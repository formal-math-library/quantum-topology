/-
Complex linear operators over a moving cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LinePieces
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.MonopoleFloer.Signs.PairStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexParts

/-!
# Complex linear operators over a moving cylinder

Let the metric of a cylinder move near one time, and let complex linear limits at its ends be near a
complex linear term at this time.  Then an operator with these limits is complex linear, and it is
near the operator over the product with this term.  So its complex sign is one.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_mem_operators_complexSigns`: **complex linear
  operators.**
-/

open Filter MeasureTheory Set UniformSpace
open scoped ContDiff Manifold NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Paths

variable {F F' V V' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V']

/-- The constant operator `β` on paths, as an operator on the values. -/
private def onValues (p : F ≃L[ℝ] SquarePaths V) (β : V →L[ℝ] V) : F →L[ℝ] F :=
  p.symm.toContinuousLinearMap ∘L β.compLpL 2 volume ∘L p.toContinuousLinearMap

private theorem apply_onValues (p : F ≃L[ℝ] SquarePaths V) (β : V →L[ℝ] V) (f : F) :
    p (onValues p β f) = β.compLpL 2 volume (p f) := p.apply_symm_apply _

private theorem pathEquiv_compLpL (A : V' ≃L[ℝ] V) (β : V' →L[ℝ] V') (g : SquarePaths V') :
    pathEquiv A (β.compLpL 2 volume g) = (A.arrowCongr A β).compLpL 2 volume (pathEquiv A g) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_pathEquiv A (β.compLpL 2 volume g), β.coeFn_compLpL (p := 2) g,
    (A.arrowCongr A β).coeFn_compLpL (p := 2) (pathEquiv A g), coeFn_pathEquiv A g]
    with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact congrArg (fun x => A (β x)) (A.symm_apply_apply _).symm

private theorem norm_compLpL_sub_le (β y : V →L[ℝ] V) (g : SquarePaths V) :
    ‖β.compLpL 2 volume g - y.compLpL 2 volume g‖ ≤ ‖β - y‖ * ‖g‖ := by
  have h1 := ContinuousLinearMap.add_compLpL (p := 2) (μ := (volume : Measure ℝ)) (β - y) y
  rw [sub_add_cancel] at h1
  rw [h1, add_apply, add_sub_cancel_right]
  exact ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.norm_compLpL_le _) g

variable {Q : Pieces F F (F × F') (F × F')} {σ : ℝ} {hσ : σ * σ = 1} {a : ℝ} {r : Ioi (0 : ℝ)}
  {p : F ≃L[ℝ] SquarePaths V} {e : F' ≃L[ℝ] SquarePaths V'} {A : V' ≃L[ℝ] V}

/-- Near constant operators on an end. -/
private theorem norm_attach_sub_le (hQ : Q.IsCarried (timePieces hσ a r) p p
      (p.prodCongr (e.trans (pathEquiv A))) (p.prodCongr (e.trans (pathEquiv A))))
    (β : V' →L[ℝ] V') (y : V →L[ℝ] V) (f : F) :
    ‖p ((Q.attach (onValues e β) - onValues p y ∘L Q.tail) f)‖ ≤
      4 * ‖A.arrowCongr A β - y‖ * ‖p f‖ := by
  obtain ⟨g, hg⟩ : ∃ g, ((timePieces hσ a r).cut (p f)).2 = g := ⟨_, rfl⟩
  have hg' : e.trans (pathEquiv A) (Q.cut f).2 = g :=
    (congrArg Prod.snd (hQ.cut f)).symm.trans hg
  have h1 : p (Q.attach (onValues e β) f) =
      (timePieces hσ a r).glueF (0, (A.arrowCongr A β).compLpL 2 volume g) := by
    refine (hQ.glueF _).symm.trans (congrArg _ (Prod.ext (map_zero p) ?_))
    exact (congrArg (pathEquiv A) (apply_onValues e β _)).trans ((pathEquiv_compLpL _ _ _).trans
      (congrArg _ hg'))
  have h2 : p (onValues p y (Q.tail f)) =
      (timePieces hσ a r).glueF (0, y.compLpL 2 volume g) := by
    have h3 : p (Q.tail f) = (timePieces hσ a r).glue (0, g) :=
      (hQ.glue _).symm.trans (congrArg _ (Prod.ext (map_zero p) hg'))
    rw [apply_onValues, h3]
    refine (map_add (y.compLpL 2 volume) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact (compLpL_cutPath _ _ _ _).trans (congrArg _ (map_zero _))
    · exact compLpL_cutPath _ _ _ _
  have hP := isBoundedBy_timePieces (H := V) hσ a r
  have h3 := (norm_snd_le _).trans (hP.norm_cut (p f))
  have h4 := (norm_compLpL_sub_le (A.arrowCongr A β) y g).trans
    (mul_le_mul_of_nonneg_left (hg ▸ h3) (norm_nonneg _))
  rw [sub_apply, ContinuousLinearMap.comp_apply, map_sub, h1, h2, ← map_sub, Prod.mk_sub_mk,
    sub_zero]
  refine (hP.norm_glueF _).trans ?_
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  linarith

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {i : E ≃L[ℝ] E'} {j : F ≃L[ℝ] F'} {v : E →L[ℝ] F} {v' : E' →L[ℝ] F'}
  {D : E →L[ℝ] F} {D' : E' →L[ℝ] F'} {d c : ℝ} {y : V →L[ℝ] V} {R : F' →L[ℝ] F'}

/-- Operators with near terms of order zero. -/
private theorem norm_add_comp_sub_le (hv : ∀ u, v' (i u) = j (v u))
    (hD : ‖j.symm.toContinuousLinearMap ∘L D' ∘L i.toContinuousLinearMap - D‖ ≤ d) (hc : 0 ≤ c)
    (hR : ∀ f, ‖j.symm.trans p (R f)‖ ≤ c * ‖j.symm.trans p f‖) :
    ‖j.symm.toContinuousLinearMap ∘L (D' + (onValues (j.symm.trans p) y + R) ∘L v') ∘L
      i.toContinuousLinearMap - (D + onValues p y ∘L v)‖ ≤
        d + c * (‖p.symm.toContinuousLinearMap‖ * (‖p.toContinuousLinearMap‖ * ‖v‖)) := by
  have hd := (norm_nonneg _).trans hD
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ hD u
  have h2 := hR (j (v u))
  have h3 : j.symm.trans p (j (v u)) = p (v u) := congrArg p (j.symm_apply_apply _)
  have h4 := p.symm.toContinuousLinearMap.le_opNorm (j.symm.trans p (R (j (v u))))
  have h5 : p.symm.toContinuousLinearMap (j.symm.trans p (R (j (v u)))) = j.symm (R (j (v u))) :=
    p.symm_apply_apply _
  have h6 := (p.toContinuousLinearMap.le_opNorm (v u)).trans
    (mul_le_mul_of_nonneg_left (v.le_opNorm u) (norm_nonneg _))
  have h7 : (j.symm.toContinuousLinearMap ∘L (D' + (onValues (j.symm.trans p) y + R) ∘L v') ∘L
      i.toContinuousLinearMap - (D + onValues p y ∘L v)) u =
      (j.symm.toContinuousLinearMap ∘L D' ∘L i.toContinuousLinearMap - D) u +
        j.symm (R (j (v u))) := by
    simp [hv, onValues]
    abel
  rw [h3] at h2
  rw [h5] at h4
  rw [h7]
  refine (norm_add_le _ _).trans ((add_le_add h1 (h4.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left h6 hc)) (norm_nonneg _)))).trans_eq ?_)
  ring

end Paths

private theorem exists_forall_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : E →L[ℝ] F}
    (hZ : Z.IsInvertible) : ∃ c > 0, ∀ X, ‖X - Z‖ ≤ c → X.IsInvertible := by
  obtain ⟨M, rfl⟩ := hZ
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 M.nhds
  exact ⟨r / 2, half_pos hr, fun X hX => h (mem_ball_iff_norm.2 (hX.trans_lt (half_lt_self hr)))⟩

private theorem exists_number {m C G : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hG : 0 ≤ G) (n B : ℝ) :
    ∃ ρ > 0, ∀ δ ≤ ρ, ∀ d ≤ 2 * G * δ + n * (4 * ρ) * B, C * d ≤ m := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_mul_lt hm (C * (2 * G + n * 4 * B))
  refine ⟨ρ, hρ, fun δ hδ d hd => (mul_le_mul_of_nonneg_left ?_ hC).trans
    ((mul_assoc C _ ρ).symm.trans_le h.le)⟩
  linarith [mul_le_mul_of_nonneg_left hδ hG]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle (isIdentification_pairs isSmooth_pairs_stretch)

private theorem SliceDatum.lineTerm_eq {N : SliceDatum} (β : N.ZeroTerm) :
    MetricBundle.lineTerm (Ψ := N.metric.cylinderEnd 1 (by norm_num)) N.pairs
      (slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair)
      (slicePair.symm.toContinuousLinearEquiv : SlicePair →L[ℝ] PairSpace) β =
        onValues N.valuePaths β := by
  have h1 (f : SquarePaths (Completion (SmoothSection N.pairs))) :
      FloerAnalysis.fibreMul volume 2 (.const ℝ β) f = β.compLpL 2 volume f :=
    Lp.ext ((FloerAnalysis.coeFn_fibreMul _ f).trans (β.coeFn_compLpL f).symm)
  exact ContinuousLinearMap.ext fun f => congrArg N.valuePaths.symm (h1 (N.valuePaths f))

/-- A constant operator over the cylinder. -/
private theorem SliceDatum.line_const_eq {N : SliceDatum} (β : N.ZeroTerm) :
    N.line (.const ℝ β) = N.spinc.pairs.diracOperator pairSymbol 0 +
      onValues N.valuePaths β ∘L N.spinc.pairs.jetValue := by
  rw [← lineTerm_eq]
  exact ContinuousLinearMap.ext fun u => MetricBundle.diracOperator_eq_add u

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

private theorem metricOperator_one_eq :
    S.metricOperator 1 = S.pairs.diracOperator pairSymbol 0 :=
  MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- The values of pairs which are cut. -/
private theorem jetValue_cut (k : κ) (a : Ioi (0 : ℝ)) (u : S.pairs.jets) :
    (N k).spinc.pairs.jetValue ((W.pieces k a).cut u).2 =
      ((W.pieces k a).cutF (S.pairs.jetValue u)).2 :=
  (W.isEndSystem.neck k a.2).swap.isSharedCutoff.jetValue_cutJets
    (W.isEndSystem.isIdentification_neck_right k a.2 (N k).isIdentification_pairs
      (isIdentification_pairs (W.isIdentification_plus k))) u

/-- The values of the part of a pair over an end. -/
private theorem jetValue_tail (k : κ) (a : Ioi (0 : ℝ)) (u : S.pairs.jets) :
    S.pairs.jetValue ((W.pieces k a).tail u) =
      (W.pieces k a).values.tail (S.pairs.jetValue u) := by
  have h1 := ((W.isEndSystem.neck k a.2).isSharedCutoff.symm.jetValue_cutJets
    (W.isEndSystem.isIdentification_neck_left k a.2 S.pairs).symm 0).trans
      (congrArg _ (map_zero S.pairs.jetValue))
  have h2 := (W.isEndSystem.neck k a.2).swap.isSharedCutoff.symm.jetValue_cutJets
    (W.isEndSystem.isIdentification_neck_right k a.2 (N k).isIdentification_pairs
      (isIdentification_pairs (W.isIdentification_plus k))).symm ((W.pieces k a).cut u).2
  exact (map_add S.pairs.jetValue _ _).trans
    (congrArg₂ (· + ·) h1 (h2.trans (congrArg _ (jetValue_cut W k a u))))

variable [Fintype κ]

private theorem eventually_add_sum_mem (x : ∀ k, (N k).Label) :
    ∀ᶠ a in atTop, S.metricOperator 1 + ∑ k, (W.pieces k a).attach
      (onValues (N k).valuePaths (x k).term ∘L (N k).spinc.pairs.jetValue) ∈ W.operators x 1 := by
  simp only [← SliceDatum.lineTerm_eq]
  rw [SpincBundle.Ends.operators, metricOperator_one_eq]
  exact W.isEndSystem.eventually_add_sum_attach_mem (W := PairSpace)
    (F := fun k => (N k).pairs) (F' := fun k => (N k).spinc.pairs) (G := S.pairs)
    (L := (slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair))
    (L' := (slicePair.symm.toContinuousLinearEquiv : SlicePair →L[ℝ] PairSpace))
    (β := fun k => (x k).term) (γ := pairSymbol) (fun k => (N k).isIdentification_pairs)
    fun k => isIdentification_pairs (W.isIdentification_plus k)

/-- **Operators with given limits** whose term of order zero is `B` off the ends. -/
private theorem eventually_add_mem_operators (x : ∀ k, (N k).Label)
    (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume) : ∀ᶠ a in atTop,
    S.metricOperator 1 + (B + ∑ k, ((W.pieces k a).values.attach
      (onValues (N k).valuePaths (x k).term) - B ∘L (W.pieces k a).values.tail)) ∘L
        S.pairs.jetValue ∈ W.operators x 1 := by
  filter_upwards [eventually_add_sum_mem W x] with a ha
  rw [← W.hull_operators]
  refine ⟨_, ha, (congrArg (· ∈ PropertyP.approximable S.pairs.jets (Lp PairSpace 2 T.volume))
    (ContinuousLinearMap.ext fun u => ?_)).mp (W.isEndSystem.comp_core_mem (W := PairSpace)
      (F' := fun k => (N k).spinc.pairs) (fun k => (N k).isIdentification_pairs)
        (fun k => isIdentification_pairs (W.isIdentification_plus k)) B a)⟩
  have h2 : core W.pieces a u = u - ∑ k, (W.pieces k a).tail u := by
    rw [core, sub_apply, sum_apply]
    rfl
  have h3 (k : κ) : (W.pieces k a).attach
      (onValues (N k).valuePaths (x k).term ∘L (N k).spinc.pairs.jetValue) u =
        (W.pieces k a).values.attach (onValues (N k).valuePaths (x k).term) (S.pairs.jetValue u) :=
    congrArg (fun v => (W.pieces k a).glueF (0, onValues (N k).valuePaths (x k).term v))
      (jetValue_cut W k a u)
  refine (congrArg (fun v => B (S.pairs.jetValue v)) h2).trans ?_
  simp only [map_sub, map_sum, jetValue_tail, add_apply, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply, h3, Finset.sum_sub_distrib]
  abel

end Ends

section Near

variable {D : SliceDatum} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × D.Slice) 4}
  {S : SpincBundle T} {δ : ℝ≥0} (h : D.spinc.pairs.IsNear S.pairs δ)

/-- The complex structures of square integrable pairs are the same. -/
private theorem lpI_lpEquiv_symm (f : Lp PairSpace 2 T.volume) :
    D.lpI ((h.lpEquiv PairSpace).symm f) =
      (h.lpEquiv PairSpace).symm (pairI.compLpL 2 T.volume f) := by
  have h1 := h.compLpL_lpEquiv h pairI ((h.lpEquiv PairSpace).symm f)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The complex structures of pairs of class `L²_1` are the same. -/
private theorem isPairI_apply {A : S.pairs.jets →L[ℝ] S.pairs.jets} (hA : S.IsPairI 1 A)
    (u : D.spinc.pairs.jets) : A (h.jetEquiv u) = h.jetEquiv (D.jetsI u) := by
  refine S.pairs.injective_jetValue (Lp.ext ?_)
  have h0 : T.volume ≪ D.metric.cylinder.volume :=
    Measure.absolutelyContinuous_of_le_smul h.volume_le
  filter_upwards [hA.coeFn_jetValue (h.jetEquiv u), h.coeFn_jetEquiv u,
    h.coeFn_jetEquiv (D.jetsI u), h0.ae_le (SliceDatum.coeFn_jetValue_jetsI u)] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2]
  exact DFunLike.congr_fun framePairI_one _

/-- Pairs for the near metric as paths of pairs over the slice. -/
private def nearPaths : Lp PairSpace 2 T.volume ≃L[ℝ]
    SquarePaths (Completion (SmoothSection D.pairs)) :=
  (h.lpEquiv PairSpace).symm.trans D.valuePaths

/-- The distance of an operator for the near metric from one over the cylinder. -/
private def nearDist (X : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)
    (Z : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume) : ℝ :=
  ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L X ∘L h.jetEquiv.toContinuousLinearMap - Z‖

/-- A bound for the terms of order zero. -/
private def termBound (D : SliceDatum) : ℝ := ‖D.valuePaths.symm.toContinuousLinearMap‖ *
  (‖D.valuePaths.toContinuousLinearMap‖ * ‖D.spinc.pairs.jetValue‖)

private theorem nearDist_le {y : D.ZeroTerm}
    {R : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ f, ‖nearPaths h (R f)‖ ≤ c * ‖nearPaths h f‖)
    {X : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume} (hX : X = S.pairs.diracOperator pairSymbol 0)
    {Z : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hZ : Z = D.spinc.pairs.diracOperator pairSymbol 0 +
      onValues D.valuePaths y ∘L D.spinc.pairs.jetValue) :
    nearDist h (X + (onValues (nearPaths h) y + R) ∘L S.pairs.jetValue) Z ≤
      2 * ‖symbolMap pairSymbol‖ * δ + c * termBound D := by
  subst hX hZ
  exact norm_add_comp_sub_le (fun u => h.jetValue_jetEquiv u)
    (h.norm_diracOperator_sub_le pairSymbol) hc hR

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {σ : κ → ℝ} (W : S.Ends N σ)
  {A : ∀ k, Completion (SmoothSection (N k).pairs) ≃L[ℝ] Completion (SmoothSection D.pairs)}
  {a : κ → ℝ}

/-- The ends are cut like paths of pairs over the slice. -/
private def AreCarried (A : ∀ k, Completion (SmoothSection (N k).pairs) ≃L[ℝ]
    Completion (SmoothSection D.pairs)) (a : κ → ℝ) : Prop :=
  ∀ k r, (W.pieces k r).values.IsCarried (timePieces (W.sign_mul_self k) (a k) r) (nearPaths h)
    (nearPaths h) ((nearPaths h).prodCongr ((N k).valuePaths.trans (pathEquiv (A k))))
      ((nearPaths h).prodCongr ((N k).valuePaths.trans (pathEquiv (A k))))

/-- **Operators with near limits** for a near metric. -/
private theorem exists_mem_operators_nearDist_le (hW : AreCarried h W A a) (y : D.ZeroTerm)
    (x : ∀ k, (N k).Label) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ∀ k, ‖(A k).arrowCongr (A k) (x k).term - y‖ ≤ ρ) :
    ∃ K ∈ W.operators x 1, nearDist h K (D.line (.const ℝ y)) ≤
      2 * ‖symbolMap pairSymbol‖ * δ + Fintype.card κ * (4 * ρ) * termBound D := by
  obtain ⟨r, hr⟩ := (eventually_add_mem_operators W x (onValues (nearPaths h) y)).exists
  refine ⟨_, hr, nearDist_le h (by positivity) (fun f => ?_) metricOperator_one_eq
    (SliceDatum.line_const_eq y)⟩
  rw [sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * ρ * ‖nearPaths h f‖)
    fun k _ => (norm_attach_sub_le (hW k r) (x k).term y f).trans ?_).trans_eq ?_)
  · gcongr
    exact hx k
  · rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc]

/-- **Complex linear operators with near limits** for a near metric. -/
private theorem exists_mem_complexSigns_eq_one (hW : AreCarried h W A a)
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x)) {y : D.ComplexTerm}
    (x : ∀ k, (N k).ComplexTerm) {ρ c ε : ℝ} (hρ : 0 ≤ ρ)
    (hx : ∀ k, ‖(A k).arrowCongr (A k) (x k).1 - y.1‖ ≤ ρ)
    (hc : ∀ X, ‖X - D.line (.const ℝ y.1)‖ ≤ c → X.IsInvertible)
    (H : ∀ d ≤ 2 * ‖symbolMap pairSymbol‖ * δ + Fintype.card κ * (4 * ρ) * termBound D,
      (1 + ‖D.lpI‖ * ‖D.jetsI‖) * d ≤ min ε c) :
    ∃ K ∈ W.operators (fun k => .inr (x k)) 1, nearDist h K (D.line (.const ℝ y.1)) ≤ ε ∧
      ∀ A, S.IsPairI 1 A →
        complexSigns A (pairI.compLpL 2 T.volume) (withoutBorder K) = 1 := by
  obtain ⟨K, hK, h1⟩ := exists_mem_operators_nearDist_le h W hW y.1 (fun k => .inr (x k)) hρ hx
  obtain ⟨A, hA⟩ := W.exists_isPairI hI 1
  have hJ : pairI.compLpL 2 T.volume ∘L pairI.compLpL 2 T.volume = -.id ℝ _ :=
    compLpL_comp_self (ContinuousLinearMap.ext pairI_pairI)
  obtain ⟨K', hK', h2, h3⟩ := exists_complexSigns_eq_one (W.hull_operators _ 1) hK
    SliceDatum.lpI_comp_lpI hA.comp_self hJ
    (W.isAlmostComplex_of_mem_operators hI hA hK) (isPairI_apply h hA) (lpI_lpEquiv_symm h)
    (SliceDatum.line_comp_jetsI y.2.1) hc ((H _ h1).trans (min_le_right ε c))
  exact ⟨K', hK', h2.trans ((H _ h1).trans (min_le_left ε c)), fun A' hA' => hA'.eq hA ▸ h3⟩

variable (κ) in
/-- Numbers for the limits and for the metric. -/
private theorem exists_forall_le (y : D.ComplexTerm) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∃ c, (∀ X, ‖X - D.line (.const ℝ y.1)‖ ≤ c → X.IsInvertible) ∧
      ∀ δ ≤ ρ, ∀ d ≤ 2 * ‖symbolMap pairSymbol‖ * δ + Fintype.card κ * (4 * ρ) * termBound D,
        (1 + ‖D.lpI‖ * ‖D.jetsI‖) * d ≤ min ε c := by
  obtain ⟨c, hc, hZ⟩ := exists_forall_isInvertible y.2.2
  obtain ⟨ρ, hρ, h⟩ := exists_number (lt_min hε hc) (C := 1 + ‖D.lpI‖ * ‖D.jetsI‖) (by positivity)
    (norm_nonneg (symbolMap pairSymbol)) (Fintype.card κ : ℝ) (termBound D)
  exact ⟨ρ, hρ, c, hZ, h⟩

end Near

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

section Line

variable {s s' t : ℝ} {L : TimeLine s s'} {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {δ : ℝ≥0} (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ)

private theorem areCarried_ends
    (W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) {R : ℝ}
    (hl : ∀ p : ℝ × Y, p.1 < 0 → W.map (.inl ()) p = (p.1 - R, p.2))
    (hr : ∀ p : ℝ × Y, 0 < p.1 → W.map (.inr ()) p = (p.1 + R, p.2)) :
    AreCarried (D := P.datum t) (T := P.lineFrame L) (S := P.line L) h W (endChange c c' t)
      fun _ => -(3 + R) / 2 :=
  isCarried_linePaths W hl hr h

/-- **Complex linear operators** over one moving cylinder. -/
private theorem exists_mem_operators_of_forall {y : (P.datum t).ComplexTerm} {ε ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ X, ‖X - (P.datum t).line (.const ℝ y.1)‖ ≤ r → X.IsInvertible)
    (H : ∀ d ≤ 2 * ‖symbolMap pairSymbol‖ * δ +
      Fintype.card (Unit ⊕ Unit) * (4 * ρ) * termBound (P.datum t),
        (1 + ‖(P.datum t).lpI‖ * ‖(P.datum t).jetsI‖) * d ≤ min ε r)
    (b : ∀ k, ((Sum.elim (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) k).ComplexTerm)
    (hb : ∀ k, ‖(endChange c c' t k).arrowCongr (endChange c c' t k) (b k).1 - y.1‖ ≤ ρ) :
    let W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum :=
      ((P.toLine L).change c c').ends
    ∃ K ∈ W.operators (fun k => .inr (b k)) 1,
      nearDist (D := P.datum t) (T := P.lineFrame L) (S := P.line L) h K
        ((P.datum t).line (.const ℝ y.1)) ≤ ε ∧
      ∀ A, (P.line L).IsPairI 1 A →
        complexSigns A (pairI.compLpL 2 (P.lineFrame L).volume) (withoutBorder K) = 1 := by
  intro W
  refine exists_mem_complexSigns_eq_one (D := P.datum t) (T := P.lineFrame L) (S := P.line L) h W
    (areCarried_ends h W (R := L.bound + 20) (fun p _ => ?_) fun p _ => ?_)
      (fun _ hu => isSmooth_pairs_stretch.2
        (SliceDatum.isSmooth_pairI (isSmooth_pairs_stretch.1 hu))) b hρ hb hr H
  · show (p.1 + -1 * 20 + -1 * L.bound, p.2) = _
    exact Prod.ext (by ring) rfl
  · show (p.1 + 1 * 20 + 1 * L.bound, p.2) = _
    exact Prod.ext (by ring) rfl

end Line

variable (P)

/-- **Complex linear operators over a moving cylinder.**  Let its metric be near the product metric
at the time `t`, and let complex linear limits be near the term `y`.  An operator with these limits
is complex linear and near the constant operator with the term `y`. -/
theorem exists_mem_operators_complexSigns (t : ℝ) (y : (P.datum t).ComplexTerm) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ {s s' : ℝ} {L : TimeLine s s'} {c : (P.datum s).Change}
      {c' : (P.datum s').Change} {δ : ℝ≥0}
      (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ), δ ≤ ρ →
      ∀ b : ∀ k, ((Sum.elim (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) k).ComplexTerm,
        (∀ k, ‖(endChange c c' t k).arrowCongr (endChange c c' t k) (b k).1 - y.1‖ ≤ ρ) →
        let W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum :=
          ((P.toLine L).change c c').ends
        ∃ K ∈ W.operators (fun k => .inr (b k)) 1,
          ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L K ∘L
            h.jetEquiv.toContinuousLinearMap - (P.datum t).line (.const ℝ y.1)‖ ≤ ε ∧
          ∀ A, (P.line L).IsPairI 1 A →
            complexSigns A (pairI.compLpL 2 (P.lineFrame L).volume) (withoutBorder K) = 1 :=
  (exists_forall_le (D := P.datum t) (Unit ⊕ Unit) y hε).imp fun _ h₁ =>
    ⟨h₁.1, fun h hδ b hb => exists_mem_operators_of_forall h h₁.1.le h₁.2.choose_spec.1
      (h₁.2.choose_spec.2 _ hδ) b hb⟩

end DataPath

end FurtherProofs.MonopoleKnot
