/-
Signs of isolated monopoles on a cylinder between two perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Signs.ChangedCylinder
import Canon.Lemmas.MonopoleFloer.Signs.ComplexSign

/-!
# Signs of monopoles between two perturbations

An isolated monopole on a cylinder between two perturbations has the sign of its linearised
equation.  This is the sign in normal form for all limits, up to one sign for each limit and up to
the sign of the cylinder at complex linear limits.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.monopoles`: the limits at the two ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsComplexSign.exists_isMultiple_limits`:
  **the signs of the operators**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsComplexSign.sgn_eq`: **the signs of
  isolated monopoles**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsComplexSign.sgn_clock_eq`: the signs of
  monopoles that are isolated by clocks.
-/

open scoped ContDiff
open Set Filter Function MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {D : SliceDatum}
  {j : OpenPartialHomeomorph (ℝ × D.Slice) M} (hj : D.spinc.pairs.IsIdentification S.pairs j)
  (hs : j.source = univ) (ht : j.target = univ)

omit [T2Space M] in
/-- The complex structure of square integrable pairs on the cylinder is that on the
four-manifold. -/
private theorem lpI_lpEquiv (f : Lp PairSpace 2 T.volume) :
    D.lpI (hj.toIsIdentification.lpEquiv PairSpace hs ht f) =
      hj.toIsIdentification.lpEquiv PairSpace hs ht (pairI.compLpL 2 T.volume f) := Lp.ext <| by
  filter_upwards [SliceDatum.coeFn_lpI (hj.toIsIdentification.lpEquiv PairSpace hs ht f),
    hj.toIsIdentification.coeFn_lpEquiv hs ht f,
    hj.toIsIdentification.coeFn_lpEquiv hs ht (pairI.compLpL 2 T.volume f),
    hj.toIsIdentification.ae_comp (pairI.coeFn_compLpL (p := 2) f)] with x h1 h2 h3 h4
  rw [h1, h2, h3, Function.comp_apply, Function.comp_apply, h4 (hs ▸ mem_univ x)]

/-- The complex structure of pairs of class `L²_1` on the cylinder, on the four-manifold. -/
private abbrev carriedI : S.pairs.jets →L[ℝ] S.pairs.jets :=
  (hj.jetEquiv hs ht).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L D.jetsI ∘L
    (hj.jetEquiv hs ht).toContinuousLinearEquiv.toContinuousLinearMap

private theorem isPairI_carriedI : S.IsPairI 1 (carriedI hj hs ht) := by
  intro u
  have h1 : S.pairs.jetValue (carriedI hj hs ht u) =
      pairI.compLpL 2 T.volume (S.pairs.jetValue u) := by
    refine (hj.toIsIdentification.lpEquiv PairSpace hs ht).injective ?_
    rw [← lpI_lpEquiv hj, ← hj.jetValue_jetEquiv, ← hj.jetValue_jetEquiv]
    refine (congrArg _ ((hj.jetEquiv hs ht).apply_symm_apply _)).trans ?_
    exact Lp.ext ((SliceDatum.coeFn_jetValue_jetsI _).trans (SliceDatum.coeFn_lpI _).symm)
  rw [h1]
  filter_upwards [pairI.coeFn_compLpL (p := 2) (S.pairs.jetValue u)] with x h2
  have h3 : (1 : T.Metric).toFun x = 1 := rfl
  rw [h2, h3, matrixMap_one]
  rfl

omit [T2Space M] in
private theorem lpEquiv_symm_lpI (v : Lp PairSpace 2 D.metric.cylinder.volume) :
    (hj.toIsIdentification.lpEquiv PairSpace hs ht).symm (D.lpI v) =
      pairI.compLpL 2 T.volume ((hj.toIsIdentification.lpEquiv PairSpace hs ht).symm v) := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← lpI_lpEquiv hj, LinearIsometryEquiv.apply_symm_apply]

/-- Operators over the cylinder are almost complex linear at complex linear limits. -/
private theorem isAlmostComplex_of_mem_lines {β β' : D.ComplexTerm} {ε : ℝ} {hε : ε * ε = 1}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines ε hε β.1 β'.1) : PropertyP.IsAlmostComplex D.jetsI D.lpI K := by
  exact MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := D.metric.cylinderEnd ε hε)
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (A := D.jetsI) (A' := D.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) SliceDatum.coeFn_jetValue_jetsI SliceDatum.coeFn_lpI
    SliceDatum.jetsI_comp_jetsI SliceDatum.lpI_comp_lpI (SliceDatum.line_comp_jetsI β.2.1)
    (SliceDatum.line_comp_jetsI β'.2.1) hK

/-- The complex signs on the four-manifold are those on the cylinder. -/
private theorem isMultiple_complexSigns_carried (β β' : D.ComplexTerm) :
    IsMultiple 1 (D.lines (-1) (by norm_num) β.1 β'.1) (complexSigns D.jetsI D.lpI)
      (Cobordism.carriedSigns hj hs ht
        (complexSigns (carriedI hj hs ht) (pairI.compLpL 2 T.volume))) := by
  have h1 (u : D.spinc.pairs.jets) : (hj.jetEquiv hs ht).symm (D.jetsI u) =
      carriedI hj hs ht ((hj.jetEquiv hs ht).symm u) :=
    congrArg (fun v => (hj.jetEquiv hs ht).symm (D.jetsI v))
      ((hj.jetEquiv hs ht).apply_symm_apply u).symm
  exact isMultiple_complexSigns (a := (hj.jetEquiv hs ht).symm.toContinuousLinearEquiv)
    (b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).symm.toContinuousLinearEquiv)
    SliceDatum.jetsI_comp_jetsI SliceDatum.lpI_comp_lpI h1 (lpEquiv_symm_lpI hj hs ht)
    fun K hK => isAlmostComplex_of_mem_lines hK

private theorem isMultiple_labels {N N' : CountedDatum} {W : S.Continuation N N'}
    {σ : (∀ k, (slices N N' k).Label) → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
    {τ : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)} {η : ℤ}
    (h : ∀ x : ∀ k, (slices N N' k).ComplexTerm,
      IsMultiple η (W.operators (fun k => .inr (x k)) 1) τ (σ fun k => .inr (x k)))
    (β : N.ComplexTerm) (β' : N'.ComplexTerm) :
    IsMultiple η (W.operators (labels (.inr β) (.inr β')) 1) τ (σ (labels (.inr β) (.inr β'))) := by
  have h1 := h (Sum.rec (fun _ => β) fun _ => β')
  have h2 : labels (.inr β) (.inr β') = fun k => .inr
      (Sum.rec (motive := fun k => (slices N N' k).ComplexTerm) (fun _ => β) (fun _ => β') k) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rwa [h2]

variable {c c' : D.Change} {hc : c.datum.IsRegular} {hc' : c'.datum.IsRegular}
  {d : c.datum.OrientationData} {d' : c'.datum.OrientationData}
  {W : S.Continuation (hc.counted d) (hc'.counted d')} {r r' : ℝ}
  (hl : ∀ p, 0 < -1 * p.1 → W.toEnds.map (.inl ()) p = j (p.1 + -1 * r, p.2))
  (hr : ∀ p, 0 < 1 * p.1 → W.toEnds.map (.inr ()) p = j (p.1 + 1 * r', p.2))
  {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {e : c.datum.Label → ℤ} {e' : c'.datum.Label → ℤ}
  (he : c.IsLimitSign hc.hasRegularLines ρ (hc.counted d).normalSigns.line e)
  (he' : c'.IsLimitSign hc'.hasRegularLines ρ (hc'.counted d').normalSigns.line e') {η : ℤˣ}
  (hη : W.IsComplexSign η)

include hl hr hρ he he' hη in
/-- **The signs of the operators** are signs in normal form for all limits, up to one sign for each
limit and up to the sign of the cylinder. -/
theorem IsComplexSign.exists_isMultiple_limits :
    ∃ (φ : ∀ k, (slices (hc.counted d) (hc'.counted d') k).metric.FormTerm) (o : FormSigns T)
      (σ : W.NormalSigns (fun _ => 0) parity (endSigns (hc.counted d) (hc'.counted d')) φ o),
      W.signs = (σ.areClassSigns isRegular_slices (orientations (hc.counted d) (hc'.counted d'))
        parity_eq).signSystem isRegular_slices ∧
      ∀ (s : c.datum.Label) (t : c'.datum.Label),
        IsMultiple (η * (e s * e' t)) (D.lines (-1) (by norm_num) t.term s.term)
          (ρ (c'.toLimit hc'.hasRegularLines t) (c.toLimit hc.hasRegularLines s))
          (Cobordism.carriedSigns hj hs ht
            (σ.sign (labels (N := hc.counted d) (N' := hc'.counted d') s t) 1)) := by
  obtain ⟨φ, o, σ, hσ, h1⟩ := hη
  obtain ⟨η', -, h2⟩ := Continuation.exists_isMultiple_limits hj hs ht hl hr hρ he he' σ
  have h3 : η' = η := by
    obtain ⟨β⟩ : Nonempty D.ComplexTerm := inferInstance
    obtain ⟨p, q, K, hK, i⟩ :=
      (SliceDatum.isGlueing_limits 0 (.inr β) (.inr β) (.inr β)).whole.exists_isInvertible
    have h3 := isMultiple_labels (N := hc.counted d) (N' := hc'.counted d')
      (σ := fun x => σ.sign x 1) (fun x => h1 x 1 _ (isPairI_carriedI hj hs ht)) β β
    have h4 := h3 _ (corner_carried_symm_mem (a := (hj.jetEquiv hs ht).toContinuousLinearEquiv)
      (b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv)
      (carriedOperator_mem_labels hj hs ht hl hr hK)) (isInvertible_carried i)
    have h5 := h2 (.inr β) (.inr β) K hK i
    have h6 : e (.inr β) = 1 := he.eq_one β
    have h7 : e' (.inr β) = 1 := he'.eq_one β
    rw [h6, h7, mul_one, mul_one] at h5
    have h8 := isMultiple_complexSigns_carried hj hs ht β β K hK i
    have h9 := hρ.eq_given ⟨β, rfl⟩ ⟨β, rfl⟩ K hK i
    rw [one_mul] at h8 h9
    exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one ((hρ.orients _ _).mul_self hK i))
      (h5.symm.trans (h4.trans (congrArg ((η : ℤ) * ·) (h8.trans h9))))
  exact ⟨φ, o, σ, hσ, h3 ▸ h2⟩

/-- Monopoles as limits at the two ends. -/
def monopoles {N N' : CountedDatum} (x : N.Monopole) (y : N'.Monopole) :
    ∀ k, (slices N N' k).Monopole
  | .inl _ => x
  | .inr _ => y

private theorem inl_monopoles {N N' : CountedDatum} (x : N.Monopole) (y : N'.Monopole) :
    (fun k => .inl (monopoles x y k) : ∀ k, (slices N N' k).Label) = labels (.inl x) (.inl y) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

include hl hr hρ he he' hη in
/-- **The sign of an isolated monopole with clocks** is that of its linearised equation with the
derivatives of the clocks as further equations. -/
theorem IsComplexSign.sgn_clock_eq {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] {P : S.Family Unit} (hP : P.IsCylindrical W) (hP1 : P.metric () = 1)
    {x : c.datum.Monopole} {y : c'.datum.Monopole} {u : M → PairSpace}
    (hu : ((), u) ∈ P.solutions
      (W.near (monopoles (N := hc.counted d) (N' := hc'.counted d') x y)))
    {h : (M → PairSpace) → Φ} (hu' : (P.problem fun _ => h).IsRegular ((), u))
    {K : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hK : corner (bordered K) ∈ D.lines (-1) (by norm_num)
      (SliceDatum.Label.term (N := c'.datum) (.inl y))
      (SliceDatum.Label.term (N := c.datum) (.inl x)))
    (hK' : ∀ J : S.pairs.jets, (P.problem fun _ => h).linearization ((), u) ((), J) =
      ((hj.toIsIdentification.lpEquiv PairSpace hs ht).symm (K ((), hj.jetEquiv hs ht J)).1,
        (K ((), hj.jetEquiv hs ht J)).2)) :
    (W.signs.signs hP fun k =>
        (monopoles (N := hc.counted d) (N' := hc'.counted d') x y k).toClass).sgn ((), u)
      ((P.problem fun _ => h).linearization ((), u)) =
      η * (e (.inl x) * e' (.inl y)) * ρ (c'.toLimit hc'.hasRegularLines (.inl y))
        (c.toLimit hc.hasRegularLines (.inl x)) (bordered K) := by
  obtain ⟨φ, o, σ, hσ, h0⟩ := hη.exists_isMultiple_limits hj hs ht hl hr hρ he he'
  obtain ⟨L, hL, hi⟩ := hu'
  rw [hL.linearization_eq] at hK' ⊢
  let a := (hj.jetEquiv hs ht).toContinuousLinearEquiv
  let b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv
  have h1 := (σ.areClassSigns isRegular_slices (orientations (hc.counted d) (hc'.counted d'))
    parity_eq).isGivenBy isRegular_slices hP univ
      (monopoles (N := hc.counted d) (N' := hc'.counted d') x y)
  have h2 : ((), u) ∈ P.solutions (withLimits W.toEnd fun k =>
      (monopoles (N := hc.counted d) (N' := hc'.counted d') x y k).toClass) :=
    ⟨hu.1, W.near_subset _ hu.2⟩
  have h3 : carried a b (bordered L) = bordered K := ContinuousLinearMap.ext fun ⟨J, _⟩ => by
    have h3 := hK' (a.symm J)
    rw [show hj.jetEquiv hs ht (a.symm J) = J from a.apply_symm_apply J] at h3
    refine (congrArg (fun v => (b v.1, (Module.finBasis ℝ Φ).equivFunL v.2)) h3).trans ?_
    exact Prod.ext (b.apply_symm_apply _) rfl
  have h4 := h1.sign_eq (y := ⟨((), u), hu.1, mem_univ _, hu.2⟩) (S := bordered L)
    ((corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL hu.1.isField))
      (isInvertible_bordered hi)
  have h5 : hP.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hP1
  have h6 := h0 (.inl x) (.inl y) (carried a b (bordered L)) (h3 ▸ hK)
    (isInvertible_carried (isInvertible_bordered hi))
  rw [hσ]
  refine (dif_pos h2).trans (h4.trans ?_)
  refine (congrArg (fun G => σ.sign (fun k =>
    .inl (monopoles (N := hc.counted d) (N' := hc'.counted d') x y k)) G (bordered L)) h5).trans ?_
  refine (congrArg (fun z => σ.sign z 1 (bordered L))
    (inl_monopoles (N := hc.counted d) (N' := hc'.counted d') x y)).trans ?_
  rw [← h3]
  refine Eq.trans ?_ h6
  exact (congrArg (fun K => σ.sign (labels (N := hc.counted d) (N' := hc'.counted d') (.inl x)
    (.inl y)) 1 K) (carried_symm_carried (a := a) (b := b) (bordered L))).symm

section Corner

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ} {K : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

/-- The sign of an operator without borders. -/
private theorem apply_eq_of_corner (σ : BorderFunction E F) (hp : p = 0) (hq : q = 0)
    {K' : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)} (h : corner K = corner K') : σ K = σ K' := by
  subst hp hq
  have h1 : K = K' := ContinuousLinearMap.ext fun x => by
    obtain ⟨x, y⟩ := x
    obtain rfl : y = 0 := Subsingleton.elim _ _
    exact Prod.ext (DFunLike.congr_fun h x) (Subsingleton.elim _ _)
  rw [h1]

end Corner

include hl hr hρ he he' hη in
/-- **The sign of an isolated monopole** is that of its linearised equation in normal form for all
limits, up to one sign for each limit and up to the sign of the cylinder. -/
theorem IsComplexSign.sgn_eq {P : S.Family Unit} (hP : P.IsCylindrical W) (hP1 : P.metric () = 1)
    {x : c.datum.Monopole} {y : c'.datum.Monopole} {u : M → PairSpace}
    (hu : ((), u) ∈ P.solutions
      (W.near (monopoles (N := hc.counted d) (N' := hc'.counted d') x y)))
    (hu' : (P.problem fun _ _ => ()).IsRegular ((), u))
    {K : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin 0 → ℝ)}
    (hK : corner K ∈ D.lines (-1) (by norm_num) (SliceDatum.Label.term (N := c'.datum) (.inl y))
      (SliceDatum.Label.term (N := c.datum) (.inl x)))
    (hK' : (P.problem fun _ _ => ()).fieldOperator ((), u) =
      carriedOperator hj hs ht (corner K)) :
    (W.signs.signs hP fun k =>
        (monopoles (N := hc.counted d) (N' := hc'.counted d') x y k).toClass).sgn ((), u)
      ((P.problem fun _ _ => ()).linearization ((), u)) =
      η * (e (.inl x) * e' (.inl y)) * ρ (c'.toLimit hc'.hasRegularLines (.inl y))
        (c.toLimit hc.hasRegularLines (.inl x)) K := by
  let K' : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Unit :=
    (corner K ∘L .snd ℝ Unit _).prod 0
  have h1 : corner (bordered K') = corner K := corner_bordered K'
  obtain ⟨L, hL, -⟩ := id hu'
  refine (hη.sgn_clock_eq hj hs ht hl hr hρ he he' hP hP1 hu hu' (h1 ▸ hK) fun J => ?_).trans
    (congrArg _ (apply_eq_of_corner _ Module.finrank_zero_of_subsingleton
      Module.finrank_zero_of_subsingleton h1))
  rw [hL.linearization_eq]
  exact Prod.ext (DFunLike.congr_fun
    ((Family.fst_comp_eq_fieldOperator hL hu.1.isField).trans hK') J) rfl

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
