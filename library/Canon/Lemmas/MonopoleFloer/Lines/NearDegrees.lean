/-
The degrees of monopoles at the ends of short slow lines.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineDimension
import Canon.Lemmas.MonopoleFloer.Levels.NearHessians
import Canon.Lemmas.MonopoleFloer.Levels.NearLines
import Canon.Lemmas.MonopoleFloer.Lines.JointPath
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.NearOperators

/-!
# Degrees of near monopoles

Monopoles for perturbations near one-forms at the ends of a short slow line may be near one
nondegenerate monopole.  The segment between them is a field on the line at which the linearised
equations are near the constant operator of this monopole, and so they are invertible.  Their index
is the difference of the degrees.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.isInvertible_line`: this operator.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasDegree_and_hasDegree`: the degrees.
-/

open scoped ContDiff Manifold
open Filter MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The linearised problem has index zero if its restriction to the fields is invertible. -/
private theorem index_eq_zero_of_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Unit × E →L[ℝ] F × Unit}
    (h : (.fst ℝ F Unit ∘L L ∘L .inr ℝ Unit E).IsInvertible) : L.toLinearMap.index = 0 := by
  obtain ⟨e, he⟩ := h
  let K : (Unit × E) ≃ₗ[ℝ] F × Unit :=
    (LinearEquiv.uniqueProd.trans e.toLinearEquiv).trans LinearEquiv.prodUnique.symm
  have h1 : L.toLinearMap = K.toLinearMap := LinearMap.ext fun x => Prod.ext
    ((DFunLike.congr_fun he x.2).symm) rfl
  rw [h1]
  exact LinearEquiv.index_eq_zero

/-- Operators near an invertible one are invertible. -/
private theorem exists_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}
    (h : L.IsInvertible) : ∃ η > 0, ∀ A : E →L[ℝ] F, ‖A - L‖ ≤ η → A.IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨η, hη, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 e.nhds
  exact ⟨η, hη, fun A hA => h1 (mem_closedBall_iff_norm.2 hA)⟩

/-- **Nondegenerate monopoles** have an invertible operator over the cylinder. -/
theorem SliceDatum.IsNondegenerate.isInvertible_line {D : SliceDatum}
    {x : MonopoleFloer.Field D.Slice} (hx : D.IsNondegenerate x) :
    (D.line (.const ℝ (D.limitTerm hx.1.smooth))).IsInvertible := by
  obtain ⟨c, hc, h⟩ := exists_isSliceOperator_hessian hx.1 hx.2
  refine (isInvertible_line_iff _).2 (D.isParallelSymbol_slicePairSymbol.isInvertible_evolution
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hc (isHyperbolic_of_isSymmetric
      (Q := D.hessian hx.1.smooth - D.isParallelSymbol_slicePairSymbol.operator)
      (D.limitTerm_coe hx.1.smooth) ((isSymmetric_hessian hx.1.smooth).sub
        (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol)) ?_))
  rw [add_sub_cancel]
  exact h.toIsPathBounded

/-- The equations of a line, for its own metric. -/
private theorem SliceDatum.Line.exists_equation_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [T2Space Y] {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (V : D.Line D' f f') : ∃ F : V.bundle.Family Unit, F.IsCylindrical V.ends ∧
      F.equation () = (V.equation 1).add fun _ => 0 := by
  obtain ⟨Z, hZ, hZG, hZf, -⟩ := V.ends.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  obtain ⟨F, hF, hFe, -⟩ := V.exists_family (Q := Z) hZ.posDef
    fun l x _ => ⟨by rw [hZG]; rfl, by rw [hZf]; rfl⟩
  exact ⟨F, hF.isCylindrical, by rw [hFe, hZG, hZf]⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)
  {s s' : ℝ} {L : TimeLine s s'} {c : (P.datum s).Change} {c' : (P.datum s').Change}

/-- A path of pairs with constant ends is a field on the moving cylinder with these limits. -/
private theorem isAsymptotic_pathEquiv
    (W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) {R : ℝ}
    (hR : 1 ≤ R) (hl : ∀ p : ℝ × Y, p.1 < 0 → W.map (.inl ()) p = (p.1 - R, p.2))
    (hr : ∀ p : ℝ × Y, 0 < p.1 → W.map (.inr ()) p = (p.1 + R, p.2))
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {y y' : MonopoleFloer.Field Y} (hy : ∀ τ ≤ 0, z τ = y) (hy' : ∀ τ ≥ 1, z τ = y') :
    SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) ((P.datum 0).pathEquiv (0, z)) (fun
      | .inl _ => y
      | .inr _ => y') := by
  have h1 : ((P.comp L.contDiff).datum 0).pathEquiv (0, z) = (P.datum 0).pathEquiv (0, z) :=
    congrArg (fun e => e (0, z)) ((P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0).symm
  have h2 : ((P.comp L.contDiff).datum 0).spinc.pairs.IsSmooth
      (((P.comp L.contDiff).datum 0).pathEquiv (0, z)) :=
    SliceDatum.isSmooth_path.2 ⟨contMDiff_const, hz⟩
  have h0 (r : ℝ) (x : MonopoleFloer.Field Y) {a t : ℝ} {q : Y} (h : z a = x) :
      (P.datum 0).pathEquiv (0, z) (a, q) = (P.datum r).pathEquiv (0, fun _ => x) (t, q) := by
    rw [P.pathEquiv_datum (Q := P) rfl r 0]
    exact SliceDatum.pathEquiv_congr (P.datum 0) (b := (0, fun _ => x)) (p := (a, q)) rfl h
  refine ⟨SpincBundle.isSmooth_pairs_stretch.2 (h1 ▸ h2), ?_⟩
  rintro (k | k)
  · refine ⟨0, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (fun t ht => ?_) 1⟩
    refine SpincBundle.Neck.time_slice_eq (SpincBundle.Ends.toEnd W (.inl k)).toNeck (c := 0)
      (z := fun _ => y) fun q => ?_
    have ht' : 0 < -1 * t := ht
    have h3 := congrArg ((P.datum 0).pathEquiv (0, z)) (hl (t, q) (by linarith))
    exact h3.trans (h0 s y (hy _ (by linarith)))
  · refine ⟨0, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (fun t ht => ?_) 1⟩
    refine SpincBundle.Neck.time_slice_eq (SpincBundle.Ends.toEnd W (.inr k)).toNeck (c := 0)
      (z := fun _ => y') fun q => ?_
    have ht' : 0 < 1 * t := ht
    have h3 := congrArg ((P.datum 0).pathEquiv (0, z)) (hr (t, q) (by linarith))
    exact h3.trans (h0 s' y' (hy' _ (by linarith)))

/-- The ends of a path of pairs at which the linearised problem is invertible have one degree. -/
private theorem degree_eq
    {W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum}
    (hW : ((P.toLine L).change c c').cylinders.IsShift W) {F : (P.line L).Family Unit}
    (hF : F.IsCylindrical W) {y y' : MonopoleFloer.Field Y} (hy : c.datum.IsNondegenerate y)
    (hy' : c'.datum.IsNondegenerate y') {k k' : ℤ} (hk : c.datum.HasDegree y k)
    (hk' : c'.datum.HasDegree y' k') {v : ℝ × Y → PairSpace} (hv0 : (P.line L).theory.IsField v)
    (hv : SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) v (fun
      | .inl _ => y
      | .inr _ => y'))
    (h : ((F.problem fun _ _ => ()).fieldOperator ((), v)).IsInvertible) : k = k' := by
  have hC := (P.line L).theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  obtain ⟨L₁, hL₁, -, h4⟩ := (P.comp L.contDiff).hasDimension_of_isShift (Q := P) rfl
    L.one_le_bound (fun τ hτ => congrArg P.frame (L.eq_left τ hτ))
    (fun τ hτ => congrArg P.frame (L.eq_right τ hτ)) hW hF hC hy hy' hk hk' (l := ()) hv
  rw [hL₁.fieldOperator_eq hv0] at h
  rw [index_eq_zero_of_isInvertible h] at h4
  linarith

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Segments of pairs near `x` are near `x` as fields on the cylinder. -/
private theorem exists_norm_pathEquiv_sub_le (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {y y' : MonopoleFloer.Field Y},
      IsSmoothField y → IsSmoothField y' → fieldNorm (P.frame t) 2 (y - x) ≤ ρ →
      fieldNorm (P.frame t) 2 (y' - x) ≤ ρ → ∀ {χ : ℝ → ℝ}, (∀ τ, χ τ ∈ Set.Icc 0 1) → ∀ p,
        ‖(P.datum t).pathEquiv (0, fun τ => y + χ τ • (y' - y)) p -
          (P.datum t).pathEquiv (0, fun _ => x) p‖ ≤ ε := by
  obtain ⟨C, hC, h1⟩ := exists_norm_le_fieldNorm (P.isLocalFrameOn t)
  refine ⟨ε / (2 * (C + 1)), by positivity, fun {y y'} hy hy' hyx hyx' χ hχ p => ?_⟩
  have h2 := h1 _ (isSmoothField_sub hy hx) p.2
  have h3 := h1 _ (isSmoothField_sub hy' hx) p.2
  have h4 {a : ℝ} (ha : a ≤ ε / (2 * (C + 1))) : C * a ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left ha hC).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c : V} (h : ‖a - c‖ ≤ ε / 2)
      (h' : ‖b - c‖ ≤ ε / 2) : ‖a + χ p.1 • (b - a) - c‖ ≤ ε / 2 := by
    rw [← mem_closedBall_iff_norm] at h h' ⊢
    exact (convex_closedBall c (ε / 2)).add_smul_sub_mem h h' (hχ p.1)
  have h6 : (P.datum t).pathEquiv (0, fun τ => y + χ τ • (y' - y)) p -
      (P.datum t).pathEquiv (0, fun _ => x) p =
        (P.datum t).pathEquiv (0, fun τ => y + χ τ • (y' - y) - x) p := by
    refine (congrFun ((P.datum t).pathLinear.map_sub (0, fun τ => y + χ τ • (y' - y))
      (0, fun _ => x)) p).symm.trans ?_
    exact congrArg (fun c => (P.datum t).pathEquiv (c, fun τ => y + χ τ • (y' - y) - x) p)
      (sub_zero 0)
  rw [h6]
  refine ((P.datum t).norm_pathEquiv_zero_le _ p).trans ((add_le_add (h5 (h2.1.trans (h4 hyx))
    (h3.1.trans (h4 hyx'))) (h5 (h2.2.trans (h4 hyx)) (h3.2.trans (h4 hyx')))).trans_eq (by ring))

omit [ConnectedSpace Y] in
/-- Pairs whose components at a near time are near `x` are near `x`. -/
theorem exists_fieldNorm_sub_le_of_transfer (t : ℝ) (k : ℕ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ s, |s - t| ≤ ρ →
      ∀ y : MonopoleFloer.Field Y, IsSmoothField y →
        fieldNorm (P.frame t) k (P.transfer s t y - x) ≤ ρ →
          fieldNorm (P.frame t) k (y - x) ≤ ε := by
  have he := P.isLocalFrameOn t
  have hA : 0 < fieldNorm (P.frame t) k x + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
    one_pos
  set A := fieldNorm (P.frame t) k x + 1 with hA'
  obtain ⟨ρ, hρ, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (P.eventually_fieldNorm_transfer_sub_le_mul t k (ε := ε / (2 * A)) (by positivity))
  refine ⟨min ρ (min 1 (ε / 2)), by positivity, fun s hs y hy hyx => ?_⟩
  have hz := isSmoothField_transfer (P := P) (s := s) (t := t) hy
  have h2 := h1 (x := s) (hs.trans (min_le_left _ _)) _ hz
  rw [transfer_transfer, transfer_self] at h2
  have h3 := fieldNorm_add_le he k (isSmoothField_sub hz hx) hx
  have h4 := fieldNorm_add_le he k (isSmoothField_sub hy hz) (isSmoothField_sub hz hx)
  rw [sub_add_cancel] at h3
  rw [sub_add_sub_cancel] at h4
  have h5 := hyx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := hyx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h7 : ε / (2 * A) * fieldNorm (P.frame t) k (P.transfer s t y) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (h3.trans (by linarith : _ ≤ A)) (by positivity)).trans_eq ?_
    field_simp
  linarith

/-- **Monopoles near a nondegenerate one** at the ends of a short step have the same degree. -/
theorem exists_hasDegree_and_hasDegree (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : (P.datum t).IsNondegenerate x) : ∃ ρ > (0 : ℝ), ∀ {s s' : ℝ}, |s - t| ≤ ρ →
      |s' - t| ≤ ρ → ∀ {w w' : Y → Fin 3 → ℝ}
      {q : ℕ → MonopoleFloer.Field (P.datum s).Slice → MonopoleFloer.Field (P.datum s).Slice}
      {q' : ℕ → MonopoleFloer.Field (P.datum s').Slice → MonopoleFloer.Field (P.datum s').Slice},
      (P.datum s).TendsToForm q w → (P.datum s').TendsToForm q' w' → ∀ᶠ n in atTop,
      ∀ (c : (P.datum s).Change) (c' : (P.datum s').Change), c.perturbation = q n →
        c'.perturbation = q' n → ∀ {y y' : MonopoleFloer.Field Y}, c.datum.IsNondegenerate y →
          c'.datum.IsNondegenerate y' → fieldNorm (P.frame t) 7 (P.transfer s t y - x) ≤ ρ →
          fieldNorm (P.frame t) 7 (P.transfer s' t y' - x) ≤ ρ →
            ∃ k, c.datum.HasDegree y k ∧ c'.datum.HasDegree y' k := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h0 := @SliceDatum.IsNondegenerate.isInvertible_line (P.datum t) x hx
  obtain ⟨η, hη, h1⟩ := exists_isInvertible h0
  obtain ⟨ρ₁, hρ₁, h2⟩ := P.exists_norm_fieldOperator_sub_le t hx hη
  obtain ⟨ρ₂, hρ₂, h3⟩ := P.exists_isNear t (δ := ⟨ρ₁, hρ₁.le⟩) hρ₁
  obtain ⟨ρ₃, hρ₃, h4⟩ := P.exists_norm_pathEquiv_sub_le t hx.1.smooth hρ₁
  obtain ⟨ρ₄, hρ₄, h5⟩ := P.exists_fieldNorm_sub_le_of_transfer t 2 hx.1.smooth hρ₃
  refine ⟨min (min 1 (ρ₂ / 4)) ρ₄, by positivity, fun {s s'} hs hs' {w w' q q'} hq hq' => ?_⟩
  filter_upwards [h2 hq hq' (fieldNorm (P.frame t) 7 x + 1)] with n h2 c c' hc hc' y y' hy hy' hyx
    hyx'
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (D := c.datum)
    (SliceDatum.zeroPart_mem_symmOps hy.1.smooth)
  obtain ⟨k', hk'⟩ := SliceDatum.exists_hasFlow (D := c'.datum)
    (SliceDatum.zeroPart_mem_symmOps hy'.1.smooth)
  let L := TimeLine.step s s'
  let V := (P.toLine L).change c c'
  obtain ⟨F, hF, hFe⟩ := V.exists_equation_eq
  let z (τ : ℝ) : MonopoleFloer.Field Y := y + Real.smoothTransition τ • (y' - y)
  have hz : IsSmoothFamily z := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ⟨(hy.1.smooth.1.comp contMDiff_snd).add (h1.smul
      ((hy'.1.smooth.1.comp contMDiff_snd).sub (hy.1.smooth.1.comp contMDiff_snd))),
      (hy.1.smooth.2.comp contMDiff_snd).add (h1.smul
      ((hy'.1.smooth.2.comp contMDiff_snd).sub (hy.1.smooth.2.comp contMDiff_snd)))⟩
  have hzy (τ : ℝ) (hτ : τ ≤ 0) : z τ = y := by
    simp [z, Real.smoothTransition.zero_of_nonpos hτ]
  have hzy' (τ : ℝ) (hτ : τ ≥ 1) : z τ = y' := by
    simp [z, Real.smoothTransition.one_of_one_le hτ]
  have hv := P.isAsymptotic_pathEquiv V.ends (R := L.bound + 20) (by linarith [L.one_le_bound])
    (fun p _ => Prod.ext (show p.1 + -1 * 20 + -1 * L.bound = p.1 - (L.bound + 20) by ring) rfl)
    (fun p _ => Prod.ext (show p.1 + 1 * 20 + 1 * L.bound = p.1 + (L.bound + 20) by ring) rfl)
    hz hzy hzy'
  have hv0 : (P.line L).theory.IsField ((P.datum 0).pathEquiv (0, z)) := ⟨hv.1,
    SpincBundle.exists_norm_le_of_isAsymptotic V.ends.isEndSystem hv.1
      (Sum.rec (fun _ => hy.1.smooth) fun _ => hy'.1.smooth) hv.2⟩
  obtain rfl : k = k' := by
    refine P.degree_eq (SpincBundle.Ends.isShift_late _ _) hF hy hy' hk hk' hv0 hv ?_
    have hL := TimeLine.isSlow_step (t := t) (ρ := ρ₂)
      (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hs'.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h := h3 L.contDiff hL.norm_sub_le hL.norm_deriv_le
    have h6 := h2 L c c' hc hc' hFe h le_rfl hv0 (fun p => ?_)
      ((equivalence_isGaugeEquivalent _).refl _) fun τ hτ => ?_
    · exact ContinuousLinearMap.isInvertible_comp_equiv.1
        (ContinuousLinearMap.isInvertible_equiv_comp.1 (h1 _ h6))
    · have h7 {r : ℝ} {y : MonopoleFloer.Field Y} (hr : |r - t| ≤ min (min 1 (ρ₂ / 4)) ρ₄)
          (hy : IsSmoothField y) (hyx : fieldNorm (P.frame t) 7 (P.transfer r t y - x) ≤
            min (min 1 (ρ₂ / 4)) ρ₄) : fieldNorm (P.frame t) 2 (y - x) ≤ ρ₃ :=
        h5 r (hr.trans (min_le_right _ _)) y hy
          ((fieldNorm_mono (by norm_num) _).trans (hyx.trans (min_le_right _ _)))
      have h8 := h4 hy.1.smooth hy'.1.smooth (h7 hs hy.1.smooth hyx) (h7 hs' hy'.1.smooth hyx')
        (fun τ => ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩) p
      rwa [P.pathEquiv_datum (Q := P) rfl t 0] at h8 ⊢
    · refine ⟨1, const_mem_gaugeGroup norm_one, ?_⟩
      have h7 {r : ℝ} {y : MonopoleFloer.Field Y} (hy : IsSmoothField y)
          (hyx : fieldNorm (P.frame t) 7 (P.transfer r t y - x) ≤ min (min 1 (ρ₂ / 4)) ρ₄) :
          fieldNorm (P.frame t) 7 (P.transfer r t y) ≤ fieldNorm (P.frame t) 7 x + 1 := by
        have h8 := fieldNorm_add_le (P.isLocalFrameOn t) 7
          (isSmoothField_sub (isSmoothField_transfer (P := P) (s := r) (t := t) hy) hx.1.smooth)
          hx.1.smooth
        rw [sub_add_cancel] at h8
        linarith [hyx.trans ((min_le_left _ _).trans (min_le_left _ _))]
      have h8 : (P.comp L.contDiff).slice ((P.datum 0).pathEquiv (0, z)) τ = z τ := by
        refine congrFun (congrArg Prod.snd (Equiv.symm_apply_eq _ |>.2 ?_ :
          ((P.comp L.contDiff).datum 0).pathEquiv.symm _ = (0, z))) τ
        exact congrArg (fun e => e (0, z)) ((P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0)
      refine (congrArg (fieldNorm (P.datum t).frame 7) ((gaugeField_one _).trans
        (congrArg (P.transfer (L.toFun τ) t) h8))).trans_le ?_
      obtain hτ | hτ := lt_abs.1 hτ
      · rw [L.eq_right τ hτ, hzy' τ hτ.le]
        exact h7 hy'.1.smooth hyx'
      · rw [L.eq_left τ (by linarith), hzy τ (by linarith [L.one_le_bound])]
        exact h7 hy.1.smooth hyx
  exact ⟨k, hk, hk'⟩

end DataPath

end FurtherProofs.MonopoleKnot
