/-
Two piecewise linear knots of the 3-sphere read as polygons in a box of 3-space.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.PiecewiseLinear.CubeBox
import Canon.Lemmas.PiecewiseLinear.CubeInverse
import Canon.Lemmas.PiecewiseLinear.PolygonImage
import Canon.Lemmas.PiecewiseLinear.Push
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A chart of the sphere around two piecewise linear knots

Two piecewise linear knots miss some point of the bottom facet of the cube near its centre.  A
small tent moves the centre to that point, and the clamp chart of the cube without a small hole at
the centre then reads both knots as polygons in a box of `Fin 3 → ℝ`.  The chart is the composite
of the inverse stereographic projection and a homeomorphism of the sphere, and piecewise linear
isotopies supported in the box become piecewise linear ambient isotopies of the sphere.

## Main results

* `Knot.exists_piecewiseLinear_boxChart`.
-/

open Set Metric Filter Topology
open PiecewiseLinear (IsAffineSelectionOn BoxIsotopic)
open Knot.BoxChart (first3 punctured toBox ofBox extend holeCentre)

namespace Knot

/-- The projection of the round sphere to the cube in the two notations. -/
theorem cubeProjection_eq_cubeNormalize :
    cubeProjection = fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp := by
  funext x i
  rw [cubeNormalize_apply, ← max_abs_eq_norm]
  rfl

namespace BoxChart

/-- The height of the tent over the middle of the bottom facet. -/
noncomputable def tentHeight (y : Fin 4 → ℝ) : ℝ := max 0 (min (1 - 2 * ‖first3 y‖) (-(y 3)))

/-- The tent that moves the centre of the bottom facet by `p`. -/
noncomputable def tent (p : Fin 3 → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  y + tentHeight y • (Fin.snoc p 0 : Fin 4 → ℝ)

/-- The tent keeps the height and adds a multiple of `p` to the triple. -/
theorem first3_tent (p : Fin 3 → ℝ) (y : Fin 4 → ℝ) :
    first3 (tent p y) = first3 y + tentHeight y • p ∧ tent p y 3 = y 3 := by
  constructor
  · funext i
    simp [first3, tent]
  · simp only [tent, Pi.add_apply, Pi.smul_apply, snoc_three, smul_zero, add_zero]

/-- A small tent is a bijection of `ℝ⁴` with continuous inverse, and it preserves the boundary of
the cube. -/
theorem tent_bijective {p : Fin 3 → ℝ} (hp : ‖p‖ ≤ 1 / 4) :
    ∃ A : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ), ⇑A = tent p ∧
      ∀ y, ‖A y‖ = 1 ↔ ‖y‖ = 1 := by
  have hf : ∀ y y' : Fin 4 → ℝ, ‖first3 y - first3 y'‖ ≤ ‖y - y'‖ := fun y y' =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (y - y') i.castSucc
  have hτ : ∀ y y', |tentHeight y - tentHeight y'| ≤ 2 * ‖y - y'‖ := fun y y' => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [show (1 : ℝ) - 2 * ‖first3 y‖ - (1 - 2 * ‖first3 y'‖) =
        2 * (‖first3 y'‖ - ‖first3 y‖) by ring, abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans (hf y y')
    · have h := norm_le_pi_norm (y - y') 3
      rw [Real.norm_eq_abs, Pi.sub_apply] at h
      rw [show -(y 3) - -(y' 3) = -(y 3 - y' 3) by ring, abs_neg]
      linarith [norm_nonneg (y - y')]
  have hc4 : ‖(Fin.snoc p 0 : Fin 4 → ℝ)‖ ≤ 1 / 4 := by
    rw [norm_eq_max, first3_snoc, snoc_three, abs_zero]
    exact max_le hp (by norm_num)
  have hlip : ∀ y y', ‖tentHeight y • (Fin.snoc p 0 : Fin 4 → ℝ) -
      tentHeight y' • (Fin.snoc p 0 : Fin 4 → ℝ)‖ ≤ 1 / 2 * ‖y - y'‖ := fun y y' => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |tentHeight y - tentHeight y'| * ‖(Fin.snoc p 0 : Fin 4 → ℝ)‖
        ≤ 2 * ‖y - y'‖ * (1 / 4) := mul_le_mul (hτ y y') hc4 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hbij : Function.Bijective (tent p) :=
    PiecewiseLinear.bijective_id_add (L := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num)
      (LipschitzWith.of_dist_le_mul fun y y' => by
        rw [dist_eq_norm, dist_eq_norm, show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
        exact hlip y y')
  have hcont : Continuous (tent p) := by
    unfold tent tentHeight first3
    fun_prop
  let E := Equiv.ofBijective _ hbij
  have hinv : Continuous E.symm := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun z z' => ?_).continuous
    have e1 : tent p (E.symm z) = z := E.apply_symm_apply z
    have e2 : tent p (E.symm z') = z' := E.apply_symm_apply z'
    rw [dist_eq_norm, dist_eq_norm, show ((2 : NNReal) : ℝ) = 2 by norm_num]
    set a := E.symm z
    set a' := E.symm z'
    have h := norm_sub_le (tent p a - tent p a') (tentHeight a • (Fin.snoc p 0 : Fin 4 → ℝ) -
      tentHeight a' • (Fin.snoc p 0 : Fin 4 → ℝ))
    rw [show tent p a - tent p a' - (tentHeight a • (Fin.snoc p 0 : Fin 4 → ℝ) -
      tentHeight a' • (Fin.snoc p 0 : Fin 4 → ℝ)) = a - a' by simp only [tent]; abel, e1, e2] at h
    linarith [hlip a a']
  refine ⟨⟨E, hcont, hinv⟩, rfl, fun y => ?_⟩
  show ‖tent p y‖ = 1 ↔ ‖y‖ = 1
  obtain ⟨e1, e2⟩ := first3_tent p y
  by_cases h0 : tentHeight y = 0
  · simp [tent, h0]
  · have hpos : 0 < min (1 - 2 * ‖first3 y‖) (-(y 3)) := by
      by_contra h
      exact h0 (max_eq_left (not_lt.1 h))
    obtain ⟨h1, -⟩ := lt_min_iff.1 hpos
    have hb : |tentHeight y| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one ((min_le_left _ _).trans (by linarith [norm_nonneg (first3 y)]))
    have h2 : ‖first3 (tent p y)‖ < 1 := by
      rw [e1]
      have h := norm_add_le (first3 y) (tentHeight y • p)
      rw [norm_smul, Real.norm_eq_abs] at h
      nlinarith [norm_nonneg p]
    rw [norm_eq_max, norm_eq_max (y := y), e2]
    constructor <;> intro h
    · rcases max_choice ‖first3 (tent p y)‖ |y 3| with e | e <;> rw [e] at h
      · linarith
      · rw [h, max_eq_right (by linarith)]
    · rcases max_choice ‖first3 y‖ |y 3| with e | e <;> rw [e] at h
      · linarith [norm_nonneg (first3 y)]
      · rw [h, max_eq_right h2.le]

/-- The centre of the bottom facet moved by the tent. -/
theorem tent_holeCentre (p : Fin 3 → ℝ) : tent p holeCentre = Fin.snoc p (-1) := by
  have h : tentHeight holeCentre = 1 := by
    rw [tentHeight, holeCentre, first3_snoc, snoc_three, norm_zero]
    norm_num
  refine eq_of_first3_eq ?_ ?_
  · rw [(first3_tent p _).1, h, first3_snoc, holeCentre, first3_snoc]
    simp
  · rw [(first3_tent p _).2, holeCentre, snoc_three, snoc_three]

/-- The tent is a selection among affine maps. -/
theorem isAffineSelectionOn_tent (p : Fin 3 → ℝ) : IsAffineSelectionOn (tent p) univ := by
  have hy : ∀ j : Fin 4, IsAffineSelectionOn (fun y : Fin 4 → ℝ => y j) univ := fun j =>
    PiecewiseLinear.isAffineSelectionOn_affine
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).toAffineMap univ
  have hf : IsAffineSelectionOn first3 univ :=
    PiecewiseLinear.isAffineSelectionOn_pi fun i => hy i.castSucc
  have hh : IsAffineSelectionOn tentHeight univ :=
    ((PiecewiseLinear.isAffineSelectionOn_const 0 univ).max
      ((((PiecewiseLinear.isAffineSelectionOn_const 1 univ).sub
        (hf.norm_pi_three.const_smul 2)).congr fun y _ => by simp).min (hy 3).neg)).congr
      fun _ _ => rfl
  exact (PiecewiseLinear.isAffineSelectionOn_affine (AffineMap.id ℝ _) univ).add
    (hh.smul_const _)

/-- Two polygons of `ℝ⁴` miss some point of the middle of the bottom facet of the cube. -/
theorem exists_bottom_notMem {Z₁ Z₂ : Set (Fin 4 → ℝ)} (h₁ : IsPolygonal Z₁)
    (h₂ : IsPolygonal Z₂) :
    ∃ p : Fin 3 → ℝ, ‖p‖ ≤ 1 / 4 ∧ (Fin.snoc p (-1) : Fin 4 → ℝ) ∉ Z₁ ∪ Z₂ := by
  let r : ℝ → Fin 3 → ℝ := fun t => ![2 * t ^ 2, t, 0]
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun y => ![y 0, y 1, y 2, -y 3]
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c y => by
        ext i
        fin_cases i <;> simp }
  let S : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
    AffineMap.const ℝ _ (![1 / 4, 0, 0, 0] : Fin 4 → ℝ) + L.toAffineMap
  have hS : Function.Injective S := fun y z h => by
    ext i
    have := congrFun h i
    fin_cases i <;> simp [S, L] at this ⊢ <;> linarith
  have hfin : ∀ {Z : Set (Fin 4 → ℝ)}, IsPolygonal Z →
      {t : ℝ | (Fin.snoc (r t) (-1) : Fin 4 → ℝ) ∈ Z}.Finite := fun {Z} hZ => by
    refine Finite.of_finite_image (f := fun t => S (Fin.snoc (r t) (-1))) ?_ ?_
    · refine ((hZ.map S hS).finite_inter finite_segment_inter_parabola).subset ?_
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨mem_image_of_mem S ht, ?_, ?_, ?_⟩ <;> simp [S, L, r]
    · intro t _ t' _ h
      simpa [r, Fin.snoc] using congrFun (hS h) 1
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := ((Icc_infinite (by norm_num : (0 : ℝ) < 1 / 4)).sdiff
    ((hfin h₁).union (hfin h₂))).nonempty
  refine ⟨r t, (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_, ht⟩
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp [r] <;> constructor <;> nlinarith

end BoxChart

open BoxChart in
/-- Two piecewise linear knots of the sphere are, in one chart, simple closed polygons in a box of
3-space; the chart is the inverse stereographic projection followed by a homeomorphism of the
sphere, and it turns piecewise linear isotopies supported in the box into piecewise linear ambient
isotopies. -/
theorem exists_piecewiseLinear_boxChart {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : IsPiecewiseLinearKnot K₁) (h₂ : IsPiecewiseLinearKnot K₂) :
    ∃ (R : ℝ) (G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      0 < R ∧
      (∀ K, K = K₁ ∨ K = K₂ → ∃ (n : ℕ) (v : Fin (n + 1) → Fin 3 → ℝ),
        InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ‖v‖ < R ∧
          (fun X => G (stereoInv (WithLp.toLp 2 X))) ''
            (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) = K) ∧
      ∀ P Q : Set (Fin 3 → ℝ), P ⊆ closedBall 0 R → BoxIsotopic R P Q →
        PLAmbientIsotopic ((fun X => G (stereoInv (WithLp.toLp 2 X))) '' P)
          ((fun X => G (stereoInv (WithLp.toLp 2 X))) '' Q) := by
  classical
  set c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Fin 4 → ℝ :=
    fun x => cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp with hc
  rw [IsPiecewiseLinearKnot, cubeProjection_eq_cubeNormalize] at h₁ h₂
  obtain ⟨p, hp, hpZ⟩ := exists_bottom_notMem h₁ h₂
  obtain ⟨A, hA, hA1⟩ := tent_bijective hp
  have hA1' : ∀ z, ‖A.symm z‖ = 1 ↔ ‖z‖ = 1 := fun z => by
    rw [← hA1, A.apply_symm_apply]
  have hA0 : ∀ z : Fin 4 → ℝ, ‖z‖ = 1 → z ≠ 0 := fun z h h0 => by simp [h0] at h
  have hcS : ∀ x, ‖c x‖ = 1 := norm_cubeNormalize_coe
  have hcr : ∀ z : Fin 4 → ℝ, ‖z‖ = 1 → c (roundNormalize z) = z :=
    fun z h => cubeNormalize_roundNormalize_of_norm_eq_one h
  -- the inverse of the tent on the boundary of the cube is piecewise linear
  have hAi : IsAffineSelectionOn A.symm (sphere (0 : Fin 4 → ℝ) 1) := by
    obtain ⟨B, hB⟩ := PiecewiseLinear.exists_inverse_selection convex_facet sphere_eq_iUnion_facet
      A.continuous.continuousOn A.injective.injOn
      (hA ▸ (isAffineSelectionOn_tent p).mono (subset_univ _))
    refine ⟨B, fun z hz => ?_⟩
    obtain ⟨b, hb, h⟩ := hB (A.symm z) (mem_sphere_zero_iff_norm.2
      ((hA1' z).2 (mem_sphere_zero_iff_norm.1 hz)))
    rw [A.apply_symm_apply] at h
    exact ⟨b, hb, h.symm⟩
  -- a hole that avoids both knots
  obtain ⟨δ, hδ, hδ1, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z ∈ c '' K₁ ∪ c '' K₂, δ < ‖A.symm z - holeCentre‖ := by
    have hne : (c '' K₁ ∪ c '' K₂).Nonempty := by
      obtain ⟨n, v, -, hv⟩ := h₁
      refine ⟨polygonPath v (0, 0), Or.inl ?_⟩
      rw [← hv]
      exact mem_image_of_mem _ ⟨mem_univ _, by norm_num⟩
    obtain ⟨z₀, hz₀, hmin⟩ := (h₁.isCompact.union h₂.isCompact).exists_isMinOn hne
      (A.symm.continuous.sub continuous_const).norm.continuousOn
    have hpos : 0 < ‖A.symm z₀ - holeCentre‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hpZ (by
      rwa [← tent_holeCentre p, ← hA, ← e, A.apply_symm_apply]))
    exact ⟨min (‖A.symm z₀ - holeCentre‖ / 2) (1 / 2), lt_min (half_pos hpos) one_half_pos,
      (min_le_right _ _).trans (by norm_num), fun z hz =>
        lt_of_lt_of_le ((min_le_left _ _).trans_lt (half_lt_self hpos)) (hmin hz)⟩
  have hbottom : ∀ y : Fin 4 → ℝ, ‖y‖ = 1 → y 3 = -1 →
      ‖y - holeCentre‖ = ‖first3 y‖ := fun y _ h3 => by
    rw [norm_eq_max, Pi.sub_apply, holeCentre, snoc_three, h3, sub_self, abs_zero,
      max_eq_left (norm_nonneg _)]
    congr 1
    funext i
    simp [first3]
  -- the two knots lie over the punctured boundary, off the rim
  have hin : ∀ z ∈ c '' K₁ ∪ c '' K₂, A.symm z ∈ punctured δ ∧
      ‖toBox δ (A.symm z)‖ < 4 - δ := fun z hz => by
    have hz1 : ‖A.symm z‖ = 1 := (hA1' z).2 (by rcases hz with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> exact hcS x)
    have hpun : A.symm z ∈ punctured δ := ⟨hz1, or_iff_not_imp_right.2 fun h3 => by
      by_contra hv
      have h1 := hz1
      rw [norm_eq_max] at h1
      rcases max_choice ‖first3 (A.symm z)‖ |A.symm z 3| with e | e <;> rw [e] at h1
      · linarith
      · have h3' := ((abs_eq (zero_le_one' ℝ)).1 h1).resolve_left h3
        linarith [hsep z hz, (hbottom _ hz1 h3').le]⟩
    refine ⟨hpun, lt_of_le_of_ne (toBox_spec hδ hδ1 hpun).2.1 fun e => ?_⟩
    have h := ofBox_outer hδ (X := toBox δ (A.symm z)) (by linarith) e.le
    rw [ofBox_toBox hδ hδ1 hpun, e] at h
    linarith [hsep z hz, (hbottom _ hz1 h.2).le]
  -- the chart and the homeomorphism
  set e : (Fin 3 → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun X => roundNormalize (A (extend δ X)) with he
  set q₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := roundNormalize (A holeCentre) with hq₀
  have hext : ∀ X, ‖extend δ X‖ = 1 ∧ extend δ X ≠ holeCentre := fun X => by
    have h : extend δ X ∈ sphere (0 : Fin 4 → ℝ) 1 \ {holeCentre} :=
      range_extend hδ hδ1 ▸ mem_range_self X
    exact ⟨mem_sphere_zero_iff_norm.1 h.1, h.2⟩
  have hh1 : ‖holeCentre‖ = 1 := by
    rw [norm_eq_max, holeCentre, first3_snoc, snoc_three, norm_zero, abs_neg, abs_one]
    norm_num
  let f : OnePoint (Fin 3 → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun o => o.elim q₀ e
  have hfc : Continuous f := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
    refine ⟨?_, continuousOn_roundNormalize.comp_continuous
      (A.continuous.comp (continuous_extend hδ hδ1)) fun X => hA0 _ ((hA1 _).2 (hext X).1)⟩
    exact ((continuousOn_roundNormalize.continuousAt ((isOpen_ne_fun continuous_id
      continuous_const).mem_nhds (hA0 _ ((hA1 _).2 hh1)))).tendsto.comp
      (A.continuous.tendsto _)).comp (tendsto_extend hδ hδ1)
  have hfb : Function.Bijective f := by
    constructor
    · intro o o' h
      have key : ∀ z z' : Fin 4 → ℝ, ‖z‖ = 1 → ‖z'‖ = 1 →
          roundNormalize (A z) = roundNormalize (A z') → z = z' := fun z z' hz hz' h =>
        A.injective (by rw [← hcr _ ((hA1 z).2 hz), h, hcr _ ((hA1 z').2 hz')])
      induction o using OnePoint.rec with
      | infty =>
        induction o' using OnePoint.rec with
        | infty => rfl
        | coe X => exact absurd (key _ _ hh1 (hext X).1 h).symm (hext X).2
      | coe X =>
        induction o' using OnePoint.rec with
        | infty => exact absurd (key _ _ (hext X).1 hh1 h) (hext X).2
        | coe X' =>
          exact congrArg _ (injective_extend hδ hδ1 (key _ _ (hext X).1 (hext X').1 h))
    · intro x
      by_cases hz : A.symm (c x) = holeCentre
      · refine ⟨OnePoint.infty, ?_⟩
        show roundNormalize (A holeCentre) = x
        rw [← hz, A.apply_symm_apply]
        exact roundNormalize_cubeNormalize_coe x
      · have h : A.symm (c x) ∈ sphere (0 : Fin 4 → ℝ) 1 \ {holeCentre} :=
          ⟨mem_sphere_zero_iff_norm.2 ((hA1' _).2 (hcS x)), hz⟩
        rw [← range_extend hδ hδ1] at h
        obtain ⟨X, hX⟩ := h
        refine ⟨(X : OnePoint (Fin 3 → ℝ)), ?_⟩
        show roundNormalize (A (extend δ X)) = x
        rw [hX, A.apply_symm_apply]
        exact roundNormalize_cubeNormalize_coe x
  let h2 : OnePoint (Fin 3 → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  let σ : (Fin 3 → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun X => stereoInv (WithLp.toLp 2 X)
  have hσ : IsEmbedding σ := isOpenEmbedding_stereoInv.isEmbedding.comp
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.isEmbedding
  have hσr : range σ = {spherePole}ᶜ := by
    rw [← range_stereoInv_eq_compl_pole]
    exact Function.Surjective.range_comp (WithLp.toLp_surjective 2) stereoInv
  let h1 := OnePoint.equivOfIsEmbeddingOfRangeEq spherePole σ hσ hσr
  let G := h1.symm.trans h2
  have hG : (fun X => G (stereoInv (WithLp.toLp 2 X))) = e := funext fun X => by
    show h2 (h1.symm (σ X)) = e X
    rw [show σ X = h1 (X : OnePoint (Fin 3 → ℝ)) from rfl, h1.symm_apply_apply]
    rfl
  refine ⟨4 - δ, G, by linarith, fun K hK => ?_, fun P Q hP hPQ => ?_⟩
  · -- the polygon of a knot
    have hKZ : c '' K ⊆ c '' K₁ ∪ c '' K₂ := by
      rcases hK with rfl | rfl
      exacts [subset_union_left, subset_union_right]
    have hKp : IsPolygonal (c '' K) := by
      rcases hK with rfl | rfl
      exacts [h₁, h₂]
    have hsel : IsAffineSelectionOn (fun z => toBox δ (A.symm z)) (c '' K) :=
      (isAffineSelectionOn_toBox δ).comp
        (hAi.mono (image_subset_iff.2 fun x _ => mem_sphere_zero_iff_norm.2 (hcS x)))
        (mapsTo_univ _ _)
    obtain ⟨n, v, hv, hvP⟩ := hKp.image_of_isAffineSelectionOn
      ((continuous_toBox δ).comp A.symm.continuous).continuousOn (fun z hz z' hz' h =>
        A.symm.injective (by
          simp only [Function.comp_apply] at h
          rw [← ofBox_toBox hδ hδ1 (hin z (hKZ hz)).1, h, ofBox_toBox hδ hδ1 (hin z' (hKZ hz')).1]))
      hsel
    refine ⟨n, v, hv, (pi_norm_lt_iff (by linarith)).2 fun i => ?_, ?_⟩
    · have hm : v i ∈ (fun z => toBox δ (A.symm z)) '' (c '' K) :=
        hvP ▸ ⟨(i, 0), ⟨mem_univ _, by norm_num⟩, by simp [polygonPath]⟩
      obtain ⟨z, hz, hzv⟩ := hm
      rw [← hzv]
      exact (hin z (hKZ hz)).2
    · rw [hG, hvP, image_image, image_image]
      refine (image_congr fun x hx => ?_).trans (image_id' K)
      have h := hin (c x) (hKZ (mem_image_of_mem c hx))
      show roundNormalize (A (extend δ (toBox δ (A.symm (c x))))) = x
      rw [extend_of_le h.2.le, ofBox_toBox hδ hδ1 h.1, A.apply_symm_apply]
      exact roundNormalize_cubeNormalize_coe x
  · -- transfer of an isotopy
    obtain ⟨h, hhc, hhs, hhb, hh0, hhR, hhP⟩ := hPQ
    have hbox : ∀ t X, ‖X‖ ≤ 4 - δ → ‖h (X, t)‖ ≤ 4 - δ := fun t X hX => by
      by_contra hlt
      have e := (hhb t).1 (hhR (h (X, t)) t (le_of_not_ge hlt))
      exact hlt (by rw [e]; exact hX)
    have hbox' : ∀ t X, ‖h (X, t)‖ ≤ 4 - δ → ‖X‖ ≤ 4 - δ := fun t X hX => by
      by_contra hlt
      rw [hhR X t (le_of_not_ge hlt)] at hX
      exact hlt hX
    let H : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ := fun y =>
      if y.1 ∈ punctured δ then ofBox δ (h (toBox δ y.1, y.2)) else y.1
    have hH1 : ∀ y t, y ∈ punctured δ → H (y, t) = ofBox δ (h (toBox δ y, t)) :=
      fun y t hy => if_pos hy
    have hH2 : ∀ y t, y ∉ punctured δ → H (y, t) = y := fun y t hy => if_neg hy
    have hHp : ∀ y t, y ∈ punctured δ → H (y, t) ∈ punctured δ := fun y t hy => by
      rw [hH1 y t hy]
      exact (ofBox_spec hδ hδ1 (hbox t _ (toBox_spec hδ hδ1 hy).2.1)).1
    have hHn : ∀ y t, ‖y‖ = 1 → ‖H (y, t)‖ = 1 := fun y t hy => by
      by_cases hp : y ∈ punctured δ
      · exact (hHp y t hp).1
      · rw [hH2 y t hp]
        exact hy
    have hHc : ContinuousOn H (sphere (0 : Fin 4 → ℝ) 1 ×ˢ univ) := by
      let hole : Set (Fin 4 → ℝ) :=
        {y | ‖y‖ = 1 ∧ ‖first3 y‖ ≤ δ ∧ y 3 = -1}
      have hhole : IsClosed hole :=
        (isClosed_eq continuous_norm continuous_const).inter
          ((isClosed_le (show Continuous fun y : Fin 4 → ℝ => ‖fun i : Fin 3 => y i.castSucc‖ by
            fun_prop) continuous_const).inter (isClosed_eq (continuous_apply 3) continuous_const))
      have hcov : sphere (0 : Fin 4 → ℝ) 1 ⊆ punctured δ ∪ hole := fun y hy => by
        rw [mem_sphere_zero_iff_norm] at hy
        refine or_iff_not_imp_left.2 fun hp => ?_
        obtain ⟨hv, h3⟩ := not_or.1 fun h => hp ⟨hy, h⟩
        rw [not_le] at hv
        refine ⟨hy, hv.le, ?_⟩
        have h1 := hy
        rw [norm_eq_max] at h1
        rcases max_choice ‖first3 y‖ |y 3| with e | e <;> rw [e] at h1
        · linarith
        · exact ((abs_eq (zero_le_one' ℝ)).1 h1).resolve_left h3
      refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_punctured δ).prod isClosed_univ) (hhole.prod isClosed_univ))
        (by rw [← union_prod]; exact prod_mono_left hcov)
      · refine (((continuous_ofBox δ).comp (hhc.comp
          (((continuous_toBox δ).comp continuous_fst).prodMk continuous_snd))).continuousOn).congr
          fun y hy => hH1 y.1 y.2 hy.1
      · refine continuous_fst.continuousOn.congr fun y hy => ?_
        by_cases hp : y.1 ∈ punctured δ
        · obtain ⟨-, hv, h3⟩ := hy.1
          have hv' : ‖first3 y.1‖ = δ :=
            le_antisymm hv (hp.2.resolve_right (by rw [h3]; norm_num))
          obtain ⟨-, hle, -, hlev⟩ := toBox_spec hδ hδ1 hp
          have hge : 4 - δ ≤ ‖toBox δ y.1‖ := by
            rw [h3] at hlev
            have h2le : 2 ≤ max 0 (‖toBox δ y.1‖ - 1) := by
              linarith [min_le_right (2 : ℝ) (max 0 (‖toBox δ y.1‖ - 1))]
            have h5 : 3 ≤ ‖toBox δ y.1‖ := by
              rcases le_max_iff.1 h2le with h | h <;> linarith
            have h6 := (ofBox_outer hδ h5 hle).1
            rw [ofBox_toBox hδ hδ1 hp, hv'] at h6
            linarith
          rw [hH1 _ _ hp, hhR _ _ hge, ofBox_toBox hδ hδ1 hp]
        · exact hH2 _ _ hp
    have hHb : ∀ t, InjOn (fun y => H (y, t)) (sphere (0 : Fin 4 → ℝ) 1) ∧
        SurjOn (fun y => H (y, t)) (sphere (0 : Fin 4 → ℝ) 1) (sphere 0 1) := fun t => by
      constructor
      · intro y _ y' _ he
        by_cases hp : y ∈ punctured δ <;> by_cases hp' : y' ∈ punctured δ
        · simp only [hH1 _ _ hp, hH1 _ _ hp'] at he
          have e := congrArg (toBox δ) he
          rw [toBox_ofBox hδ hδ1 (hbox t _ (toBox_spec hδ hδ1 hp).2.1),
            toBox_ofBox hδ hδ1 (hbox t _ (toBox_spec hδ hδ1 hp').2.1)] at e
          rw [← ofBox_toBox hδ hδ1 hp, (hhb t).1 e, ofBox_toBox hδ hδ1 hp']
        · refine absurd ?_ hp'
          rw [← hH2 y' t hp', ← show H (y, t) = H (y', t) from he]
          exact hHp y t hp
        · refine absurd ?_ hp
          rw [← hH2 y t hp, show H (y, t) = H (y', t) from he]
          exact hHp y' t hp'
        · simpa only [hH2 _ _ hp, hH2 _ _ hp'] using he
      · intro z hz
        by_cases hp : z ∈ punctured δ
        · obtain ⟨X, hX⟩ := (hhb t).2 (toBox δ z)
          have hX' : ‖X‖ ≤ 4 - δ := hbox' t X (by
            rw [show h (X, t) = toBox δ z from hX]
            exact (toBox_spec hδ hδ1 hp).2.1)
          have hs := (ofBox_spec hδ hδ1 hX').1
          refine ⟨ofBox δ X, mem_sphere_zero_iff_norm.2 hs.1, ?_⟩
          show H (ofBox δ X, t) = z
          rw [hH1 _ _ hs, toBox_ofBox hδ hδ1 hX', show h (X, t) = toBox δ z from hX,
            ofBox_toBox hδ hδ1 hp]
        · exact ⟨z, hz, hH2 z t hp⟩
    -- conjugation by the tent
    let φ : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ := fun z => A (H (A.symm z.1, z.2))
    have hφm : MapsTo φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (sphere 0 1) := fun z hz =>
      mem_sphere_zero_iff_norm.2
        ((hA1 _).2 (hHn _ _ ((hA1' _).2 (mem_sphere_zero_iff_norm.1 hz.1))))
    have hφc : ContinuousOn φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      A.continuous.comp_continuousOn (hHc.comp
        ((A.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun z hz =>
          ⟨mem_sphere_zero_iff_norm.2 ((hA1' _).2 (mem_sphere_zero_iff_norm.1 hz.1)), mem_univ _⟩)
    have hHs : IsAffineSelectionOn H univ := by
      obtain ⟨S, hS⟩ := (isAffineSelectionOn_ofBox δ).comp (hhs.comp
        (((isAffineSelectionOn_toBox δ).comp (PiecewiseLinear.isAffineSelectionOn_affine
          (LinearMap.fst ℝ (Fin 4 → ℝ) ℝ).toAffineMap univ) (mapsTo_univ _ _)).prodMk
            (PiecewiseLinear.isAffineSelectionOn_affine
              (LinearMap.snd ℝ (Fin 4 → ℝ) ℝ).toAffineMap univ)) (mapsTo_univ _ _))
        (mapsTo_univ _ _)
      refine ⟨insert (LinearMap.fst ℝ (Fin 4 → ℝ) ℝ).toAffineMap S, fun y _ => ?_⟩
      by_cases hp : y.1 ∈ punctured δ
      · obtain ⟨a, ha, hay⟩ := hS y (mem_univ _)
        exact ⟨a, Finset.mem_insert_of_mem ha, (hH1 y.1 y.2 hp).trans hay⟩
      · exact ⟨_, Finset.mem_insert_self _ _, hH2 y.1 y.2 hp⟩
    have hφs : IsAffineSelectionOn φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ univ) := by
      refine IsAffineSelectionOn.comp (hA ▸ isAffineSelectionOn_tent p : IsAffineSelectionOn A univ)
        (hHs.comp ((hAi.comp (PiecewiseLinear.isAffineSelectionOn_affine
          (LinearMap.fst ℝ (Fin 4 → ℝ) ℝ).toAffineMap _) fun z hz => hz.1).prodMk
            (PiecewiseLinear.isAffineSelectionOn_affine
              (LinearMap.snd ℝ (Fin 4 → ℝ) ℝ).toAffineMap _)) (mapsTo_univ _ _))
        (mapsTo_univ _ _)
    obtain ⟨S, hS⟩ := hφs
    have hmove : ∀ (t : unitInterval) X, ‖X‖ ≤ 4 - δ →
        cubeLift φ (e X, t) = e (h (X, (t : ℝ))) := fun t X hX => by
      have hs := (ofBox_spec hδ hδ1 hX).1
      show roundNormalize (A (H (A.symm (c (roundNormalize (A (extend δ X)))), (t : ℝ)))) = _
      rw [hcr _ ((hA1 _).2 (hext X).1), A.symm_apply_apply, extend_of_le hX, hH1 _ _ hs,
        toBox_ofBox hδ hδ1 hX, he]
      simp only [extend_of_le (hbox _ X hX)]
    rw [hG]
    refine ⟨cubeLift φ, ⟨continuous_cubeLift hφc hφm, S, fun q => ?_⟩, fun t => ?_, ?_, ?_⟩
    · obtain ⟨a, ha, hq⟩ := hS (c q.1, (q.2 : ℝ))
        ⟨mem_sphere_zero_iff_norm.2 (hcS q.1), mem_univ _⟩
      refine ⟨a, ha, ?_⟩
      simp only [cubeProjection_eq_cubeNormalize]
      rw [cubeNormalize_cubeLift hφm]
      exact hq
    · refine isHomeomorph_cubeLift hφc hφm t (fun z hz z' hz' he' => A.symm.injective
        ((hHb t).1 ?_ ?_ (A.injective he'))) (fun z hz => ?_)
      · exact mem_sphere_zero_iff_norm.2 ((hA1' _).2 (mem_sphere_zero_iff_norm.1 hz))
      · exact mem_sphere_zero_iff_norm.2 ((hA1' _).2 (mem_sphere_zero_iff_norm.1 hz'))
      · obtain ⟨y, hy, hyz⟩ := (hHb t).2
          (mem_sphere_zero_iff_norm.2 ((hA1' z).2 (mem_sphere_zero_iff_norm.1 hz)))
        refine ⟨A y, mem_sphere_zero_iff_norm.2 ((hA1 y).2 (mem_sphere_zero_iff_norm.1 hy)), ?_⟩
        show A (H (A.symm (A y), (t : ℝ))) = z
        rw [A.symm_apply_apply, show H (y, (t : ℝ)) = A.symm z from hyz, A.apply_symm_apply]
    · rw [image_image]
      refine image_congr fun X hX => ?_
      rw [hmove 0 X (mem_closedBall_zero_iff.1 (hP hX)), Set.Icc.coe_zero, hh0]
    · rw [image_image, ← hhP, image_image]
      refine image_congr fun X hX => ?_
      rw [hmove 1 X (mem_closedBall_zero_iff.1 (hP hX)), Set.Icc.coe_one]

end Knot
