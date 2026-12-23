import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Fields on the product of the circle and the two-sphere

A field on space less the origin that commutes with dilations descends to `S¹ × S²`. The radial
field gives the field along the circles and a tangential field gives a transverse one that is
radial near one core and has one further circle of zeros, over the point `(3/5, 0, -4/5)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real Function Filter

namespace Canon.CircleSurgery

/-- A vector valued function on space less the origin is a continuous vector field. -/
lemma continuous_puncturedSection {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : ∀ x : puncturedSpace, ContinuousAt X x) :
    Continuous fun x : puncturedSpace => (⟨x, X x⟩ : TangentBundle (𝓡 3) puncturedSpace) := by
  refine continuous_iff_continuousAt.2 fun x₀ =>
    (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, ?_⟩
  refine ((hX x₀).comp continuousAt_subtype_val).congr (Eventually.of_forall fun y => ?_)
  exact ((tangentBundleCore (𝓡 3) puncturedSpace).coordChange_self
    (achart (EuclideanSpace ℝ (Fin 3)) y) y (mem_achart_source _ y) (X y)).symm

/-- The vectors at the images of the chosen lifts. -/
def descendedField (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : CircleTimesSphere) : TangentSpace (𝓡 3) z :=
  differential (𝓡 3) (𝓡 3) dilationProj (surjInv surjective_dilationProj z)
    (X (surjInv surjective_dilationProj z : puncturedSpace))

lemma differential_dilate (c : ℝ) (hc : 0 < c) (u : puncturedSpace) :
    differential (𝓡 3) (𝓡 3) (dilate c hc) u =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have hd := contMDiff_dilate c hc
  have h1 := mfderiv_comp u
    ((contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3) (n := ∞)).mdifferentiable (by simp)
      (dilate c hc u)) (hd.mdifferentiable (by simp) u)
  have h2 := ((contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3) (n := ∞)).mdifferentiable
    (by simp) u).hasMFDerivAt.const_smul c
  have h3 := h2.mfderiv
  rw [mfderiv_opens_val] at h3
  refine Eq.trans ?_ h3
  refine Eq.trans ?_ h1.symm
  rw [mfderiv_opens_val]
  exact (ContinuousLinearMap.id_comp _).symm

/-- A field commuting with dilations. -/
def IsDilationInvariant (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (c : ℝ) (x : puncturedSpace), 0 < c → X (c • (x : EuclideanSpace ℝ (Fin 3))) = c • X x

lemma descendedField_dilationProj {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : IsDilationInvariant X) (x : puncturedSpace) :
    (descendedField X (dilationProj x) : EuclideanSpace ℝ (Fin 3)) =
      differential (𝓡 3) (𝓡 3) dilationProj x (X x) := by
  obtain ⟨k, hk⟩ := exists_dilate_eq
    (surjInv_eq surjective_dilationProj (dilationProj x)).symm
  set c := exp (k * (2 * π))
  have hg : dilationProj ∘ dilate c (exp_pos _) = dilationProj := funext (dilationProj_dilate k)
  unfold descendedField
  rw [← hk]
  conv_rhs => rw [← hg, differential_comp
    ((isLocalDiffeomorph_dilationProj.contMDiff).mdifferentiable (by simp) _)
    ((contMDiff_dilate _ _).mdifferentiable (by simp) x), differential_dilate]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply]
  exact congrArg _ (hX c x (exp_pos _))

lemma continuous_descendedField {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : IsDilationInvariant X) (hc : ∀ x : puncturedSpace, ContinuousAt X x) :
    Continuous fun z => (⟨z, descendedField X z⟩ : TangentBundle (𝓡 3) CircleTimesSphere) := by
  rw [(isLocalHomeomorph_dilationProj.isOpenMap.isQuotientMap
    isLocalHomeomorph_dilationProj.continuous surjective_dilationProj).continuous_iff]
  refine ((isLocalDiffeomorph_dilationProj.contMDiff.continuous_tangentMap (by simp)).comp
    (continuous_puncturedSection hc)).congr fun x => ?_
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
    (⟨dilationProj x, v⟩ : TangentBundle (𝓡 3) CircleTimesSphere))
    (descendedField_dilationProj hX x)).symm

/-- The field along the circles, against the increasing parameter. -/
def radialVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -(2 * π) • x

/-- The tangential field: radial in the stereographic discs over the upper half, with one further
ray of zeros below. -/
def transverseVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (x 2 / ‖x‖) • x - ‖x‖ • EuclideanSpace.single 2 1 +
    (15 / 16 * max 0 (-(x 2 / ‖x‖))) •
      (‖x‖ • EuclideanSpace.single 0 1 - (x 0 / ‖x‖) • x)

lemma isDilationInvariant_radialVec : IsDilationInvariant radialVec := fun c x _ => by
  simp [radialVec, smul_smul, mul_comm]

lemma isDilationInvariant_transverseVec : IsDilationInvariant transverseVec := fun c x hc => by
  have hn : ‖c • (x : EuclideanSpace ℝ (Fin 3))‖ = c * ‖(x : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hq : ∀ i, (c • (x : EuclideanSpace ℝ (Fin 3))) i / (c * ‖(x : EuclideanSpace ℝ (Fin 3))‖) =
      (x : EuclideanSpace ℝ (Fin 3)) i / ‖(x : EuclideanSpace ℝ (Fin 3))‖ := fun i => by
    simp [mul_div_mul_left _ _ hc.ne']
  simp only [transverseVec, hn, hq, smul_add, smul_sub, smul_smul]
  module

/-- The field along the circles of the product of circle and sphere. -/
def flatField : NonsingularVectorField 3 CircleTimesSphere where
  toFun := descendedField radialVec
  continuous_toFun := continuous_descendedField isDilationInvariant_radialVec fun x =>
    (continuous_id.const_smul (-(2 * π))).continuousAt
  ne_zero z h := by
    have hb := bijective_differential (isLocalDiffeomorph_dilationProj
      (surjInv surjective_dilationProj z)) (by simp)
    exact smul_ne_zero (neg_ne_zero.2 two_pi_pos.ne') (ne_zero_of_mem _)
      (hb.1 (h.trans (map_zero _).symm))

/-- The field along the circles at twice the speed. -/
def doubleFlatField : NonsingularVectorField 3 CircleTimesSphere where
  toFun z := (2 : ℝ) • flatField z
  continuous_toFun :=
    NonsingularVectorField.continuous_smul_family flatField.continuous_toFun continuous_const
  ne_zero z := smul_ne_zero two_ne_zero (flatField.ne_zero z)

/-- The transverse field of the product of circle and sphere. -/
def flatTransverse (z : CircleTimesSphere) : TangentSpace (𝓡 3) z :=
  descendedField transverseVec z

lemma continuousAt_transverseVec (x : puncturedSpace) : ContinuousAt transverseVec x := by
  have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_mem x)
  unfold transverseVec
  fun_prop (disch := exact hn)

lemma continuous_flatTransverse :
    Continuous fun z => (⟨z, flatTransverse z⟩ : TangentBundle (𝓡 3) CircleTimesSphere) :=
  continuous_descendedField isDilationInvariant_transverseVec continuousAt_transverseVec

/-- The transverse field is orthogonal to the radius. -/
lemma sum_mul_transverseVec {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    x 0 * transverseVec x 0 + x 1 * transverseVec x 1 + x 2 * transverseVec x 2 = 0 := by
  have hn := norm_ne_zero_iff.2 hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [transverseVec]
  field_simp
  linear_combination (16 * (x 2 - 15 / 16 * max 0 (-(x 2 / ‖x‖)) * x 0)) * hsq

/-- Its zeros: the rays through the north pole and through `(3, 0, -4)`. -/
lemma transverseVec_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h : transverseVec x = 0) :
    x = ‖x‖ • sphereVec 1 0 ∨ x = ‖x‖ • sphereVec 1 3 := by
  have hn := norm_pos_iff.2 hx
  set r := ‖x‖ with hr
  set n := fun i => x i / r with hndef
  have hxn : ∀ i, x i = r * n i := fun i => by simp [hndef, mul_div_cancel₀ _ hn.ne']
  have hsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
      simp [hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hndef, div_pow, ← add_div, this, div_self (pow_ne_zero 2 hn.ne')]
  have e : ∀ i, n 2 * n i - (if i = 2 then 1 else 0) +
      15 / 16 * max 0 (-n 2) * ((if i = 0 then 1 else 0) - n 0 * n i) = 0 := fun i => by
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
    simp [transverseVec, ← hr, show x 2 / r = n 2 from rfl, show x 0 / r = n 0 from rfl,
      PiLp.single_apply] at h'
    rw [hxn i] at h'
    refine (mul_eq_zero.1 (?_ : r * _ = 0)).resolve_left hn.ne'
    split_ifs at h' ⊢ <;> linear_combination h' 
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp at e0 e1 e2
  have hne : n 2 ≠ 0 := fun h0 => by simp [h0] at e2
  rcases le_or_gt 0 (n 2) with hp | hp
  · left
    rw [max_eq_left (by linarith)] at e0 e1 e2
    have h0 : n 0 = 0 := by simpa [hne] using e0
    have h1 : n 1 = 0 := by simpa [hne] using e1
    rw [h0, h1] at hsq
    have h2 : n 2 = 1 := by nlinarith
    ext i
    rw [hxn i]
    fin_cases i <;> simp [sphereVec, h0, h1, h2]
  · right
    rw [max_eq_right (by linarith)] at e0 e1 e2
    have h1 : n 1 = 0 := by
      have h' : n 2 * n 1 * (1 + 15 / 16 * n 0) = 0 := by linear_combination e1
      have hb : n 0 ≥ -1 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
      exact ((mul_eq_zero.1 h').resolve_right (by linarith)) |> fun q =>
        (mul_eq_zero.1 q).resolve_left hne
    rw [h1] at hsq
    have hA : n 0 = 15 / 16 * n 2 ^ 2 := by
      have e' : n 2 * (n 0 - 15 / 16 * (1 - n 0 ^ 2)) = 0 := by linear_combination e0
      have e'' := (mul_eq_zero.1 e').resolve_left hne
      linear_combination e'' - 15 / 16 * hsq
    have h2 : n 2 = -4 / 5 := by
      have hq : (15 / 16 : ℝ) ^ 2 * (n 2 ^ 2) ^ 2 + n 2 ^ 2 - 1 = 0 := by
        rw [hA] at hsq; linear_combination hsq
      have h4 : n 2 ^ 2 = 16 / 25 := by nlinarith [sq_nonneg (n 2)]
      nlinarith
    rw [h2] at hA
    ext i
    rw [hxn i]
    fin_cases i <;> simp [sphereVec, hA, h1, h2, Complex.normSq] <;> norm_num

end Canon.CircleSurgery

end
