import Canon.Topology.Grassmannian
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Planes pushed along linear maps

A plane `K` of a Euclidean space is moved by a linear map `L` that is injective on the orthogonal
complement of `K` to the orthogonal complement of the image of that complement.  This is how
normal planes follow maps of tangent spaces.  With `P` the projection onto `K` and
`B = L (1 - P)` the new projection is `1 - B (B† B + P)⁻¹ B†`, so it is continuous in `L` and `P`.

## Main definitions and results

* `TangleGeneral.pushProj L P`: the new projection.
* `TangleGeneral.pushPlane L P h`: the new point of the Grassmannian.
* `TangleGeneral.toSubmodule_pushPlane`: its plane.
-/

open ContinuousLinearMap Module

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The projection onto the orthogonal complement of the image under `L` of the kernel of the
projection `P`. -/
def pushProj (L P : V →L[ℝ] V) : V →L[ℝ] V :=
  1 - L * (1 - P) * Ring.inverse (star (L * (1 - P)) * (L * (1 - P)) + P) * star (L * (1 - P))

variable {L L' P : V →L[ℝ] V}

/-- The operator inverted by `pushProj` is invertible when `L` is injective on the kernel. -/
theorem isUnit_gram_add (hP : IsStarProjection P) (hL : ∀ v, P v = 0 → L v = 0 → v = 0) :
    IsUnit (star (L * (1 - P)) * (L * (1 - P)) + P) := by
  have hinj : Function.Injective (star (L * (1 - P)) * (L * (1 - P)) + P : V →L[ℝ] V) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h := congrArg (fun w ↦ inner ℝ w v) hv
    have hPv : inner ℝ (P v) v = inner ℝ (P v) (P v) := by
      have h2 := adjoint_inner_left P v (P v)
      rw [hP.isSelfAdjoint.adjoint_eq,
        show P (P v) = P v from DFunLike.congr_fun hP.isIdempotentElem.eq v] at h2
      exact h2
    simp only [add_apply, mul_apply_eq_comp, inner_add_left, inner_zero_left, hPv,
      star_eq_adjoint, adjoint_inner_left, real_inner_self_eq_norm_sq] at h
    have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    have hP0 : P v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.2)
    have hL0 : L ((1 - P) v) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.1)
    rw [sub_apply, one_apply_eq_self, hP0, sub_zero] at hL0
    exact hL v hP0 hL0
  exact isUnit_iff_bijective.2 ⟨hinj, LinearMap.surjective_of_injective (f :=
    (star (L * (1 - P)) * (L * (1 - P)) + P : V →L[ℝ] V).toLinearMap) hinj⟩

/-- The complementary operator fixes the image. -/
theorem one_sub_pushProj_mul (hP : IsStarProjection P)
    (hL : ∀ v, P v = 0 → L v = 0 → v = 0) :
    (1 - pushProj L P) * (L * (1 - P)) = L * (1 - P) := by
  set B := L * (1 - P) with hB
  set G := star B * B + P with hG
  have hBP : B * P = 0 := by
    rw [hB, mul_assoc, sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self, mul_zero]
  have hGP : G * P = P := by
    rw [hG, add_mul, mul_assoc, hBP, mul_zero, zero_add, hP.isIdempotentElem.eq]
  have hinv : Ring.inverse G * P = P := by
    conv_lhs => rw [← hGP, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_gram_add hP hL), one_mul]
  rw [pushProj, sub_sub_cancel]
  show B * Ring.inverse G * star B * B = B
  rw [mul_assoc, show star B * B = G - P from eq_sub_of_add_eq rfl, mul_sub, mul_assoc B,
    mul_assoc B, Ring.inverse_mul_cancel _ (isUnit_gram_add hP hL), hinv, hBP, mul_one, sub_zero]

/-- The pushed operator is an orthogonal projection. -/
theorem isStarProjection_pushProj (hP : IsStarProjection P)
    (hL : ∀ v, P v = 0 → L v = 0 → v = 0) : IsStarProjection (pushProj L P) := by
  have h : IsStarProjection (1 - pushProj L P) := by
    refine ⟨?_, ?_⟩
    · have hc := one_sub_pushProj_mul hP hL
      rw [pushProj, sub_sub_cancel] at hc ⊢
      rw [IsIdempotentElem, ← mul_assoc _ _ (star (L * (1 - P))), ← mul_assoc, hc]
    · rw [pushProj, sub_sub_cancel]
      have hG := ((IsSelfAdjoint.star_mul_self (L * (1 - P))).add hP.isSelfAdjoint).ringInverse
      generalize L * (1 - P) = B at hG ⊢
      rw [IsSelfAdjoint, star_mul, star_mul, star_star, hG.star_eq, mul_assoc]
  simpa using h.one_sub

/-- The kernel of the pushed projection is the image of the kernel. -/
theorem range_one_sub_pushProj (hP : IsStarProjection P)
    (hL : ∀ v, P v = 0 → L v = 0 → v = 0) :
    (1 - pushProj L P).range = (1 - P).range.map L.toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [pushProj, sub_sub_cancel]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨L ((1 - P) v), DFunLike.congr_fun (one_sub_pushProj_mul hP hL) v⟩

variable {c : ℕ}

/-- The plane pushed along a linear map injective on the orthogonal complement. -/
def pushPlane (L : V →L[ℝ] V) (P : RealGrassmannian c V)
    (hL : ∀ v, P.1 v = 0 → L v = 0 → v = 0) : RealGrassmannian c V :=
  ⟨pushProj L P.1, isStarProjection_pushProj P.2.1 hL, by
    obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
    obtain ⟨K', hK', hPK'⟩ :=
      isStarProjection_iff_eq_starProjection.1 (isStarProjection_pushProj P.2.1 hL)
    have hc : finrank ℝ K = c := by
      rw [← Submodule.range_starProjection K, ← hPK]
      exact P.2.2
    have hr := range_one_sub_pushProj P.2.1 hL
    rw [hPK', hPK, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection,
      ← Submodule.starProjection_orthogonal', Submodule.range_starProjection] at hr
    have hinj : Function.Injective (L.toLinearMap.domRestrict Kᗮ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hL v ?_ hv)
      rw [hPK]
      exact (Submodule.starProjection_apply_eq_zero_iff K).2 v.2
    have hdim : finrank ℝ K'ᗮ = finrank ℝ Kᗮ := by
      rw [hr, ← LinearMap.range_domRestrict]
      exact LinearMap.finrank_range_of_inj hinj
    rw [hPK', Submodule.range_starProjection]
    have h1 := K.finrank_add_finrank_orthogonal
    have h2 := K'.finrank_add_finrank_orthogonal
    omega⟩

/-- The pushed plane is orthogonal to the image of the orthogonal complement. -/
theorem toSubmodule_pushPlane (P : RealGrassmannian c V)
    (hL : ∀ v, P.1 v = 0 → L v = 0 → v = 0) :
    (pushPlane L P hL).toSubmodule = (P.toSubmoduleᗮ.map L.toLinearMap)ᗮ := by
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
  obtain ⟨K', hK', hPK'⟩ :=
    isStarProjection_iff_eq_starProjection.1 (isStarProjection_pushProj P.2.1 hL)
  have hr := range_one_sub_pushProj P.2.1 hL
  rw [hPK', hPK, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection,
    ← Submodule.starProjection_orthogonal', Submodule.range_starProjection] at hr
  show (pushProj L P.1).range = ((P.1.range)ᗮ.map L.toLinearMap)ᗮ
  rw [hPK', hPK, Submodule.range_starProjection, Submodule.range_starProjection, ← hr,
    Submodule.orthogonal_orthogonal]

/-- Only the map on the orthogonal complement matters. -/
theorem pushPlane_congr (P : RealGrassmannian c V) (hL : ∀ v, P.1 v = 0 → L v = 0 → v = 0)
    (hL' : ∀ v, P.1 v = 0 → L' v = 0 → v = 0) (h : ∀ v, P.1 v = 0 → L v = L' v) :
    pushPlane L P hL = pushPlane L' P hL' := by
  have he : L * (1 - P.1) = L' * (1 - P.1) := ContinuousLinearMap.ext fun v ↦ h _ (by
    show P.1 (v - P.1 v) = 0
    rw [map_sub,
      show P.1 (P.1 v) = P.1 v from DFunLike.congr_fun P.2.1.isIdempotentElem.eq v, sub_self])
  exact Subtype.ext (by simp only [pushPlane, pushProj, he])

/-- A map fixing the orthogonal complement keeps the plane. -/
theorem pushPlane_of_fixed (P : RealGrassmannian c V) (hL : ∀ v, P.1 v = 0 → L v = 0 → v = 0)
    (h : ∀ v, P.1 v = 0 → L v = v) : pushPlane L P hL = P := by
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (isStarProjection_pushProj P.2.1 hL) P.2.1).2 ?_)
  change (pushPlane L P hL).toSubmodule = P.toSubmodule
  rw [toSubmodule_pushPlane]
  have he : P.toSubmoduleᗮ.map L.toLinearMap = P.toSubmoduleᗮ := by
    obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
    have hfix : ∀ v ∈ P.toSubmoduleᗮ, L v = v := fun v hv ↦ h v (by
      rw [RealGrassmannian.toSubmodule, hPK, Submodule.range_starProjection] at hv
      rw [hPK]
      exact (Submodule.starProjection_apply_eq_zero_iff K).2 hv)
    ext w
    exact ⟨fun ⟨v, hv, e⟩ ↦ e ▸ (hfix v hv).symm ▸ hv, fun hw ↦ ⟨w, hw, hfix w hw⟩⟩
  rw [he, Submodule.orthogonal_orthogonal]

/-- The pushed plane depends continuously on the map and the plane. -/
theorem continuous_pushPlane {X : Type*} [TopologicalSpace X] {L : X → V →L[ℝ] V}
    {P : X → RealGrassmannian c V} (hLc : Continuous L) (hPc : Continuous P)
    (hL : ∀ x v, (P x).1 v = 0 → L x v = 0 → v = 0) :
    Continuous fun x ↦ pushPlane (L x) (P x) (hL x) := by
  have hP' : Continuous fun x ↦ (P x).1 := continuous_subtype_val.comp hPc
  have hB : Continuous fun x ↦ L x * (1 - (P x).1) := hLc.mul (continuous_const.sub hP')
  have hBa : Continuous fun x ↦ star (L x * (1 - (P x).1)) := continuous_star.comp hB
  have hG : Continuous fun x ↦ Ring.inverse
      (star (L x * (1 - (P x).1)) * (L x * (1 - (P x).1)) + (P x).1) :=
    continuous_iff_continuousAt.2 fun x ↦ by
      obtain ⟨u, hu⟩ := isUnit_gram_add (P x).2.1 (hL x)
      have h := NormedRing.inverse_continuousAt u
      rw [hu] at h
      exact ContinuousAt.comp (f := fun x ↦
        star (L x * (1 - (P x).1)) * (L x * (1 - (P x).1)) + (P x).1) h
        ((hBa.mul hB).add hP').continuousAt
  exact (continuous_const.sub ((hB.mul hG).mul hBa)).subtype_mk _

end TangleGeneral
