/-
Real projective space is a spherical space form.
-/
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Riemannian.SphericalSpaceForm

/-!
# Projective space as a spherical space form

* `Riemannian.isSphericalSpaceForm_projectiveSpace`: it is the quotient by the powers of the
  antipodal map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

/-- Real projective space is the quotient of the sphere by the powers of the antipodal map. -/
theorem isSphericalSpaceForm_projectiveSpace (n : ℕ) :
    IsSphericalSpaceForm n (FinRealProjectiveSpace n) := by
  let a : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearIsometryEquiv.neg ℝ
  have ha2 : a ^ 2 = 1 := by rw [pow_two]; exact LinearIsometryEquiv.ext fun v => neg_neg v
  have hcase : ∀ γ ∈ Subgroup.zpowers a, γ = 1 ∨ γ = a := fun γ hγ => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · left
      rw [← two_mul, zpow_mul, zpow_ofNat, ha2, one_zpow]
    · right
      rw [zpow_add, zpow_one, zpow_mul, zpow_ofNat, ha2, one_zpow, one_mul]
  have hfin : Finite (Subgroup.zpowers a) :=
    ((Set.toFinite ({1, a} : Set _)).subset fun γ hγ => (hcase γ hγ).imp id id).to_subtype
  refine ⟨Subgroup.zpowers a, hfin, fun γ hγ p hp => ?_, FinRealProjectiveSpace.proj n,
    FinRealProjectiveSpace.surjective_proj n, FinRealProjectiveSpace.isLocalDiffeomorph_proj (n := n),
    fun p q => FinRealProjectiveSpace.proj_eq_proj_iff.trans ⟨?_, ?_⟩⟩
  · refine (hcase γ hγ).resolve_right fun h => ne_zero_of_mem_unit_sphere p ?_
    subst h
    have hneg : -(p : EuclideanSpace ℝ (Fin (n + 1))) = p := hp
    refine (smul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℝ))
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hneg.symm
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · refine ⟨a, Subgroup.mem_zpowers a, ?_⟩
      show -((-q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
        EuclideanSpace ℝ (Fin (n + 1))) = q
      rw [coe_neg_sphere, neg_neg]
  · rintro ⟨γ, hγ, h⟩
    rcases hcase γ hγ with rfl | rfl
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (by rw [coe_neg_sphere]; exact neg_eq_iff_eq_neg.1 h))

end Riemannian

end
