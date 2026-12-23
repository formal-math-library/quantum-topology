/-
Rigidity of triangle groups.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Euclidean
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Hyperbolic

/-!
# Rigidity of triangle groups

An automorphism of the orbifold group of a sphere with three cone points, of orders `p`, `q`, `r`
with `1/p + 1/q + 1/r ≤ 1`, that sends each cone to a conjugate of itself is inner.

## Main results

* `Manifold3.SeifertIsotopy.exists_inner_of_forall_isConj_cone`
-/

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.SeifertClass

/-- **Rigidity of triangle groups.**  An automorphism that keeps the class of each cone of an
infinite triangle group is inner. -/
theorem exists_inner_of_forall_isConj_cone {α : Fin 3 → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 ≤ α 0 * α 1 * α 2)
    (ψ : OrbifoldGroup true 0 α ≃* OrbifoldGroup true 0 α)
    (hψ : ∀ i, IsConj (PresentedGroup.of (cone i)) (ψ (PresentedGroup.of (cone i)))) :
    ∃ u, ∀ x, ψ x = u * x * u⁻¹ := by
  set x : OrbifoldGroup true 0 α := PresentedGroup.of (cone 0)
  set y : OrbifoldGroup true 0 α := PresentedGroup.of (cone 1)
  obtain ⟨u, (hu : u * x * u⁻¹ = ψ x)⟩ := isConj_iff.1 (hψ 0)
  let φ := ψ.trans (MulAut.conj u⁻¹)
  have hφ : ∀ g, φ g = u⁻¹ * ψ g * u := fun g => by simp [φ]
  have hφx : φ x = x := by rw [hφ, ← hu]; group
  obtain ⟨v, (hv : v * y * v⁻¹ = ψ y)⟩ := isConj_iff.1 (hψ 1)
  have hφy : φ y = (u⁻¹ * v) * y * (u⁻¹ * v)⁻¹ := by rw [hφ, ← hv]; group
  obtain ⟨i, k, hik⟩ : ∃ i k : ℤ, u⁻¹ * v = x ^ i * y ^ k := by
    rcases hsum.eq_or_lt with he | hlt
    · exact exists_cone_powers_of_equiv hα he φ hφx hφy
    · refine exists_cone_powers_of_isConj hα hlt ?_
      obtain ⟨w, hw⟩ := isConj_iff.1 (hψ 2)
      have hz : (PresentedGroup.of (cone 2) : OrbifoldGroup true 0 α) = (x * y)⁻¹ :=
        eq_inv_of_mul_eq_one_right cone_mul_cone_mul_cone
      refine isConj_iff.2 ⟨u⁻¹ * w, ?_⟩
      rw [← hφy]
      calc u⁻¹ * w * (x * y) * (u⁻¹ * w)⁻¹ = u⁻¹ * (w * (x * y)⁻¹ * w⁻¹)⁻¹ * u := by group
        _ = u⁻¹ * ψ (x * y) * u := by rw [← hz, hw, hz, map_inv, inv_inv]
        _ = φ (x * y) := (hφ _).symm
        _ = x * φ y := by rw [map_mul, hφx]
  refine ⟨u * x ^ i, DFunLike.congr_fun (f := ψ.toMonoidHom)
    (g := (MulAut.conj (u * x ^ i)).toMonoidHom) (triangle_hom_ext ?_ ?_)⟩
  · show ψ x = u * x ^ i * x * (u * x ^ i)⁻¹
    rw [← hu]
    group
  · show ψ y = u * x ^ i * y * (u * x ^ i)⁻¹
    rw [← hv, show v = u * (x ^ i * y ^ k) by rw [← hik, mul_inv_cancel_left]]
    group

end Manifold3.SeifertIsotopy
