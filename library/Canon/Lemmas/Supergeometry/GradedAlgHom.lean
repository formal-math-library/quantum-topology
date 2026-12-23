/-
Homomorphisms of superalgebras as maps of graded algebras.
-/
import Canon.Supergeometry.Supermanifold

/-!
# Homomorphisms of superalgebras

The homomorphisms of superalgebras are the homomorphisms of algebras that carry even elements to
even and odd elements to odd ones.  Between complex superalgebras, the real homomorphisms that keep
the square root of `-1` are those over `ℂ`.

* `SuperCommAlgebra.exists_hom_iff`
* `SuperCommAlgebra.existsUnique_hom_complex_iff`
-/

universe u

namespace SuperCommAlgebra

variable {A B : SuperCommAlgebra.{u}}

/-- A homomorphism of algebras is one of superalgebras if and only if it keeps the degrees of the
even and of the odd elements. -/
theorem exists_hom_iff {𝕜 : Type} [CommSemiring 𝕜] [Algebra 𝕜 A] [Algebra 𝕜 B] (f : A →ₐ[𝕜] B) :
    (∃ g : Hom A B 𝕜, g.toAlgHom = f) ↔
      (∀ a, A.parity a = a → B.parity (f a) = f a) ∧
        ∀ a, A.parity a = -a → B.parity (f a) = -f a := by
  refine ⟨?_, fun ⟨h0, h1⟩ => ⟨⟨f, fun a => ?_⟩, rfl⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨fun a h => by rw [← g.map_parity, h], fun a h => by rw [← g.map_parity, h, map_neg]⟩
  · -- twice an element is the sum of an even and an odd one
    have h2 := h0 (a + A.parity a) (by rw [map_add, A.parity_parity, add_comm])
    have h3 := h1 (a - A.parity a) (by rw [map_sub, A.parity_parity, neg_sub])
    rw [map_add, map_add] at h2
    rw [map_sub, map_sub, neg_sub] at h3
    have h4 : (2 : ℝ) • f (A.parity a) = (2 : ℝ) • B.parity (f a) := by
      rw [two_smul, two_smul, show f (A.parity a) + f (A.parity a) =
        f a + f (A.parity a) + (f (A.parity a) - f a) by abel, ← h2, ← h3]
      abel
    exact smul_right_injective _ two_ne_zero h4

/-- Between complex superalgebras, the homomorphisms over `ℂ` are the real ones that keep the
square root of `-1`. -/
theorem existsUnique_hom_complex_iff [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℝ ℂ A]
    [IsScalarTower ℝ ℂ B] (f : Hom A B) :
    (∃! g : Hom A B ℂ, ∀ a, g a = f a) ↔
      f (algebraMap ℂ A Complex.I) = algebraMap ℂ B Complex.I := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg, -⟩ := h
    exact (hg _).symm.trans (g.toAlgHom.commutes _)
  · have h1 : (f.toAlgHom.comp (IsScalarTower.toAlgHom ℝ ℂ A)) = IsScalarTower.toAlgHom ℝ ℂ B :=
      Complex.algHom_ext h
    exact ⟨⟨{ f.toAlgHom with commutes' := AlgHom.congr_fun h1 }, f.map_parity⟩, fun _ => rfl,
      fun g hg => Hom.ext (funext hg)⟩

end SuperCommAlgebra
