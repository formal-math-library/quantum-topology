/-
Excision for the torsion elements of a resolution of the functor of units.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Excision

/-!
# Excision for torsion elements

Let `B` be an étale neighbourhood of the zeros of `f ∈ A`. The elements of a resolution of the units
which are killed by `N` have the same exact sequences for `B` and `A_f` as the resolution itself,
because the resolution is divisible.

## Main results

* `EtaleCohomology.UnitsResolution.exists_torsion_map_sub_map_eq_of_away`: torsion elements over
  `B_f` are differences of torsion elements.
-/

universe u v

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {N n : ℕ}
  {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra k A]
  [Algebra k B] [Algebra k C] [Algebra k D] [Algebra A B] [IsScalarTower k A B] [Algebra A C]
  [IsScalarTower k A C] [Algebra B D] [IsScalarTower k B D] [Algebra A D] [IsScalarTower k A D]
  [IsScalarTower A B D] {f : A} [IsLocalization.Away f C]
  [IsLocalization.Away (algebraMap A B f) D] [Algebra.Etale A B]
  (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
  (s : B →ₐ[A] A ⧸ Ideal.span {f}) (α : C →ₐ[A] D)

include hB s

/-- A torsion element over the localisation of an étale neighbourhood of the zeros of `f` is the
difference of a torsion element over the localisation of the base and one over the neighbourhood. -/
theorem exists_torsion_map_sub_map_eq_of_away (hN0 : N ≠ 0) {u : J.obj n D} (hu : N • u = 0) :
    ∃ (c : J.obj n C) (b : J.obj n B), N • c = 0 ∧ N • b = 0 ∧
      J.map n (α.restrictScalars k) c - J.map n (IsScalarTower.toAlgHom k B D) b = u := by
  obtain ⟨c, b, rfl⟩ := J.exists_map_sub_map_eq_of_away n hB s α u
  rw [smul_sub, sub_eq_zero, ← map_nsmul, ← map_nsmul] at hu
  obtain ⟨a, ha, ha'⟩ := J.exists_map_eq_of_away n hB s α hu.symm
  obtain ⟨a, rfl⟩ := J.exists_nsmul_eq hN0 a
  refine ⟨c - J.map n (IsScalarTower.toAlgHom k A C) a,
    b - J.map n (IsScalarTower.toAlgHom k A B) a, ?_, ?_, ?_⟩
  · rw [smul_sub, ← ha', map_nsmul, sub_self]
  · rw [smul_sub, ← ha, map_nsmul, sub_self]
  · have h : (α.restrictScalars k).comp (IsScalarTower.toAlgHom k A C) =
        (IsScalarTower.toAlgHom k B D).comp (IsScalarTower.toAlgHom k A B) :=
      AlgHom.ext fun a => (α.commutes a).trans (IsScalarTower.algebraMap_apply A B D a)
    rw [map_sub, map_sub, ← J.map_comp, ← J.map_comp, h, sub_sub_sub_cancel_right]

end StatementNotions.EtaleCohomology.UnitsResolution
