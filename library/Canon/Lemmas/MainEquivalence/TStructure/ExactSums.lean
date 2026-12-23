import Canon.Lemmas.MainEquivalence.TStructure.ExactUpToKernel

/-!
# Sums of exact functors

Functors isomorphic to exact functors for t-structures are exact, and so are functors whose values
are finite sums of the values of exact functors.

See more: Beilinson, Bernstein and Deligne, *Faisceaux pervers*, 1.3.

## Main results

* `SatakeTheory.MainEquivalence.IsTExact.of_iso`: isomorphic functors.
* `SatakeTheory.MainEquivalence.IsTExact.of_iso_biproduct`: finite sums.
-/

open CategoryTheory Limits Triangulated

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {t : TStructure C} {s : TStructure D} {F : C ⥤ D}

/-- Functors isomorphic to exact functors are exact. -/
theorem IsTExact.of_iso {G : C ⥤ D} (hF : IsTExact t s F) (i : F ≅ G) : IsTExact t s G where
  isLE X hX := have := hF.isLE X hX; s.isLE_of_iso (i.app X) 0
  isGE X hX := have := hF.isGE X hX; s.isGE_of_iso (i.app X) 0

/-- **Functors whose values are sums** of those of exact functors are exact. -/
theorem IsTExact.of_iso_biproduct [HasFiniteBiproducts D] {J : Type*} [Finite J] {G : J → C ⥤ D}
    (hG : ∀ j, IsTExact t s (G j)) (i : ∀ X, Nonempty (F.obj X ≅ ⨁ fun j => (G j).obj X)) :
    IsTExact t s F where
  isLE X hX := by
    obtain ⟨i⟩ := i X
    have h : s.IsLE (⨁ fun j => (G j).obj X) 0 :=
      (s.isLE_iff_orthogonal 0 _ rfl _).2 fun Y _ hY => biproduct.hom_ext' _ _ fun j =>
        ((s.isLE_iff_orthogonal 0 _ rfl _).1 ((hG j).isLE X hX) Y _ hY).trans comp_zero.symm
    exact s.isLE_of_iso i.symm 0
  isGE X hX := by
    obtain ⟨i⟩ := i X
    have h : s.IsGE (⨁ fun j => (G j).obj X) 0 :=
      (s.isGE_iff_orthogonal (-1) 0 (by lia) _).2 fun Y _ hY => biproduct.hom_ext _ _ fun j =>
        ((s.isGE_iff_orthogonal (-1) 0 (by lia) _).1 ((hG j).isGE X hX) Y _ hY).trans zero_comp.symm
    exact s.isGE_of_iso i.symm 0

end SatakeTheory.MainEquivalence
