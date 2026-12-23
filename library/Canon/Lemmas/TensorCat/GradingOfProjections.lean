/-
A grading from a family of natural projections.
-/
import Canon.Lemmas.TensorCat.Grading
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Gradings from natural projections

Let `C` be a semisimple monoidal category with an additive tensor product, `G` a finite group,
and for each `g : G` a natural family `P g X : X ⟶ X` of endomorphisms of the objects of `C`,
such that for each object the `P g X` are orthogonal and add up to the identity. If
`P (g * h) (X ⊗ Y)` is the identity whenever `P g X` and `P h Y` are, then the objects on which
`P g` is the identity are the components of a grading of `C` by `G`.

* `TensorCat.Grading.ofProjections`: this grading.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Fintype G] {C : Type u} [Category.{v} C] [Preadditive C]

/-- Orthogonal endomorphisms that add up to the identity are idempotent. -/
theorem comp_self_of_orthogonal [DecidableEq G] {X : C} (P : G → (X ⟶ X))
    (horth : ∀ g h, g ≠ h → P g ≫ P h = 0) (hsum : ∑ g, P g = 𝟙 X) (g : G) :
    P g ≫ P g = P g := by
  calc P g ≫ P g = ∑ h, P g ≫ P h := by
        rw [Finset.sum_eq_single g (fun h _ hh => horth g h (Ne.symm hh))
          (fun hg => absurd (Finset.mem_univ g) hg)]
    _ = P g := by rw [← Preadditive.comp_sum, hsum, Category.comp_id]

/-- Among orthogonal endomorphisms of a simple object that add up to the identity, one is the
identity. -/
theorem exists_eq_id_of_simple [HasKernels C] {S : C} [Simple S] (P : G → (S ⟶ S))
    (horth : ∀ g h, g ≠ h → P g ≫ P h = 0) (hsum : ∑ g, P g = 𝟙 S) : ∃ g, P g = 𝟙 S := by
  classical
  have h0 : ∃ g, P g ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun g _ => h g] at hsum
    exact id_nonzero S hsum.symm
  obtain ⟨g, hg⟩ := h0
  have : IsIso (P g) := isIso_of_hom_simple hg
  exact ⟨g, by rw [← cancel_mono (P g), comp_self_of_orthogonal P horth hsum, Category.id_comp]⟩

variable [Group G] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The grading of a monoidal category in which every object is a direct sum of finitely many
simple objects, given by natural families of orthogonal endomorphisms, indexed by a finite
group, that add up to the identity and are compatible with the tensor product: the objects of
degree `g` are those on which the `g`-th family is the identity. -/
def ofProjections [HasKernels C]
    (hss : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (P : G → ∀ X : C, X ⟶ X)
    (hnat : ∀ (g : G) {X Y : C} (f : X ⟶ Y), P g X ≫ f = f ≫ P g Y)
    (horth : ∀ g h, g ≠ h → ∀ X, P g X ≫ P h X = 0)
    (hsum : ∀ X, ∑ g, P g X = 𝟙 X)
    (htens : ∀ g h X Y, P g X = 𝟙 X → P h Y = 𝟙 Y → P (g * h) (X ⊗ Y) = 𝟙 (X ⊗ Y)) :
    Grading G C :=
  Grading.ofTensorAdditive (fun g X => P g X = 𝟙 X)
    (fun hX hY => htens _ _ _ _ hX hY)
    (by
      intro g h hgh X Y hX hY f
      calc f = P g X ≫ f := by rw [hX, Category.id_comp]
        _ = f ≫ P g Y ≫ P h Y := by rw [hnat, hY, Category.comp_id]
        _ = 0 := by rw [horth g h hgh, comp_zero])
    (by
      intro X
      obtain ⟨n, S, b, hS, hb, i⟩ := hss X
      choose j hj using fun i =>
        haveI := hS i
        exists_eq_id_of_simple (fun g => P g (S i)) (fun g h hgh => horth g h hgh (S i))
          (hsum (S i))
      exact ⟨n, j, S, b, hj, hb, i⟩)
    (by
      intro g n Y b hb hY
      calc P g b.pt = P g b.pt ≫ ∑ i, b.π i ≫ b.ι i := by
            rw [IsBilimit.total hb, Category.comp_id]
        _ = ∑ i, b.π i ≫ b.ι i := by
            rw [Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun i _ => by
              rw [← Category.assoc, hnat, hY, Category.comp_id]
        _ = 𝟙 b.pt := IsBilimit.total hb)

end Grading

end TensorCat
