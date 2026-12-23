import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Morphism spaces between semisimple objects are symmetric

For semisimple objects `X` and `Y` of a linear category with kernels, the spaces of morphisms
`X ⟶ Y` and `Y ⟶ X` are isomorphic; in particular they have the same dimension. Both are the
product of the spaces of morphisms between the simple summands, and by Schur's lemma the
space of morphisms between two simple objects is zero in both directions, or the two objects
are isomorphic.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The morphisms between the cone points of two bilimit bicones are the matrices of
morphisms between the summands. -/
noncomputable def biconeHomLinearEquiv {n m : ℕ} {S : Fin n → C} {T : Fin m → C}
    (b : Bicone S) (c : Bicone T) (hb : b.IsBilimit) (hc : c.IsBilimit) :
    (b.pt ⟶ c.pt) ≃ₗ[k] ((i : Fin n) → (j : Fin m) → (S i ⟶ T j)) where
  toFun f i j := b.ι i ≫ f ≫ c.π j
  invFun g := ∑ i, ∑ j, b.π i ≫ g i j ≫ c.ι j
  map_add' f f' := by
    funext i j
    simp
  map_smul' a f := by
    funext i j
    simp
  left_inv f := by
    have h : ∑ i, ∑ j, b.π i ≫ (b.ι i ≫ f ≫ c.π j) ≫ c.ι j =
        (∑ i, b.π i ≫ b.ι i) ≫ f ≫ ∑ j, c.π j ≫ c.ι j := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Category.assoc]
    change ∑ i, ∑ j, b.π i ≫ (b.ι i ≫ f ≫ c.π j) ≫ c.ι j = f
    rw [h, IsBilimit.total hb, IsBilimit.total hc, Category.id_comp, Category.comp_id]
  right_inv g := by
    funext i j
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [bicone_ι_π_self, Category.comp_id, bicone_ι_π_self_assoc]
    · intro j' _ hj
      rw [bicone_ι_π_ne c hj, comp_zero, comp_zero, comp_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [bicone_ι_π_ne_assoc b (Ne.symm hi), zero_comp]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- **Schur's lemma**, symmetric form: for two simple objects of a linear category with
kernels, the spaces of morphisms in the two directions are isomorphic. -/
theorem nonempty_hom_linearEquiv_of_simple [HasKernels C] (S T : C) [Simple S] [Simple T] :
    Nonempty ((S ⟶ T) ≃ₗ[k] (T ⟶ S)) := by
  by_cases h : ∃ f : S ⟶ T, f ≠ 0
  · obtain ⟨f, hf⟩ := h
    have := isIso_of_hom_simple hf
    exact ⟨Linear.homCongr k (asIso f) (asIso f).symm⟩
  · have hST : ∀ f : S ⟶ T, f = 0 := fun f => by
      by_contra hf
      exact h ⟨f, hf⟩
    have hTS : ∀ g : T ⟶ S, g = 0 := fun g => by
      by_contra hg
      have := isIso_of_hom_simple hg
      apply id_nonzero T
      rw [← IsIso.hom_inv_id g, hST (inv g), comp_zero]
    have : Subsingleton (S ⟶ T) := ⟨fun f f' => by rw [hST f, hST f']⟩
    have : Subsingleton (T ⟶ S) := ⟨fun g g' => by rw [hTS g, hTS g']⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- For direct sums `X` and `Y` of finitely many simple objects of a linear category with
kernels, the spaces of morphisms from `X` to `Y` and from `Y` to `X` are isomorphic. -/
theorem nonempty_hom_linearEquiv_of_isSemisimpleObject [HasKernels C] {X Y : C}
    (hX : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hY : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt)) :
    Nonempty ((X ⟶ Y) ≃ₗ[k] (Y ⟶ X)) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hX
  obtain ⟨m, T, c, hT, ⟨hc⟩, ⟨e'⟩⟩ := hY
  have key : ∀ i j, Nonempty ((S i ⟶ T j) ≃ₗ[k] (T j ⟶ S i)) := fun i j =>
    haveI := hS i
    haveI := hT j
    nonempty_hom_linearEquiv_of_simple (S i) (T j)
  let φ : ((i : Fin n) → (j : Fin m) → (S i ⟶ T j)) ≃ₗ[k]
      ((j : Fin m) → (i : Fin n) → (T j ⟶ S i)) :=
    { toFun := fun g j i => (key i j).some (g i j)
      invFun := fun g i j => (key i j).some.symm (g j i)
      map_add' := fun g g' => by
        funext j i
        simp
      map_smul' := fun a g => by
        funext j i
        simp
      left_inv := fun g => by
        funext i j
        simp
      right_inv := fun g => by
        funext j i
        simp }
  exact ⟨(Linear.homCongr k e e').trans ((biconeHomLinearEquiv b c hb hc).trans
    (φ.trans ((biconeHomLinearEquiv c b hc hb).symm.trans (Linear.homCongr k e' e).symm)))⟩

/-- In a semisimple locally finite linear category with kernels, the spaces of morphisms from
`X` to `Y` and from `Y` to `X` have the same dimension. -/
theorem finrank_hom_comm_of_isSemisimple {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasKernels C] [IsLocallyFinite k C] [IsSemisimple C]
    (X Y : C) : Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) :=
  (nonempty_hom_linearEquiv_of_isSemisimpleObject (exists_bicone_simple k X)
    (exists_bicone_simple k Y)).some.finrank_eq

end TensorCat
