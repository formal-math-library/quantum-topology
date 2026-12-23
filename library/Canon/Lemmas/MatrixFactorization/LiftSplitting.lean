/-
The value of an additive functor on a complex of formal sums, split along the summands.
-/
import Canon.Lemmas.MatrixFactorization.Splitting
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The splitting of the value of a functor on a complex of formal sums

An additive functor to a category with finite biproducts, applied to a complex of formal direct
sums, gives a complex that is split along the summands.  The entries of the matrix of this
splitting are the values of the functor at the entries of the differential.

## Main definitions

* `MatrixFactorization.liftSplitting`: the splitting along the summands.

## Main results

* `MatrixFactorization.liftSplitting_mat`: the entries of its matrix.
-/

open CategoryTheory
open scoped Limits

universe v u

namespace MatrixFactorization

noncomputable section

section Biproduct

variable {C : Type*} [Category C] [Preadditive C] [Limits.HasFiniteBiproducts C] {J : Type}
  [Fintype J] (f : J → C)

/-- A summand named by an equal object composes with its projection to the identity. -/
theorem eqToHom_ι_π_eqToHom {X : C} {a : J} (p : X = f a) :
    (eqToHom p ≫ Limits.biproduct.ι f a) ≫ Limits.biproduct.π f a ≫ eqToHom p.symm = 𝟙 X := by
  subst p
  simp

/-- Different summands compose to zero. -/
theorem eqToHom_ι_π_eqToHom_ne {X Z : C} {a b : J} (hab : a ≠ b) (p : X = f a) (q : f b = Z) :
    (eqToHom p ≫ Limits.biproduct.ι f a) ≫ Limits.biproduct.π f b ≫ eqToHom q = 0 := by
  subst p q
  simp [Limits.biproduct.ι_π_ne f hab]

/-- The summands of a biproduct, named by the indices in a subtype, add up to the identity. -/
theorem sum_π_ι_subtype {T : Type} [Fintype T] {P : T → Prop} [DecidablePred P]
    (e : {t // P t} ≃ J) (X : T → C) (hX : ∀ t h, f (e ⟨t, h⟩) = X t) :
    ∑ t, (if h : P t then Limits.biproduct.π f (e ⟨t, h⟩) ≫ eqToHom (hX t h) else 0) ≫
        (if h : P t then eqToHom (hX t h).symm ≫ Limits.biproduct.ι f (e ⟨t, h⟩) else 0) =
      𝟙 (⨁ f) := by
  refine Limits.biproduct.hom_ext _ _ fun i => ?_
  obtain ⟨⟨t₀, h₀⟩, rfl⟩ := e.surjective i
  rw [Preadditive.sum_comp, Finset.sum_eq_single t₀]
  · simp [dif_pos h₀]
  · intro t _ ht
    by_cases h : P t
    · have hne : e ⟨t, h⟩ ≠ e ⟨t₀, h₀⟩ := fun he => ht (congrArg Subtype.val (e.injective he))
      simp [dif_pos h, Limits.biproduct.ι_π_ne _ hne]
    · rw [dif_neg h, Limits.zero_comp, Limits.zero_comp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An entry of a matrix of morphisms between named summands. -/
theorem eqToHom_ι_matrix_π_eqToHom {J' : Type} [Fintype J'] {g : J' → C}
    (M : ∀ a b, f a ⟶ g b) {X Z : C} {a : J} {b : J'} (p : X = f a) (q : g b = Z) :
    (eqToHom p ≫ Limits.biproduct.ι f a) ≫ Limits.biproduct.matrix M ≫
        Limits.biproduct.π g b ≫ eqToHom q = eqToHom p ≫ M a b ≫ eqToHom q := by
  subst p q
  simp

end Biproduct

/-- The value of an additive functor on a complex of formal sums is split along the summands,
named by a type of indices with a degree. -/
def liftSplitting {A D : Type u} [Category.{v} A] [Category.{v} D] [Preadditive A]
    [Preadditive D]
    [Limits.HasFiniteBiproducts D] (G : A ⥤ D) [G.Additive] (K : CochainComplex (Mat_ A) ℤ)
    (T : Type) [Fintype T] (deg : T → ℤ)
    (e : ∀ k, {t // deg t = k} ≃ (K.X k).ι) (Y : T → A)
    (hY : ∀ k t h, (K.X k).X (e k ⟨t, h⟩) = Y t) :
    Splitting (((Mat_.lift G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) T where
  obj t := G.obj (Y t)
  deg := deg
  ι k t := if h : deg t = k then
      eqToHom (congrArg G.obj (hY k t h).symm) ≫
        Limits.biproduct.ι (fun i => G.obj ((K.X k).X i)) (e k ⟨t, h⟩)
    else 0
  π k t := if h : deg t = k then
      Limits.biproduct.π (fun i => G.obj ((K.X k).X i)) (e k ⟨t, h⟩) ≫
        eqToHom (congrArg G.obj (hY k t h))
    else 0
  ι_π_self t := by
    rw [dif_pos rfl, dif_pos rfl]
    exact eqToHom_ι_π_eqToHom (fun i => G.obj ((K.X (deg t)).X i))
      (congrArg G.obj (hY _ t rfl).symm)
  ι_π_of_ne k t t' ht := by
    split_ifs with h h'
    · exact eqToHom_ι_π_eqToHom_ne (fun i => G.obj ((K.X k).X i))
        (fun he => ht (congrArg Subtype.val ((e k).injective he))) _ _
    · exact Limits.comp_zero
    · exact Limits.zero_comp
    · exact Limits.zero_comp
  ι_eq_zero k t h := dif_neg (Ne.symm h)
  π_eq_zero k t h := dif_neg (Ne.symm h)
  sum_π_ι k := sum_π_ι_subtype (fun i => G.obj ((K.X k).X i)) (e k) (fun t => G.obj (Y t))
    fun t h => congrArg G.obj (hY k t h)

/-- An entry of the matrix of `liftSplitting` is the value of the functor on an entry of the
differential. -/
theorem liftSplitting_mat {A D : Type u} [Category.{v} A] [Category.{v} D] [Preadditive A]
    [Preadditive D]
    [Limits.HasFiniteBiproducts D] (G : A ⥤ D) [G.Additive]
    (K : CochainComplex (Mat_ A) ℤ) (T : Type) [Fintype T]
    (deg : T → ℤ) (e : ∀ k, {t // deg t = k} ≃ (K.X k).ι) (Y : T → A)
    (hY : ∀ k t h, (K.X k).X (e k ⟨t, h⟩) = Y t) (t t' : T) (h : deg t' = deg t + 1) :
    (liftSplitting G K T deg e Y hY).mat t t' =
      G.map (eqToHom (hY _ t rfl).symm ≫
        K.d (deg t) (deg t + 1) (e (deg t) ⟨t, rfl⟩) (e (deg t + 1) ⟨t', h⟩) ≫
        eqToHom (hY _ t' h)) := by
  unfold Splitting.mat liftSplitting
  simp only [dif_pos h, dite_true]
  rw [G.map_comp, G.map_comp, eqToHom_map, eqToHom_map]
  exact eqToHom_ι_matrix_π_eqToHom (fun i => G.obj ((K.X (deg t)).X i))
    (fun a b => G.map (K.d (deg t) (deg t + 1) a b)) _ _

end

end MatrixFactorization
