/-
Duals of simple objects are simple.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# Duals of simple objects

In an abelian monoidal category with additive tensor product in which every object has a
right and a left dual, a right dual of a simple object is simple
(`TensorCat.simple_of_exactPairing`), and so is a left dual
(`TensorCat.simple_of_simple_rightDual`). The proofs pass through mates: a subobject of
the dual corresponds to a quotient of the object. In particular this holds in a multitensor
category (`TensorCat.IsMultitensor.simple_of_exactPairing`,
`TensorCat.IsMultitensor.simple_of_exactPairing_right`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- A morphism with zero mate is zero. -/
theorem eq_zero_of_rightMate_eq_zero (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) (h : rightMate X X' Y Y' f = 0) : f = 0 :=
  (rightMateEquiv X X' Y Y').injective (h.trans CenterInduction.rightMate_zero.symm)

end Preadditive

/-- A right dual `Y` of a simple object `X` is simple, in an abelian monoidal category
with additive tensor product in which every object has a right dual and a left dual. -/
theorem simple_of_exactPairing [Abelian C] [MonoidalPreadditive C] (X Y : C)
    [ExactPairing X Y] [Simple X]
    (hr : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z Z'))
    (hl : ∀ W : C, ∃ V : C, Nonempty (ExactPairing V W)) : Simple Y := by
  refine ⟨fun {W} f _ => ⟨?_, ?_⟩⟩
  · intro hiso h0
    apply id_ne_zero_dual X Y (id_nonzero X)
    have h1 : 𝟙 Y = inv f ≫ f := by simp
    have h2 : inv f ≫ f = 0 := by
      have : inv f ≫ f = inv f ≫ 0 := congrArg (fun g => inv f ≫ g) h0
      rw [this, comp_zero]
    rw [h1, h2]
  · intro hne
    obtain ⟨V, ⟨pV⟩⟩ := hl W
    -- `f` is the mate of a morphism `h : X ⟶ V`
    let h : X ⟶ V := (rightMateEquiv X Y V W).symm f
    have hf : rightMate X Y V W h = f := (rightMateEquiv X Y V W).apply_symm_apply f
    have hh : h ≠ 0 := by
      intro h0
      apply hne
      rw [← hf, h0, CenterInduction.rightMate_zero]
    have hepi : Epi h := by
      refine Preadditive.epi_of_cancel_zero h fun {Z} u hu => ?_
      obtain ⟨Z', ⟨pZ⟩⟩ := hr Z
      apply eq_zero_of_rightMate_eq_zero V W Z Z'
      apply zero_of_comp_mono f
      rw [← hf, ← CenterInduction.rightMate_comp, hu, CenterInduction.rightMate_zero]
    have hiso : IsIso h := isIso_of_epi_of_nonzero hh
    refine ⟨⟨rightMate V W X Y (inv h), ?_, ?_⟩⟩
    · rw [← hf, ← CenterInduction.rightMate_comp, IsIso.inv_hom_id, CenterInduction.rightMate_id]
    · rw [← hf, ← CenterInduction.rightMate_comp, IsIso.hom_inv_id, CenterInduction.rightMate_id]

/-- An object `X` with a simple right dual `Y` is simple, in an abelian monoidal category
with additive tensor product in which every object has a right dual and a left dual. -/
theorem simple_of_simple_rightDual [Abelian C] [MonoidalPreadditive C] (X Y : C)
    [ExactPairing X Y] [Simple Y]
    (hr : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z Z'))
    (hl : ∀ W : C, ∃ V : C, Nonempty (ExactPairing V W)) : Simple X := by
  refine ⟨fun {W} f _ => ⟨?_, ?_⟩⟩
  · intro hiso h0
    apply id_nonzero Y
    have h1 : 𝟙 X = 0 := by
      have h2 : 𝟙 X = inv f ≫ f := by simp
      have h3 : inv f ≫ f = inv f ≫ 0 := congrArg (fun g => inv f ≫ g) h0
      rw [h2, h3, comp_zero]
    rw [← CenterInduction.rightMate_id X Y, h1, CenterInduction.rightMate_zero]
  · intro hne
    obtain ⟨W', ⟨pW⟩⟩ := hr W
    -- the mate `g : Y ⟶ W'` of `f` is a nonzero epimorphism out of a simple object
    let g : Y ⟶ W' := rightMate W W' X Y f
    have hg : g ≠ 0 := fun h0 => hne (eq_zero_of_rightMate_eq_zero W W' X Y f h0)
    have hepi : Epi g := by
      refine Preadditive.epi_of_cancel_zero g fun {Z} u hu => ?_
      obtain ⟨V, ⟨pV⟩⟩ := hl Z
      let u' : V ⟶ W := (rightMateEquiv V Z W W').symm u
      have hu' : rightMate V Z W W' u' = u := (rightMateEquiv V Z W W').apply_symm_apply u
      have h1 : u' ≫ f = 0 := by
        apply eq_zero_of_rightMate_eq_zero V Z X Y
        rw [CenterInduction.rightMate_comp (Y' := W'), hu']
        exact hu
      have h2 : u' = 0 := zero_of_comp_mono f h1
      rw [← hu', h2, CenterInduction.rightMate_zero]
    have hiso : IsIso g := isIso_of_epi_of_nonzero hg
    let h : X ⟶ W := (rightMateEquiv X Y W W').symm (inv g)
    have hh : rightMate X Y W W' h = inv g := (rightMateEquiv X Y W W').apply_symm_apply (inv g)
    refine ⟨⟨h, ?_, ?_⟩⟩
    · apply (rightMateEquiv W W' W W').injective
      change rightMate W W' W W' (f ≫ h) = rightMate W W' W W' (𝟙 W)
      rw [CenterInduction.rightMate_comp (Y' := Y), hh, CenterInduction.rightMate_id, IsIso.inv_hom_id]
    · apply (rightMateEquiv X Y X Y).injective
      change rightMate X Y X Y (h ≫ f) = rightMate X Y X Y (𝟙 X)
      rw [CenterInduction.rightMate_comp (Y' := W'), hh, CenterInduction.rightMate_id, IsIso.hom_inv_id]

/-- In a multitensor category a right dual of a simple object is simple. -/
theorem IsMultitensor.simple_of_exactPairing (k : Type*) [Field k] [Preadditive C]
    [Linear k C] [h : IsMultitensor k C] (X Y : C) [ExactPairing X Y] [Simple X] :
    Simple Y :=
  letI := IsLocallyFinite.toAbelian k C
  haveI := h.monoidalPreadditiveB
  TensorCat.simple_of_exactPairing X Y (IsMultitensor.exists_rightDual k)
    (IsMultitensor.exists_leftDual k)

/-- In a multitensor category an object with a simple right dual is simple: a left dual of
a simple object is simple. -/
theorem IsMultitensor.simple_of_exactPairing_right (k : Type*) [Field k] [Preadditive C]
    [Linear k C] [h : IsMultitensor k C] (X Y : C) [ExactPairing X Y] [Simple Y] :
    Simple X :=
  letI := IsLocallyFinite.toAbelian k C
  haveI := h.monoidalPreadditiveB
  TensorCat.simple_of_simple_rightDual X Y (IsMultitensor.exists_rightDual k)
    (IsMultitensor.exists_leftDual k)

end TensorCat
