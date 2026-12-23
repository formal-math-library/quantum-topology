import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace OplaxTransformationExample

open CategoryTheory Bicategory

/-- The category of types, as an object of the bicategory of categories. -/
abbrev typeCat : Cat.{0, 1} := Cat.of (Type)

/-- The endofunctor `X ↦ Xⁿ = (Fin n → X)` of the category of types: tuples of length `n`. -/
def tuples (n : ℕ) : Type ⥤ Type where
  obj X := Fin n → X
  map f := TypeCat.ofHom (fun v i => f (v i))

/-- For `m ≤ n`, the natural map `Xⁿ → Xᵐ` keeping the first `m` entries of a tuple. -/
def restrict {m n : ℕ} (h : m ≤ n) : tuples n ⟶ tuples m where
  app X := TypeCat.ofHom (fun v => v ∘ Fin.castLE h)

/-- The constant homomorphism from the order `ℕ`, as a locally discrete bicategory, to the
bicategory of categories, with value the category of types. -/
abbrev constType : LocallyDiscrete ℕ ⥤ᵖ Cat.{0, 1} :=
  ((Functor.const ℕ).obj typeCat).toPseudofunctor'

/-- The oplax transformation of the constant homomorphism at the category of types to itself
with component `X ↦ Xⁿ` at `n` and, at `m ≤ n`, the restriction `Xⁿ → Xᵐ` of tuples as its
naturality 2-cell. -/
def tupleTrans : Oplax.OplaxTrans constType.toOplax constType.toOplax where
  app a := (tuples a.as).toCatHom
  naturality f := (restrict (leOfHom f.as)).toCatHom₂
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rfl
  naturality_id a := rfl
  naturality_comp f g := rfl

/-- The arrow `0 ⟶ 1` of the order `ℕ`, as a 1-cell of the locally discrete bicategory. -/
abbrev zeroToOne : (⟨0⟩ : LocallyDiscrete ℕ) ⟶ ⟨1⟩ := (homOfLE (Nat.zero_le 1)).toLoc

/-- The naturality 2-cell of the tuple transformation at `m ≤ n` sends a tuple `v` of length `n`
to its first `m` entries. -/
theorem tupleTrans_naturality_app {a b : LocallyDiscrete ℕ} (f : a ⟶ b) (X : Type) :
    (tupleTrans.naturality f).toNatTrans.app X =
      TypeCat.ofHom (fun v : Fin b.as → X => v ∘ Fin.castLE (leOfHom f.as)) :=
  rfl

/-- The naturality 2-cell of the tuple transformation at `0 ≤ 1` is not invertible: an inverse
would recover a one-entry tuple of booleans from the empty tuple. So the tuple transformation
is an oplax transformation between homomorphisms that is not a (strong) transformation. -/
theorem tupleTrans_naturality_not_isIso : ¬ IsIso (tupleTrans.naturality zeroToOne) := by
  intro h
  have key : ∀ v : Fin 1 → Bool,
      TypeCat.Hom.hom (X := Fin 0 → Bool) (Y := Fin 1 → Bool)
        ((inv (tupleTrans.naturality zeroToOne)).toNatTrans.app Bool)
        (v ∘ Fin.castLE (Nat.zero_le 1)) = v := fun v =>
    congrArg (fun θ : constType.toOplax.map zeroToOne ≫ tupleTrans.app ⟨1⟩ ⟶
        constType.toOplax.map zeroToOne ≫ tupleTrans.app ⟨1⟩ =>
      TypeCat.Hom.hom (X := Fin 1 → Bool) (Y := Fin 1 → Bool) (θ.toNatTrans.app Bool) v)
      (IsIso.hom_inv_id (tupleTrans.naturality zeroToOne))
  have h1 := key (fun _ => true)
  have h2 := key (fun _ => false)
  have e : (fun _ : Fin 1 => true) ∘ Fin.castLE (Nat.zero_le 1) =
      (fun _ : Fin 1 => false) ∘ Fin.castLE (Nat.zero_le 1) := funext (fun i => i.elim0)
  rw [e] at h1
  exact absurd (congrFun (h1.symm.trans h2) 0) (by decide)

/-- The component of the tuple transformation at `2` sends the two-element type of booleans to
the type of pairs of booleans, which has `2 ^ 2 = 4` elements. -/
theorem card_tupleTrans_app_two : Nat.card ((tupleTrans.app ⟨2⟩).toFunctor.obj Bool) = 4 := by
  change Nat.card (Fin 2 → Bool) = 4
  simp

end OplaxTransformationExample
