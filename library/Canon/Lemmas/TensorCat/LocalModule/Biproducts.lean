import Canon.Lemmas.TensorCat.LocalModule.Action
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite direct sums and direct summands of local modules

Let `A` be an algebra of a braided monoidal category `C`.

* A family of local `A`-modules whose underlying objects have a biproduct has a biproduct,
  computed on the underlying objects: `A` acts on `⨁ M j` summand by summand
  (`TensorCat.LocalMod.biproductMod`, `TensorCat.LocalMod.biproductBicone`,
  `TensorCat.LocalMod.hasFiniteBiproducts`).
* If the underlying morphism of an endomorphism `e` of a local module `M` splits in `C` through
  an object `Y`, then `Y` is a local module and the two halves of the splitting are module maps
  (`TensorCat.LocalMod.ofSplit`); so idempotents of local modules split when those of `C` do
  (`TensorCat.LocalMod.isIdempotentComplete`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Biproduct

variable [Preadditive C] [MonoidalPreadditive C]
variable {J : Type w} (M : J → LocalMod A) [HasBiproduct fun j => (M j).X]

/-- The biproduct of the underlying objects of a family of local modules, with the action
computed summand by summand: the component at `j` of the action is the projection to `M j`
followed by the action of `M j`. -/
noncomputable def biproductMod : LocalMod A where
  X := ⨁ fun j => (M j).X
  act := biproduct.lift fun j => biproduct.π (fun j => (M j).X) j ▷ A ≫ (M j).act
  act_one := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Category.assoc, biproduct.lift_π, whisker_exchange_assoc, (M j).act_one,
      rightUnitor_naturality]
  act_mul := by
    refine biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.lift_π]
    rw [← comp_whiskerRight_assoc, biproduct.lift_π, comp_whiskerRight, Category.assoc,
      whisker_exchange_assoc, (M j).act_mul, associator_inv_naturality_left_assoc]
  act_local := by
    refine biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.lift_π]
    rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc, (M j).act_local]

/-- The projection of the biproduct of local modules to a summand is a module map. -/
noncomputable def biproductπ (j : J) : biproductMod M ⟶ M j :=
  ⟨biproduct.π (fun j => (M j).X) j, biproduct.lift_π _ _⟩

/-- The inclusion of a summand into the biproduct of local modules is a module map. -/
noncomputable def biproductι (j : J) : M j ⟶ biproductMod M :=
  ⟨biproduct.ι (fun j => (M j).X) j, by
    classical
    refine biproduct.hom_ext _ _ fun i => ?_
    change ((M j).act ≫ biproduct.ι (fun j => (M j).X) j) ≫ biproduct.π _ i =
      (biproduct.ι (fun j => (M j).X) j ▷ A ≫
        biproduct.lift fun j => biproduct.π (fun j => (M j).X) j ▷ A ≫ (M j).act) ≫
          biproduct.π _ i
    rw [Category.assoc, Category.assoc, biproduct.lift_π, ← comp_whiskerRight_assoc,
      biproduct.ι_π]
    by_cases h : j = i
    · subst h
      simp
    · simp [h]⟩

/-- The bicone of local modules on the biproduct of the underlying objects. -/
noncomputable def biproductBicone : Bicone M where
  pt := biproductMod M
  π := biproductπ M
  ι := biproductι M
  ι_π j j' := by
    classical
    apply hom_ext
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      exact biproduct.ι_π_self (fun j => (M j).X) j
    · rw [dif_neg h]
      exact biproduct.ι_π_ne (fun j => (M j).X) h

end Biproduct

variable (A) in
/-- Local modules have finite biproducts, computed on the underlying objects. -/
theorem hasFiniteBiproducts [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] :
    HasFiniteBiproducts (LocalMod A) :=
  ⟨fun _ => ⟨fun M => hasBiproduct_of_total (biproductBicone M) <| hom_ext <| by
    have h := (forget A).map_sum
      (fun j => (biproductBicone M).π j ≫ (biproductBicone M).ι j) Finset.univ
    exact h.trans biproduct.total⟩⟩

section Split

variable {M : LocalMod A} (e : M ⟶ M) {Y : C} (i : Y ⟶ M.X) (p : M.X ⟶ Y)

/-- The local module structure on an object `Y` through which an endomorphism `e` of a local
module `M` splits, `e = p ≫ i` with `i ≫ p = 𝟙 Y`: the algebra acts on `Y` by `i`, then the
action on `M`, then `p`. -/
def ofSplit (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.1) : LocalMod A where
  X := Y
  act := i ▷ A ≫ M.act ≫ p
  act_one := by
    rw [whisker_exchange_assoc, ← Category.assoc (M.X ◁ η[A]), M.act_one,
      rightUnitor_naturality_assoc, hip, Category.comp_id]
  act_mul := by
    have hep : e.1 ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    rw [whisker_exchange_assoc, ← Category.assoc (M.X ◁ μ[A]), M.act_mul]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc p i A, hpi, ← reassoc_of% e.2, hep,
      associator_inv_naturality_left_assoc]
  act_local := by
    rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
      ← Category.assoc (β_ M.X A).hom, ← Category.assoc ((β_ M.X A).hom ≫ (β_ A M.X).hom),
      Category.assoc (β_ M.X A).hom, M.act_local]

/-- The inclusion `i` of a splitting of an endomorphism of a local module is a module map. -/
def ofSplitι (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.1) : ofSplit e i p hip hpi ⟶ M :=
  ⟨i, by
    have hie : i ≫ e.1 = i := by rw [← hpi, ← Category.assoc, hip, Category.id_comp]
    change (i ▷ A ≫ M.act ≫ p) ≫ i = i ▷ A ≫ M.act
    rw [Category.assoc, Category.assoc, hpi, e.2, ← comp_whiskerRight_assoc, hie]⟩

/-- The projection `p` of a splitting of an endomorphism of a local module is a module map. -/
def ofSplitπ (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.1) : M ⟶ ofSplit e i p hip hpi :=
  ⟨p, by
    have hep : e.1 ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    change M.act ≫ p = p ▷ A ≫ i ▷ A ≫ M.act ≫ p
    rw [← comp_whiskerRight_assoc, hpi, ← reassoc_of% e.2, hep]⟩

end Split

variable (A) in
/-- Idempotents of local modules split when those of the ambient category do. -/
theorem isIdempotentComplete [IsIdempotentComplete C] : IsIdempotentComplete (LocalMod A) := by
  refine ⟨fun M e he => ?_⟩
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split M.X e.1
    (congrArg Subtype.val he)
  exact ⟨ofSplit e i p hip hpi, ofSplitι e i p hip hpi, ofSplitπ e i p hip hpi,
    hom_ext hip, hom_ext hpi⟩

end LocalMod

end TensorCat
