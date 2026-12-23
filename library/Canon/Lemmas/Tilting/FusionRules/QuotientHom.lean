/-
Morphisms in the quotient of the tilting modules by the negligible morphisms: the class of the
zero module, the classes of isomorphic modules and the class of a direct sum.
-/
import Canon.Tilting.Category
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.Hopf.FDRepBlocks

/-!
# Morphisms into the class of a zero module, of isomorphic modules and of a direct sum

In the quotient of the category of tilting modules by the tensor ideal of negligible morphisms:

* `Tilting.finrank_hom_quotient_of_subsingleton`: there is no nonzero morphism into the class of
  a module whose underlying space is zero;
* `Tilting.finrank_hom_quotient_congr`: the spaces of morphisms from a fixed class into the
  classes of two isomorphic tilting modules have the same dimension;
* `Tilting.finrank_hom_quotient_prod`: the dimension of the space of morphisms from a fixed
  class into the class of a direct sum of two tilting modules is the sum of the dimensions of
  the spaces of morphisms into the classes of the summands.

The last one holds in the quotient of any linear monoidal category with finite-dimensional
morphism spaces by a tensor ideal, since the quotient functor is additive
(`CategoryTheory.TensorIdeal.Quotient.finrank_hom_of_isBilimit`), and in any linear category
(`CategoryTheory.Limits.BinaryBicone.IsBilimit.finrank_hom_eq_add`).
-/

universe w v u

namespace CategoryTheory

open Limits

section Linear

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- In a linear category the dimension of the space of morphisms from an object into a direct
sum is the sum of the dimensions of the spaces of morphisms into the two summands. -/
theorem Limits.BinaryBicone.IsBilimit.finrank_hom_eq_add {A B : E} {b : BinaryBicone A B}
    (hb : b.IsBilimit) (X : E) [Module.Finite k (X ⟶ A)] [Module.Finite k (X ⟶ B)] :
    Module.finrank k (X ⟶ b.pt) = Module.finrank k (X ⟶ A) + Module.finrank k (X ⟶ B) := by
  have hinj : Function.Injective
      ((Linear.rightComp k X b.fst).prod (Linear.rightComp k X b.snd)) := by
    intro f g h
    have h1 : f ≫ b.fst = g ≫ b.fst := (Prod.ext_iff.1 h).1
    have h2 : f ≫ b.snd = g ≫ b.snd := (Prod.ext_iff.1 h).2
    rw [← Category.comp_id f, ← Category.comp_id g, ← IsBilimit.binary_total hb,
      Preadditive.comp_add,
      Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, h1, h2]
  have hsurj : Function.Surjective
      ((Linear.rightComp k X b.fst).prod (Linear.rightComp k X b.snd)) := by
    rintro ⟨p, q⟩
    refine ⟨p ≫ b.inl + q ≫ b.inr, Prod.ext ?_ ?_⟩
    · show (p ≫ b.inl + q ≫ b.inr) ≫ b.fst = p
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, b.inl_fst, b.inr_fst,
        Category.comp_id, comp_zero, add_zero]
    · show (p ≫ b.inl + q ≫ b.inr) ≫ b.snd = q
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, b.inl_snd, b.inr_snd,
        Category.comp_id, comp_zero, zero_add]
  rw [(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod]

end Linear

namespace TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- In the quotient by a tensor ideal of a category with finite-dimensional morphism spaces,
the dimension of the space of morphisms from the class of an object to the class of a direct
sum is the sum of the dimensions of the spaces of morphisms to the classes of the summands. -/
theorem Quotient.finrank_hom_of_isBilimit [∀ X Y : C, Module.Finite k (X ⟶ Y)] (T : C)
    {M N : C} {b : BinaryBicone M N} (hb : b.IsBilimit) :
    Module.finrank k (I.quotientFunctor.obj T ⟶ I.quotientFunctor.obj b.pt) =
      Module.finrank k (I.quotientFunctor.obj T ⟶ I.quotientFunctor.obj M) +
        Module.finrank k (I.quotientFunctor.obj T ⟶ I.quotientFunctor.obj N) := by
  have hb' : (I.quotientFunctor.mapBinaryBicone b).IsBilimit := isBinaryBilimitOfTotal _ (by
    have h := congrArg I.quotientFunctor.map (IsBilimit.binary_total hb)
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h)
  have := I.quotient_finite_hom (I.quotientFunctor.obj T) (I.quotientFunctor.obj M)
  have := I.quotient_finite_hom (I.quotientFunctor.obj T) (I.quotientFunctor.obj N)
  exact hb'.finrank_hom_eq_add (I.quotientFunctor.obj T)

end TensorIdeal

end CategoryTheory

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory Limits

section Finite

variable {I : Type*} (C : CartanDatum I) (ζ : ℂˣ)

/-- The spaces of morphisms of tilting modules are finite-dimensional. -/
theorem finite_hom_isTilting (X Y : (isTilting C ζ).FullSubcategory) :
    Module.Finite ℂ (X ⟶ Y) :=
  Module.Finite.equiv (InducedCategory.homLinearEquiv (R := ℂ)).symm

end Finite

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)
  [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- The class of the zero module is a zero object of the quotient by the negligible morphisms:
there are no nonzero morphisms into it. -/
theorem finrank_hom_quotient_of_subsingleton (T M : (isTilting C ζ).FullSubcategory)
    (h : Subsingleton M.obj.V) :
    Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj M) = 0 := by
  have : Subsingleton
      ((TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).quotientFunctor.obj T ⟶
        (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).quotientFunctor.obj M) := by
    refine ⟨fun f g => ?_⟩
    obtain ⟨f', rfl⟩ := TensorIdeal.quotientFunctor_map_surjective _ T M f
    obtain ⟨g', rfl⟩ := TensorIdeal.quotientFunctor_map_surjective _ T M g
    congr 1
    ext
    exact Hopf.FDRep.hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _)
  exact Module.finrank_zero_of_subsingleton

/-- Isomorphic tilting modules have isomorphic classes in the quotient by the negligible
morphisms: the spaces of morphisms from a class into their classes have the same dimension. -/
theorem finrank_hom_quotient_congr (T M N : (isTilting C ζ).FullSubcategory)
    (e : Nonempty (M.obj ≅ N.obj)) :
    Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj M) =
      Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj N) := by
  obtain ⟨e⟩ := e
  exact (Linear.homCongr ℂ (Iso.refl _)
    ((TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).quotientFunctor.mapIso
      ((isTilting C ζ).ι.preimageIso e))).finrank_eq

/-- **The morphisms in the quotient from an object to the class of a direct sum.** In the
quotient of the tilting modules by the negligible morphisms, the dimension of the space of
morphisms from the class of a tilting module to the class of a tilting module that is the
direct sum of two tilting modules as a representation is the sum of the dimensions of the
spaces of morphisms to the classes of the two summands. -/
theorem finrank_hom_quotient_prod (T M N MN : (isTilting C ζ).FullSubcategory)
    (e : Nonempty (MN.obj ≅ Hopf.FDRep.prod M.obj N.obj)) :
    Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj MN) =
      Module.finrank ℂ
          ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ⟶
            (TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj M) +
        Module.finrank ℂ
          ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ⟶
            (TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj N) := by
  obtain ⟨e⟩ : Nonempty (MN.obj ≅ (Hopf.FDRep.prodBicone M.obj N.obj).pt) := e
  have ht := IsBilimit.binary_total (Hopf.FDRep.prodBiconeIsBilimit M.obj N.obj)
  generalize Hopf.FDRep.prodBicone M.obj N.obj = c at e ht
  -- the module `MN` is a direct sum of `M` and `N` among the tilting modules
  let b : BinaryBicone M N :=
    { pt := MN
      fst := ObjectProperty.homMk (e.hom ≫ c.fst)
      snd := ObjectProperty.homMk (e.hom ≫ c.snd)
      inl := ObjectProperty.homMk (c.inl ≫ e.inv)
      inr := ObjectProperty.homMk (c.inr ≫ e.inv)
      inl_fst := by
        ext : 1
        show (c.inl ≫ e.inv) ≫ e.hom ≫ c.fst = 𝟙 M.obj
        rw [Category.assoc, e.inv_hom_id_assoc, c.inl_fst]
      inl_snd := by
        ext : 1
        show (c.inl ≫ e.inv) ≫ e.hom ≫ c.snd = 0
        rw [Category.assoc, e.inv_hom_id_assoc, c.inl_snd]
      inr_fst := by
        ext : 1
        show (c.inr ≫ e.inv) ≫ e.hom ≫ c.fst = 0
        rw [Category.assoc, e.inv_hom_id_assoc, c.inr_fst]
      inr_snd := by
        ext : 1
        show (c.inr ≫ e.inv) ≫ e.hom ≫ c.snd = 𝟙 N.obj
        rw [Category.assoc, e.inv_hom_id_assoc, c.inr_snd] }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal _ (by
    ext : 1
    show (e.hom ≫ c.fst) ≫ c.inl ≫ e.inv + (e.hom ≫ c.snd) ≫ c.inr ≫ e.inv = 𝟙 MN.obj
    calc _ = e.hom ≫ (c.fst ≫ c.inl + c.snd ≫ c.inr) ≫ e.inv := by
          rw [Preadditive.add_comp, Preadditive.comp_add]
          simp only [Category.assoc]
      _ = 𝟙 MN.obj := by rw [ht, Category.id_comp, e.hom_inv_id])
  have hfin := finite_hom_isTilting C ζ
  exact TensorIdeal.Quotient.finrank_hom_of_isBilimit
    (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory) T hb

end Tilting
