import Canon.Lemmas.RefinedNotions.ConstantModules.Operators

/-!
# Tuples with one position

The objects of a symmetric monoidal category are its tuples over one position.

## Main definitions

* `RefinedNotions.ConstantModules.singleFibre`: the objects as tuples over one position, which is an
  equivalence of categories.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat ComplementaryLemmas.OperatorNerve
  ComplementaryLemmas.SymmetricCoherence

noncomputable section

namespace RefinedNotions.ConstantModules

variable (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The objects of a symmetric monoidal category, as tuples over one position. -/
def singleFibre : C ⥤ (positions C).Fiber (FinPtd.of.{u + 1} 1) where
  obj X := ⟨(singleTuple C).obj X, rfl⟩
  map f := ⟨(singleTuple C).map f, IsHomLift.map (positions C) ((singleTuple C).map f)⟩
  map_id X := Subtype.ext ((singleTuple C).map_id X)
  map_comp f g := Subtype.ext ((singleTuple C).map_comp f g)

instance : (singleFibre C).IsEquivalence where
  faithful := ⟨fun {X _ _ _} h => by
    have h' := (SymmetricOperators.Hom.ext_iff.1 (congrArg Subtype.val h)).2
    exact (cancel_epi (fibreTensorIdHom (fun _ : Fin 1 => X) 0)).1
      (congrFun (eq_of_heq h') (0 : Fin 1))⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨h, hf⟩ := exists_eq_tupleMap f.1 (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions C)
      (single X) (single Y) (𝟙 _) f.1 f.2).symm
    refine ⟨h 0, Subtype.ext ((congrArg tupleMap (funext fun j => ?_)).trans hf.symm)⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl⟩
  essSurj := ⟨fun x => by
    obtain ⟨Y, hY⟩ := exists_eq_single (x := x.1) (congrArg FinPtd.card x.2 :)
    exact ⟨Y, ⟨eqToIso (Subtype.ext hY.symm)⟩⟩⟩

end RefinedNotions.ConstantModules
