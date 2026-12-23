import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.Generated

/-!
# Bimodule maps described on names

Besides isomorphisms that only regroup and permute the names of pure tensors (`Canon.Alg2.GenIso`),
bimodule maps that send each name to a name, not necessarily bijectively, compose under whiskering,
tensor products and pasting. The class `Canon.Alg2.GenMap` finds the resulting description by
instance search; the value on a name holds by `rfl`.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A A' A'' B B' B'' C : Alg2 k}

/-- A map of bimodules described on names. -/
class GenMap {M N : A ⟶ B} [Gen M] [Gen N] (φ : M ⟶ N) where
  /-- The map of names. -/
  map : Gen.carrier M → Gen.carrier N
  /-- The map sends named elements to named elements. -/
  app_gen : ∀ x, app φ (Gen.gen x) = Gen.gen (map x)

section Pasting

variable {L M N : A ⟶ B} [Gen L] [Gen M] [Gen N]

noncomputable instance (priority := low) genMapOfGenIso (e : M ≅ N) [GenIso e] : GenMap e.hom :=
  ⟨GenIso.map e, GenIso.app_gen⟩

noncomputable instance genMapTrans (e : L ≅ M) (e' : M ≅ N) [GenMap e.hom] [GenMap e'.hom] :
    GenMap (e ≪≫ e').hom where
  map x := GenMap.map e'.hom (GenMap.map e.hom x)
  app_gen x := by rw [Iso.trans_hom, app_comp, GenMap.app_gen, GenMap.app_gen]

end Pasting

section Whisker

variable {f f' : A ⟶ B} {g g' : B ⟶ C} [Gen f] [Gen f'] [Gen g] [Gen g']

noncomputable instance genMapWhiskerLeft (e : g ≅ g') [GenMap e.hom] :
    GenMap (whiskerLeftIso f e).hom where
  map x := (GenMap.map e.hom x.1, x.2)
  app_gen x := (app_whiskerLeft_cmk f g e.hom _ _).trans
    (congrArg (fun y => cmk f g' y _) (GenMap.app_gen x.1))

noncomputable instance genMapWhiskerRight (e : f ≅ f') [GenMap e.hom] :
    GenMap (whiskerRightIso e g).hom where
  map x := (x.1, GenMap.map e.hom x.2)
  app_gen x := (app_whiskerRight_cmk f g e.hom _ _).trans
    (congrArg (cmk f' g _) (GenMap.app_gen x.2))

end Whisker

noncomputable instance genMapTensorIso {f f' : A ⟶ B} {g g' : A' ⟶ B'} [Gen f] [Gen f'] [Gen g]
    [Gen g'] (e : f ≅ f') (e' : g ≅ g') [GenMap e.hom] [GenMap e'.hom] :
    GenMap (tensorIso e e').hom where
  map x := (GenMap.map e.hom x.1, GenMap.map e'.hom x.2)
  app_gen x := (app_tensorMap_tmk e.hom e'.hom _ _).trans
    (congrArg₂ (fun y y' => tmk f' g' y y') (GenMap.app_gen x.1) (GenMap.app_gen x.2))

end Canon.Alg2
