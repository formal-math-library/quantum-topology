import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorLeftUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit

/-!
# Inverse images along projections as external products with the functions

As the functions are a two-sided unit of the tensor product over the functions and pull back to
the functions, inverse image along the first projection is the external product with the functions
of the second factor, naturally, and likewise for the second projection.

## Main definitions

* `LanglandsSatake.pairRightUnit`, `LanglandsSatake.pairLeftUnit`: the isomorphisms, for any two
  maps out of one space.

## Main results

* `LanglandsSatake.rightUnitComparison_comp_map`, `LanglandsSatake.leftUnitComparison_comp_map`:
  followed by a map of the factor.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Abstract

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ C) (G : B ⥤ C)
  (T : C × C ⥤ C) {O' : C}

/-- A functor is the product with an object carried to a right unit. -/
def rightUnitComparison (η : 𝟭 C ≅ (Functor.curry.obj T).flip.obj O') (O : B)
    (e : G.obj O ≅ O') :
    F ≅ (Functor.curry.obj (F.prod G ⋙ T)).flip.obj O :=
  NatIso.ofComponents
    (fun M => η.app (F.obj M) ≪≫ ((Functor.curry.obj T).obj (F.obj M)).mapIso e.symm)
    fun {M M'} f => by
      have h := η.hom.naturality (F.map f)
      simp only [Functor.id_map, Functor.id_obj] at h
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      rw [reassoc_of% h]
      simp [← Functor.map_comp]

/-- A functor is the product with an object carried to a left unit. -/
def leftUnitComparison (η : 𝟭 C ≅ (Functor.curry.obj T).obj O') (O : A) (e : F.obj O ≅ O') :
    G ≅ (Functor.curry.obj (F.prod G ⋙ T)).obj O :=
  NatIso.ofComponents
    (fun N => η.app (G.obj N) ≪≫ ((Functor.curry.obj T).mapIso e.symm).app (G.obj N))
    fun {N N'} g => by
      have h := η.hom.naturality (G.map g)
      simp only [Functor.id_map, Functor.id_obj] at h
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      rw [reassoc_of% h]
      simp [← Functor.map_comp]

/-- The right comparison followed by a map of the factor is one map of the product. -/
theorem rightUnitComparison_comp_map (η : 𝟭 C ≅ (Functor.curry.obj T).flip.obj O') {O N : B}
    (e : G.obj O ≅ O') (φ : O ⟶ N) (M : A) :
    (rightUnitComparison F G T η O e).hom.app M ≫
        ((Functor.curry.obj (F.prod G ⋙ T)).obj M).map φ =
      (η.hom.app (F.obj M) ≫
        T.map ((𝟙 (F.obj M), e.inv ≫ G.map φ) : (F.obj M, O') ⟶ (F.obj M, G.obj N)) :) := by
  change (η.hom.app (F.obj M) ≫
      T.map ((𝟙 (F.obj M), e.inv) : (F.obj M, O') ⟶ (F.obj M, G.obj O))) ≫
    T.map ((F.map (𝟙 M), G.map φ) : (F.obj M, G.obj O) ⟶ (F.obj M, G.obj N)) = _
  rw [Category.assoc, ← T.map_comp]
  congr 2
  ext <;> simp

/-- The left comparison followed by a map of the factor is one map of the product. -/
theorem leftUnitComparison_comp_map (η : 𝟭 C ≅ (Functor.curry.obj T).obj O') {O M : A}
    (e : F.obj O ≅ O') (φ : O ⟶ M) (N : B) :
    (leftUnitComparison F G T η O e).hom.app N ≫
        ((Functor.curry.obj (F.prod G ⋙ T)).map φ).app N =
      (η.hom.app (G.obj N) ≫
        T.map ((e.inv ≫ F.map φ, 𝟙 (G.obj N)) : (O', G.obj N) ⟶ (F.obj M, G.obj N)) :) := by
  change (η.hom.app (G.obj N) ≫
      T.map ((e.inv, 𝟙 (G.obj N)) : (O', G.obj N) ⟶ (F.obj O, G.obj N))) ≫
    T.map ((F.map φ, G.map (𝟙 N)) : (F.obj O, G.obj N) ⟶ (F.obj M, G.obj N)) = _
  rw [Category.assoc, ← T.map_comp]
  congr 2
  ext <;> simp

end Abstract

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom]

/-- `p^* M ≅ p^* M ⊗ q^* O_Y`, naturally. -/
def pairRightUnit [Smooth Y.hom] (p : Z ⟶ X) (q : Z ⟶ Y) : modulePullback p ≅
    (Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z)).flip.obj
      (structureModule Y) :=
  rightUnitComparison (modulePullback p) (modulePullback q) (tensorModules Z) tensorFunctorUnit
    (structureModule Y) (transferPullbackEvalIso q)

/-- `q^* N ≅ p^* O_X ⊗ q^* N`, naturally. -/
def pairLeftUnit [Smooth X.hom] (p : Z ⟶ X) (q : Z ⟶ Y) : modulePullback q ≅
    (Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z)).obj
      (structureModule X) :=
  leftUnitComparison (modulePullback p) (modulePullback q) (tensorModules Z) tensorFunctorLeftUnit
    (structureModule X) (transferPullbackEvalIso p)

end SatakePackage.LanglandsSatake

end
