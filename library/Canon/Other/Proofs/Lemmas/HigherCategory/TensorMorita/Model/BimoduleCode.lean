import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TensorTransport

/-!
# Coded finite bimodule categories

Every finite bimodule category between finite tensor categories has a code, on which the codes of
the tensor categories act; bimodule functors and their transformations move to the codes
functorially, and every bimodule functor of codes comes from one of the original categories.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section Conjugation

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction C N'] [MonoidalRightAction D N'] [BimoduleCategory k C D N']

/-- Bimodule functors between two bimodule categories, put between two others by a fixed functor
before and a fixed functor after. -/
def BimoduleFunctor.conjugate (P : BimoduleFunctor k C D M' M) (Q : BimoduleFunctor k C D N N') :
    BimoduleFunctor k C D M N ⥤ BimoduleFunctor k C D M' N' where
  obj F := (P.comp F).comp Q
  map {F G} η :=
    { toNatTrans := Functor.whiskerRight (Functor.whiskerLeft P.toFunctor η.toNatTrans) Q.toFunctor
      left_comm := fun c m ↦ by
        change (μₗ Q.toFunctor c _ ≫ Q.toFunctor.map (μₗ F.toFunctor c _ ≫
              F.toFunctor.map (μₗ P.toFunctor c m))) ≫
            Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj (c ⊙ₗ m))) =
          c ⊴ₗ Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj m)) ≫
            μₗ Q.toFunctor c _ ≫ Q.toFunctor.map (μₗ G.toFunctor c _ ≫
              G.toFunctor.map (μₗ P.toFunctor c m))
        rw [μₗ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc, η.toNatTrans.naturality, reassoc_of% η.left_comm]
      right_comm := fun m d ↦ by
        change (μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map (μᵣ F.toFunctor _ d ≫
              F.toFunctor.map (μᵣ P.toFunctor m d))) ≫
            Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj (m ⊙ᵣ d))) =
          Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj m)) ⊵ᵣ d ≫
            μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map (μᵣ G.toFunctor _ d ≫
              G.toFunctor.map (μᵣ P.toFunctor m d))
        rw [μᵣ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc, η.toNatTrans.naturality, reassoc_of% η.right_comm] }
  map_id F := by
    apply BimoduleFunctor.hom_ext
    ext m
    exact Q.toFunctor.map_id _
  map_comp η θ := by
    apply BimoduleFunctor.hom_ext
    ext m
    exact Q.toFunctor.map_comp _ _

end Conjugation

namespace FiniteBimoduleCat

variable {k : Type w} [Field k] {S T : FiniteTensorCat.{w, v, u} k}
  (M : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- A code of a finite bimodule category. -/
def code : FiniteCode k :=
  (FiniteCode.exists_equivalence k M.carrier).choose

/-- The category of the code of a finite bimodule category is equivalent to it. -/
def codeEquivalence : M.code.Obj ≌ M.carrier :=
  (FiniteCode.exists_equivalence k M.carrier).choose_spec.choose

instance : M.codeEquivalence.functor.Additive :=
  (FiniteCode.exists_equivalence k M.carrier).choose_spec.choose_spec.1

instance : M.codeEquivalence.functor.Linear k :=
  (FiniteCode.exists_equivalence k M.carrier).choose_spec.choose_spec.2

instance : M.codeEquivalence.symm.functor.Additive :=
  inferInstanceAs M.codeEquivalence.inverse.Additive

instance : M.codeEquivalence.symm.functor.Linear k :=
  inferInstanceAs (M.codeEquivalence.inverse.Linear k)

/-- The code of the source acts on the category through decoding. -/
instance decodedLeftAction : MonoidalLeftAction S.code.Obj M.carrier :=
  restrictLeftAction S.decode M.carrier

/-- The code of the target acts on the category through decoding. -/
instance decodedRightAction : MonoidalRightAction T.code.Obj M.carrier :=
  restrictRightAction T.decode M.carrier

/-- The category is a bimodule category over the two codes. -/
instance decodedBimodule : BimoduleCategory k S.code.Obj T.code.Obj M.carrier :=
  BimoduleCategory.restrict S.decode T.decode S.isRightExactLinear_decode
    T.isRightExactLinear_decode

/-- The code of the source acts on the code of a bimodule category. -/
instance codeLeftAction : MonoidalLeftAction S.code.Obj M.code.Obj :=
  leftActionOfEquivalence M.codeEquivalence.symm

/-- The code of the target acts on the code of a bimodule category. -/
instance codeRightAction : MonoidalRightAction T.code.Obj M.code.Obj :=
  rightActionOfEquivalence M.codeEquivalence.symm

/-- The code of a bimodule category is a bimodule category over the codes. -/
instance codeBimodule : BimoduleCategory k S.code.Obj T.code.Obj M.code.Obj :=
  BimoduleCategory.ofEquivalence M.codeEquivalence.symm

/-- Encoding, as a bimodule functor. -/
def encode : BimoduleFunctor k S.code.Obj T.code.Obj M.carrier M.code.Obj :=
  BimoduleFunctor.ofEquivalence M.codeEquivalence.symm

/-- Decoding, as a bimodule functor. -/
def decode : BimoduleFunctor k S.code.Obj T.code.Obj M.code.Obj M.carrier :=
  BimoduleFunctor.inverseOfEquivalence M.codeEquivalence.symm

/-- Encoding is an equivalence of bimodule categories. -/
theorem isBimoduleEquivalence_encode : M.encode.IsBimoduleEquivalence :=
  BimoduleFunctor.isBimoduleEquivalence_ofEquivalence M.codeEquivalence.symm

/-- Decoding is an equivalence of bimodule categories. -/
theorem isBimoduleEquivalence_decode : M.decode.IsBimoduleEquivalence :=
  BimoduleFunctor.isBimoduleEquivalence_inverseOfEquivalence M.codeEquivalence.symm

/-- Bimodule functors and their transformations on the codes. -/
def codeMap (N : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier) :
    BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier ⥤
      BimoduleFunctor k S.code.Obj T.code.Obj M.code.Obj N.code.Obj :=
  BimoduleFunctor.restrict S.decode T.decode S.isRightExactLinear_decode
      T.isRightExactLinear_decode ⋙
    BimoduleFunctor.conjugate M.decode N.encode

end FiniteBimoduleCat

end Canon

end
