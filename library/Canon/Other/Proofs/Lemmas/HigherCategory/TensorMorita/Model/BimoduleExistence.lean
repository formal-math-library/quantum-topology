import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleUnrestrict
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeRecognition

/-!
# Every diagram on an edge is that of a finite bimodule category

A coded bimodule category over the codes of two finite tensor categories, with its objects lifted
by one universe, is a finite bimodule category over them whose code is equivalent to it, so every
collage on `[1]` between the collages of two finite tensor categories is equivalent, by a morphism
that is the identity at both ends, to that of a finite bimodule category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Canon

universe w v u

variable {k : Type w} [Field k]

namespace FiniteBimoduleCat

variable (S T : FiniteTensorCat.{w, w, w + 1} k) (N : FiniteCode k)
  [MonoidalLeftAction S.code.Obj N.Obj] [MonoidalRightAction T.code.Obj N.Obj]
  [BimoduleCategory k S.code.Obj T.code.Obj N.Obj]

/-- The action of the source on a coded bimodule category, one universe up. -/
@[instance_reducible]
def carrierLeftAction : MonoidalLeftAction S.carrier N.Carrier :=
  letI := restrictLeftAction S.encode N.Obj
  leftActionOfEquivalence N.carrierEquivalence.symm

/-- The action of the target on a coded bimodule category, one universe up. -/
@[instance_reducible]
def carrierRightAction : MonoidalRightAction T.carrier N.Carrier :=
  letI := restrictRightAction T.encode N.Obj
  rightActionOfEquivalence N.carrierEquivalence.symm

instance : N.carrierEquivalence.symm.functor.Additive :=
  inferInstanceAs N.carrierEquivalence.inverse.Additive

instance : N.carrierEquivalence.symm.functor.Linear k :=
  inferInstanceAs (N.carrierEquivalence.inverse.Linear k)

/-- The finite bimodule category of a coded bimodule category over the codes of two finite tensor
categories. -/
def ofCode : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier :=
  letI := restrictLeftAction S.encode N.Obj
  letI := restrictRightAction T.encode N.Obj
  letI := BimoduleCategory.restrict (M := N.Obj) S.encode T.encode S.isRightExactLinear_encode
    T.isRightExactLinear_encode
  { carrier := N.Carrier
    leftAction := carrierLeftAction S N
    rightAction := carrierRightAction T N
    bimodule := BimoduleCategory.ofEquivalence N.carrierEquivalence.symm }

/-- Lifting, as a bimodule functor over the codes. -/
def liftOfCode : BimoduleFunctor k S.code.Obj T.code.Obj N.Obj (ofCode S T N).carrier :=
  letI := restrictLeftAction S.encode N.Obj
  letI := restrictRightAction T.encode N.Obj
  letI := BimoduleCategory.restrict (M := N.Obj) S.encode T.encode S.isRightExactLinear_encode
    T.isRightExactLinear_encode
  let F := BimoduleFunctor.ofEquivalence (k := k) (C := S.carrier) (D := T.carrier)
    N.carrierEquivalence.symm
  BimoduleFunctor.unrestrict S.decode S.encode S.decodeEncodeIso T.decode T.encode
    T.decodeEncodeIso S.isRightExactLinear_decode S.isRightExactLinear_encode
    T.isRightExactLinear_decode T.isRightExactLinear_encode
    (M' := (ofCode S T N).carrier) F

/-- Lifting and then encoding, from a coded bimodule category to the code of its lift. -/
def encodeOfCode : BimoduleFunctor k S.code.Obj T.code.Obj N.Obj (ofCode S T N).code.Obj :=
  (liftOfCode S T N).comp (ofCode S T N).encode

instance : (encodeOfCode S T N).toFunctor.IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ N.carrierEquivalence.inverse
    (ofCode S T N).codeEquivalence.inverse inferInstance
    (ofCode S T N).codeEquivalence.isEquivalence_inverse

end FiniteBimoduleCat

/-- Every collage on `[1]` between the collages of two finite tensor categories is equivalent, by a
morphism that is the identity at both ends, to that of a finite bimodule category. -/
theorem exists_collageHom_edge {S T : FiniteTensorCat.{w, w, w + 1} k} (E : CollageData k ⦋1⦌)
    (h₁ : E.pullback (SimplexCategory.const ⦋0⦌ _ 0) = S.collage)
    (h₀ : E.pullback (SimplexCategory.const ⦋0⦌ _ 1) = T.collage) :
    ∃ (M : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier) (H : CollageHom E M.collage),
      (∀ i j h, (H.app i j h).IsEquivalence) ∧
        HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 0)) (CollageHom.id S.collage) ∧
        HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 1)) (CollageHom.id T.collage) := by
  obtain ⟨N, _, _, _, rfl⟩ := Collage.exists_eq_edge E h₁ h₀
  refine ⟨FiniteBimoduleCat.ofCode S T N,
      Collage.edgeMap (FiniteBimoduleCat.encodeOfCode S T N), ?_,
    heq_of_eq (Collage.edgeMap_pullback_source _), heq_of_eq (Collage.edgeMap_pullback_target _)⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [inferInstanceAs (𝟭 S.code.Obj).IsEquivalence,
    inferInstanceAs (FiniteBimoduleCat.encodeOfCode S T N).toFunctor.IsEquivalence,
    inferInstanceAs (𝟭 T.code.Obj).IsEquivalence]

end Canon

end
