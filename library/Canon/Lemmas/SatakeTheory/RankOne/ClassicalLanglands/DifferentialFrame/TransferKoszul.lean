import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Spencer
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.TransferGrowth
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.TransferTorTensor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Direct image in coordinates of a resolved holonomic module

Let `T` be an `(E, D')`-bimodule that is flat over the functions of a frame `Φ'` of `D'`. Applying
`T ⊗_{D'} -` to the Spencer resolution of a bounded above complex of projective modules resolving
`M` gives the Koszul complex of the derivations on `T ⊗ M` over the functions, which so computes
`T ⊗^L M`. If `T` is the transfer module of a map in coordinates and `M` has growth the rank of
`Φ'`, its cohomology is holonomic over the frame of `E`.

## Main results

* `BalancedTensorProduct.leftTensor`: `T ⊗_D -` to the modules over a second ring.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

namespace SatakeTheory.RankOne.BalancedTensorProduct

variable (E D : Type u) [Ring E] [Ring D] (T : Type u) [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T]

/-- The left action on a bimodule acts on the tensor product. -/
def leftAction (N : Type u) [AddCommGroup N] [Module D N] :
    E →+* AddMonoid.End (BalancedTensorProduct D T N) where
  toFun P := map (DistribSMul.toLinearMap Dᵐᵒᵖ T P) LinearMap.id
  map_one' := addHom_ext fun t n => by simp; rfl
  map_mul' P Q := addHom_ext fun t n => by simp [mul_smul]; rfl
  map_zero' := addHom_ext fun t n => by simp; rfl
  map_add' P Q := addHom_ext fun t n => by simp [add_smul]; rfl

/-- The tensor product with a bimodule, as a module over the left ring. -/
def leftTensorObj (N : ModuleCat.{u} D) : ModuleCat.{u} E :=
  letI := Module.compHom (BalancedTensorProduct D T N) (leftAction E D T N)
  ModuleCat.of E (BalancedTensorProduct D T N)

/-- The tensor product with a bimodule as a functor to the modules over the left ring. -/
def leftTensor : ModuleCat.{u} D ⥤ ModuleCat.{u} E where
  obj N := leftTensorObj E D T N
  map {N N'} g :=
    letI := Module.compHom (BalancedTensorProduct D T N) (leftAction E D T N)
    letI := Module.compHom (BalancedTensorProduct D T N') (leftAction E D T N')
    ModuleCat.ofHom (X := BalancedTensorProduct D T N) (Y := BalancedTensorProduct D T N')
      { map LinearMap.id g.hom with
        map_smul' := fun P z => DFunLike.congr_fun (addHom_ext
          (φ := (map LinearMap.id g.hom).comp (leftAction E D T N P))
          (ψ := (leftAction E D T N' P).comp (map LinearMap.id g.hom)) fun t n => by
            simp [leftAction]; rfl) z }
  map_id N := by
    refine ModuleCat.hom_ext (DFunLike.ext _ _ fun z => ?_)
    exact map_id z
  map_comp {N N' N''} g g' := by
    refine ModuleCat.hom_ext (DFunLike.ext _ _ fun z => ?_)
    exact DFunLike.congr_fun (addHom_ext (φ := map LinearMap.id (g ≫ g').hom)
      (ψ := (map LinearMap.id g'.hom).comp (map LinearMap.id g.hom)) fun t n => by simp) z

instance : (leftTensor E D T).Additive where
  map_add {N N' g g'} := ModuleCat.hom_ext <| LinearMap.ext fun z => by
    exact DFunLike.congr_fun (addHom_ext (φ := map LinearMap.id (g + g').hom)
      (ψ := map LinearMap.id g.hom + map LinearMap.id g'.hom) fun t n => by simp) z

variable {E D T}

/-- An elementary tensor in the value of the functor. -/
def leftTmul {N : ModuleCat.{u} D} (t : T) (n : N) : (leftTensor E D T).obj N :=
  tmulHom D T N t n

theorem smul_leftTmul {N : ModuleCat.{u} D} (P : E) (t : T) (n : N) :
    P • leftTmul t n = (leftTmul (P • t) n : (leftTensor E D T).obj N) :=
  rfl

theorem leftTmul_smul {N : ModuleCat.{u} D} (Q : D) (t : T) (n : N) :
    (leftTmul (op Q • t) n : (leftTensor E D T).obj N) = leftTmul t (Q • n) :=
  tmulHom_balanced t Q n

/-- Linear maps out of the tensor product agree if they do on elementary tensors. -/
theorem leftTensor_hom_ext {N : ModuleCat.{u} D} {Z : ModuleCat.{u} E}
    {φ ψ : (leftTensor E D T).obj N ⟶ Z}
    (h : ∀ t n, φ.hom (leftTmul t n) = ψ.hom (leftTmul t n)) : φ = ψ :=
  ModuleCat.hom_ext <| LinearMap.ext fun z =>
    DFunLike.congr_fun (addHom_ext (φ := φ.hom.toAddMonoidHom) (ψ := ψ.hom.toAddMonoidHom) h) z

end SatakeTheory.RankOne.BalancedTensorProduct

namespace SatakeTheory.RankOne.DifferentialFrame

open _root_.BalancedTensorProduct SatakeTheory.RankOne.BalancedTensorProduct

variable {R' D' : Type u} [CommRing R'] [Ring D'] {d : ℕ} (Φ' : DifferentialFrame R' D' d)

variable {E : Type u} [Ring E] (T : Type u) [AddCommGroup T] [Module E T] [Module D'ᵐᵒᵖ T]
  [SMulCommClass E D'ᵐᵒᵖ T] [Module R' T] [SMulCommClass R' E T]

section Spencer

variable {Φ' T}

variable (E) in
/-- A Spencer endomorphism, tensored with the bimodule. -/
def spencerLeftTensor (i : Fin d) :
    Φ'.inducedFunctor ⋙ leftTensor E D' T ⟶ Φ'.inducedFunctor ⋙ leftTensor E D' T :=
  Functor.whiskerRight (Φ'.spencerNat i) (leftTensor E D' T)

omit [Module R' T] [SMulCommClass R' E T] in
theorem spencerLeftTensor_comm (i j : Fin d) (M : ModuleCat.{u} D') :
    (spencerLeftTensor E (Φ' := Φ') (T := T) i).app M ≫ (spencerLeftTensor E j).app M =
      (spencerLeftTensor E (Φ' := Φ') (T := T) j).app M ≫ (spencerLeftTensor E i).app M := by
  let := Φ'.coeffModule M
  refine ((leftTensor E D' T).map_comp _ _).symm.trans
    (Eq.trans ?_ ((leftTensor E D' T).map_comp _ _))
  exact congrArg (leftTensor E D' T).map
    (ModuleCat.hom_ext (Φ'.spencerEnd_comm M (Φ'.coeffModule_smul M) j i))

end Spencer

attribute [local instance] SMulCommClass.symm

end SatakeTheory.RankOne.DifferentialFrame
