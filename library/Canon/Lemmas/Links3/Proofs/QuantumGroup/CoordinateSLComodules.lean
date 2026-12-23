import Canon.Lemmas.Comodule.Tannaka.CorestrictionEquivalence
import Canon.Lemmas.Links3.Proofs.Hopf.FiniteComodules
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateSL
import Canon.Other.Proofs.QuantumGroup.CoordinateSL.Comodule
import Canon.QuantumGroup.OqSL.CenterGrading

/-!
# Comodules of the quantum `SL(n)`

The finite-dimensional comodules over the two presentations of the quantum coordinate algebra of
`SL(n)` form equivalent linear monoidal categories.  The gradings by the characters of the centre
agree.

## Main results

* `toFDComod`, `isEquivalence_toFDComod`: the equivalence of linear monoidal categories.
* `component_centerGrading_iff`: the homogeneous comodules of each degree are the same.
-/

noncomputable section

open Canon CategoryTheory QuantumGroup
open scoped TensorProduct

universe u

namespace Published3.Links.CoordinateSL

variable {k : Type u} [Field k] (n : ℕ) (q : kˣ)

/-- The isomorphism of the two presentations as a homomorphism. -/
abbrev bialgHom : Canon.CoordinateSL n q →ₐc[k] (OqSL k q n).1 := equiv n q

/-- The functor that keeps the space of a comodule and reads its coaction in the other
presentation. -/
def toFDComod : QuantumSLComodule n q ⥤ FDComod k (OqSL k q n).1 :=
  FiniteComodules.toFDComod k (Canon.CoordinateSL n q) ⋙
    FDComod.corestrict (bialgHom n q).toCoalgHom

instance : (toFDComod n q).Additive where

instance : (toFDComod n q).Linear k where

instance : (toFDComod n q).Monoidal :=
  inferInstanceAs (FiniteComodules.toFDComod k (Canon.CoordinateSL n q) ⋙
    FDComod.corestrict (bialgHom n q).toCoalgHom).Monoidal

/-- **The categories of comodules** over the two presentations are equivalent. -/
instance isEquivalence_toFDComod : (toFDComod n q).IsEquivalence :=
  have := FDComod.isEquivalence_corestrict (bialgHom n q).toCoalgHom (equiv n q).bijective
  inferInstanceAs (FiniteComodules.toFDComod k (Canon.CoordinateSL n q) ⋙
    FDComod.corestrict (bialgHom n q).toCoalgHom).IsEquivalence

variable [NeZero n]

/-- The two restrictions to the centre agree. -/
theorem centerMap_bialgHom (x : Canon.CoordinateSL n q) :
    OqSL.centerMap q n (bialgHom n q x) = CoordinateSL.centralBialgHom n q x := by
  have h : (OqSL.centerAlgHom q n).comp (toOqSL n q) = CoordinateSL.centralCharacter n q :=
    CoordinateSL.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, toOqSL_gen, OqSL.centerAlgHom_x, CoordinateSL.centralCharacter_gen]
      rfl
  have h1 : OqSL.centerMap q n (bialgHom n q x) = OqSL.centerAlgHom q n (toOqSL n q x) := rfl
  have h2 : CoordinateSL.centralBialgHom n q x = CoordinateSL.centralCharacter n q x := rfl
  rw [h1, h2, ← h, AlgHom.comp_apply]

/-- The projection to the part of degree `a` is the action of the same functional. -/
theorem toLinearMap_map_proj (a : Multiplicative (ZMod n)) (V : QuantumSLComodule n q) :
    FDComod.Hom.toLinearMap ((toFDComod n q).map ((CoordinateSL.centralGrading n q).proj a V)) =
      FDComod.act (FDComod.degreeFunctional (OqSL.centerMap q n : (OqSL k q n).1 →ₗ[k] _) a)
        ((toFDComod n q).obj V) := by
  refine Eq.trans ?_ (FDComod.act_corestrictObj (bialgHom n q).toCoalgHom _
    ((FiniteComodules.toFDComod k (Canon.CoordinateSL n q)).obj V)).symm
  have h : FDComod.degreeFunctional (OqSL.centerMap q n : (OqSL k q n).1 →ₗ[k] _) a ∘ₗ
      (bialgHom n q).toCoalgHom.toLinearMap =
        FDComodule.degreeFunctional (CoordinateSL.centralBialgHom n q) a :=
    LinearMap.ext fun x => congrArg (FDComod.coeffFunctional k a) (centerMap_bialgHom n q x)
  rw [h]
  rfl

/-- **The gradings by the characters of the centre agree**: a comodule is homogeneous of degree `a`
exactly when the projection to its part of degree `a` is the identity. -/
theorem component_centerGrading_iff (a : Multiplicative (ZMod n)) (V : QuantumSLComodule n q) :
    (OqSL.centerGrading q n).component a ((toFDComod n q).obj V) ↔
      (CoordinateSL.centralGrading n q).proj a V = 𝟙 V := by
  let G := CoordinateSL.centralGrading n q
  constructor
  · intro h
    refine (toFDComod n q).map_injective (FDComod.hom_ext ?_)
    rw [toLinearMap_map_proj]
    refine LinearMap.ext fun v => ?_
    exact (FDComod.HasDegree.act_eq h a v).trans (if_pos rfl)
  · intro h
    refine FDComod.hasDegree_of_act_eq fun b v => ?_
    rw [← toLinearMap_map_proj]
    have hb : G.proj b V = if a = b then 𝟙 V else 0 := by
      have h1 := G.proj_comp a b V
      rwa [h, Category.id_comp] at h1
    change FDComod.Hom.toLinearMap ((toFDComod n q).map (G.proj b V)) v = _
    rw [hb]
    split_ifs <;> rfl

end Published3.Links.CoordinateSL
