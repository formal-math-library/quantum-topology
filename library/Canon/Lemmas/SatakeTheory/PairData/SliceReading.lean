/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FactorRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.CutGysin

/-!
# Reading the moved classes of a family at a slice

When every family of a slice of a map moves classes as a fixed map reads them after an endomorphism,
so does every family of the map, for the classes read at the slice.

## Main definitions

* `SatakeTheory.IsMapSlice`: a map at a slice of its source and target.
* `SatakeTheory.ClassesRestrictTo`: classes of a family restrict to classes of a slice.

## Main results

* `SatakeTheory.IsMapSlice.exists_reading`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian LanglandsStatement LanglandsSatake

namespace SatakeTheory

section Ext

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sheaves of modules have small groups of extensions. As a property of the sheaf of rings it is
compared in two spellings without unfolding complexes of modules. -/
@[reducible]
def HasModuleExt : Prop := HasExt.{u} (SheafOfModules.{u} R)

/-- Sheaves of modules have small groups of extensions. -/
theorem hasModuleExt : HasModuleExt R := SheafOfModules.hasExt R

end Ext

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian

section Slice

variable {k : Type u} [Field k] [CharZero k] {S S₀ : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
  (p : S ⟶ S₀) (s : Γ(S.left, ⊤)) [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]

/-- A map from the cut of a family to the image of a module at a slice. -/
@[reducible]
def CutHom (K : SheafOfModules.{u} (differentialOperatorSheaf S))
    (K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)) : Type u :=
  (cutTarget s).obj K ⟶ (sliceImage p s).obj K₀

section Restrict

variable {O K : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {O₀ K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (r : O ⟶ (modulePullback p).obj O₀)
  (r' : CutHom p s K K₀)

/-- **Classes of a family restrict to classes of a slice**: following by the cut the first ones are
the Gysin images of the second ones. -/
def ClassesRestrictTo (x : ∀ n, Ext.{u} O K n) (z : ∀ n, Ext.{u} O₀ K₀ n) : Prop :=
  ∀ n, (x n).comp ((cut s K).comp (Ext.mk₀ r') (add_zero 1)) (add_comm n 1) =
    gysinClass (sliceImage p s)
      ((Ext.mk₀ r).comp (cut s ((modulePullback p).obj O₀)) (zero_add 1)) rfl (z n)

end Restrict

variable {T T₀ : Over (Spec (CommRingCat.of k))} [Smooth S₀.hom] [Smooth T.hom] [Smooth T₀.hom]

/-- **A map at a slice of its source and target**: the map `f` lies over its value `f₀` at the slice
of the functions `s` and `t`, along the retractions `p` and `q`. -/
structure IsMapSlice (f : S ⟶ T) (f₀ : S₀ ⟶ T₀) (q : T ⟶ T₀) (t : Γ(T.left, ⊤)) (δ : ℕ) : Prop where
  source : ∃ V : SmoothVariety k, V.obj = S
  source₀ : ∃ V : SmoothVariety k, V.obj = S₀
  target : ∃ V : SmoothVariety k, V.obj = T
  target₀ : ∃ V : SmoothVariety k, V.obj = T₀
  smooth : Smooth f.left
  smooth₀ : Smooth f₀.left
  square : f ≫ q = p ≫ f₀
  function : f.left.appTop t = s
  slice : ∃ σ : S₀ ⟶ S, IsClosedImmersion σ.left ∧
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf S₀), IsHolonomicDModule M →
      Nonempty ((sliceImage p s).obj M ≅ (pushforwardDModule σ).obj M)) ∧
    ∀ n, σ.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n
  surjective : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf S₀), IsHolonomicDModule M →
    IsHolonomicDModule N → ∀ n,
      Function.Surjective fun x : Ext.{u} M N n => x.mapExactFunctor (sliceImage p s)

end Slice

variable {k : Type u} [Field k] [CharZero k]
  {S S₀ T T₀ : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
  [Smooth S₀.hom] [Smooth T.hom] [Smooth T₀.hom]
  {f : S ⟶ T} {f₀ : S₀ ⟶ T₀} {p : S ⟶ S₀} {q : T ⟶ T₀} {s : Γ(T.left, ⊤)} {s' : Γ(S.left, ⊤)}
  [(sliceImage p s').Additive] [(sliceImage p s').Linear k]
  [PreservesFiniteLimits (sliceImage p s')] [PreservesFiniteColimits (sliceImage p s')] {δ : ℕ}
  (h : IsMapSlice p s' f f₀ q s δ)
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
  [PreservesFiniteLimits (modulePullback f₀)] [PreservesFiniteColimits (modulePullback f₀)]
  [(sliceImage q s).Additive] [(sliceImage q s).Linear k]
  [PreservesFiniteLimits (sliceImage q s)] [PreservesFiniteColimits (sliceImage q s)]
  -- the module of the family with its slice
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)} [Mono ((localisationUnit s).app L)]
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)} (hN : IsHolonomicDModule N)
  (θ : (cutTarget s).obj L ≅ (sliceImage q s).obj N)
  (hc : ∀ n, Function.Bijective
    (gysinClass (sliceImage q s) (sliceClass q s) (N := N) (m := n) rfl))
  -- the family of the source and its slice
  {K : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (hK₀ : IsHolonomicDModule K₀)
  {Ψ : ∀ n, Ext ((modulePullback f).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f δ L K)
  {O : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (v₀ : O₀ ≅ structureModule S₀)
  (hO : ∀ M, IsHolonomicDModule M → ∀ (a : O ⟶ (modulePullback p).obj O₀), IsIso a → ∀ n,
    Function.Bijective (gysinClass (sliceImage p s')
      ((Ext.mk₀ a).comp (cut s' ((modulePullback p).obj O₀)) (zero_add 1))
        (N := M) (m := n) rfl))
  -- moved classes of the slice
  (R : (∀ n, Ext.{u} (structureModule T₀) N n) → ∀ n, Ext.{u} O₀ K₀ n)
  (hR : ∀ (v : O₀ ⟶ (modulePullback f₀).obj (structureModule T₀)),
    ∀ Φ ∈ codimensionClasses f₀ δ N K₀, ∃ w : N ⟶ N, ∀ ζ,
      gradedPre v (gradedComp (gradedMap (modulePullback f₀) ζ) Φ) = R (gradedPost ζ w))

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
include h hN hK₀ hΨ v₀ hO hR in
/-- **Moved classes of a family are read at a slice** as those of the slice are. -/
theorem IsMapSlice.exists_reading (u : O ⟶ (modulePullback f).obj (structureModule T))
    (r : O ⟶ (modulePullback p).obj O₀) (r' : CutHom p s' K K₀)
    (hr : IsIso r) :
    ∃ w : N ⟶ N, ∀ (ξ : ∀ n, Ext.{u} (structureModule T) L n) (z : ∀ n, Ext.{u} O₀ K₀ n),
      ClassesRestrictTo p s' r r' (gradedPre u (gradedComp (gradedMap (modulePullback f) ξ) Ψ)) z →
      z = R (gradedPost ((sliceFactorFibre q s θ hc).restrict ξ) w) := by
  obtain ⟨σ, _, hi, hparts⟩ := h.slice
  have := h.smooth
  have := h.smooth₀
  have e : O₀ ≅ (modulePullback f₀).obj (structureModule T₀) :=
    v₀ ≪≫ (transferPullbackEvalIso f₀).symm
  refine (exists_movedFactor_restrict h.source h.source₀ h.target h.target₀ f f₀ σ h.square
    h.function hi δ hparts θ hc hK₀ hΨ r'
    (h.surjective _ _ (isHolonomicDModule_transferPullback f₀ hN) hK₀) r e.hom
    (hO K₀ hK₀ r hr) (hO _ (isHolonomicDModule_transferPullback f₀
      isHolonomicDModule_structureModule) r hr 0).2).elim fun Φ hΦ => ?_
  refine (hΦ.2 u).elim fun v hv => ?_
  refine (hR v Φ hΦ.1).elim fun w hw => ⟨w, fun ξ z hz => ?_⟩
  rw [← hw]
  exact hv ξ _ z (fun n => gysinClass_fibreRestrict k (sliceImage q s) hc _ ξ n)
    fun n => (hz n).symm

end SatakeTheory
end
