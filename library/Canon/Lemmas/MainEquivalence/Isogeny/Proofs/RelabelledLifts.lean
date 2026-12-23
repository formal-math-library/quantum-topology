import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PartLifts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibrewiseEquivalences
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EquivalentParts

/-!
# Lifts of parts, read at operations with the same nodes

Maps of operations that keep the nodes do not change the chains of modifications on the curve.  So
the chains for a group with a lift of a part along a map of groups, and those without a lift of the
whole chain, can be read at either operation.

## Main definitions and results

* `MainEquivalence.isPointEquivalence_of_isNodeBijective`: the chains are the same.
* `MainEquivalence.earlierCurveLifts`: a lift of a part of a part is one of this part.
* `MainEquivalence.exists_mem_pointsOff_toCurveLifts`: chains without a lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)

namespace MainEquivalence

/-- **Parts with the nodes of the whole** have the chains of the whole. -/
theorem isPointEquivalence_of_isNodeBijective {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (L : StackLine (bunStack X G)) {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsNodeBijective o) : IsPointEquivalence (rootedCurveTransport L o) := by
  refine .of_isEquivalence_fibre fun R => isEquivalence_fiber_operationTransport_of_backLift
    (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L) o R fun A hA _ => ?_
  change A.chain.operation = σ at hA
  subst hA
  let f := ChainBack.fromChain A.chain ho
  have hf : IsNodeBijective f.operation := ho
  have hmap : IsIso f.map := show IsIso (𝟙 A.chain.algebra) from inferInstance
  obtain ⟨m, hm, hfac⟩ := RootedBack.exists_cartesian A f hf hmap fun g v ψ hv hψ => by
    obtain ⟨h, ⟨h₁, h₂, h₃⟩, huniq⟩ := ChainBack.existsUnique_factor A.chain ho g v hv
    have e : ψ = g.map := (Category.comp_id ψ).symm.trans hψ
    exact ⟨h, ⟨h₁, h₂.trans e.symm, h₃⟩,
      fun h' hh => huniq h' ⟨hh.1, hh.2.1.trans e, hh.2.2⟩⟩
  refine ⟨_, m, ⟨rfl, rfl, rfl, Prod.ext ((congrArg GlobalChain.Hom.operation hm).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm) (congrArg GlobalChain.Hom.map hm)⟩,
    fun A' g ⟨ha, _, h, e⟩ => ?_⟩
  have e₁ : g.chain.operation = eqToHom ha ≫ o := (congrArg Prod.fst e).trans
    (congrArg (eqToHom ha ≫ ·) (Category.comp_id o))
  have e₂ : g.chain.map = eqToHom h := congrArg Prod.snd e
  have e₃ : eqToHom ha = eqToHom ha ≫ 𝟙 ρ ≫ eqToHom rfl :=
    ((congrArg (eqToHom ha ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hu⟩ := hfac g (eqToHom ha) g.chain.map e₁.symm (Category.comp_id _)
  exact ⟨χ, ⟨⟨ha, rfl, h, Prod.ext (h₁.trans e₃) (h₂.trans e₂)⟩, h₃⟩, fun χ' ⟨⟨_, _, _, e'⟩, h'⟩ =>
    hu χ' ⟨(congrArg Prod.fst e').trans e₃.symm, (congrArg Prod.snd e').trans e₂.symm, h'⟩⟩

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ ρ' σ σ' : ModuleOperation.{u + 1}}

section Earlier

variable (o : ρ ⟶ ρ') (o' : ρ' ⟶ σ)

/-- **A lift of a part of a part** is one of this part. -/
def earlierCurveLifts :
    (curveLifts i (o ≫ o')).toBasedCategory ⥤ᵇ (curveLifts i o').toBasedCategory :=
  mapFiberProduct (a := rootedCurveTransport L₂ o) (b := BasedFunctor.id _)
    (c := BasedFunctor.id _) (PointArrows.transportComp (rootedCurveBase_exists_lift L₂)
      (rootedCurveBase_existsUnique_factor L₂) o o').inv (𝟙 (curveFibreMap i σ))

/-- It is compatible with the maps of the chains for the first group. -/
def toEarlierCurveLifts : (toCurveLifts i (o ≫ o')).comp (earlierCurveLifts i o o') ⟶
    (rootedCurveTransport L₁ o).comp (toCurveLifts i o') :=
  let β : (curveFibreMap i σ).comp (BasedFunctor.id _) ⟶
    (BasedFunctor.id _).comp (curveFibreMap i σ) := 𝟙 (curveFibreMap i σ)
  let α : (rootedCurveTransport L₂ (o ≫ o')).comp (BasedFunctor.id _) ⟶
      (rootedCurveTransport L₂ o).comp (rootedCurveTransport L₂ o') :=
    (PointArrows.transportComp (rootedCurveBase_exists_lift L₂)
      (rootedCurveBase_existsUnique_factor L₂) o o').inv
  pairLiftMap (p := rootedCurveTransport L₂ o') (q := curveFibreMap i σ)
    (A := curveFibreMap i ρ') (B := rootedCurveTransport L₁ o')
    (θ := (curveTransportAlong i o').inv)
    (A' := (toCurveLifts i (o ≫ o')).comp ((fiberProductFst _ _).comp (rootedCurveTransport L₂ o)))
    (B' := (toCurveLifts i (o ≫ o')).comp ((fiberProductSnd _ _).comp (BasedFunctor.id _)))
    (θ' := BasedCategory.whiskerLeft (toCurveLifts i (o ≫ o')) (mapFiberProductHom α β))
    (rootedCurveTransport L₁ o) (curveTransportAlong i o).inv
    (PointArrows.transportComp (rootedCurveBase_exists_lift L₁)
      (rootedCurveBase_existsUnique_factor L₁) o o').inv fun a => by
    have h := comp_mapFiberProductHom α β ((toCurveLifts i (o ≫ o')).obj a)
    have h' := PointArrows.transportAlong_comp (rootedCurveBase_exists_lift L₁)
        (rootedCurveBase_existsUnique_factor L₁) (rootedCurveBase_exists_lift L₂)
        (rootedCurveBase_existsUnique_factor L₂) o o' (rootedGlobalFunctor X i) rfl a
    have := isIso_transformation_app α ((curveFibreMap i ρ).obj a)
    refine (cancel_epi (α.toNatTrans.app ((curveFibreMap i ρ).obj a))).1 (h'.symm.trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).symm
    exact congrArg (· ≫ _) (Category.comp_id _).symm

end Earlier

/-- **Points off the chains for the first group**, read at operations with the same nodes. -/
theorem exists_mem_pointsOff_toCurveLifts {o : ρ ⟶ σ} {v : σ ⟶ σ'} {u : ρ ⟶ ρ'} {o' : ρ' ⟶ σ'}
    (h : o ≫ v = u ≫ o') (hu : IsNodeBijective u) (hv : IsNodeBijective v)
    {b : (curveLifts i o).obj} (hb : b ∈ pointsOff (toCurveLifts i o)) :
    ∃ b' ∈ pointsOff (toCurveLifts i o'), b'.fst = (rootedCurveTransport L₂ u).obj b.fst ∧
      b'.snd = (rootedCurveTransport L₁ v).obj b.snd := by
  have hid {P : ClassicalPrestack k} : IsPointEquivalence (BasedFunctor.id P.toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 _, IsHomLift.id rfl⟩⟩
  let γ : (toCurveLifts i o).comp (laterCurveLifts i o v) ⟶
    (BasedFunctor.id _).comp (toCurveLifts i (o ≫ v)) := invTransformation (toLaterCurveLifts i o v)
  have h₁ := map_mem_pointsOff (isPointEquivalence_mapFiberProduct hid
    (isPointEquivalence_of_isNodeBijective L₁ hv) (isPointEquivalence_of_isNodeBijective L₂ hv))
      hid γ hb
  obtain ⟨b₁, hb₁, e₁, e₂⟩ : ∃ b₁ ∈ pointsOff (toCurveLifts i (u ≫ o')), b₁.fst = b.fst ∧
      b₁.snd = (rootedCurveTransport L₁ v).obj b.snd := h ▸ ⟨_, h₁, rfl, rfl⟩
  exact ⟨(earlierCurveLifts i u o').obj b₁, map_mem_pointsOff (isPointEquivalence_mapFiberProduct
    (isPointEquivalence_of_isNodeBijective L₂ hu) hid hid)
      (isPointEquivalence_of_isNodeBijective L₁ hu) (toEarlierCurveLifts i u o') hb₁,
    congrArg (rootedCurveTransport L₂ u).obj e₁, e₂⟩

end MainEquivalence

end
