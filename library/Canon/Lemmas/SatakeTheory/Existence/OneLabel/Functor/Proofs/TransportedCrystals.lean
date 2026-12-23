import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootedImages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedCrystals

/-!
# Half-twisted crystals of crystals on loops under transport

Chains with a chart with spinors keep it and their canonical roots under maps of operations with one
label, and their loops are those of their images.  So the half-twisted crystal of a crystal on loops
is pulled back to that over another operation.

## Main definitions and results

* `SatakeTheory.transportWith`, `SatakeTheory.natOver_addRoots`: the images of chains with a property,
  and their chosen roots.
* `SatakeTheory.nonempty_rootedCrystals_transport_iso`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsι restrictPointsLift)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow)
open LanglandsTheory.LoopFamilies
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke

namespace SatakeTheory

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {ρ σ : FactorisationOperation.{u + 1}}
  (hρ : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart ρ B.operation →
    G A → G B)
  (hσ : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart σ B.operation →
    G A → G B) (o : ρ ⟶ σ)

/-- The images of chains with a property. -/
def transportWith : (chainsWith hρ).toBasedCategory ⥤ᵇ (chainsWith hσ).toBasedCategory :=
  restrictPointsLift (X := chainsOver k H X σ) (hP := fun {_ b} φ => hσ φ.1 (.inl b.2))
    ((restrictPointsι (chainsOver k H X ρ) (fun c => G c.1) fun {_ b} φ => hρ φ.1 (.inl b.2)).comp
      (operationTransport (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor o))
    fun b => hσ (transportHom (chainBase k H X) chainBase_exists_lift o b.obj)
      (.inl (transportObj (chainBase k H X) chainBase_exists_lift o b.obj).2) b.property

/-- The map of a chain to its image. -/
def toTransportWith (b : (chainsWith hρ).obj) :
    (chainWith hρ).obj b ⟶ (chainWith hσ).obj ((transportWith hρ hσ o).obj b) :=
  G.homMk (transportHom (chainBase k H X) chainBase_exists_lift o b.obj)

omit [Algebra.FiniteType k H] in
theorem toTransportWith_naturality {a b : (chainsWith hρ).obj} (φ : a ⟶ b) :
    (chainWith hρ).map φ ≫ toTransportWith hρ hσ o b =
      toTransportWith hρ hσ o a ≫ (chainWith hσ).map ((transportWith hρ hσ o).map φ) :=
  G.hom_ext ((transportTransformation (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor o).naturality φ.hom)

variable {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (hκ : κ ⋙ RootedChainPoint.toChain k H X = G.ι)

/-- **The chosen roots move to those of the images.** -/
theorem natOver_addRoots : NatOver (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) o (addRoots hL hρ hκ)
      ((transportWith hρ hσ o).comp (addRoots hL hσ hκ)) := by
  have key : ∀ {A A' B B' : ChainPoint.{u, u + 1} X (hopfGroup k H)} (e : A = A') (e' : B' = B)
      {f : A' ⟶ B'}, IsMapOver (chainBase k H X) o f →
        IsMapOver (chainBase k H X) o (eqToHom e ≫ f ≫ eqToHom e') := by
    rintro A _ B _ rfl rfl f h
    simpa using h
  refine ⟨fun b => κ.map (toTransportWith hρ hσ o b), fun b => ?_, fun a b φ => ?_⟩
  · exact (congrArg (IsMapOver (chainBase k H X) o) (CategoryTheory.Functor.congr_hom hκ
      (toTransportWith hρ hσ o b))).mpr (key _ _
        (isMapOver_transportHom (p := chainBase k H X) chainBase_exists_lift o b.obj))
  · have h := congrArg κ.map (toTransportWith_naturality hρ hσ o φ)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
    exact h

end Roots

section Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ σ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hσ : HasOneLabel σ) {o : ρ ⟶ σ} (hb : inputsBelow o = heckeInputs ρ) {I : Type} [Nonempty I]
  {c : I → ChainNode ρ} {c' : I → ChainNode σ}
  (hc : ∀ i, (aroundAll (c' i) ∅).lift o = aroundAll (c i) ∅)

/-- The images of chains with a chart with spinors. -/
@[reducible] def spinorTransport (o : ρ ⟶ σ) :
    (spinorChains hH 𝒜 F hρ).toBasedCategory ⥤ᵇ (spinorChains hH 𝒜 F hσ).toBasedCategory :=
  transportWith (hasSpinorChart_of_hom hH hρ) (hasSpinorChart_of_hom hH hσ) o

omit [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Nonempty I] in
theorem isHomLift_toLoops {C D : ChartedChain.{u, 0, u + 1} X H I} (f : C ⟶ D)
    {R : CommAlgCat.{u} k} (hC : C.chain.algebra = R) (hD : D.chain.algebra = R)
    (h : ChainPoint.Hom.map f.chain = eqToHom (hC.trans hD.symm)) :
    (LoopChain.overAlgebras k H I).p.IsHomLift (𝟙 R) (ChartedChain.toLoops.map f) :=
  IsHomLift.of_fac' _ _ _ hC hD (h.trans (by
    rw [Category.id_comp]
    exact (eqToHom_trans hC hD.symm).symm))

/-- The charts of chains with a chart with spinors. -/
def spinorCharted (c : I → ChainNode ρ) :
    (spinorChains hH 𝒜 F hρ).obj ⥤ ChartedChain.{u, 0, u + 1} X H I :=
  have := hρ.subsingleton
  ObjectProperty.ιOfLE (fun _ => isCharted_of_hasSpinorChart c) ⋙ toCharted c hρ.isHecke

include hb hc in
/-- **The charts of a chain map to those of its image.** -/
theorem exists_spinorCharted_hom : ∃ τ : spinorCharted hH 𝒜 F hρ c ⟶
    (spinorTransport hH 𝒜 F hρ hσ o).toFunctor ⋙ spinorCharted hH 𝒜 F hσ c',
      ∀ b, (τ.app b).chain = transportHom (chainBase k H X) chainBase_exists_lift o b.obj := by
  have := hρ.subsingleton
  let S := spinorTransport hH 𝒜 F hρ hσ o
  have ho (b : (spinorChains hH 𝒜 F hρ).obj) := congrArg Prod.fst
    (map_transportHom (chainBase k H X) chainBase_exists_lift o b.obj)
  exact ⟨{
    app b :=
      { chain := transportHom (chainBase k H X) chainBase_exists_lift o b.obj
        cut_le := fun i => (lift_transport b.obj.2.symm (S.obj b).obj.2.symm (ho b) (hc i)).ge
        top_le :=
          have hf := facts_transport b.obj.2.symm (S.obj b).obj.2.symm (ho b) hb
            fun j => ⟨0, Subsingleton.elim _ j⟩
          (lift_topNode_of_below hf.1 hf.2 _ _).ge }
    naturality a b φ := ChartedChain.Hom.ext ((transportTransformation (chainBase k H X)
      chainBase_exists_lift chainBase_existsUnique_factor o).naturality φ.hom) }, fun _ => rfl⟩

include hb hc in
/-- **The loops of a chain are those of its image.** -/
theorem nonempty_spinorLoops_hom : Nonempty (spinorLoops hH 𝒜 F hρ c ⟶
    (spinorTransport hH 𝒜 F hρ hσ o).comp (spinorLoops hH 𝒜 F hσ c')) := by
  obtain ⟨τ, hτ⟩ := exists_spinorCharted_hom hH 𝒜 F hρ hσ hb hc
  exact ⟨{ toNatTrans := Functor.whiskerRight τ ChartedChain.toLoops
           isHomLift' := fun b => isHomLift_toLoops (τ.app b) rfl
             (transportObj_snd (chainBase k H X) chainBase_exists_lift o b.obj).symm
             ((congrArg ChainPoint.Hom.map (hτ b)).trans (congrArg Prod.snd
               (map_transportHom (chainBase k H X) chainBase_exists_lift o b.obj))) }⟩

variable (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hb hc in
/-- **The half-twisted crystal of a crystal on loops** is pulled back to that over another
operation with the same inputs. -/
theorem nonempty_rootedCrystals_transport_iso (N : Crystals (loopPrestack k H I)) :
    Nonempty ((crystalPullback (localTransport hL o)).obj ((rootedCrystals hH 𝒜 F hσ hL c').obj N) ≅
      (rootedCrystals hH 𝒜 F hρ hL c).obj N) := by
  let S := spinorTransport hH 𝒜 F hρ hσ o
  let R := spinorRoots hH 𝒜 F hρ hL
  let R' := spinorRoots hH 𝒜 F hσ hL
  let M := (rootedCrystals hH 𝒜 F hσ hL c').obj N
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have hM : negatedAtInputs hL ρ ((crystalPullback (localTransport hL o)).obj M) := fun a => by
    obtain ⟨ha, b, -, hab, hb'⟩ := hb.ge a.2
    have hb₁ := FactorisationOperation.mem_heckeInputs_pre ha hab hb'
    exact negatedCrystals_hoPullback (localTransport hL o)
      (localTransport_map_inputCentre hL a.2.1 o hb₁.1 hab)
      (negatedAtInputs_rootedCrystals hH 𝒜 F hσ hL c' N ⟨b, hb₁⟩)
  have hN := negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N
  obtain ⟨α⟩ := ((NatOver.transport R o).factor (g := 𝟙 σ)
    (natOver_addRoots hL (hasSpinorChart_of_hom hH (𝒜 := 𝒜) (F := F) hρ)
      (hasSpinorChart_of_hom hH hσ) o rfl) (Category.comp_id o)).nonempty_hom
  obtain ⟨β⟩ := nonempty_spinorLoops_hom hH 𝒜 F hρ hσ hb hc
  obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  obtain ⟨j⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap β).nonempty_iso_hoFunctor
  have e₁ := congrArg (fun G => G.obj M) (crystalPullback_comp R (localTransport hL o))
  have e₂ := congrArg (fun G => G.obj M) (crystalPullback_comp S R')
  have e₃ := congrArg (fun G => G.obj N) (crystalPullback_comp S (spinorLoops hH 𝒜 F hσ c'))
  let K := (negatedEquivalence hH 𝒜 F hρ hL).functor
  exact ⟨(negatedAtInputs hL ρ).ι.mapIso (K.preimageIso (X := ⟨_, hM⟩) (Y := ⟨_, hN⟩)
    (eqToIso e₁.symm ≪≫ i.app M ≪≫ eqToIso e₂ ≪≫
      (crystalPullback S).mapIso ((rootedCrystalsIso hH 𝒜 F hσ hL c').app N) ≪≫ eqToIso e₃.symm ≪≫
        j.symm.app N ≪≫ ((rootedCrystalsIso hH 𝒜 F hρ hL c).app N).symm))⟩

end Loops

end SatakeTheory

end
