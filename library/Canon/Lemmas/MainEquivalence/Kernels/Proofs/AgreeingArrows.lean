import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleLocus
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LocusSlices
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.StepSigns

/-!
# Arrows over the chains some of whose bundles agree

Consider the chains some of whose bundles agree, and a part of a chain such that, at each cut, the
bundles then agree with those at a cut of the part.  Such a chain is determined by the part.  So a
universal arrow from a crystal supported on these chains, along the map to the parts, is an
isomorphism there.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_chainHom_of_part`: maps of such chains are those of the
  parts.
* `SatakeTheory.MainEquivalence.isIso_map_agreeingι`: universal arrows are isomorphisms there.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode le_topNode chainHom_ext_top exists_chainHom_of_cuts)
open LanglandsTheory.LoopFamilies (nodeAt lift_transport)
open LanglandsTheory.UnitLocus (CutsExtend)
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory.MainEquivalence

section Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B U : ChainPoint.{u, w} X (hopfGroup k H)}

/-- **Maps of chains some of whose bundles agree** are maps to a part of the second one, if at each
cut the bundles agree with those at a cut of the part. -/
theorem existsUnique_chainHom_of_part {p : B ⟶ U} [IsIso (ChainPoint.Hom.map p)]
    (hs : Function.Surjective (labelMap (ChainPoint.Hom.operation p)))
    (hk : (colour U.operation).isHecke = (colour B.operation).isHecke)
    {o : A.operation ⟶ B.operation} (hl : Function.Surjective (labelMap o))
    (h : ∀ c : ChainNode B.operation, ∃ m : ChainNode U.operation,
      let n := (aroundAll m ∅).lift (ChainPoint.Hom.operation p)
      CutsExtend B c n ∧ CutsExtend A ((aroundAll n ∅).lift o) ((aroundAll c ∅).lift o))
    (φ : A.algebra ⟶ B.algebra) {g : A ⟶ U}
    (ho : o ≫ ChainPoint.Hom.operation p = ChainPoint.Hom.operation g)
    (hφ : φ ≫ ChainPoint.Hom.map p = ChainPoint.Hom.map g) :
    ∃! χ : A ⟶ B, ChainPoint.Hom.operation χ = o ∧ ChainPoint.Hom.map χ = φ ∧ χ ≫ p = g := by
  have hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i) := by
    intro i
    obtain ⟨j, rfl⟩ := hs i
    refine (cancel_epi (testHom (ChainPoint.Hom.map p))).1 ?_
    rw [← ChainPoint.Hom.points_eq p j, ChainPoint.Hom.points_eq g j, ← hφ, ← ho, labelMap_comp,
      PuncturedDiscData.testHom_comp, Category.assoc]
  by_cases h' : (colour B.operation).isHecke = true
  swap
  · exact ⟨⟨o, φ, hp, fun N => absurd N.isHecke h', fun {N _} _ => absurd N.isHecke h'⟩,
      ⟨rfl, rfl, ChainPoint.Hom.ext' ho hφ fun N => absurd N.isHecke fun h => h' (hk.symm.trans h)⟩,
      fun χ' h => ChainPoint.Hom.ext' h.1 h.2.1 fun N => absurd N.isHecke h'⟩
  have hU := hk.trans h'
  obtain ⟨le₁, le₂⟩ := topNode_equiv (ChainPoint.Hom.operation p) h' hU hs
  obtain ⟨top, htop⟩ := exists_nodeTorsorMap_of_part p g ho hφ (hp := hp) le₁ le₂
  have hct : CarriesPart p g ho top (topNode hU) := ⟨le₁, htop⟩
  have key (c : ChainNode B.operation) : ExtendsTop top c ∅ := by
    obtain ⟨m, hB, hA⟩ := h c
    have hn : aroundAll ((aroundAll m ∅).lift (ChainPoint.Hom.operation p)) ∅ =
        (aroundAll m ∅).lift (ChainPoint.Hom.operation p) :=
      ChainNode.ext (Set.image_univ_of_surjective hs).symm (Set.image_empty _).symm rfl
    obtain ⟨t, -, ht⟩ := extendsTop_of_part hφ hct (le_topNode hU m ∅) le₂ hn.le hn.ge
    exact extendsTop_of_cutsExtend hl ⟨t, ht⟩ hB hA
  choose t ht using key
  obtain ⟨χ, rfl, rfl, h₃⟩ := exists_chainHom_of_cuts h' o φ hp top t ht
  have e : ChainPoint.Hom.torsor χ (topNode h') = top :=
    MapOver.ext ((ChainPoint.comp_restrict_self _ _).symm.trans h₃)
  have hχ : χ ≫ p = g := by
    refine chainHom_ext_top hU ho hφ ?_
    obtain ⟨_, h₂⟩ := carriesPart_torsor χ p le₁ (y := topNode hU)
    rw [e, htop] at h₂
    have hle : (topNode hU).lift (ChainPoint.Hom.operation g) ≤
        (topNode h').lift (ChainPoint.Hom.operation χ) :=
      ho ▸ (ChainNode.lift_comp_le _ _ _).1.trans (ChainNode.lift_monotone _ le₂)
    have := isIso_restrict_of_le_of_le (lift_le_lift_part p g ho le₁) hle
    refine (cancel_mono (A.restrict (lift_le_lift_part p g ho le₁)).hom).1 ?_
    rw [Category.assoc, A.restrict_trans]
    exact h₂.symm
  exact ⟨χ, ⟨rfl, rfl, hχ⟩, fun χ' h =>
    chainHom_eq_of_comp_eq p h' hU hs h.1 h.2.1 (h.2.2.trans hχ.symm)⟩

end Chains

section Images

open SatakeTheory.LocalHecke (localFibre localTransport agreeing)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} {w y : (localFibre hL ρ).obj}

/-- **Maps of chains some of whose bundles agree** are those of their images over a part, if at each
cut the bundles agree with those at a cut of the part. -/
theorem bijective_chainImage_of_part {o : ρ ⟶ σ} (ho : Function.Surjective (labelMap o))
    (hk : (colour σ).isHecke = (colour ρ).isHecke) {R : Set (ChainNode ρ × ChainNode ρ)}
    (hR : ∀ c : ChainNode ρ, ∃ (m : ChainNode σ) (n : ChainNode ρ),
      (aroundAll m ∅).lift o = aroundAll n ∅ ∧ (c, n) ∈ R) (hw : w ∈ agreeing hL R)
    (hy : y ∈ agreeing hL R) : Function.Bijective ((chainImage hL o w).app y) := by
  have e := congrArg Prod.fst (LanglandsSpectral.map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y)
  have : IsIso (ChainPoint.Hom.map ((RootedChainPoint.toChain k H X).map (toImage hL o y))) :=
    isIso_map_transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
      o y
  have hwy := LocalHecke.surjective_and_le_lift_nodeAt w.2.symm y.2.symm rfl
  refine bijective_chainImage_of_existsUnique hL fun φ g h₁ h₂ =>
    existsUnique_chainHom_of_part (p := (RootedChainPoint.toChain k H X).map (toImage hL o y))
      (surjective_labelMap_of_eq ho y.2 ((localTransport hL o).obj y).2.symm e)
      ((congrArg (fun τ => (colour τ).isHecke) ((localTransport hL o).obj y).2).trans
        (hk.trans (congrArg (fun τ => (colour τ).isHecke) y.2.symm)))
      hwy.1 (fun c => ?_) φ h₁ h₂
  obtain ⟨m, n, hmn, hn⟩ := hR (nodeAt y.2 c)
  have hc : nodeAt y.2.symm (nodeAt y.2 c) = c := LoopFamilies.nodeAt_nodeAt _ _ rfl c
  have key (n : ChainNode ρ) : (aroundAll (nodeAt y.2.symm n) ∅).lift
      (eqToHom (w.2.trans y.2.symm)) = aroundAll (nodeAt w.2.symm n) ∅ :=
    LoopFamilies.nodeAt_nodeAt w.2.symm (w.2.trans y.2.symm) y.2.symm n ▸
      LoopFamilies.lift_nodeAt (w.2.trans y.2.symm) rfl (nodeAt w.2.symm n)
  have main {x : ChainNode y.1.chain.operation} (hx : x = aroundAll (nodeAt y.2.symm n) ∅) :
      CutsExtend y.1.chain c x ∧ CutsExtend w.1.chain
        ((aroundAll x ∅).lift (eqToHom (w.2.trans y.2.symm)))
          ((aroundAll c ∅).lift (eqToHom (w.2.trans y.2.symm))) := by
    subst hx
    have h₁ : CutsExtend y.1.chain c (nodeAt y.2.symm n) := hc ▸ hy _ hn
    have h₂ := (hw _ hn).symm
    have e₁ := key n
    have e₂ : (aroundAll c ∅).lift (eqToHom (w.2.trans y.2.symm)) =
        aroundAll (nodeAt w.2.symm (nodeAt y.2 c)) ∅ :=
      (congrArg (fun c => (aroundAll c ∅).lift (eqToHom (w.2.trans y.2.symm))) hc.symm).trans
        (key _)
    refine ⟨h₁.trans (.of_inputs_eq rfl), ?_⟩
    exact ((CutsExtend.of_inputs_eq (congrArg ChainNode.inputs e₁)).trans h₂).trans
      (.of_inputs_eq (congrArg ChainNode.inputs e₂).symm)
  exact ⟨nodeAt ((localTransport hL o).obj y).2.symm m,
    main (lift_transport y.2.symm ((localTransport hL o).obj y).2.symm e hmn)⟩

end Images

section Arrows

open SatakeTheory.LocalHecke (agreeing cutOut_agreeing inputCentre localFibre localTransport)
open DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup
  preadditiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- **Universal arrows from a negated crystal supported on the chains some of whose bundles agree**
are isomorphisms there, if at each cut the bundles agree with those at a cut of the part. -/
theorem isIso_map_agreeingι (hH : HopfAlgebra.IsReductive k H)
    {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    (hF : IsUniversallyLeftAdjointable (deRhamMap (localTransport hL o)))
    (ho : heckeInputs ρ ⊆ inputsBelow o) (hl : Function.Surjective (labelMap o))
    (hk : (colour σ).isHecke = (colour ρ).isHecke) {R : Set (ChainNode ρ × ChainNode ρ)}
    (hR : ∀ c : ChainNode ρ, ∃ (m : ChainNode σ) (n : ChainNode ρ),
      (aroundAll m ∅).lift o = aroundAll n ∅ ∧ (c, n) ∈ R) {M : HoCrystals (localFibre hL ρ)}
    (hM : negatedAtInputs hL ρ M) (hM' : ZeroOver (Kashiwara.avoiding _ (agreeing hL R)) M)
    {N : HoCrystals (localFibre hL σ)} (hN : negatedAtInputs hL σ N)
    {η : M ⟶ (hoPullback (localTransport hL o)).obj N}
    (hη : (hoPullback (localTransport hL o)).IsUniversalArrowTo η) :
    IsIso ((hoPullback (restrictPointsι (localFibre hL ρ) (agreeing hL R)
      fun φ => mem_agreeing_of_hom hL φ)).map η) := by
  choose _ f _ hf hf' using fun a : heckeInputs ρ => ho a.2
  let f' (a : heckeInputs ρ) : heckeInputs σ := ⟨f a, o.pre.hecke_of_meets (hf a) a.2.1, hf' a⟩
  refine isIso_map_restrictPointsι_of_slices hF (f := f')
    (fun a y => LocalHecke.localTransport_map_inputCentre hL a.2.1 o (f' a).2.1 (hf a) y)
    (cutOut_agreeing hL R) hM (mem_zeroCrystals_iff.2 hM') hN hη
    (fun φ => mem_agreeing_of_hom hL φ) fun w hw => ⟨chainMaps hL w, chainMaps hL _,
      chainImage hL o w, chainMapId hL w, fun y χ => mem_agreeing_of_chainMaps hL χ hw,
      fun y hy => bijective_chainImage_of_part hL hl hk hR hw hy,
      isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl, ?_⟩
  rw [chainImage_id]
  exact isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl

end Arrows

end SatakeTheory.MainEquivalence
