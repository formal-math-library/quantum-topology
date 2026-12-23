import Canon.Lemmas.LanglandsTheory.Hecke.Segal.ChainOfCuts
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.MainEquivalence.Isogeny.HeckeChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PartNodes
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.StartLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ConstantValues

/-!
# Lifts of one modification on the curve

Let a chain with at most one modification on a curve for the second group of an isogeny have a last
bundle that comes from the first group.  If its restriction to discs comes from the first group,
too, then it has a point over which the whole chain does so.

## Main results

* `MainEquivalence.exists_chain_of_lastPart`: the lift of a chain over an algebraically closed
  field.
* `MainEquivalence.not_mem_pointsOff_toCurveLifts`: chains without modification.
* `MainEquivalence.not_mem_pointsOff_toCurveLifts_of_cross`: chains with one modification.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.Tori SatakeTheory.HeckeKernel ModuleOperation InfinityCat
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.CoarseFunctor (exists_algHom_ker_eq)

namespace MainEquivalence

/-- **A map to a chain on discs factors over a morphism of chains on the curve** if its operation
and its map of algebras do. -/
theorem exists_crossChain_factor {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' : GlobalChain.{u, w} X G}
    {B : ColourChain.{u, w} X G} (g : A ⟶ A') (y : CrossChain A B)
    (o : CrossMap A'.operation B.operation)
    (ho : o.precomp (GlobalChain.Hom.operation g) = y.operation) (ψ : A'.algebra ⟶ B.chain.algebra)
    (hψ : GlobalChain.Hom.map g ≫ ψ = y.map) :
    ∃ v : CrossChain A' B, v.operation = o ∧ v.map = ψ := by
  let x := CrossChain.toRestrict A' o (𝟙 A'.algebra)
  obtain ⟨m, ⟨h₁, h₂, -⟩, -⟩ := CrossChain.existsUnique_factor
    (B := CrossChain.restrictChain A' o (𝟙 A'.algebra)) (𝟙 B.operation) (x.precomp g) y ψ
    ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) _).trans ho)
    ((congrArg (· ≫ ψ) (Category.comp_id (GlobalChain.Hom.map g))).trans hψ)
  exact ⟨x.postcomp m, (congrArg o.postcomp h₁).trans
    (Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) _),
    (Category.id_comp _).trans h₂⟩

/-- All colours that act go to a part along identifications of operations if they do before. -/
theorem inputsBelow_precomp_eqToHom {ρ σ : ModuleOperation.{u + 1}} {τ : ColourOperation.{u + 1}}
    (e : σ = ρ) {f : CrossMap ρ τ} (h : f.inputsBelow = actingInputs ρ) :
    (f.precomp (eqToHom e)).inputsBelow = actingInputs σ := by
  subst e
  exact (congrArg CrossMap.inputsBelow (Category.id_comp
    (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) f)).trans h

/-- Identifications of operations before a map to a part cancel. -/
theorem precomp_eqToHom {ρ σ : ModuleOperation.{u + 1}} {τ : ColourOperation.{u + 1}}
    {f : CrossMap ρ τ} {g : ρ ⟶ σ} (e : ρ = σ) (hg : g = eqToHom e) :
    (f.precomp (eqToHom e.symm)).precomp g = f := by
  subst e hg
  exact (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _).trans
    (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) f)

section Chains

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A chain without modification lifts** with its bundle. -/
theorem exists_chain_of_no_acting {ρ : ModuleOperation.{u + 1}} (hρ : actingInputs ρ = ∅)
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} (hA : A.operation = ρ)
    (Q : (curveFibre X (hopfGroup k H₁) (lastPart ρ)).obj)
    (t : GlobalChain.Hom A (inducedGlobal φ Q.1).chain) (ht : IsIso t.map)
    (ht' : t.operation = eqToHom hA ≫ toLastPart ρ ≫ eqToHom (operation_eq Q).symm) :
    ∃ (P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)) (hP : P.operation = ρ) (f : P ⟶ Q.1)
      (χ : A ⟶ (globalChainFunctor φ X).obj P),
      GlobalChain.Hom.operation χ = eqToHom (hA.trans hP.symm) ∧ IsIso (GlobalChain.Hom.map χ) ∧
        χ ≫ (globalChainFunctor φ X).map f = t := by
  have hρ' : (actingInputs ρ).Subsingleton := hρ ▸ Set.subsingleton_empty
  have hl := lift_lastPart hA (operation_eq Q) ht' (reachedNode ρ)
  have hM := globalNode_cast hA ((reachedNode ρ).lift (toLastPart ρ)) (inputs_lift_toLastPart ρ _)
  have := isIso_liftDomain t.operation t.map t.points_eq (nodeAt Q (reachedNode ρ))
  obtain ⟨S, s, w, hw⟩ := exists_along_of_isIso
    ((inducedGlobal φ Q.1).along (nodeAt Q (reachedNode ρ))) (t.torsor (nodeAt Q (reachedNode ρ)))
  have hA' : actingInputs A.operation = ∅ := hA ▸ hρ
  have h₁ : ((reachedNode ρ).lift (toLastPart ρ)).punctured = ∅ := by
    rw [punctured_lift_toLastPart]
    exact Set.eq_empty_of_forall_notMem fun j ⟨a, ha, _⟩ => (hρ ▸ ha : a ∈ (∅ : Set _))
  refine exists_chain_of_startLift (isNodeExtension_toLastPart ρ hρ')
    (isLeastOverStart_reachedNode ρ) hA Q t ht ht' ?_ ?_ le_rfl s w (hw.trans ?_)
  · exact (congrArg GlobalNode.inputs hl).trans (hM.1.trans hA')
  · exact (congrArg GlobalNode.punctured hl).trans (hM.2.1 h₁)
  · rw [A.restrict_refl, Category.comp_id]

/-- **A chain on the curve without modification lifts** with its bundle. -/
theorem not_mem_pointsOff_toCurveLifts {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ : ModuleOperation.{u + 1}}
    (hρ : actingInputs ρ = ∅) (b : (curveLifts i (toLastPart ρ)).obj)
    (hb : Nontrivial ((curveLifts i (toLastPart ρ)).p.obj b)) :
    b ∉ pointsOff (toCurveLifts i (toLastPart ρ)) := by
  obtain ⟨P, hP, f, χ, ho, hm, hχ⟩ := exists_chain_of_no_acting hρ (A := b.fst.1.chain) b.fst.2
    ((forgetCurveRoots L₁ (lastPart ρ)).obj b.snd) (RootedGlobalChain.Hom.chain (curveOuterMap b))
    (isIso_map_curveOuterMap i b) (operation_curveOuterMap i b)
  have hb' : Nontrivial b.fst.1.chain.algebra := hb
  exact not_mem_pointsOff_of_curveChain i (CommAlgCat.algEquivOfIso
    (asIso (GlobalChain.Hom.map χ))).symm.toEquiv.nontrivial hP f χ ho hm hχ

end Chains

section Restrictions

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Restriction of a chain and of its image, read at nodes of a chain over the whole. -/
theorem restrict_along_comp {A : GlobalChain.{u, w} X (hopfGroup k H₂)}
    {Q : GlobalChain.{u, w} X (hopfGroup k H₁)} {T : InducedGlobalBundles φ Q}
    (t : GlobalChain.Hom A T.chain) {M N : GlobalNode Q.operation} (h : M ≤ N)
    {a b : GlobalNode A.operation} (hab : a ≤ b) (ha : a ≤ M.lift t.operation)
    (hb : b ≤ N.lift t.operation) :
    GlobalNode.restrictDomain Q.points h ≫ GlobalChain.liftDomain t.operation t.map t.points_eq M ≫
        GlobalNode.restrictDomain A.points ha =
      (GlobalChain.liftDomain t.operation t.map t.points_eq N ≫
        GlobalNode.restrictDomain A.points hb) ≫ GlobalNode.restrictDomain A.points hab ∧
    (Q.restrict h).hom ≫ (T.along M).hom ≫ ((t.torsor M).comp (A.restrict ha)).hom =
      (T.along N).hom ≫ ((t.torsor N).comp (A.restrict hb)).hom ≫ (A.restrict hab).hom := by
  have h₁ := restrictDomain_liftDomain t.operation t.map t.points_eq h
  have h₂ := t.naturality h
  constructor
  · rw [Category.assoc, Segal.restrictDomain_comp, reassoc_of% h₁, Segal.restrictDomain_comp]
  · simp only [MapOver.comp, Category.assoc]
    rw [reassoc_of% T.restrict_along h, reassoc_of% h₂, A.restrict_trans, A.restrict_trans]

/-- Successive restrictions after a map of bundles. -/
theorem comp_comp_restrict {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A : GlobalChain.{u, w} X G} {Y W : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {a b c : GlobalNode A.operation} {g : Y ⟶ c.domain A.points} (x : W ⟶ P.tot)
    (m : MapOver g P (A.torsor c)) (hb : b ≤ c) (ha : a ≤ b) :
    x ≫ (m.comp (A.restrict hb)).hom ≫ (A.restrict ha).hom =
      x ≫ m.hom ≫ (A.restrict (ha.trans hb)).hom := by
  simp only [MapOver.comp, Category.assoc, A.restrict_trans]

end Restrictions

section Discs

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁]
  [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} {τ : ColourOperation.{u + 1}}
  {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}
  {hF : F.operation = ColourOperation.toFactorisation.obj τ} {T : InducedBundles φ F}
  {v : CrossChain A ⟨τ, T.chain, hF⟩}

/-- **A chain lifts along an isogeny** if its part after the first modification and this
modification on discs do, over an algebraically closed field. -/
theorem exists_chain_of_discLift (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (e : F.algebra ≅ CommAlgCat.of k K) (hv : IsIso v.map)
    {m n p : ChainNode F.operation} (hn : n.punctured = ∅) (hms : m.support = Set.univ)
    (hm : m.punctured = ∅) (hps : p.support = Set.univ) (hp : p.punctured = Set.univ) (hnp : n ≤ p)
    (hmp : m ≤ p) (hm' : (nodeUnder v m).inputs = ∅) {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsNodeExtension o) {N : GlobalNode σ} (hN : IsLeastOverStart o N) (hA : A.operation = ρ)
    (Q : (curveFibre X (hopfGroup k H₁) σ).obj)
    (t : GlobalChain.Hom A (inducedGlobal φ Q.1).chain) (ht : IsIso t.map)
    (ht' : t.operation = eqToHom hA ≫ o ≫ eqToHom (operation_eq Q).symm)
    {M : GlobalNode Q.1.operation} (hM : M ≤ nodeAt Q N)
    (hn' : nodeUnder v n = M.lift t.operation)
    (hp' : nodeUnder v p = (nodeAt Q N).lift t.operation) :
    ∃ (P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)) (hP : P.operation = ρ) (f : P ⟶ Q.1)
      (χ : A ⟶ (globalChainFunctor φ X).obj P),
      GlobalChain.Hom.operation χ = eqToHom (hA.trans hP.symm) ∧ IsIso (GlobalChain.Hom.map χ) ∧
        χ ≫ (globalChainFunctor φ X).map f = t := by
  have ha : IsIso (GlobalNode.restrictDomain A.points hn'.le) :=
    isIso_restrictDomain hn'.le (hn' ▸ subset_rfl)
  have hb : IsIso (GlobalNode.restrictDomain A.points hp'.le) :=
    isIso_restrictDomain hp'.le (hp' ▸ subset_rfl)
  have ha' := isIso_liftDomain t.operation t.map t.points_eq M
  have hb' := isIso_liftDomain t.operation t.map t.points_eq (nodeAt Q N)
  have hp₀ : p.support.Nonempty := hps ▸ Set.univ_nonempty
  have hn'' : nodeUnder v n ≤ nodeUnder v p :=
    v.operation.lift_mono (ColourChain.node_mono _ hnp) (ColourChain.node_support_nonempty _ hp₀)
  have hm'' : nodeUnder v m ≤ nodeUnder v p :=
    v.operation.lift_mono (ColourChain.node_mono _ hmp) (ColourChain.node_support_nonempty _ hp₀)
  have hQ := restrict_along_comp t hM hn'' hn'.le hp'.le
  obtain ⟨S, s, w, hw⟩ := exists_startLift h h₁ h₂ e hn hms hm hps hp hnp hmp hn'' hm''
    ((inducedGlobal φ Q.1).along M) ((t.torsor M).comp (A.restrict hn'.le))
    ((inducedGlobal φ Q.1).along (nodeAt Q N)) ((t.torsor (nodeAt Q N)).comp (A.restrict hp'.le))
    (Q.1.restrict hM) hQ.1 hQ.2
  exact exists_chain_of_startLift ho hN hA Q t ht ht' hm' (v.lift_punctured_eq_empty hm)
    (hm''.trans hp'.le) s w (hw.trans (comp_comp_restrict _ _ hp'.le hm''))

/-- **One modification over an algebraically closed field lifts** if the bundle after it and its
restriction to discs do. -/
theorem exists_chain_of_lastPart (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (e : F.algebra ≅ CommAlgCat.of k K) (hv : IsIso v.map)
    (hB : (FactorisationOperation.colour F.operation).isHecke = true)
    (hb : v.operation.inputsBelow = actingInputs A.operation) {ρ : ModuleOperation.{u + 1}}
    (hρ : (actingInputs ρ).Subsingleton) (hA : A.operation = ρ)
    (Q : (curveFibre X (hopfGroup k H₁) (lastPart ρ)).obj)
    (t : GlobalChain.Hom A (inducedGlobal φ Q.1).chain) (ht : IsIso t.map)
    (ht' : t.operation = eqToHom hA ≫ toLastPart ρ ≫ eqToHom (operation_eq Q).symm) :
    ∃ (P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)) (hP : P.operation = ρ) (f : P ⟶ Q.1)
      (χ : A ⟶ (globalChainFunctor φ X).obj P),
      GlobalChain.Hom.operation χ = eqToHom (hA.trans hP.symm) ∧ IsIso (GlobalChain.Hom.map χ) ∧
        χ ≫ (globalChainFunctor φ X).map f = t := by
  let n := ChainPoint.endNode hB
  obtain ⟨hm, hn, hp⟩ := nodeUnder_lastPart v hB hb hA (operation_eq Q) ht'
  exact exists_chain_of_discLift h h₁ h₂ e hv (m := ChainPoint.startNode hB) (n := n)
    (p := aroundAll n Set.univ) rfl rfl rfl rfl rfl (aroundAll_mono n (Set.empty_subset _))
    ⟨subset_rfl, fun _ h => h.elim, fun _ _ _ _ _ => trivial⟩ hm (isNodeExtension_toLastPart ρ hρ)
    (isLeastOverStart_reachedNode ρ) hA Q t ht ht' (M := nodeAt Q (GlobalCut.start (lastPart ρ)).1)
    (GlobalNode.lift_monotone _ (start_le_of_inputs_eq_empty rfl)) hn hp

end Discs

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ : ModuleOperation.{u + 1}}

/-- **A modification over an algebraically closed field lifts** if the bundle after it and its
restriction to discs do. -/
theorem not_mem_pointsOff_of_crossChain (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (hρ : (actingInputs ρ).Subsingleton) {b : (curveLifts i (toLastPart ρ)).obj}
    {τ : ColourOperation.{u + 1}} {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}
    (e : F.algebra ≅ CommAlgCat.of k K) {hF : F.operation = ColourOperation.toFactorisation.obj τ}
    {T : InducedBundles φ F} (v : CrossChain b.fst.1.chain ⟨τ, T.chain, hF⟩) (hv : IsIso v.map)
    (hB : (FactorisationOperation.colour F.operation).isHecke = true)
    (hb : v.operation.inputsBelow = actingInputs b.fst.1.chain.operation) :
    b ∉ pointsOff (toCurveLifts i (toLastPart ρ)) := by
  obtain ⟨P, hP, f, χ, ho, hm, hχ⟩ := exists_chain_of_lastPart h h₁ h₂ e hv hB hb hρ b.fst.2
    ((forgetCurveRoots L₁ (lastPart ρ)).obj b.snd) (RootedGlobalChain.Hom.chain (curveOuterMap b))
    (isIso_map_curveOuterMap i b) (operation_curveOuterMap i b)
  exact not_mem_pointsOff_of_curveChain i (CommAlgCat.algEquivOfIso
    ((asIso (GlobalChain.Hom.map χ)).symm ≪≫ asIso v.map ≪≫ e)).toEquiv.nontrivial hP f χ ho hm hχ

/-- **One modification on the curve lifts at some point** if the bundle after it and its restriction
to discs do. -/
theorem not_mem_pointsOff_toCurveLifts_of_cross (h : IsIsogeny P₁ P₂ φ f) (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) (hφ : DetTransfer.{u, u + 1} φ)
    {χ : RatioFamily.{u, u + 1} L₂} (hρ : (actingInputs ρ).Subsingleton)
    (b : (curveLifts i (toLastPart ρ)).obj) {F : RootedColourChain.{u, u + 1} k H₁ X}
    (hF : IsField F.point.chain.algebra)
    (m : RootedCrossChain χ b.fst.1 ((rootedColourFunctor X hφ).obj F))
    (hm : m.chain.operation.inputsBelow = actingInputs b.fst.1.chain.operation) :
    b ∉ pointsOff (toCurveLifts i (toLastPart ρ)) := by
  intro hb
  let D := curveLifts i (toLastPart ρ)
  let A := b.fst.1.chain
  let y : CrossChain A ⟨F.operation, (induced φ F.point.chain).chain, F.operation_eq⟩ := m.chain
  have := hF.nontrivial
  by_cases h₀ : actingInputs ρ = ∅
  · exact not_mem_pointsOff_toCurveLifts i h₀ b y.map.hom.toRingHom.domain_nontrivial hb
  have hA : A.operation = ρ := b.fst.2
  obtain ⟨a, ha⟩ : (actingInputs A.operation).Nonempty :=
    Set.nonempty_iff_ne_empty.2 (hA ▸ h₀)
  obtain ⟨hk, a', ha', hr⟩ := hm.ge ha
  have hB : (FactorisationOperation.colour F.point.chain.operation).isHecke = true :=
    F.operation_eq ▸ F.operation.hom.points.hecke_of_meets hr (y.operation.pre.points.hecke_of_meets
      ha' hk)
  obtain ⟨I, hI⟩ := Ideal.exists_maximal F.point.chain.algebra
  obtain ⟨K, _, _, _, q, -⟩ := exists_algHom_ker_eq (k := k) I
  let ψ : F.point.chain.algebra ⟶ CommAlgCat.of k K := CommAlgCat.ofHom q
  let g₀ : D.p.obj b ⟶ CommAlgCat.of k K := y.map ≫ ψ
  obtain ⟨b', n, hn⟩ := D.exists_lift b g₀
  have hb' : b' ∈ pointsOff (toCurveLifts i (toLastPart ρ)) := fun a ha =>
    ⟨fun l => (hb a ha).false (n ≫ l)⟩
  have e : b'.fst.1.chain.algebra = CommAlgCat.of k K := IsHomLift.codomain_eq D.p g₀ n
  let F' := LanglandsSpectral.ChainPoint.push F.point.chain (𝟙 _) ψ
  let r : (⟨F.operation, (induced φ F.point.chain).chain, F.operation_eq⟩ :
      ColourChain.{u, u + 1} X (hopfGroup k H₂)) ⟶
        ⟨F.operation, (induced φ F').chain, F.operation_eq⟩ :=
    ⟨𝟙 _, (chainFunctor φ X).map (LanglandsSpectral.ChainPoint.toPush F.point.chain (𝟙 _) ψ),
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((eqToHom_trans _ _).trans
        (CategoryTheory.Functor.map_id _ _).symm)⟩
  let o : CrossMap b'.fst.1.chain.operation F.operation :=
    y.operation.precomp (eqToHom (b'.fst.2.trans b.fst.2.symm))
  obtain ⟨v, ho, hv⟩ := exists_crossChain_factor (RootedGlobalChain.Hom.chain n.fst.1)
    (y.postcomp r) o ((precomp_eqToHom (b.fst.2.trans b'.fst.2.symm)
      (fiber_map_fst (rootedCurveBase L₂) n.fst)).trans (Category.comp_id
        (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _).symm) (eqToHom e)
    ((IsHomLift.fac D.p g₀ n).trans (Category.id_comp _)).symm
  have hi : IsIso (eqToHom e) := inferInstance
  exact not_mem_pointsOff_of_crossChain i h hH₁ hH₂ hρ (F := F') (Iso.refl _) v
    ((congrArg IsIso hv).mpr hi) hB ((congrArg CrossMap.inputsBelow ho).trans
      (inputsBelow_precomp_eqToHom _ hm)) hb'

end MainEquivalence
