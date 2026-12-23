import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialSections
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport

/-!
# Two trivial modifications in turn

The chains all whose bundles are equal, by which two colours act in turn, are such chains for both
colours and for their join, and the bundles of their discs agree.

## Main results

* `SatakeTheory.MainEquivalence.IsJointDisc.mem_agreeing`: the bundles of the disc of a chain agree
  when those of the chain do.
* `SatakeTheory.MainEquivalence.nonempty_unchangedPair_joinOfPair`,
  `SatakeTheory.MainEquivalence.nonempty_unchangedPair_firstOfPair`,
  `SatakeTheory.MainEquivalence.nonempty_unchangedPair_laterOfPair`: the three chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry SSet SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open SatakeTheory.LocalHecke (agreeing)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Cuts

variable {sA : HeckeActionOperad.{u + 1}} {tA : FactorisationOperad.{u + 1}}
  {vA : MarkedFin.{u + 1} Unit}

/-- **All bundles of a chain read without colours agree.** -/
theorem cutsAgree_changedGlobalChain (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
    {hA : sA ⟶ ⟨tA, vA, A.operation.tgt.size⟩} (e : ModuleOperation.actingInputs A.operation = ∅)
    {c₀ c₁ u : GlobalNode (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{u + 1})}
    (h₀ : c₀ ≤ u) (h₁ : c₁ ≤ u) (hc₀ : c₀.punctured = ∅) (hc₁ : c₁.punctured = ∅) :
    UnitLocus.CutsAgree (changedGlobalChain A (NodeReading.idle e hA)) h₀ h₁ hc₁ := by
  have he : (NodeReading.idle e hA).node c₁ = (NodeReading.idle e hA).node c₀ :=
    GlobalNode.ext rfl (hc₁.trans hc₀.symm)
  have hb : GlobalNode.restrictDomain A.points he.le ≍
      UnitLocus.cutsHom (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) A.points c₀ hc₁ := by
    refine heq_of_eq (graphsComplement.hom_ext ?_)
    exact (GlobalNode.domainHom_ι A.points _ _ _ _).trans (GlobalNode.domainHom_ι
      (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) A.points c₁ c₀ _ _).symm
  let t : SchemeTorsor.MapOver
      (UnitLocus.cutsHom (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) A.points c₀ hc₁)
      (changedTorsor A (NodeReading.idle e hA) c₀) (changedTorsor A (NodeReading.idle e hA) c₁) :=
    { hom := show (A.torsor ((NodeReading.idle e hA).node c₀)).tot ⟶
          (A.torsor ((NodeReading.idle e hA).node c₁)).tot from (A.restrict he.le).hom
      isPullback := GlobalChain.isPullback_of_eq (eq_of_heq hb) (A.restrict he.le).isPullback
      act_hom := (A.restrict he.le).act_hom }
  have ht : (A.restrict ((NodeReading.idle e hA).node_mono h₀)).hom ≫ (A.restrict he.le).hom =
      (A.restrict ((NodeReading.idle e hA).node_mono h₁)).hom := A.restrict_trans _ _
  refine ⟨t, ?_⟩
  unfold changedGlobalChain changedRestrict changedTorsor
  exact ht

variable [IsAlgClosed k]

/-- The bundles of a disc agree when those of a chain on the curve that maps to it do. -/
theorem cutsExtend_of_crossChain {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (v : CrossChain A B)
    [Nonempty (FactorisationOperation.Label B.chain.operation)]
    (hA : ∀ {c₀ c₁ c : GlobalNode A.operation} (h₀ : c₀ ≤ c) (h₁ : c₁ ≤ c)
      (_ : c₀.punctured = ∅) (hc₁ : c₁.punctured = ∅), UnitLocus.CutsAgree A h₀ h₁ hc₁)
    (m m' : ChainNode B.chain.operation) : UnitLocus.CutsExtend B.chain m m' := by
  have hp (m : ChainNode B.chain.operation) (hm : m.punctured = ∅) :
      (v.operation.lift (B.node m)).punctured = ∅ := by
    refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun i hi => ?_)
    exact Set.notMem_empty _ (hm ▸ B.mem_node_punctured.1 hi)
  have hle {m m' : ChainNode B.chain.operation} (h : m ≤ m') (hm : m'.support.Nonempty) :=
    v.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hm)
  obtain ⟨d, hd⟩ := UnitLocus.exists_discHom B.chain.points (n₀ := aroundAll m ∅)
    (n₁ := aroundAll m' ∅) rfl rfl
  exact ⟨d, hd, UnitLocus.nodesAgree_of_cutsAgree v Set.univ_nonempty _ _
    (hle (le_topNode m.isHecke _ ∅) Set.univ_nonempty)
    (hle (le_topNode m.isHecke _ ∅) Set.univ_nonempty) (hp _ rfl) d hd
    (hA _ _ (hp _ rfl) _)⟩

end Cuts

section Discs

variable [IsAlgClosed k] [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Y : FactorisationOperad.{u + 1}} {t s : ℕ} {f : Y ⟶ (heckeObject.{u + 1} t).points}
  {e : Fin (t + 1) → Fin s}

/-- **The disc of a chain all whose bundles agree** by which the colours of a join act in turn. -/
theorem IsJointDisc.mem_agreeing {ψ : (rootedCurveFibre L (jointAction f e)).toBasedCategory ⥤ᵇ
      (joinDisc hL f).toBasedCategory} (hψ : IsJointDisc hG hL f e ψ)
    (a : (rootedCurveFibre L (jointAction f e)).obj)
    (ha : ∀ {c₀ c₁ c : GlobalNode a.1.chain.operation} (h₀ : c₀ ≤ c) (h₁ : c₁ ≤ c)
      (_ : c₀.punctured = ∅) (hc₁ : c₁.punctured = ∅), UnitLocus.CutsAgree a.1.chain h₀ h₁ hc₁) :
    ψ.obj a ∈ agreeing hL Set.univ := by
  obtain ⟨m, -, -⟩ := hψ
  let B : RootedColourChain.{u, u + 1} k H X := ⟨joinColour f s, (ψ.obj a).1, (ψ.obj a).2⟩
  let v : RootedCrossChain χ a.1 B := m a
  have h : (ψ.obj a).1.chain.operation = ⟨Y, (heckeObject t).points, f, (0 : Fin 1)⟩ := (ψ.obj a).2
  have : Nonempty (FactorisationOperation.Label (ψ.obj a).1.chain.operation) := by
    rw [h]
    exact inferInstanceAs (Nonempty (Fin (t + 1)))
  exact fun p _ => cutsExtend_of_crossChain (B := B.colourChain) v.chain ha _ _

end Discs

variable (L : StackLine (bunStack X (hopfGroup k H)))

section Parts

variable {Y₀ Y Y' Z Z' : HeckeActionOperad.{u + 1}} {P₀ : FactorisationOperad.{u + 1}}
  {v₀ : MarkedFin.{u + 1} Unit} {f₀ : Y₀ ⟶ ⟨P₀, v₀, Z.size⟩} (h₀ : IsIdle (mapOperation f₀))
  {P : FactorisationOperad.{u + 1}} {v : MarkedFin.{u + 1} Unit} (f : Y ⟶ Z)
  {f' : Y' ⟶ ⟨P, v, Z.size⟩} (o : mapOperation f ⟶ mapOperation f')

/-- **A part of a chain all whose bundles are equal** is one. -/
theorem nonempty_unchangedChains_comp
    (h : ∀ j, ModuleOperation.labelMap o j = ModuleOperation.labelMap (𝟙 (mapOperation f₀)) j) :
    Nonempty ((unchangedChains L h₀ f).comp (rootedCurveTransport L o) ⟶
      unchangedChains L (Z := ⟨P, v, Z.size⟩) h₀ f') := by
  obtain ⟨α⟩ := ((NatOver.transport _ o).factor (natOver_unchangedChains (L := L)
    (Z' := ⟨P, v, Z.size⟩) h₀ h₀ (𝟙 _) o h) (Category.comp_id o)).nonempty_hom
  obtain ⟨β⟩ := (NatOver.transport (hfac := rootedCurveBase_existsUnique_factor L)
    (BasedFunctor.id (rootedCurveFibre L (mapOperation f₀)).toBasedCategory)
      (𝟙 (mapOperation f₀))).symm.nonempty_hom
  exact ⟨α ≫ BasedCategory.whiskerRight β (unchangedChains L (Z := ⟨P, v, Z.size⟩) h₀ f')⟩

end Parts

section Pairs

variable {n r t s : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1))
  (hq : Function.Surjective q) (e : Fin (t + 1) → Fin s)

/-- The chains all whose bundles are equal by which two colours act in turn. -/
abbrev unchangedPair : (rootedCurveFibre L (identityOperation (moduleObject s))).toBasedCategory ⥤ᵇ
    (pairFibre L q hq e).toBasedCategory :=
  unchangedBundles (joinBeside (pairJoin.{u} q hq) s ≫ colourAction t e)

/-- The join acts in the same way. -/
theorem nonempty_unchangedPair_joinOfPair :
    Nonempty ((unchangedPair L q hq e).comp (joinOfPair L q hq e) ⟶
      unchangedBundles (colourAction t e)) :=
  nonempty_unchangedChains_comp L _ _ (toJoinAction (pairJoin q hq) e) fun _ => rfl

/-- The second colour acts in the same way. -/
theorem nonempty_unchangedPair_laterOfPair :
    Nonempty ((unchangedPair L q hq e).comp (laterOfPair L q hq e) ⟶
      unchangedBundles (colourAction r (e ∘ q ∘ rightLabel n r))) :=
  nonempty_unchangedChains_comp L _ _ (secondOfPair q hq e) fun _ => rfl

variable [IsAlgClosed k]

/-- The first colour acts in the same way. -/
theorem nonempty_unchangedPair_firstOfPair :
    Nonempty ((unchangedPair L q hq e).comp (firstOfPair L q hq e) ⟶
      unchangedBundles (colourAction n (e ∘ q ∘ leftLabel n r))) := by
  obtain ⟨α⟩ := nonempty_unchangedChains_comp L (isIdle_identityOperation (moduleObject s))
    (joinBeside (pairJoin.{u} q hq) s ≫ colourAction t e) (keptOfPair q hq e) fun _ => rfl
  obtain ⟨β⟩ := nonempty_unchangedChains_comp L (isIdle_identityOperation (moduleObject s))
    (joinBeside (keepFirst n r) s ≫ colourAction n (e ∘ q ∘ leftLabel n r)) (forgetKept r _)
      fun _ => rfl
  obtain ⟨γ⟩ := (isPointEquivalence_forgetKept L (e ∘ q ∘ leftLabel n r)).nonempty_hom_of_comp
    (A := (unchangedPair L q hq e).comp (firstAlone L q hq e)) (B := unchangedBundles _)
    (BasedCategory.whiskerLeft (unchangedPair L q hq e) (firstAloneHom L q hq e) ≫ α ≫
      invTransformation β)
  obtain ⟨δ⟩ := nonempty_unchangedChains_comp L (f₀ := 𝟙 (moduleObject s))
    (isIdle_identityOperation (moduleObject s))
    (joinBeside (keepFirst n r) s ≫ colourAction n (e ∘ q ∘ leftLabel n r))
      (toJoinAction (keepFirst n r) (e ∘ q ∘ leftLabel n r)) fun _ => rfl
  exact ⟨BasedCategory.whiskerRight γ (rootedCurveTransport L (toJoinAction _ _)) ≫ δ⟩

variable {L q hq e} [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- **The bundles of their discs agree.** -/
theorem IsJointDisc.unchangedPair_mem_agreeing
    {ψ : (pairFibre L q hq e).toBasedCategory ⥤ᵇ (joinDisc hL (pairJoin q hq)).toBasedCategory}
    (hψ : IsJointDisc hG hL (pairJoin q hq) e ψ)
    (a : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj) :
    ψ.obj ((unchangedPair L q hq e).obj a) ∈ agreeing hL Set.univ :=
  hψ.mem_agreeing _ fun h₀ h₁ hc₀ hc₁ => cutsAgree_changedGlobalChain _ _ h₀ h₁ hc₀ hc₁

end Pairs

end SatakeTheory.MainEquivalence

end
