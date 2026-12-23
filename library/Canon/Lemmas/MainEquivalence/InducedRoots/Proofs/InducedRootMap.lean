import Canon.Lemmas.MainEquivalence.InducedRoots.ChartedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedRoot

/-!
# Roots of induced chains along morphisms of chains

Bases of the first isotropic part of the sections of a bundle, modulo multiples, go to such bases,
and elements of the roots of a chain and of the induced chain that correspond to each other by two
bases go to elements that correspond to each other by the images of the bases.

## Main results

* `MainEquivalence.LieSplitting.isBasisModulo_posPush`: bases.
* `MainEquivalence.LieSplitting.IsInducedRoot.map`: the roots of induced chains are natural.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory QuadraticMap
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.OneLabel (wholeDisc)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace MainEquivalence.LieSplitting

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂} (S : LieSplitting φ F₁ F)
  {X : Over (Spec (CommRingCat.of k))} [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {A B : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) (U : InducedBundles φ B) {i j : 𝒜.Chart}
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}

/-- A section of the first isotropic part that is one of a bundle around the points. -/
theorem mem_posRange {n : ChainNode A.operation} {x : OuterSections T.chain hA}
    (hx : x ∈ LinearMap.range (nodePart T (topNode hA) S.inl))
    (hx' : x ∈ outerRange (A := T.chain) hA n) : x ∈ S.posRange T hA n := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, hz⟩ := hx'
  refine ⟨y, ⟨S.toPos T (n.around Set.univ) z, ?_⟩, rfl⟩
  rw [← S.toPos_nodeRestrict T (le_topNode hA n ∅) z, hz, S.toPos_nodePart]

/-- Sections of the second isotropic part orthogonal to multiples of the first part of a bundle are
orthogonal to multiples of the bundle. -/
theorem polar_eq_zero_of_deepRange {m : ChainNode A.operation} {e : ℕ}
    {x : OuterSections T.chain hA} (hx : x ∈ LinearMap.range (nodePart T (topNode hA) S.inr))
    (h : ∀ y ∈ (deepRange S.pos hA m e).map (nodePart T (topNode hA) S.inl),
      polar (inducedForm F 𝒜 T hA i) y x = 0) :
    ∀ y ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (A.discOn Set.univ)) (T.chain.SectionsOn Set.univ m)),
        polar (inducedForm F 𝒜 T hA i) (nodeRestrict (A := T.chain) (n := m.around Set.univ)
          (le_topNode hA m ∅) y) x = 0 := by
  intro y hy
  have H := S.isHyperbolicSum 𝒜 T hA i
  have e := S.toPos_nodeRestrict T (le_topNode hA m ∅) y
  obtain ⟨a, c, hc⟩ := S.exists_add_eq T (topNode hA) (nodeRestrict (A := T.chain)
    (n := m.around Set.univ) (le_topNode hA m ∅) y)
  rw [← hc, polar_add_left, polar_add_left, H.polar_eq_zero _ _ (Submodule.mem_sup_right hx),
    polar_eq_zero_of_isotropic H.isotropic' ⟨c, rfl⟩ hx, zero_add, add_zero, e]
  exact h _ ⟨_, ⟨_, apply_mem_smul_top (S.toPos T (m.around Set.univ)) hy, rfl⟩, rfl⟩

variable [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]

/-- The products of adjoint sections along morphisms of chains. -/
theorem polar_inducedPush (hT : IsSpinorChart 𝒜 F T.chain i) (hU : IsSpinorChart 𝒜 F U.chain j)
    (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation)
    (x y : OuterSections T.chain hA) : polar (inducedForm F 𝒜 U hB j) (inducedPush T U f h i j x)
      (inducedPush T U f h i j y) = f.map.hom.toRingHom (polar (inducedForm F 𝒜 T hA i) x y) := by
  have hf (x) : inducedForm F 𝒜 U hB j (inducedPush T U f h i j x) =
      f.map.hom.toRingHom (inducedForm F 𝒜 T hA i x) :=
    outerForm_chartPush (A := T.chain) (B := U.chain) (InducedBundles.map T U f) h F.basis
      F.invariant hT.card_points hU.card_points hT.mem hU.mem x
  rw [polar, ← map_add, hf, hf, hf, polar, map_sub, map_sub]

include hH₂ in
/-- **Frames along morphisms of chains.** -/
theorem isFrameModulo_inducedPush (hT : IsSpinorChart 𝒜 F T.chain i)
    (hU : IsSpinorChart 𝒜 F U.chain j) (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) {n m : ChainNode A.operation}
    {n' m' : ChainNode B.operation}
    (hn : n.around Set.univ ≤ (n'.around Set.univ).lift f.operation)
    (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) {e p : ℕ}
    {v w : Fin p → OuterSections T.chain hA}
    (hd : IsFrameModulo (inducedForm F 𝒜 T hA i) (LinearMap.range (nodePart T (topNode hA) S.inr))
      ((deepRange S.pos hA m e).map (nodePart T (topNode hA) S.inl)) (S.posRange T hA n) v w) :
    IsFrameModulo (inducedForm F 𝒜 U hB j) (LinearMap.range (nodePart U (topNode hB) S.inr))
      ((deepRange S.pos hB m' e).map (nodePart U (topNode hB) S.inl)) (S.posRange U hB n')
      (inducedPush T U f h i j ∘ v)
      (inducedPush T U f h i j ∘ w) := by
  have hone := hT.card_points
  have hone' := hU.card_points
  refine IsFrameModulo.map (M := outerRange hA n) (g := S.leviPart T (topNode hA))
    (L' := outerRange (A := U.chain) hB n') (S.isHyperbolicSum 𝒜 U hB j) hd
    (inducedPush T U f h i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact outerForm_chartPush (A := T.chain) (B := U.chain) (InducedBundles.map T U f) h F.basis
      F.invariant hone hone' hT.mem hU.mem
  · exact fun z => ⟨_, S.inducedPush_leviPart T U f h i j z⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, bundleChartPush_mem f h i j hn hy, (inducedPush_nodePart T U S.inl f h i j y).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, (inducedPush_nodePart T U S.inr f h i j y).symm⟩
  · exact (S.outerRange_chain 𝒜 T hA i n (hT.isLagrangian hH₂ n)) ▸
      isLatticeImage_chartPush (A := T.chain) (B := U.chain) hH₂ (InducedBundles.map T U f) h hT.mem
        hU.mem hone hone' hn (hT.exists_frame n)
  · exact hU.isLagrangian hH₂ n'
  · exact LinearMap.map_le_range
  · exact S.posRange_le U hB n'
  · exact fun x hx hx' => S.mem_posRange U hx hx'
  · exact LinearMap.map_le_range
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, bundleChartPush_mem_deepRange f h i j hm hT.mem hone hone' hy,
      (inducedPush_nodePart T U S.inl f h i j y).symm⟩
  · rintro x hx hxK _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have := polar_chartPush_eq_zero (A := T.chain) (B := U.chain) (hT.isLagrangian hH₂ m)
      (hU.isLagrangian hH₂ m') (S.polar_eq_zero_of_deepRange T hx hxK) hT.mem hone hone'
      (InducedBundles.map T U f) h hm _
      (apply_mem_smul_top (inducedMap (U.along (m'.around Set.univ)) S.inl) hy)
    exact (congrArg (fun y => polar (inducedForm F 𝒜 U hB j) y _)
      (nodeRestrict_nodePart U S.inl (le_topNode hB m' ∅) y)).symm.trans this
  · exact S.exists_finset_mem_deepRange hH₂ U hU hone' n' m' e

include hH₂ in
/-- **Bases and dual vectors along morphisms of chains.** -/
theorem isDualModulo_inducedPush (hT : IsSpinorChart 𝒜 F T.chain i)
    (hU : IsSpinorChart 𝒜 F U.chain j) (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) {n m : ChainNode A.operation}
    {n' m' : ChainNode B.operation}
    (hn : n.around Set.univ ≤ (n'.around Set.univ).lift f.operation)
    (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) {e p : ℕ}
    {v w : Fin p → OuterSections T.chain hA}
    (hd : IsDualModulo (inducedForm F 𝒜 T hA i) (LinearMap.range (nodePart T (topNode hA) S.inr))
      ((deepRange S.pos hA m e).map (nodePart T (topNode hA) S.inl)) (S.posRange T hA n) v w) :
    IsDualModulo (inducedForm F 𝒜 U hB j) (LinearMap.range (nodePart U (topNode hB) S.inr))
      ((deepRange S.pos hB m' e).map (nodePart U (topNode hB) S.inl)) (S.posRange U hB n')
      (inducedPush T U f h i j ∘ v) (inducedPush T U f h i j ∘ w) :=
  isDualModulo_iff.2 ⟨S.isFrameModulo_inducedPush hH₂ T U hT hU f h hn hm (isDualModulo_iff.1 hd).1,
    fun a b => (polar_inducedPush T U hT hU f h _ _).trans ((congrArg f.map.hom.toRingHom
      (hd.polar_eq a b)).trans ((apply_ite _ _ _ _).trans (by rw [map_one, map_zero])))⟩

attribute [local instance] SatakeTheory.invertibleTwo

/-- The vacuum line of a chain in the Fock module of the induced chain. -/
theorem fockMap_leviMap_mem (hA : IsSpinorChart 𝒜 F₁ A i) (hT : IsSpinorChart 𝒜 F T.chain i)
    (D : RootSet A.operation) (s : (hA.toSpinorSpace hH₁).line D) :
    fockMap (S.leviMap T hA) (S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT).form_map
      (S.leviMap_mem_before hH₁ hH₂ T hA hT D) s.1 ∈ vacuumLine (rootForm F₁ hH₂ T hA hT)
        ((hT.toSpinorSpace hH₂).before D) (((hA.toSpinorSpace hH₁).after D).map (S.leviMap T hA) ⊔
          polarSum (rootForm F₁ hH₂ T hA hT) (LinearMap.range (S.negMap T hA))
            ((bundleRange S.pos hA.isHecke D.before).map (S.posMap T hA))) :=
  (hA.exists_spinor_before_after hH₁ D).elim fun _ hc => hc.2.elim fun _ h => h.elim fun _ h =>
    h.elim fun _ h => ((S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT).exists_fockEquiv
      LinearMap.map_le_range (hA.isLagrangian_before hH₁ D) (hT.isLagrangian_before hH₂ D)
      (S.before_chain hH₁ hH₂ T hA hT D) (S.leviMap_mem_before hH₁ hH₂ T hA hT D) hc.1 h.1
        h.2).elim fun ψ hψ => hψ s ▸ (ψ s).2

variable (hA : IsSpinorChart 𝒜 F₁ A i) (hT : IsSpinorChart 𝒜 F T.chain i)
  (hB : IsSpinorChart 𝒜 F₁ B j) (hU : IsSpinorChart 𝒜 F U.chain j) (f : ChainPoint.Hom A B)
  {D : RootSet A.operation} {D' : RootSet B.operation} (hD : RootSet.IsComap f.operation D D')

/-- The map of the first isotropic part. -/
abbrev posPush : OuterBundle A S.pos hA.isHecke →ₛₗ[f.map.hom.toRingHom]
    OuterBundle B S.pos hB.isHecke :=
  bundleChartPush f (topNode_le_lift_of_subsingleton f.operation) i j

/-- The map of the adjoint sections of the induced chains. -/
abbrev rootPush : OuterSections T.chain hA.isHecke →ₛₗ[f.map.hom.toRingHom]
    OuterSections U.chain hB.isHecke :=
  inducedPush T U f (topNode_le_lift_of_subsingleton f.operation) i j

theorem rootPush_comp_posMap {p : ℕ} (v : Fin p → OuterBundle A S.pos hA.isHecke) :
    rootPush T U hA hB f ∘ (S.posMap T hA ∘ v) = S.posMap U hB ∘ (S.posPush hA hB f ∘ v) :=
  funext fun l => inducedPush_nodePart T U S.inl f _ i j (v l)

theorem form_rootPush (x : OuterSections T.chain hA.isHecke) :
    rootForm F₁ hH₂ U hB hU (rootPush T U hA hB f x) =
      f.map.hom.toRingHom (rootForm F₁ hH₂ T hA hT x) :=
  (hT.toSpinorMap hH₂ hU (InducedBundles.map T U f)).form_map x

include hD in
theorem rootPush_mem (x : OuterSections T.chain hA.isHecke) (hx : x ∈ rootBefore F₁ hH₂ T hA hT D) :
    rootPush T U hA hB f x ∈ rootBefore F₁ hH₂ U hB hU D' :=
  (hT.toSpinorMap hH₂ hU (InducedBundles.map T U f)).map_mem hD x hx

theorem fockMap_rootPush (s : (hA.toSpinorSpace hH₁).line D) :
    fockMap (rootPush T U hA hB f) (form_rootPush hH₂ T U hA hT hB hU f)
        (rootPush_mem hH₂ T U hA hT hB hU f hD)
        (fockMap (S.leviMap T hA) (S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT).form_map
          (S.leviMap_mem_before hH₁ hH₂ T hA hT D) s.1) =
      fockMap (S.leviMap U hB) (S.isHyperbolicSum_rootForm hH₁ hH₂ U hB hU).form_map
        (S.leviMap_mem_before hH₁ hH₂ U hB hU D')
          ((hA.toSpinorMap hH₁ hB f).lineMap hD s).1 :=
  fockMap_comm _ _ (S.inducedPush_leviPart T U f _ i j) _ _ (hA.toSpinorMap hH₁ hB f).form_map _ _
    ((hA.toSpinorMap hH₁ hB f).map_mem hD) _ s.1

include hH₂ hT hU in
/-- **Bases along morphisms of chains.** -/
theorem isBasisModulo_posPush {n m : ChainNode A.operation} {n' m' : ChainNode B.operation}
    (hn : n.around Set.univ ≤ (n'.around Set.univ).lift f.operation)
    (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) {e p : ℕ}
    {v : Fin p → OuterBundle A S.pos hA.isHecke}
    (hv : IsBasisModulo (deepRange S.pos hA.isHecke m e) (bundleRange S.pos hA.isHecke n) v) :
    IsBasisModulo (deepRange S.pos hB.isHecke m' e) (bundleRange S.pos hB.isHecke n')
      (S.posPush hA hB f ∘ v) := by
  obtain ⟨w, hw⟩ := S.exists_isDualModulo hH₂ T hA hT n hv le_rfl
  refine (isBasisModulo_map_iff (S.injective_nodePart U _)).1 ?_
  have h := (S.isDualModulo_inducedPush hH₂ T U hT hU f (hB := hB.isHecke)
    (topNode_le_lift_of_subsingleton f.operation) hn hm hw).isBasis
  rwa [S.rootPush_comp_posMap T U hA hB f v] at h

/-- **Roots of induced chains are natural.** -/
theorem IsInducedRoot.map {m : ChainNode A.operation} {m' : ChainNode B.operation}
    (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) {e p q : ℕ}
    {v : Fin p → OuterBundle A S.pos hA.isHecke} {u : Fin q → OuterBundle A S.pos hA.isHecke}
    (hv : IsBasisModulo (deepRange S.pos hA.isHecke m e) (bundleRange S.pos hA.isHecke D.before) v)
    {s : (hA.toSpinorSpace hH₁).line D} {t : (hT.toSpinorSpace hH₂).line D}
    (h : S.IsInducedRoot hH₁ hH₂ T hA hT D (deepRange S.pos hA.isHecke m e) v u s t) :
    S.IsInducedRoot hH₁ hH₂ U hB hU D' (deepRange S.pos hB.isHecke m' e) (S.posPush hA hB f ∘ v)
      (S.posPush hA hB f ∘ u) ((hA.toSpinorMap hH₁ hB f).lineMap hD s)
      ((hT.toSpinorMap hH₂ hU (InducedBundles.map T U f)).lineMap hD t) := by
  obtain ⟨w, hw⟩ := S.exists_isDualModulo hH₂ T hA hT D.before hv le_rfl
  have hn : D.before.around Set.univ ≤ (D'.before.around Set.univ).lift f.operation := by
    have : D.before.around D.labels ≤ (D'.before.around D'.labels).lift f.operation :=
      hD.before_le_lift
    rwa [D.labels_eq_univ, D'.labels_eq_univ] at this
  have hw' := S.isDualModulo_inducedPush hH₂ T U hT hU f (hB := hB.isHecke)
    (topNode_le_lift_of_subsingleton f.operation) hn hm hw
  have e₁ := S.fockMap_rootPush hH₁ hH₂ T U hA hT hB hU f hD s
  have key := AreCreated.map (rootPush T U hA hB f) (form_rootPush hH₂ T U hA hT hB hU f)
    (S.isHyperbolicSum_rootForm hH₁ hH₂ U hB hU) (rootPush_mem hH₂ T U hA hT hB hU f hD) h hw hw'
    (M₁' := (hB.toSpinorSpace hH₁).after D') ?_ LinearMap.map_le_range ?_
  · exact key.congr (S.rootPush_comp_posMap T U hA hB f v)
      (S.rootPush_comp_posMap T U hA hB f u) e₁ rfl
  · rw [hB.after_eq hH₁]
    exact (hB.isLagrangian hH₁ D'.after).isotropic
  · rw [e₁]
    exact S.fockMap_leviMap_mem hH₁ hH₂ U hB hU D' _

end MainEquivalence.LieSplitting
