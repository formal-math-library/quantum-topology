import Canon.Lemmas.MainEquivalence.Families.Proofs.GivenPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleEquivalences
import Canon.Lemmas.MainEquivalence.Families.Proofs.KeptSelections
import Canon.Lemmas.MainEquivalence.Families.Proofs.SingleIsomorphisms
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedChains
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingImages

/-!
# Comparisons on bundles with points in an open part

Readings of the families of `M` and of `G` may be compared at the chains of `M`.  If a comparison is
an isomorphism at the chains without modifications whose bundle lies in an open part, then so are
its maps at bundles with points that lie there.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hom_imagedCurve`: the chains of bundles with points.
* `SatakeTheory.MainEquivalence.Comparison.isIso_restrict_onBundles`: the statement.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral
  DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsLift)
open InfinityCat.SegalFibration (mapHo)
open _root_.MainEquivalence (bundlesOver imagedCurve pairProjection inclusionPairProjection
  imagedBundle imagedPairs lastPart pairInclusion)
open SatakeTheory.Tori (bunHopfMap)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section Functors

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {a b c : C} {f : a ⟶ b}

/-- A map is an isomorphism after a composite if it is one after the first functor. -/
private theorem isIso_map_of_comp_eq {E : Type*} [Category* E] {G : D ⥤ E} {H : C ⥤ E}
    (e : F ⋙ G = H) (h : IsIso (F.map f)) : IsIso (H.map f) := by
  subst e
  exact Functor.map_isIso G (F.map f)

/-- Composites with isomorphisms are isomorphisms where the maps are. -/
private theorem isIso_map_comp {g : b ⟶ c} (hf : IsIso (F.map f)) (hg : IsIso g) :
    IsIso (F.map (f ≫ g)) := by
  rw [F.map_comp]
  infer_instance

end Functors

section Tuples

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ : 𝒴₁} {x₂ : 𝒴₂}

/-- **Comparisons at the output of an identity** give those at all tuples with this position. -/
theorem Comparison.isIso_restrict_of_output (c : Comparison R₁ R₂ Z x₁ x₂)
    (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections) {p : PartTuple π}
    {j : Fin (π.obj p.whole).card} (hj : Z (Operation.identity p.whole j))
    (hp : ∀ s, InfinityCat.positionMap π (𝟙 p.whole) (p.position s) = some j) (h₁ h₂)
    {S : ClassicalPrestack k} {f : S.toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (Operation.identity p.whole j)).toBasedCategory}
    (h : IsIso ((restrictImaged f).map (c.app hj (RootTuple.output _) h₁ h₂))) :
    IsIso ((restrictImaged f).map
      (c.app hj ⟨p, 𝟙 _, 𝟙 _, Category.id_comp _, hp⟩ h₁ h₂)) := by
  refine c.isIso_restrict_of_single hR₁ hR₂ hj _ h₁ h₂ fun l => ?_
  have key {a} (ha : a = j) (u : Operation.identity p.whole j ⟶ Operation.identity p.whole a)
      (hu : u.pre = 𝟙 _) (hu' : u.post = 𝟙 _) :
      IsIso ((restrictImaged f).map (c.app hj (RootTuple.single u) h₁ h₂)) := by
    subst ha
    obtain rfl : u = 𝟙 _ := Operation.Hom.ext hu hu'
    exact h
  refine key (Option.some_injective _ ?_) _ rfl rfl
  exact (congrFun (InfinityCat.positionMap_id π _) _).symm.trans (hp l)

omit [CharZero k] in
/-- **Readings that go through others** are isomorphisms with them. -/
theorem Comparison.isIso_map_through {E : Type (u + 1)} {ℰ 𝒟 : Type*} [Category.{0} E]
    [Category* ℰ] [Category* 𝒟] {ρ : Operation π} (hρ : Z ρ) {T : E ⥤ RootTuple ρ}
    {N : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤ ℰ}
    {G₁ : BaseChange (T ⋙ RootTuple.operator ρ) P₁ ⥤ ℰ}
    {G₂ : BaseChange (T ⋙ RootTuple.operator ρ) P₂ ⥤ ℰ}
    (h₁ : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = G₁) (h₂ : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = G₂)
    (c : Comparison R₁ R₂ Z x₁ x₂) {F : ℰ ⥤ 𝒟} {F'} (w : N ⋙ F = F') {e : E} {k₁ k₂}
    (h : IsIso (F'.map (c.app hρ (T.obj e) k₁ k₂))) :
    IsIso (F.map (c.through hρ h₁ h₂ e k₁ k₂)) := by
  subst h₁ h₂ w
  exact (congrArg (fun f => IsIso (F.map f))
    ((Category.id_comp _).trans (Category.comp_id _))).mpr h

end Tuples

section Labels

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)} {I : Type*}
  [Category* I] {m : ℕ} {Λ : IdleLabels.{u} I m} {i : I}

/-- The bundle of a bundle with points is that of its chain. -/
theorem IdleLabels.of_chainsAt {O : ObjectProperty (bunStack X G).obj}
    (hO : ∀ {x y : (bunStack X G).obj}, (x ⟶ y) → O x → O y)
    {F : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).toBasedCategory ⥤ᵇ
      (rootedCurveFibre L (Λ.operation.obj i)).toBasedCategory} (α : F ⟶ Λ.chainsAt L i)
    {a : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).obj} (ha : O a.fst.point) :
    O ((cutFunctor (GlobalCut.start _)).obj ((forgetCurveRoots L _).obj (F.obj a))) := by
  obtain ⟨_, r, -⟩ := ((Λ.tuplesAt L i).obj a).exists_root
    (cutAt ((forgetCurveRoots L _).obj ((Λ.chainsAt L i).obj a)) (GlobalCut.start _))
  exact hO (((forgetCurveRoots L _).comp (cutFunctor (GlobalCut.start _))).map
    ((invTransformation α).toNatTrans.app a)) (hO r.point ha)

end Labels

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))} {n : ℕ}

section Ends

variable {E : Type (u + 1)} [Category.{0} E] {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s)

include ht in
/-- **The chains on the curve** of bundles with points. -/
theorem nonempty_hom_imagedCurve :
    let ι := (ModuleSlots.position (Fin n)).along s
    let τ : KeptOperation ι := ⟨e₀, e₁, h₀.to e₁, (0 : Fin 1)⟩
    let Λ := (ModuleSlots.labels n).along (KeptOperation.along (ModuleSlots.position (Fin n)) s)
    Nonempty (t.comp (imagedCurve i hG hM (Λ.operation.obj τ)) ⟶ Λ.chainsAt L' τ) := by
  intro ι τ Λ
  have hτ : (RootTuple.underEnds ι h₀ h₁ fun _ _ =>
      ModuleOperation.positionsMap_modulePosition _).obj τ = Under.mk (𝟙 _) := by
    refine congrArg Under.mk (Operation.Hom.ext ?_ ?_)
    · exact (congrArg (s ⋙ ModuleSlots.forget (Fin n)).map (h₀.hom_ext _ _)).trans
        ((s ⋙ ModuleSlots.forget (Fin n)).map_id e₀)
    · exact (congrArg (s ⋙ ModuleSlots.forget (Fin n)).map (h₁.hom_ext _ _)).trans
        ((s ⋙ ModuleSlots.forget (Fin n)).map_id e₁)
  obtain ⟨α⟩ := nonempty_hom_of_images
    (G := (Λ.chainsAt L' τ).comp (pairInclusion i hG hM (Λ.operation.obj τ))) hτ ht rfl
  exact ⟨BasedCategory.whiskerRight α (pairProjection i hG hM (Λ.operation.obj τ)) ≫
    BasedCategory.whiskerLeft _ (inclusionPairProjection i hG hM _)⟩

end Ends

section Bundles

variable {O : ObjectProperty (bunStack X (hopfGroup k H')).obj}
  (hO : (bunStack X (hopfGroup k H')).IsOpenPart O) {ρ : ModuleOperation.{u + 1}}
  {m : Fin ρ.tgt.size → Fin n}
  {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := (Functor.const OneSlot.{u}).obj (⟨ρ.tgt, m⟩ : ModuleSlots (Fin n)) ⋙
          ModuleSlots.forget (Fin n)) isInitialOne
            (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along
        ((Functor.const OneSlot.{u}).obj ⟨ρ.tgt, m⟩)) isInitialOne isTerminalOne fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i _)

include hO ht in
/-- The last bundle of the chain of a bundle with points lies in the same open parts. -/
theorem imagedBundle_of_pairsOfBundles {a : (rootedTuples L' n).obj} (ha : O a.fst.point) :
    O ((imagedBundle i hG hM ρ).obj (t.obj a)) := by
  have H := nonempty_hom_imagedCurve (hG := hG) (hM := hM) ht
  obtain ⟨α⟩ := H
  exact IdleLabels.of_chainsAt hO.of_hom α ha

variable {B : ClassicalPrestack k} {f : B.toBasedCategory ⥤ᵇ (rootedTuples L' n).toBasedCategory}
  (hf : ∀ a, O (f.obj a).fst.point)

include ht hf in
/-- Bundles with points in an open part have chains over this part. -/
theorem exists_comp_bundlesOver : ∃ g, f.comp t = BasedFunctor.comp g (bundlesOver i hG hM ρ hO) :=
  ⟨restrictPointsLift (X := imagedPairs i hG hM (lastPart ρ)) (f.comp t)
    fun a => imagedBundle_of_pairsOfBundles hO ht (hf a), rfl⟩

variable [CharZero k] (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  {z₁ : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
  {z₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  {c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂}
  (h : ∀ h h', IsIso ((restrictImaged (bundlesOver i hG hM ρ hO)).map
    (c.app (ρ := ModuleOperation.toOperation.obj (lastPart ρ)) rfl (RootTuple.output _) h h')))

include ht hf h in
/-- Comparisons are isomorphisms at the chains of bundles with points in an open part if they are
over this part. -/
theorem Comparison.isIso_restrict_output (h₁ h₂) :
    IsIso ((restrictImaged (f.comp t)).map (c.app (ρ := ModuleOperation.toOperation.obj
      (lastPart ρ)) rfl (RootTuple.output _) h₁ h₂)) := by
  obtain ⟨g, hg⟩ := exists_comp_bundlesOver hO ht hf
  exact isIso_map_of_comp_eq (pullValues_comp (f := deRhamMap g)
    (g := deRhamMap (bundlesOver i hG hM ρ hO)) (h := deRhamMap (f.comp t))
      ((deRhamMap_comp' g _).symm.trans (congrArg deRhamMap hg.symm))) (h h₁ h₂)

include ht hf h in
/-- The same at the tuple along which bundles with points are read. -/
theorem Comparison.isIso_restrict_ofEnds (k₁ k₂) :
    IsIso ((restrictImaged (f.comp t)).map (c.app rfl ((RootTuple.ofEnds
      ((ModuleSlots.position (Fin n)).along ((Functor.const OneSlot.{u}).obj ⟨ρ.tgt, m⟩))
        isInitialOne isTerminalOne fun _ _ => ModuleOperation.positionsMap_modulePosition _).obj
          ⟨PUnit.unit⟩) k₁ k₂)) := by
  let Y := (RootTuple.ofEnds
      ((ModuleSlots.position (Fin n)).along ((Functor.const OneSlot.{u}).obj ⟨ρ.tgt, m⟩))
        isInitialOne isTerminalOne fun _ _ => ModuleOperation.positionsMap_modulePosition _).obj
          ⟨PUnit.unit⟩
  have h₁ := c.isIso_restrict_output hO ht hf hA hA' h k₁ k₂
  have h₂ : (sourceReadings i hG hM hA').KeepsSelections :=
    ImagedReadings.keepsSelections_ofFamily _ _ _ _ _
  have h₃ : (inducedReadings i hG hM hA).KeepsSelections :=
    ImagedReadings.keepsSelections_ofFamily _ _ _ _ _
  have key := c.isIso_restrict_of_output h₂ h₃ (p := Y.tuple)
    (j := ModuleOperation.modulePosition ρ.tgt) rfl Y.positionMap_eq k₁ k₂ h₁
  exact key

omit hO hf h in
include ht in
/-- Maps at bundles with points are isomorphisms where the comparisons at their chains are. -/
theorem Comparison.isIso_map_atBundles {𝒟 : Type*} [Category* 𝒟]
    {F : ((truncation 2).obj (valueTensor (rootedTuples L' n).deRham).total).HomotopyCategory ⥤ 𝒟}
    {k₁ k₂} (h : IsIso (F.map (c.through (Z := moduleOutputs)
      (N := mapHo (pullValues (deRhamMap t))) rfl (sourceReadings_pairsOfBundles hA' ht)
        (inducedReadings_pairsOfBundles hA ht) ⟨PUnit.unit⟩ k₁ k₂))) :
    IsIso (F.map (c.atBundles hA hA' ht ⟨PUnit.unit⟩ k₁ k₂)) := by
  delta Comparison.atBundles
  refine isIso_map_comp ?_ ?_
  · exact h
  · exact NatIso.hom_app_isIso (inducedReadingsIso i hA _) _

include hO hf h in
/-- Maps at bundles with points in an open part, for given chains. -/
theorem Comparison.isIso_restrict_atBundles (k₁ k₂) : IsIso ((mapHo (pullValues (deRhamMap f))).map
    (c.atBundles hA hA' ht ⟨PUnit.unit⟩ k₁ k₂)) :=
  c.isIso_map_atBundles ht hA hA' (c.isIso_map_through (Z := moduleOutputs)
    (N := mapHo (pullValues (deRhamMap t))) rfl (sourceReadings_pairsOfBundles hA' ht)
      (inducedReadings_pairsOfBundles hA ht) (pullValues_comp (f := deRhamMap f) (g := deRhamMap t)
        (h := deRhamMap (f.comp t)) (deRhamMap_comp' f t).symm)
          (c.isIso_restrict_ofEnds hO ht hf hA hA' h k₁ k₂))

omit hO hf h in
/-- Maps at bundles with points are isomorphisms where those for all chains are. -/
theorem Comparison.isIso_map_onBundles {𝒟 : Type*} [Category* 𝒟]
    {F : ((truncation 2).obj (valueTensor (rootedTuples L' n).deRham).total).HomotopyCategory ⥤ 𝒟}
    {Y : ModuleSlots.{u} (Fin n)} {k₁ k₂} (h : ∀ {t} ht, IsIso (F.map (c.atBundles
      (h₀ := isInitialOne) (h₁ := isTerminalOne) (t := t) (s := (Functor.const OneSlot.{u}).obj Y)
        hA hA' ht ⟨PUnit.unit⟩ k₁ k₂))) : IsIso (F.map (c.onBundles hA hA' Y k₁ k₂)) :=
  h _

include hO hf h in
/-- **Comparisons at bundles with points** in an open part are isomorphisms if those at the chains
without modifications over this part are. -/
theorem Comparison.isIso_restrict_onBundles (k₁ k₂) : IsIso ((mapHo (pullValues (deRhamMap f))).map
    (c.onBundles hA hA' (⟨ρ.tgt, m⟩ : ModuleSlots (Fin n)) k₁ k₂)) :=
  c.isIso_map_onBundles hA hA' fun ht => c.isIso_restrict_atBundles hO ht hf hA hA' h k₁ k₂

end Bundles

end SatakeTheory.MainEquivalence
