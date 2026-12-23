import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CrossFromCuts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscModification

/-!
# Chains on the curve from their first bundle and their disc

Let labels act in one step.  A chain on the discs at the labels whose first bundle is that of a
bundle on the curve is the part on the discs of a chain on the curve that starts from this bundle.

## Main results

* `SatakeTheory.CoarseFunctor.exists_crossChain_of_step`
* `SatakeTheory.CoarseFunctor.exists_chain_of_disc`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsSpectral LanglandsSpectral.CrossChain
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.SegalSquare (CutData IsRestriction)
open SatakeTheory.HeckeKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Step

variable {ι : Type u} [Fintype ι] {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {l : ι → Fin A.operation.tgt.size} {F : ColourChain.{u, u + 1} X (hopfGroup k H)}
  (hF : (FactorisationOperation.colour F.chain.operation).isHecke = true)
  {o : CrossMap A.operation F.operation} {φ : A.algebra ⟶ F.chain.algebra}
  (hp : ∀ i, F.chain.points (F.label i) = testHom φ ≫ A.points (o.labelMap i))
  {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A.algebra)}
  {β : S.pullback (offLabels l A.points) ≅ Q.pullback (offLabels l A.points)}
  {c₀ c₁ : ChainNode F.chain.operation}
  (hc : ∀ c : ChainNode F.chain.operation, aroundAll c ∅ = aroundAll c₀ ∅ ∨
    aroundAll c ∅ = aroundAll c₁ ∅)
  (h₀ : o.lift (F.node (aroundAll c₀ ∅)) = (GlobalCut.start A.operation).1)
  (h₁ : o.lift (F.node (aroundAll c₁ ∅)) = (finish A.operation).1)
  (h₂ : o.lift (F.node (topNode hF)) = offNode l)
  (hl : (finish A.operation).1 ≤ offNode l)
  {a : MapOver (domainι A.points (GlobalCut.start A.operation).1) (A.torsor _) S}
  {b : MapOver (domainι A.points (finish A.operation).1) (A.torsor _) Q}
  {n : MapOver (nodeToStep l A.points) (A.torsor (offNode l)) (S.pullback (offLabels l A.points))}
  (ha : (A.restrict (start_le_offNode l)).hom ≫ a.hom = n.hom ≫ S.pullbackFst _)
  (hb : (A.restrict hl).hom ≫ b.hom = n.hom ≫ β.hom.hom ≫ Q.pullbackFst _)
  {i₀ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll c₀ ∅).disc F.chain.points)) ⟶
    X ⊗ testScheme A.algebra}
  {i₁ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll c₁ ∅).disc F.chain.points)) ⟶
    X ⊗ testScheme A.algebra}
  {j : testScheme (PuncturedDiscData.functionsFunctor.obj ((topNode hF).disc F.chain.points)) ⟶
    graphsComplement fun i => A.points (l i)}
  (hi₀ : IsDiscToCurve ((aroundAll c₀ ∅).disc F.chain.points) φ i₀)
  (hi₁ : IsDiscToCurve ((aroundAll c₁ ∅).disc F.chain.points) φ i₁)
  (hj : IsDiscToCurve ((topNode hF).disc F.chain.points) φ (j ≫ offLabels l A.points))
  (s : MapOver i₀ (F.chain.torsor (aroundAll c₀ ∅)) S)
  (t : MapOver i₁ (F.chain.torsor (aroundAll c₁ ∅)) Q)
  (p : MapOver j (F.chain.torsor (topNode hF)) (S.pullback (offLabels l A.points)))
  (hs : p.hom ≫ S.pullbackFst _ = (F.chain.restrict (le_topNode hF c₀ ∅)).hom ≫ s.hom)
  (ht : p.hom ≫ β.hom.hom ≫ Q.pullbackFst _ =
    (F.chain.restrict (le_topNode hF c₁ ∅)).hom ≫ t.hom)

include hp hc h₀ h₁ h₂ ha hb hi₀ hi₁ hj hs ht in
/-- **The chain of a modification maps to a chain on discs** when its bundles at both ends do. -/
theorem exists_crossChain_of_step : ∃ (y : CrossChain A F)
    (m : MapOver (X ◁ testHom (𝟙 _)) (cutWhole A (GlobalCut.start _)) S),
      y.operation = o ∧ y.map = φ ∧
        ∀ hle, (discToCut y (aroundAll c₀ ∅) hle).hom ≫ m.hom = s.hom := by
  let a' : MapOver (domainι A.points (o.lift (F.node (aroundAll c₀ ∅)))) (A.torsor _) S :=
    (A.restrict h₀.ge).compOver a (restrictDomain_domainι A.points h₀.ge)
  let b' : MapOver (domainι A.points (o.lift (F.node (aroundAll c₁ ∅)))) (A.torsor _) Q :=
    (A.restrict h₁.ge).compOver b (restrictDomain_domainι A.points h₁.ge)
  let n' := (A.restrict h₂.ge).compOver n rfl
  let q₁ : MapOver (offLabels l A.points) (S.pullback (offLabels l A.points)) Q :=
    (MapOver.ofIso β).compOver (MapOver.ofPullback Q (offLabels l A.points)) (Category.id_comp _)
  have ha' : ∀ hle, (A.restrict hle).hom ≫ a'.hom =
      n'.hom ≫ (MapOver.ofPullback S (offLabels l A.points)).hom := fun hle => by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg ((A.restrict h₂.ge).hom ≫ ·) ha)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ a.hom) ((A.restrict_trans _ _).trans (A.restrict_trans _ _).symm)
  have hb' : ∀ hle, (A.restrict hle).hom ≫ b'.hom = n'.hom ≫ q₁.hom := fun hle => by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg ((A.restrict h₂.ge).hom ≫ ·) hb)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ b.hom) ((A.restrict_trans _ _).trans (A.restrict_trans _ _).symm)
  have hν : (GlobalNode.restrictDomain A.points h₂.ge ≫ nodeToStep l A.points) ≫
      offLabels l A.points = domainι A.points (o.lift (F.node (topNode hF))) := by
    rw [Category.assoc, nodeToStep_ι]
    exact restrictDomain_domainι A.points h₂.ge
  obtain ⟨y, ho, hφ, hy⟩ := exists_crossChain_of_maps hp hF
    (MapOver.ofPullback S (offLabels l A.points)) q₁ a' b' n' s t p hc hi₀ hi₁ hj ha' hb' hν hs.symm
    ht.symm
  refine ⟨y, fromWholeCut a, ho, hφ, fun hle => ?_⟩
  refine Eq.trans ?_ (hy (by rw [ho]))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((nodeToCut_fromWholeCut hle a).trans
    (Eq.trans ?_ (Category.assoc _ _ _))))
  exact congrArg (· ≫ a.hom) (A.restrict_trans _ _).symm

end Step

section Chain

variable [Algebra.FiniteType k H] {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι]
  {l : ι → Fin ρ.tgt.size} (h : IsStep l) {R : CommAlgCat.{u} k}
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {F : ColourChain.{u, u + 1} X (hopfGroup k H)}
  (hF : (FactorisationOperation.colour F.chain.operation).isHecke = true)
  (o : CrossMap ρ F.operation) {φ : R ⟶ F.chain.algebra} [IsIso φ]
  (hp : ∀ i, F.chain.points (F.label i) = testHom φ ≫ x (o.labelMap i))
  {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} {c₀ c₁ : ChainNode F.chain.operation}
  (hc : ∀ c : ChainNode F.chain.operation, aroundAll c ∅ = aroundAll c₀ ∅ ∨
    aroundAll c ∅ = aroundAll c₁ ∅)
  (h₀ : o.lift (F.node (aroundAll c₀ ∅)) = (GlobalCut.start ρ).1)
  (h₁ : o.lift (F.node (aroundAll c₁ ∅)) = (finish ρ).1)
  (h₂ : o.lift (F.node (topNode hF)) = offNode l)
  {i₀ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll c₀ ∅).disc F.chain.points)) ⟶
    X ⊗ testScheme R}
  (hi₀ : IsDiscToCurve ((aroundAll c₀ ∅).disc F.chain.points) φ i₀)
  (s : MapOver i₀ (F.chain.torsor (aroundAll c₀ ∅)) S)

include hF hp hc h h₀ h₁ h₂ hi₀ in
/-- **A chain on discs that starts from a bundle on the curve is one on the curve.** -/
theorem exists_chain_of_disc :
    ∃ (T : CutData X H x) (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
        MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
      (hr : IsRestriction T @r) (y : CrossChain (T.chainOf @r hr) F)
      (m : MapOver (X ◁ testHom (𝟙 R)) (cutWhole (T.chainOf @r hr) (GlobalCut.start _)) S),
        y.operation = o ∧ y.map = φ ∧ ∀ hle, (discToCut y (aroundAll c₀ ∅) hle).hom ≫ m.hom =
          s.hom := by
  obtain ⟨Q, β, j, i, p, t, hj, hi, hpS, hpQ⟩ := exists_modification_of_disc (l := l) o hp
    (le_topNode hF c₀ ∅) (le_topNode hF c₁ ∅) rfl rfl rfl rfl (congrArg GlobalNode.punctured h₂)
    (congrArg GlobalNode.punctured h₁) hi₀ s
  obtain ⟨r, hr⟩ := (stepData β).exists_isRestriction fun c n a hc ha hn hp =>
    linked_stepData β h c n a hc ha hn hp
  obtain ⟨a, b, n, hpa, hqb⟩ := exists_stepMaps β h (hr.topMap_restrict (start_le_offNode l))
    (hr.topMap_restrict h.finish_le_offNode)
  exact ⟨stepData β, @r, hr, exists_crossChain_of_step (A := (stepData β).chainOf @r hr) (o := o)
    (φ := φ) hF hp hc h₀ h₁ h₂ h.finish_le_offNode (a := a) (b := b) (n := n) hpa hqb hi₀ hi hj
    s t p hpS hpQ⟩

end Chain

end SatakeTheory.CoarseFunctor

end
