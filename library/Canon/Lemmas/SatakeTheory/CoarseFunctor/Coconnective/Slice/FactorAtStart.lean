import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.ChainFactor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc

/-!
# Maps of chains from maps of their first bundles on the whole curve

Let one Hecke colour act, and let two chains on the curve map to one chain on the disc of the
colour.  A map of their first bundles on the whole curve that agrees with both on the disc is that
of a map of chains.

## Main results

* `SatakeTheory.CoarseFunctor.exists_chainHom_of_start`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.Segal (puncNode outerNode outerNode_mono)
open SatakeTheory.HeckeKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {F : ColourChain.{u, u + 1} X (hopfGroup k H)} (y : CrossChain B F) (x : CrossChain A F)
  (hk : (FactorisationOperation.colour F.chain.operation).isHecke = true)
  {o : A.operation ⟶ B.operation} (ho : x.operation = y.operation.precomp o)
  {φ : A.algebra ⟶ B.algebra} (hφ : x.map = φ ≫ y.map)
  (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
  {m₀ m₁ : ChainNode F.chain.operation} (h₀ : m₀ ≤ puncNode hk) (h₁ : m₁ ≤ puncNode hk)

omit [IsAlgClosed k] in
/-- A map of bundles on the whole curve that agrees with the discs does so without the rest of the
curve. -/
theorem restriction_comp_of_whole {m : ChainNode F.chain.operation} {c : GlobalCut B.operation}
    {d : GlobalCut A.operation} (h : c.1 ≤ y.operation.lift (F.node m))
    (h' : d.1 ≤ x.operation.lift (F.node m)) {s : (cutWhole B c).tot ⟶ (cutWhole A d).tot}
    {t : (B.torsor c.1).tot ⟶ (A.torsor d.1).tot}
    (ht : (B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2) ≫ t =
      s ≫ (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2))
    (hs : (discToCut y m h).hom ≫ s = (discToCut x m h').hom) :
    ((y.restriction m).torsor.hom ≫ (B.restrict h).hom) ≫ t =
      (x.restriction m).torsor.hom ≫ (A.restrict h').hom := by
  rw [← nodeToCut_fst h, ← nodeToCut_fst h', ← Category.assoc (x.restriction m).torsor.hom,
    ← discToCut_hom, ← hs, Category.assoc _ s, ← ht, discToCut_hom]
  simp only [Category.assoc]

include hk ho hφ hp h₀ h₁ in
/-- **A map of first bundles that agrees with the discs is that of a map of chains.** -/
theorem exists_chainHom_of_start [IsIso y.map] (hq₀ : m₀.punctured = ∅)
    (hm₁ : m₁.support = Set.univ) (hq₁ : m₁.punctured = ∅) {c : GlobalCut B.operation}
    {d : GlobalCut A.operation} (hc₀ : outerNode y m₀ = c.1) (hd : d = c.lift o)
    (hc : ∀ c' : GlobalCut B.operation, c' = c ∨ c'.1 = outerNode y m₁)
    (s : MapOver (X ◁ testHom φ) (cutWhole B c) (cutWhole A d))
    (hy : c.1 ≤ y.operation.lift (F.node m₀)) (hx : d.1 ≤ x.operation.lift (F.node m₀))
    (hs : (discToCut y m₀ hy).hom ≫ s.hom = (discToCut x m₀ hx).hom) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧ f.map = φ ∧ y.precomp f = x ∧
      ∀ h : d.1 ≤ c.1.lift f.operation, (cutTorsor f h).hom = s.hom := by
  obtain rfl : c = ⟨outerNode y m₀, y.lift_punctured_eq_empty hq₀⟩ := Subtype.ext hc₀.symm
  subst hd
  obtain ⟨t, ht⟩ := exists_torsor_of_whole o hp _ s
  have hs' : (y.restriction m₀).torsor.hom ≫ t.hom =
      (x.restriction m₀).torsor.hom ≫ (A.restrict (outerNode_eq y x ho m₀).ge).hom := by
    have e := restriction_comp_of_whole y x hy hx ht hs
    rwa [GlobalChain.comp_restrict_self] at e
  obtain ⟨f, hf, hf', hf'', hft⟩ := exists_chainHom_of_cross y x hk ho hφ hp h₀ h₁ t hs' hq₀ hm₁ hq₁
    fun c' => (hc c').imp (congrArg Subtype.val) id
  refine ⟨f, hf, hf', hf'', fun h => ?_⟩
  subst hf hf'
  refine congrArg MapOver.hom (MapOver.hom_ext_of_comp (MapOver.ofPullback (A.torsor _)
    (GlobalNode.wholeCurve A.points _ _)) ?_)
  exact (cutTorsor_fst f h).trans ((congrArg (_ ≫ ·) hft).trans ht)

end SatakeTheory.CoarseFunctor

end
