import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CrossGlue
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms

/-!
# Chains on the curve are determined by their first bundle and their disc

Let one Hecke colour act, so that a chain on the curve has a first and a last bundle, and let two
such chains map to one chain on the disc of the colour, the second one over an isomorphism of
algebras.  Then a map of their first bundles that agrees with both on the disc is that of a map of
chains: the last bundle is glued from the first one off the labels and from the disc.

## Main results

* `SatakeTheory.CoarseFunctor.exists_chainHom_of_cross`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.Segal (puncNode outerNode outerNode_mono)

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

include ho in
omit [IsAlgClosed k] in
/-- The node of the first chain under a node of the disc is that through the second one. -/
theorem outerNode_eq (m : ChainNode F.chain.operation) :
    outerNode x m = (outerNode y m).lift o := by
  rw [outerNode, ho]
  exact y.operation.lift_precomp o (F.node m)

include hφ in
/-- The disc maps to the curve of the first chain through that of the second one. -/
theorem restriction_base_liftDomain (m : ChainNode F.chain.operation) :
    (y.restriction m).base ≫ GlobalChain.liftDomain o φ hp (outerNode y m) =
      (x.restriction m).base ≫ GlobalNode.restrictDomain A.points (outerNode_eq y x ho m).ge := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, LanglandsTheory.Segal.liftDomain_domainι,
    restrictDomain_domainι, ← Category.assoc]
  have h := (y.restriction m).isDiscToCurve.comp_testHom φ
  rw [← hφ] at h
  exact discToCurve_eq h (x.restriction m).isDiscToCurve

variable {m₀ m₁ : ChainNode F.chain.operation} (h₀ : m₀ ≤ puncNode hk) (h₁ : m₁ ≤ puncNode hk)
  (s : MapOver (GlobalChain.liftDomain o φ hp (outerNode y m₀)) (B.torsor (outerNode y m₀))
    (A.torsor ((outerNode y m₀).lift o)))
  (hs : (y.restriction m₀).torsor.hom ≫ s.hom =
    (x.restriction m₀).torsor.hom ≫ (A.restrict (outerNode_eq y x ho m₀).ge).hom)

/-- The map off the labels of the colour under one of the first bundles. -/
def offMap : MapOver (GlobalChain.liftDomain o φ hp (outerNode y (puncNode hk)))
    (B.torsor (outerNode y (puncNode hk))) (A.torsor ((outerNode y (puncNode hk)).lift o)) :=
  have h : outerNode y m₀ ≤ outerNode y (puncNode hk) := outerNode_mono y h₀ rfl
  (A.restrict (GlobalNode.lift_monotone o h)).lift ((B.restrict h).compOver s rfl)
    (GlobalChain.liftDomain o φ hp (outerNode y (puncNode hk)))
    (restrictDomain_liftDomain o φ hp h).symm

omit [IsAlgClosed k] in
theorem offMap_restrict : (offMap y hk hp h₀ s).hom ≫
    (A.restrict (GlobalNode.lift_monotone o (outerNode_mono y h₀ rfl))).hom =
      (B.restrict (outerNode_mono y h₀ rfl)).hom ≫ s.hom :=
  MapOver.lift_hom_fst _ _ _ (restrictDomain_liftDomain o φ hp _).symm

include hφ hs in
/-- On the punctured disc it is the map of the disc. -/
theorem restriction_offMap : (y.restriction (puncNode hk)).torsor.hom ≫ (offMap y hk hp h₀ s).hom =
    (x.restriction (puncNode hk)).torsor.hom ≫
      (A.restrict (outerNode_eq y x ho (puncNode hk)).ge).hom := by
  have hu : (Set.univ : Set (FactorisationOperation.Label F.chain.operation)).Nonempty :=
    LanglandsTheory.Segal.nonempty_univ F
  refine congrArg MapOver.hom (MapOver.hom_ext_of_comp
    (A.restrict (GlobalNode.lift_monotone o (outerNode_mono y h₀ rfl)))
    (m := (y.restriction (puncNode hk)).torsor.compOver (offMap y hk hp h₀ s)
      (restriction_base_liftDomain y x ho hφ hp (puncNode hk)))
    (m' := (x.restriction (puncNode hk)).torsor.compOver
      (A.restrict (outerNode_eq y x ho (puncNode hk)).ge) rfl) ?_)
  change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, offMap_restrict, ← Category.assoc, ← y.naturality h₀ hu, Category.assoc, hs,
    ← Category.assoc, x.naturality h₀ hu, Category.assoc, Category.assoc, A.restrict_trans,
    A.restrict_trans]

include hφ hs in
/-- **The map of the last bundles** is glued from that off the labels and from the disc. -/
theorem exists_lastMap [IsIso y.map] (hm₁ : m₁.support = Set.univ) (hq₁ : m₁.punctured = ∅) :
    ∃ t : MapOver (GlobalChain.liftDomain o φ hp (outerNode y m₁)) (B.torsor (outerNode y m₁))
        (A.torsor ((outerNode y m₁).lift o)),
      (B.restrict (outerNode_mono y h₁ rfl)).hom ≫ t.hom = (offMap y hk hp h₀ s).hom ≫
          (A.restrict (GlobalNode.lift_monotone o (outerNode_mono y h₁ rfl))).hom ∧
        (y.restriction m₁).torsor.hom ≫ t.hom = (x.restriction m₁).torsor.hom ≫
          (A.restrict (outerNode_eq y x ho m₁).ge).hom := by
  have hu : (Set.univ : Set (FactorisationOperation.Label F.chain.operation)).Nonempty :=
    LanglandsTheory.Segal.nonempty_univ F
  have h : outerNode y m₁ ≤ outerNode y (puncNode hk) := outerNode_mono y h₁ rfl
  refine (LanglandsTheory.Segal.hasGlueCharts_restriction y (e := puncNode hk) hm₁ hq₁ h
    rfl).exists_mapOver (LanglandsTheory.Segal.isPullback_restriction y hm₁ hq₁ h₁ h rfl)
    (y.restriction (puncNode hk)).torsor (F.chain.restrict h₁) (B.restrict h)
    (y.restriction m₁).torsor (y.naturality h₁ hu).symm (restrictDomain_liftDomain o φ hp h)
    (restriction_base_liftDomain y x ho hφ hp m₁)
    ((offMap y hk hp h₀ s).compOver (A.restrict (GlobalNode.lift_monotone o h)) rfl)
    ((x.restriction m₁).torsor.compOver (A.restrict (outerNode_eq y x ho m₁).ge) rfl) ?_
  change _ ≫ _ ≫ _ = _ ≫ _ ≫ _
  rw [← Category.assoc, restriction_offMap y x hk ho hφ hp h₀ s hs, ← Category.assoc
    (F.chain.restrict h₁).hom, x.naturality h₁ hu, Category.assoc, Category.assoc,
    A.restrict_trans, A.restrict_trans]

include hk hφ h₀ h₁ hs in
/-- **A map of first bundles that agrees with the discs is that of a map of chains** through which
the first chain maps to the disc. -/
theorem exists_chainHom_of_cross [IsIso y.map] (hq₀ : m₀.punctured = ∅)
    (hm₁ : m₁.support = Set.univ) (hq₁ : m₁.punctured = ∅)
    (hc : ∀ c : GlobalCut B.operation, c.1 = outerNode y m₀ ∨ c.1 = outerNode y m₁) :
    ∃ f : GlobalChain.Hom A B, ∃ hf : f.operation = o, f.map = φ ∧ y.precomp f = x ∧
      (f.torsor (outerNode y m₀)).hom ≫ (A.restrict (n := (outerNode y m₀).lift o)
        (n' := (outerNode y m₀).lift f.operation) (by rw [hf])).hom = s.hom := by
  obtain ⟨t₁, ht₁, hd₁⟩ := exists_lastMap y x hk ho hφ hp h₀ h₁ s hs hm₁ hq₁
  let N := outerNode y (puncNode hk)
  let off := offMap y hk hp h₀ s
  let r := A.restrict (GlobalNode.lift_monotone o (le_wholeNode N))
  let top := r.lift ((B.restrict (le_wholeNode N)).compOver off rfl)
    (GlobalChain.liftDomain o φ hp (wholeNode B.operation))
    (restrictDomain_liftDomain o φ hp (le_wholeNode N)).symm
  have htop : top.hom ≫ r.hom = (B.restrict (le_wholeNode N)).hom ≫ off.hom :=
    MapOver.lift_hom_fst _ _ _ (restrictDomain_liftDomain o φ hp (le_wholeNode N)).symm
  have hcut : ∀ (n : GlobalNode B.operation) (hn : n ≤ N)
      (t : MapOver (GlobalChain.liftDomain o φ hp n) (B.torsor n) (A.torsor (n.lift o))),
      (B.restrict hn).hom ≫ t.hom = off.hom ≫ (A.restrict (GlobalNode.lift_monotone o hn)).hom →
      (B.restrict (le_wholeNode n)).hom ≫ t.hom =
        top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode n))).hom := by
    intro n hn t ht
    rw [← A.restrict_trans (GlobalNode.lift_monotone o hn)
      (GlobalNode.lift_monotone o (le_wholeNode N)), ← Category.assoc, htop, Category.assoc, ← ht,
      ← Category.assoc, B.restrict_trans]
  have hs' := hcut _ (outerNode_mono y h₀ rfl) s (offMap_restrict y hk hp h₀ s).symm
  have ht' := hcut _ (outerNode_mono y h₁ rfl) t₁ ht₁
  have key : ∀ c : GlobalCut B.operation,
      ∃ t : MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1) (A.torsor (c.1.lift o)),
        (B.restrict (le_wholeNode c.1)).hom ≫ t.hom =
          top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c.1))).hom := by
    rintro ⟨c, hc'⟩
    rcases hc ⟨c, hc'⟩ with e | e
    · obtain rfl : c = outerNode y m₀ := e
      exact ⟨s, hs'⟩
    · obtain rfl : c = outerNode y m₁ := e
      exact ⟨t₁, ht'⟩
  choose t ht using key
  obtain ⟨f, rfl, rfl, hf⟩ := HeckeKernel.exists_chainHom_of_cuts o φ hp top t ht
  let c₀ : GlobalCut B.operation := ⟨outerNode y m₀, y.lift_punctured_eq_empty hq₀⟩
  have hu : t c₀ = s := mapOver_eq_of_restrictDomain B.points (le_wholeNode c₀.1)
    (B.restrict (le_wholeNode c₀.1)) ((ht c₀).trans hs'.symm)
  have hf₀ : (f.torsor (outerNode y m₀)).hom = s.hom := by
    have h := hf c₀ (D := c₀.lift f.operation) le_rfl le_rfl
    rw [hu] at h
    exact (GlobalChain.comp_restrict_self _ _).symm.trans
      (h.trans (GlobalChain.comp_restrict_self _ _))
  have hN : f.torsor N = off := MapOver.hom_ext_of_comp
    (A.restrict (GlobalNode.lift_monotone f.operation (outerNode_mono y h₀ rfl)))
    ((f.naturality (outerNode_mono y h₀ rfl)).symm.trans
      ((congrArg (_ ≫ ·) hf₀).trans (offMap_restrict y hk hp h₀ s).symm))
  refine ⟨f, rfl, rfl, LanglandsTheory.Segal.crossChain_ext_puncNode hk ho.symm hφ.symm ?_,
    (GlobalChain.comp_restrict_self _ _).trans hf₀⟩
  have e := restriction_offMap y x hk ho hφ hp h₀ s hs
  change ((_ ≫ (f.torsor N).hom) ≫ _) ≫ _ = _
  rw [hN, e]
  simp only [Category.assoc, A.restrict_trans]
  exact GlobalChain.comp_restrict_self _ _

end SatakeTheory.CoarseFunctor

end
