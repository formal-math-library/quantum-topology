import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CrossRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.FactorAtStart
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# Maps of chains with roots from their first roots and their discs

Let one Hecke colour act, and let two chains with roots on the curve map to chains on the disc of
the colour.  A map of their first bundles with roots and one of the discs that agree on the disc
are those of one map of chains.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_rootedHom_of_disc`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.Segal (puncNode outerNode)
open LanglandsStatement.FactorisationOperation
open SatakeTheory.HeckeKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

section Nodes

variable {ρ : FactorisationOperation.{u + 1}} (hρ : (heckeInputs ρ).Subsingleton) (D : RootSet ρ)
  (h : (colour ρ).isHecke = true)

include hρ

/-- The node before the only step is the first one. -/
theorem before_eq_startNode : D.before = (ChainPoint.startNode h).around Set.univ :=
  ChainNode.ext (LocalHecke.labels_eq_univ hρ D) rfl (LocalHecke.inputs_before hρ D)

/-- The node after the only step is the last one. -/
theorem after_eq_endNode : D.after = (ChainPoint.endNode h).around Set.univ :=
  ChainNode.ext (LocalHecke.labels_eq_univ hρ D) rfl (((congrArg (· ∪ D.carrier)
    (LocalHecke.inputs_before hρ D)).trans (Set.empty_union _)).trans
      (LocalHecke.carrier_eq_heckeInputs hρ D))

end Nodes

section Push

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The map of bundles on two discs. -/
theorem pushTorsor_hom {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {n : ChainNode A.operation}
    {n' : ChainNode B.operation} (h : n.around L ≤ (n'.around L').lift f.operation) :
    (ChainPoint.pushTorsor f h).hom = (f.torsor (n'.around L')).hom ≫ (A.restrict h).hom :=
  rfl

variable [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {F F' : RootedColourChain.{u, u + 1} k H X}

/-- The bundle on a disc after a map of discs. -/
theorem pushTorsor_discToCut (x : CrossChain A F.colourChain) (g : F ⟶ F')
    {n : ChainNode F.point.chain.operation} {n' : ChainNode F'.point.chain.operation}
    (hn : n.around Set.univ ≤ (n'.around Set.univ).lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain g.point)))
    (hs : (n'.around Set.univ).support.Nonempty) {c : GlobalCut A.operation}
    (h : c.1 ≤ x.operation.lift (F.colourChain.node (n.around Set.univ)))
    (h' : c.1 ≤ (x.postcomp (RootedColourChain.Hom.colourChain g)).operation.lift
      (F'.colourChain.node (n'.around Set.univ))) :
    (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain g.point) hn).hom ≫
        (discToCut x _ h).hom =
      (discToCut (x.postcomp (RootedColourChain.Hom.colourChain g)) _ h').hom := by
  rw [pushTorsor_hom]
  exact (discToCut_postcomp x (RootedColourChain.Hom.colourChain g) hn hs h h').symm

end Push

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {A A' : RootedGlobalChain.{u, u + 1} L} {F F' : RootedColourChain.{u, u + 1} k H X}

section Over

variable {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}

/-- Maps of bundles on a disc to the curve agree when they do after a map of bundles. -/
theorem pushTorsor_eq_of_comp (x : CrossChain A F.colourChain) (y : CrossChain A' F'.colourChain)
    (g : F.point ⟶ F'.point) {n : ChainNode F.point.chain.operation}
    {n' : ChainNode F'.point.chain.operation}
    (hn : n.around Set.univ ≤ (n'.around Set.univ).lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain g)))
    {c : GlobalCut A.operation} {c' : GlobalCut A'.operation}
    (h : c.1 ≤ x.operation.lift (F.colourChain.node (n.around Set.univ)))
    (h' : c'.1 ≤ y.operation.lift (F'.colourChain.node (n'.around Set.univ)))
    {φ : A.algebra ⟶ A'.algebra}
    (hφ : x.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain g) = φ ≫ y.map)
    (r : MapOver (X ◁ testHom φ) (cutWhole A' c') (cutWhole A c))
    {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor (hopfGroup k H) Y} {f : X ⊗ testScheme A.algebra ⟶ Y}
    (T : MapOver f (cutWhole A c) P)
    (hT : (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain g) hn).hom ≫
      (discToCut x _ h).hom ≫ T.hom = (discToCut y _ h').hom ≫ r.hom ≫ T.hom) :
    (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain g) hn).hom ≫ (discToCut x _ h).hom =
      (discToCut y _ h').hom ≫ r.hom := by
  have e : ((y.restriction (n'.around Set.univ)).base ≫ nodeι A'.points _) ≫ X ◁ testHom φ =
      functionsTestHom X (ChainPoint.pushDiscHom (RootedChainPoint.Hom.chain g)
        hn.1) ≫ (x.restriction (n.around Set.univ)).base ≫ nodeι A.points _ := by
    refine discToCurve_eq ((y.restriction (n'.around Set.univ)).isDiscToCurve.comp_testHom φ) ?_
    have h₁ := (x.restriction (n.around Set.univ)).isDiscToCurve.functionsTestHom_comp
      (ChainPoint.pushDiscHom (RootedChainPoint.Hom.chain g) hn.1)
    exact hφ ▸ h₁
  exact congrArg MapOver.hom (T.hom_ext_of_comp
    (m := (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain g) hn).compOver
      (discToCut x _ h) rfl)
    (m' := (discToCut y _ h').compOver r e)
    ((Category.assoc _ _ _).trans (hT.trans (Category.assoc _ _ _).symm)))

end Over

/-- The map of algebras under one of roots of chains. -/
def rootBase {c : GlobalCut A.chain.operation} {c' : GlobalCut A'.chain.operation}
    (w : A.rootPoint c ⟶ A'.rootPoint c') : A.chain.algebra ⟶ A'.chain.algebra :=
  w.point.map

/-- The map of bundles under one of roots of chains. -/
def rootTorsor {c : GlobalCut A.chain.operation} {c' : GlobalCut A'.chain.operation}
    (w : A.rootPoint c ⟶ A'.rootPoint c') :
    MapOver (X ◁ testHom (rootBase w)) (cutWhole A'.chain c') (cutWhole A.chain c) :=
  w.point.torsor

/-- **Maps of chains with roots from their first roots and their discs.** -/
theorem existsUnique_rootedHom_of_disc (hχ : IsDetRatio χ) (x : RootedCrossChain χ A F)
    (y : RootedCrossChain χ A' F') [IsIso y.chain.map] (g : F ⟶ F')
    {p : F.point ⟶ F'.point} (hg : RootedColourChain.Hom.point g = p)
    (hF : (colour F.point.chain.operation).isHecke = true)
    (hF' : (colour F'.point.chain.operation).isHecke = true)
    (hρ : (heckeInputs F'.point.chain.operation).Subsingleton)
    (D : RootSet F'.point.chain.operation)
    {o : A.chain.operation ⟶ A'.chain.operation}
    (ho : x.chain.operation.postcomp (RootedColourChain.Hom.operation g) =
      y.chain.operation.precomp o)
    {c : GlobalCut A.chain.operation} {c' : GlobalCut A'.chain.operation}
    (hc : x.chain.operation.lift (F.colourChain.node ((ChainPoint.startNode hF).around Set.univ)) =
      c.1)
    (hc' : y.chain.operation.lift
      (F'.colourChain.node ((ChainPoint.startNode hF').around Set.univ)) = c'.1)
    (hcc : c = c'.lift o) {d : GlobalCut A'.chain.operation} (hd : d ≠ c')
    (hd' : y.chain.operation.lift
      (F'.colourChain.node ((ChainPoint.endNode hF').around Set.univ)) = d.1)
    (hcut : ∀ a : GlobalCut A'.chain.operation, a = c' ∨ a = d)
    (w : A.rootPoint c ⟶ A'.rootPoint c')
    (hp : ∀ i, A'.chain.points i =
      testHom (rootBase w) ≫ A.chain.points (ModuleOperation.labelMap o i))
    (hφ : x.chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain p) =
      rootBase w ≫ y.chain.map)
    (hn : (ChainPoint.startNode hF).around Set.univ ≤ ((ChainPoint.startNode hF').around
      Set.univ).lift (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain p)))
    (hr : (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain p) (L := Set.univ)
        (L' := Set.univ) (n := ChainPoint.startNode hF) (n' := ChainPoint.startNode hF') hn).hom ≫
        (discToCut x.chain _ hc.ge).hom = (discToCut y.chain _ hc'.ge).hom ≫ (rootTorsor w).hom) :
    ∃! ψ : A ⟶ A', (RootedGlobalChain.Hom.chain ψ).operation = o ∧
      (∀ h, RootedGlobalChain.Hom.root ψ h = w) ∧ y.precomp ψ hχ = x.postcomp hχ g := by
  subst hg
  have hb : y.chain.cutBefore D = c' := Subtype.ext ((congrArg
    (fun n => y.chain.operation.lift (F'.colourChain.node n))
      (before_eq_startNode hρ D hF')).trans hc')
  have ha : y.chain.cutAfter D = d := Subtype.ext ((congrArg
    (fun n => y.chain.operation.lift (F'.colourChain.node n))
      (after_eq_endNode hρ D hF')).trans hd')
  have h₀ := (x.chain.operation.lift_postcomp (RootedColourChain.Hom.operation g)
    (F'.colourChain.node ((ChainPoint.startNode hF').around Set.univ))).trans
      (congrArg x.chain.operation.lift (ColourChain.node_lift (RootedColourChain.Hom.colourChain g)
        ((ChainPoint.startNode hF').around Set.univ)).symm)
  obtain ⟨f, rfl, hf, hf', hft⟩ := exists_chainHom_of_start y.chain
    (x.chain.postcomp (RootedColourChain.Hom.colourChain g)) hF' ho hφ hp
    (m₀ := (ChainPoint.startNode hF').around Set.univ)
    (m₁ := (ChainPoint.endNode hF').around Set.univ)
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩ rfl rfl rfl hc' hcc
    (fun a => (hcut a).imp id fun h => (congrArg Subtype.val h).trans hd'.symm) (rootTorsor w)
    hc'.ge (hc.ge.trans ((x.chain.operation.lift_mono (F.colourChain.node_mono hn)
      (F.colourChain.node_support_nonempty (Set.univ_nonempty.image _))).trans h₀.ge))
    (hr.symm.trans (pushTorsor_discToCut x.chain g hn Set.univ_nonempty hc.ge _))
  subst hcc
  have hw : w.point = GlobalChain.cutMap f le_rfl := by
    exact BunPoint.Hom.ext hf.symm (hft le_rfl).symm
  subst hb ha
  obtain ⟨ψ, ⟨h₁, h₂, h₃⟩, hψ⟩ := existsUnique_rootedHom_of_cross hχ y (x.postcomp hχ g) f hf'
    (fun E => (LocalHecke.subsingleton_rootSet hρ).elim E D) hcut hd w hw
  refine ⟨ψ, ⟨congrArg _ h₁, h₂, h₃⟩, fun ψ' ⟨h₁', h₂', h₃'⟩ => hψ ψ' ⟨?_, h₂', h₃'⟩⟩
  have h₄ := congrArg (GlobalCut.lift · (y.chain.cutBefore D)) h₁'.symm
  exact chainHom_ext_cut h₁' (congrArg Subtype.val h₄).le le_rfl
    ((RootedGlobalChain.Hom.root_point ψ' h₄).symm.trans
      ((congrArg SquareRootPoint.Hom.point (h₂' h₄)).trans hw))

end SatakeTheory.CoarseFunctor

end
