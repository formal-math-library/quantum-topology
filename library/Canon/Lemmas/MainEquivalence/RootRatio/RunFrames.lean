import Canon.Lemmas.LanglandsTheory.DetRatio.RunClassBase
import Canon.Lemmas.MainEquivalence.RootRatio.DiscMultiples
import Canon.Lemmas.MainEquivalence.RootRatio.RunScalars

/-!
# Frames along a step on the disc square of a run

For a chain with one label the sections of the bundle of a representation at a node are those on the
disc of the side of the node in the disc square of a run.  In these terms the lattices of two sides
are the multiples of the sections at the first, and a frame along a step is a frame on the square.

## Main definitions

* `MainEquivalence.RootRatio.runSection`: a section at a node as one on the disc of its side.

## Main results

* `MainEquivalence.RootRatio.nodeGlobal_mem_partners`, `nodeGlobal_mem_image_iff`: partners, and the
  lattice of two sides.
* `MainEquivalence.RootRatio.isLattice_of_deepRange_le`: two sides make a lattice.
* `MainEquivalence.RootRatio.isFrame_of_isBasisModulo`: frames along a step are frames.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

section Nodes

variable {ρ : FactorisationOperation.{w}} (hρ : (colour ρ).isHecke = true) {L : Set (Label ρ)}

/-- A node around all labels restricts to the one with all of them punctured. -/
theorem around_le_topNode (hL : L = Set.univ) (n : ChainNode ρ) : n.around L ≤ topNode hρ := by
  subst hL
  exact le_topNode hρ n ∅

/-- Nodes with all labels punctured restrict to each other. -/
theorem offPoints_le_topNode (hL : L = Set.univ) (n : ChainNode ρ) :
    n.offPoints L ≤ topNode hρ := by
  subst hL
  exact ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩

/-- Nodes with all labels punctured restrict to each other. -/
theorem topNode_le_offPoints (hL : L = Set.univ) (n : ChainNode ρ) :
    topNode hρ ≤ n.offPoints L := by
  subst hL
  exact ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩

end Nodes

section Disc

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {H : Type u}
  [CommRing H] [HopfAlgebra k H] {V : FDComod.{u, u} k H} {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))}

/-- A section of the bundle of a representation on a disc as a global section. -/
def globalSection (s : BundleSections V D P) : Γ(P.associatedBundle V, ⊤) :=
  s

/-- The section of a sum. -/
theorem globalSection_add (s t : BundleSections V D P) :
    globalSection (s + t) = globalSection s + globalSection t :=
  rfl

/-- The section of a multiple. -/
theorem globalSection_smul (a : (functionsFunctor.obj D : Type u)) (s : BundleSections V D P) :
    globalSection (a • s) = DiscSections.globalHom D a • globalSection s :=
  rfl

/-- Every global section is one of exactly one section on the disc. -/
theorem bijective_globalSection :
    Function.Bijective (globalSection : BundleSections V D P → Γ(P.associatedBundle V, ⊤)) :=
  ⟨fun _ _ e => e, fun x => ⟨x, rfl⟩⟩

/-- Restriction of sections of bundles is their inverse image. -/
theorem globalSection_pullback {g : D ⟶ D'}
    (e : MapOver (testHom (functionsFunctor.map g)) P' P) (s : BundleSections V D P) :
    globalSection (BundleSections.pullback g e s) =
      comparisonHom e V (le_top : (⊤ : Scheme.Opens _) ≤ ⊤) (globalSection s) :=
  (comparisonHom_le_rfl e V ⊤ (globalSection s)).symm

end Disc

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (Label B.chain.operation)} {n n' n₀ : ChainNode B.chain.operation} {hL : L.Nonempty}
  {V : FDComod.{u, u} k H}

/-- A section at a node as a global section on the disc of the side of the node. -/
def nodeGlobal (hL : L.Nonempty) (h : ChainNode.AgreesOff n n₀ L)
    (s : BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L))) :
    Γ((runSide f hL h).Q.associatedBundle V, (⊤ : (runDiscSquare f L n₀).D.left.Opens)) :=
  globalSection (D := B.chain.discOn L) (P := (runSide f hL h).Q) s

variable (h : ChainNode.AgreesOff n n₀ L)

/-- The section of a sum. -/
theorem nodeGlobal_add (s t : BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L))) :
    nodeGlobal f hL h (s + t) = nodeGlobal f hL h s + nodeGlobal f hL h t :=
  globalSection_add (D := B.chain.discOn L) (P := (runSide f hL h).Q) s t

/-- The section of a multiple. -/
theorem nodeGlobal_smul (a : (functionsFunctor.obj (B.chain.discOn L) : Type u))
    (x : BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L))) :
    nodeGlobal f hL h (a • x) = runFunctions f L n₀ a • nodeGlobal f hL h x :=
  globalSection_smul (D := B.chain.discOn L) (P := (runSide f hL h).Q) a x

/-- A section is determined by its global section. -/
theorem injective_nodeGlobal : Function.Injective (nodeGlobal (V := V) f hL h) :=
  (bijective_globalSection (D := B.chain.discOn L) (P := (runSide f hL h).Q)).1

/-- Every section on the disc is one at the node. -/
theorem surjective_nodeGlobal : Function.Surjective (nodeGlobal (V := V) f hL h) :=
  (bijective_globalSection (D := B.chain.discOn L) (P := (runSide f hL h).Q)).2

/-- The section on the disc over the whole base. -/
def runSection (hL : L.Nonempty) (h : ChainNode.AgreesOff n n₀ L)
    (s : BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L))) :
    SideSections (runSide f hL h) V :=
  nodeGlobal f hL h s

variable (hB : (colour B.chain.operation).isHecke = true) (hLu : L = Set.univ)
  (h' : ChainNode.AgreesOff n' n₀ L)

/-- Partners are the sections that agree off the points. -/
theorem nodeGlobal_mem_partners (s : NodeBundle B.chain V (n.around L))
    (t : NodeBundle B.chain V (n'.around L)) :
    (nodeGlobal f hL h s, nodeGlobal f hL h' t) ∈ partners (runSide f hL h).d (runSide f hL h').d
        V (⊤ : (runDiscSquare f L n₀).D.left.Opens) ↔
      bundleRestrict (around_le_topNode hB hLu n) s =
        bundleRestrict (around_le_topNode hB hLu n') t := by
  have e₀ := globalSection_pullback (D := B.chain.discOn L) (P := (runSide f hL h).Q)
    (D' := punctureAll (runDisc B.chain L)) (P' := (runDiscSquare f L n₀).Q₀)
    (g := ChainNode.discHom B.chain.disjoint h.around_le) (runSide f hL h).d s
  have e₁ := globalSection_pullback (D := B.chain.discOn L) (P := (runSide f hL h').Q)
    (D' := punctureAll (runDisc B.chain L)) (P' := (runDiscSquare f L n₀).Q₀)
    (g := ChainNode.discHom B.chain.disjoint h'.around_le) (runSide f hL h').d t
  have e : bundleRestrict h.around_le s = bundleRestrict h'.around_le t ↔
      bundleRestrict (around_le_topNode hB hLu n) s =
        bundleRestrict (around_le_topNode hB hLu n') t := by
    constructor
    · intro e
      rw [← bundleRestrict_bundleRestrict h.around_le (offPoints_le_topNode hB hLu n₀), e,
        bundleRestrict_bundleRestrict]
    · intro e
      rw [← bundleRestrict_bundleRestrict (around_le_topNode hB hLu n)
        (topNode_le_offPoints hB hLu n₀), e, bundleRestrict_bundleRestrict]
  rw [← e, mem_partners]
  exact ⟨fun e => e₀.trans (e.trans e₁.symm), fun e => e₀.symm.trans (e.trans e₁)⟩

/-- Multiples by a power of the ideal of the points on the disc of a side. -/
theorem nodeGlobal_mem_multiples_iff (e : ℕ)
    (s : BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L))) :
    nodeGlobal f hL h s ∈ multiples (runSide f hL h) V e ↔
      s ∈ B.chain.graphsSumIdeal L ^ e • (⊤ : Submodule
        (functionsFunctor.obj (B.chain.discOn L) : Type u)
        (BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L)))) :=
  mem_multiples_iff (runFunctions f L n₀) (surjective_runFunctions f)
    ⟨injective_nodeGlobal f h, surjective_nodeGlobal f h⟩ (nodeGlobal_add f h) (nodeGlobal_smul f h)
    (ideal_comap_runDiscSquare_pow f e) s

/-- The lattice of two sides are the multiples of the sections of the first. -/
theorem nodeGlobal_mem_image_iff (e : ℕ) (t : NodeBundle B.chain V (n'.around L)) :
    nodeGlobal f hL h' t ∈ (runSide f hL h).image (runSide f hL h') V e
        ⟨(⊤ : (runDiscSquare f L n₀).D.left.Opens), isAffineOpen_top _⟩ ↔
      bundleRestrict (around_le_topNode hB hLu n') t ∈ deepRange V hB n e := by
  subst hLu
  refine mem_image_iff.trans ⟨?_, ?_⟩
  · rintro ⟨x, hs, hst⟩
    obtain ⟨s, rfl⟩ := surjective_nodeGlobal f h x
    exact ⟨s, (nodeGlobal_mem_multiples_iff f h e s).1 hs,
      (nodeGlobal_mem_partners f h hB rfl h' s t).1 hst⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨nodeGlobal f hL h s, (nodeGlobal_mem_multiples_iff f h e s).2 hs,
      (nodeGlobal_mem_partners f h hB rfl h' s t).2 hst⟩

include hLu in
/-- **Two sides make a lattice** when multiples of the sections of the first are sections of the
second, and contain multiples of these. -/
theorem isLattice_of_deepRange_le {e e' : ℕ} (h₁ : deepRange V hB n e ≤ bundleRange V hB n')
    (h₂ : deepRange V hB n' e' ≤ deepRange V hB n e) :
    (runSide f hL h).IsLattice (runSide f hL h') V e e' := by
  subst hLu
  refine isLattice_of_multiples (fun x hs => ?_) fun x ht => ?_
  · obtain ⟨s, rfl⟩ := surjective_nodeGlobal f h x
    obtain ⟨t, ht⟩ := h₁ ⟨s, (nodeGlobal_mem_multiples_iff f h e s).1 hs, rfl⟩
    exact ⟨nodeGlobal f hL h' t, (nodeGlobal_mem_partners f h hB rfl h' s t).2 ht.symm⟩
  · obtain ⟨t, rfl⟩ := surjective_nodeGlobal f h' x
    exact (nodeGlobal_mem_image_iff f h hB rfl h' e t).2
      (h₂ ⟨t, (nodeGlobal_mem_multiples_iff f h' e' t).1 ht, rfl⟩)

/-- The algebra of the discs as functions on the disc. -/
theorem discParam_runDiscSquare (a : B.chain.algebra) :
    discParam (runDiscSquare f L n₀) a =
      runFunctions f L n₀ ((runDisc B.chain L).baseHom a) := by
  refine Eq.trans (congrArg (discBaseHom (runDiscSquare f L n₀) (runBase B)) ?_)
    (discBaseHom_runParamHom f L n₀ a)
  exact ConcreteCategory.congr_hom ((testScheme B.chain.algebra).left.presheaf.map_id _) _

/-- The sections on the disc are linear over the algebra. -/
theorem runSection_smul (a : B.chain.algebra) (s : NodeBundle B.chain V (n.around L)) :
    runSection f hL h (a • s) = discParam (runDiscSquare f L n₀) a • runSection f hL h s :=
  (nodeGlobal_smul f (hL := hL) h ((runDisc B.chain L).baseHom a) s).trans
    (congrArg (fun r : Γ((runDiscSquare f L n₀).D.left, (⊤ : (runDiscSquare f L n₀).D.left.Opens))
      => r • nodeGlobal f hL h s) (discParam_runDiscSquare f a).symm)

/-- **A frame along a step is a frame on the disc square** of the run. -/
theorem isFrame_of_isBasisModulo {e e' p : ℕ} {w : Fin p → NodeBundle B.chain V (n'.around L)}
    (hl : (runSide f hL h).IsLattice (runSide f hL h') V e e')
    (hw : IsBasisModulo (deepRange V hB n e) (bundleRange V hB n')
      fun i => bundleRestrict (around_le_topNode hB hLu n') (w i)) :
    IsFrame (runSide f hL h) e fun i => runSection f hL h' (w i) := by
  refine isFrame_of_existsUnique hl fun x => ?_
  obtain ⟨t, rfl⟩ : ∃ t, runSection f hL h' t = x := surjective_nodeGlobal f h' x
  let φ : NodeBundle B.chain V (n'.around L) →+ SideSections (runSide f hL h') V :=
    { toFun := runSection f hL h'
      map_zero' := rfl
      map_add' := nodeGlobal_add f h' }
  have key (a : Fin p → B.chain.algebra) : runSection f hL h' t - ∑ i,
      discParam (runDiscSquare f L n₀) (a i) • runSection f hL h' (w i) =
        runSection f hL h' (t - ∑ i, a i • w i) := by
    refine ((map_sub φ t _).trans (congrArg (φ t - ·) ((map_sum φ _ _).trans ?_))).symm
    exact Finset.sum_congr rfl fun i _ => runSection_smul f h' (a i) (w i)
  refine (existsUnique_congr fun a => ?_).2 (hw.existsUnique
    (bundleRestrict (around_le_topNode hB hLu n') t) ?_)
  · rw [key]
    refine (nodeGlobal_mem_image_iff f h hB hLu h' e _).trans (Iff.of_eq (congrArg (· ∈ _) ?_))
    rw [map_sub, map_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  · subst hLu
    exact ⟨t, rfl⟩

end MainEquivalence.RootRatio
