import Canon.Lemmas.MainEquivalence.Hecke.ChainClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc

/-!
# Classes of a modification on the curve and on a disc

Let a chain of modifications on the curve map to one on discs, so that its bundles at two cuts go to
those before and after the modifications on the discs.  At a point of the discs, the two bundles on
the curve have the same class as those on the discs.

## Main results

* `SatakeTheory.MainEquivalence.HasRelativeClass.of_commonIso`: torsors with a common part.
* `SatakeTheory.MainEquivalence.HasCurveClass.hasDiscClass`: the class on the disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open SatakeTheory.PointFibre (puncture allPunctured)
open SatakeTheory.Tori (restrict_nodeToCut)

namespace SatakeTheory.MainEquivalence

section Common

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {D Y U V W : Over S} {T : SchemeTorsor G D}
  {P Q : SchemeTorsor G Y} {b c : D ⟶ Y}

/-- Classes along the isomorphism of two torsors under a common one are those along the latter. -/
theorem HasRelativeClass.of_commonIso (s : MapOver b T P) (t : MapOver c T Q) {g : V ⟶ D}
    {j : V ⟶ Y} {hs : g ≫ b = j} {ht : g ≫ c = j} {y z : W ⟶ Y} {v : U ⟶ V} {i : U ⟶ W}
    {a : TrivialisedTorsor.Class G i} (h : HasRelativeClass (P.pullbackFst j)
      ((commonIso s t hs ht).hom.hom ≫ Q.pullbackFst j) y v z a) :
    HasRelativeClass s.hom t.hom y (v ≫ g) z a := by
  obtain ⟨f, t', e, m, hf, ht', h₀, h₁, ha⟩ := h
  refine ⟨f, t' ≫ (toCommon s hs).hom, e, m, hf, ?_, ?_, ?_, ha⟩
  · rw [Category.assoc, (toCommon s hs).isPullback.w, reassoc_of% ht']
  · rw [Category.assoc, toCommon_hom, h₀]
  · rw [Category.assoc, ← commonIso_hom s t hs ht, h₁]

end Common

section Cross

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A : GlobalChain.{u, u + 1} X G}
  {B : ColourChain.{u, u + 1} X G} (f : CrossChain A B)

/-- A disc in that of a chain maps to the curve through the domain of the chain on the curve. -/
theorem isDiscToCurve_restriction {n : ChainNode B.chain.operation} {D : PuncturedDiscData X}
    (δ : n.disc B.chain.points ⟶ D) : IsDiscToCurve D (f.map ≫ δ.map)
      (functionsTestHom X δ ≫ (f.restriction n).base ≫ nodeι A.points _) :=
  (f.restriction n).isDiscToCurve.functionsTestHom_comp δ

/-- The bundles on discs map compatibly to those on the curve under a common node. -/
theorem restrict_discToCut {n n' : ChainNode B.chain.operation} (h : n ≤ n')
    (hn : n'.support.Nonempty) {N : GlobalNode A.operation} {E : GlobalCut A.operation}
    (hE : E.1 ≤ N) (hN : N ≤ f.operation.lift (B.node n'))
    (h' : E.1 ≤ f.operation.lift (B.node n)) :
    (B.chain.restrict h).hom ≫ (discToCut f n h').hom =
      ((f.restriction n').torsor.comp (A.restrict hN)).hom ≫ (nodeToCut hE).hom := by
  rw [discToCut_hom, ← Category.assoc, f.naturality h hn, Category.assoc, restrict_nodeToCut]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (restrict_nodeToCut hE hN))).symm

end Cross

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The class of a modification on the curve** is that of its disc. -/
theorem HasCurveClass.hasDiscClass {I : Type u} [Fintype I]
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
    (f : CrossChain A B) (hB : (colour B.chain.operation).isHecke = true)
    {d c : GlobalCut A.operation} {N : GlobalNode A.operation} {l : I → Fin A.operation.tgt.size}
    {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l}
    (h₀ : f.operation.lift (B.node (aroundAll (ChainPoint.startNode hB) ∅)) = d.1)
    (h₁ : f.operation.lift (B.node (aroundAll (ChainPoint.endNode hB) ∅)) = c.1)
    (h₂ : f.operation.lift (B.node (topNode hB)) = N) {R : CommAlgCat.{u} k}
    {φ : B.chain.algebra ⟶ R} {ψ : A.algebra ⟶ R} (hφ : f.map ≫ φ = ψ) {x : testScheme R ⟶ X}
    (z : (topNode hB).disc B.chain.points ⟶ allPunctured (pointDisc x)) (hz : z.map = φ)
    {a : PointClass (hopfGroup k H) x} (h : HasCurveClass (chainPoint hd hc hl) ψ a) :
    HasDiscClass B.chain hB φ a := by
  obtain ⟨y, v, hy, hv, h⟩ := h
  have hdisc (n : ChainNode B.chain.operation) :
      ∃ δ : (aroundAll n ∅).disc B.chain.points ⟶ pointDisc x, δ.map = φ :=
    ⟨⟨φ, fun q hq => hz ▸ z.exists_eq q hq, fun p hp => by
      obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hi.elim⟩, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hdisc (ChainPoint.startNode hB)
  obtain ⟨d₁, hd₁⟩ := hdisc (ChainPoint.endNode hB)
  refine ⟨d₀, z, d₁, ⟨hd₀, hz, hd₁⟩, ?_⟩
  have hi {n : ChainNode B.chain.operation}
      {δ : (aroundAll n ∅).disc B.chain.points ⟶ pointDisc x} (hδ : δ.map = φ) :
      functionsTestHom X z ≫
        functionsTestHom X (ChainNode.discHom B.chain.disjoint (le_topNode hB n ∅)) =
          functionsTestHom X (puncture (pointDisc x)) ≫ functionsTestHom X δ := by
    have e : (ChainNode.discHom B.chain.disjoint (le_topNode hB n ∅)).map ≫ z.map =
        (δ ≫ puncture (pointDisc x)).map := by
      rw [hz]
      exact (Category.id_comp _).trans (hδ.symm.trans (Category.comp_id _).symm)
    exact (ChainPoint.functionsTestHom_comp _ _ (δ ≫ puncture (pointDisc x)) e).trans
      (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm
  -- the maps of the disc at the point to the curve
  have hy' {n : ChainNode B.chain.operation}
      {δ : (aroundAll n ∅).disc B.chain.points ⟶ pointDisc x} (hδ : δ.map = φ) :
      y = functionsTestHom X δ ≫ (f.restriction (aroundAll n ∅)).base ≫ nodeι A.points _ := by
    have h := isDiscToCurve_restriction f δ
    rw [hδ, hφ] at h
    exact discToCurve_eq hy h
  have hv' : v ≫ complementToNode A.points hl = functionsTestHom X z ≫
      (f.restriction (topNode hB)).base ≫ GlobalNode.restrictDomain A.points h₂.ge := by
    have h := isDiscToCurve_restriction f z
    have h' := hy.functionsTestHom_comp (puncture (pointDisc x))
    rw [hz, hφ] at h
    refine graphsComplement.hom_ext (Eq.trans ?_ ((discToCurve_eq h' ((congrArg
      (IsDiscToCurve _ · _) (Category.comp_id ψ)).mpr h)).trans ?_))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (v ≫ ·) (complementToNode_ι A.points hl)).trans hv)
    · exact ((Category.assoc _ _ _).trans (congrArg (functionsTestHom X z ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (restrictDomain_nodeι A.points h₂.ge))))).symm
  have hn : (topNode hB).support.Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩
  have h' := HasRelativeClass.of_commonIso _ _ h
  refine (hasRelativeClass_iff_of_mapOver (p := (nodeToCut hd).hom) (q := (nodeToCut hc).hom)
    (discToCut f _ h₀.ge) ((f.restriction (topNode hB)).torsor.comp (A.restrict h₂.ge))
    (discToCut f _ h₁.ge) (restrict_discToCut f _ hn hd h₂.ge h₀.ge)
    (restrict_discToCut f _ hn hc h₂.ge h₁.ge)
    (B.chain.restrict (le_topNode hB _ ∅)).isPullback.w
    (B.chain.restrict (le_topNode hB _ ∅)).isPullback.w (hi hd₀) (hi hd₁)).1 ?_
  rwa [← hy' hd₀, ← hy' hd₁, ← hv']

end SatakeTheory.MainEquivalence

end
