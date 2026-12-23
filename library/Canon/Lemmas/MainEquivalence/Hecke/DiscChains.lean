import Canon.Lemmas.MainEquivalence.Hecke.MatchedRestrictions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CrossFromCuts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc

/-!
# Chains whose modifications agree near their points

Let one colour act in two chains on the curve, and let a map of the restrictions of their first and
last bundles to the disc around the labels of the colour keep the modifications.  If the second
chain maps to a chain on discs with these labels, so does the first one.

## Main results

* `SatakeTheory.MainEquivalence.matches_discToCut`: the bundles on the disc match.
* `SatakeTheory.MainEquivalence.exists_crossChain_of_restriction`: the first chain maps to the chain
  on discs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsSpectral (discToCurve_eq)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor
open SatakeTheory.Tori (restrict_nodeToCut)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]
  {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}

section Target

variable {d c : GlobalCut A.operation} {N : GlobalNode A.operation}
  {l : ULift.{u} ι → Fin A.operation.tgt.size} {hd : d.1 ≤ N} {hc : c.1 ≤ N}
  {hl : N.punctured ⊆ Set.range l}
  {φ : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)}
  (f : CrossChain A B) (hf : ∀ i, f.operation.labelMap (φ i) = l ⟨i⟩)

include hf

omit [IsAlgClosed k] [Fintype ι] in
/-- The points on the disc are those of the modification. -/
theorem points_label (i : ι) :
    B.chain.points (B.label (φ i)) = testHom f.map ≫ A.points (l ⟨i⟩) := by
  rw [f.points_eq, hf]

omit [IsAlgClosed k] in
/-- The maps between the discs. -/
theorem exists_tupleDisc_hom (hφ : Function.Surjective φ) (hb : Function.Surjective B.label)
    (N : ChainNode B.chain.operation) {t : Set ι} (ht : ∀ j ∈ t, B.label (φ j) ∈ N.punctured) :
    ∃ g : tupleDisc ((fun i => A.points (l i)) ∘ ULift.up) t ⟶ N.disc B.chain.points,
      g.map = f.map := by
  refine ⟨⟨f.map, fun q hq => ?_, fun p hp => ?_⟩, rfl⟩
  · obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := hb i
    obtain ⟨j, rfl⟩ := hφ i
    exact ⟨A.points (l ⟨j⟩), by simp, (points_label f hf j).symm⟩
  · obtain ⟨j, hj, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨_, ht j hj, points_label f hf j⟩)

omit hf in
/-- The maps between the discs are over the curve. -/
theorem tupleDiscToCurve_eq {n : ChainNode B.chain.operation}
    {g : tupleDisc ((fun i => A.points (l i)) ∘ ULift.up) ∅ ⟶ n.disc B.chain.points}
    (hg : g.map = f.map) :
    functionsTestHom X g ≫ tupleDiscToCurve (fun i => A.points (l i)) =
      (f.restriction n).base ≫ nodeι A.points _ := by
  have h := (isDiscToCurve_tupleDiscToCurve fun i => A.points (l i)).functionsTestHom_comp g
  rw [Category.id_comp, hg] at h
  exact discToCurve_eq h (f.restriction n).isDiscToCurve

omit hf in
/-- The maps between the punctured discs are over the curve. -/
theorem tuplePuncturedToCurve_eq {n : ChainNode B.chain.operation}
    {g : tupleDisc ((fun i => A.points (l i)) ∘ ULift.up) ∅ ⟶ n.disc B.chain.points}
    (hg : g.map = f.map)
    {g' : tupleDisc ((fun i => A.points (l i)) ∘ ULift.up) Set.univ ⟶ n.disc B.chain.points}
    (hg' : g'.map = f.map) :
    (functionsTestHom X g' ≫ tuplePuncturedToCurve (fun i => A.points (l i))) ≫
      graphsComplementι (fun i => A.points (l i)) = (f.restriction n).base ≫ nodeι A.points _ := by
  have h : functionsTestHom X g' ≫ tuplePuncture ((fun i => A.points (l i)) ∘ ULift.up) =
      functionsTestHom X g :=
    ChainPoint.functionsTestHom_comp _ g' g ((Category.id_comp _).trans (hg'.trans hg.symm))
  rw [← tupleDiscToCurve_eq f hg, ← h]
  exact (Category.assoc _ _ _).trans ((congrArg (functionsTestHom X g' ≫ ·)
    (tuplePuncturedToCurve_ι fun i => A.points (l i))).trans (Category.assoc _ _ _).symm)

omit [IsAlgClosed k] hf in
/-- **The first and the last bundle on a disc match** along the modification. -/
theorem matches_discToCut {n : ChainNode B.chain.operation}
    (hn : N ≤ f.operation.lift (B.node n))
    {z : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.chain.points)) ⟶
      graphsComplement fun i => A.points (l i)}
    (hz : z ≫ graphsComplementι (fun i => A.points (l i)) =
      (f.restriction n).base ≫ nodeι A.points _) :
    Matches (HeckePoint.modification (chainPoint hd hc hl)) (discToCut f n (hd.trans hn))
      (discToCut f n (hc.trans hn)) z hz := by
  have h : (f.restriction n).base ≫ GlobalNode.restrictDomain A.points hn =
      z ≫ complementToNode A.points hl := by
    refine graphsComplement.hom_ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (restrictDomain_nodeι A.points hn)).trans (hz.symm.trans ?_)))
    exact (congrArg (z ≫ ·) (complementToNode_ι A.points hl).symm).trans (Category.assoc _ _ _).symm
  refine matches_commonIso_iff.2
    ⟨(f.restriction n).torsor.compOver (A.restrict hn) h, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (restrict_nodeToCut hd hn))
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (restrict_nodeToCut hc hn))

end Target

section Source

variable {d c : GlobalCut A.operation} {N : GlobalNode A.operation}
  {l : ULift.{u} ι → Fin A.operation.tgt.size} {hd : d.1 ≤ N} {hc : c.1 ≤ N}
  {hl : N.punctured ⊆ Set.range l}
  {d' c' : GlobalCut A'.operation} {N' : GlobalNode A'.operation}
  {l' : ULift.{u} ι → Fin A'.operation.tgt.size} {hd' : d'.1 ≤ N'} {hc' : c'.1 ≤ N'}
  {hl' : N'.punctured ⊆ Set.range l'}
  {φ : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)}
  {ψ : A.algebra ⟶ A'.algebra}
  {hx : ∀ i : ι, A'.points (l' ⟨i⟩) = testHom ψ ≫ A.points (l ⟨i⟩)}
  {p : MapOver (tupleDiscMap (x := (fun i => A.points (l i)) ∘ ULift.up)
      (x' := (fun i => A'.points (l' i)) ∘ ULift.up) ψ hx ∅)
    ((cutWhole A' d').pullback (tupleDiscToCurve fun i => A'.points (l' i)))
    ((cutWhole A d).pullback (tupleDiscToCurve fun i => A.points (l i)))}
  {q : MapOver (tupleDiscMap (x := (fun i => A.points (l i)) ∘ ULift.up)
      (x' := (fun i => A'.points (l' i)) ∘ ULift.up) ψ hx ∅)
    ((cutWhole A' c').pullback (tupleDiscToCurve fun i => A'.points (l' i)))
    ((cutWhole A c).pullback (tupleDiscToCurve fun i => A.points (l i)))}

/-- A chain whose bundles map to those of a chain that maps to one on discs, on the disc around its
points and compatibly with the modifications, maps to it, too. -/
theorem exists_crossChain_of_viaDisc
    (hpq : (MapOver.ofPullback (cutWhole A' d') _).pullIso (.ofPullback (cutWhole A' c') _)
        (tuplePuncturedToCurve fun i => A'.points (l' i))
        (tuplePuncturedToCurve_ι fun i => A'.points (l' i)) (chainPoint hd' hc' hl').modification =
      p.pullIso q (tupleDiscMap (x := (fun i => A.points (l i)) ∘ ULift.up)
          (x' := (fun i => A'.points (l' i)) ∘ ULift.up) ψ hx Set.univ) (tupleDiscMap_puncture ψ hx)
        ((MapOver.ofPullback (cutWhole A d) _).pullIso (.ofPullback (cutWhole A c) _)
          (tuplePuncturedToCurve fun i => A.points (l i))
          (tuplePuncturedToCurve_ι fun i => A.points (l i)) (chainPoint hd hc hl).modification))
    (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    {c₀ c₁ : ChainNode B.chain.operation}
    (h₀₁ : ∀ c : ChainNode B.chain.operation, aroundAll c ∅ = aroundAll c₀ ∅ ∨
      aroundAll c ∅ = aroundAll c₁ ∅)
    (hφ : Function.Surjective φ) (hb : Function.Surjective B.label)
    {o : CrossMap A.operation B.operation} (ho : ∀ i, o.labelMap (φ i) = l ⟨i⟩)
    (f : CrossChain A' B) (hf : ∀ i, f.operation.labelMap (φ i) = l' ⟨i⟩)
    (ho₀ : o.lift (B.node (aroundAll c₀ ∅)) = d.1) (ho₁ : o.lift (B.node (aroundAll c₁ ∅)) = c.1)
    (ho₂ : o.lift (B.node (topNode hB)) = N)
    (hf₀ : f.operation.lift (B.node (aroundAll c₀ ∅)) = d'.1)
    (hf₁ : f.operation.lift (B.node (aroundAll c₁ ∅)) = c'.1)
    (hf₂ : f.operation.lift (B.node (topNode hB)) = N') :
    ∃ g : CrossChain A B, g.operation = o ∧ g.map = ψ ≫ f.map := by
  have hp : ∀ i, B.chain.points (B.label i) =
      testHom (ψ ≫ f.map) ≫ A.points (o.labelMap i) := fun i => by
    obtain ⟨j, rfl⟩ := hφ i
    rw [points_label f hf, ho, PuncturedDiscData.testHom_comp, Category.assoc, hx]
  obtain ⟨δ₀, hδ₀⟩ := exists_tupleDisc_hom f hf hφ hb (aroundAll c₀ ∅) (t := ∅) fun _ h => h.elim
  obtain ⟨δ₁, hδ₁⟩ := exists_tupleDisc_hom f hf hφ hb (aroundAll c₁ ∅) (t := ∅) fun _ h => h.elim
  obtain ⟨δ₂, hδ₂⟩ := exists_tupleDisc_hom f hf hφ hb (topNode hB) (t := ∅) fun _ h => h.elim
  obtain ⟨δ, hδ⟩ := exists_tupleDisc_hom f hf hφ hb (topNode hB) (t := Set.univ)
    fun _ _ => Set.mem_univ _
  have hz := tuplePuncturedToCurve_eq f hδ₂ hδ
  obtain ⟨z, hz', hm⟩ :=
    (matches_discToCut f (hd := hd') (hc := hc') (hl := hl') hf₂.ge hz).viaDisc (hβ := hpq)
      (g := δ₂) (g' := δ) (hδ.trans hδ₂.symm) (hf := tupleDiscToCurve_eq f hδ₂)
  obtain ⟨w, hw₀, hw₁⟩ := matches_commonIso_iff.1 hm
  have hj : IsDiscToCurve ((topNode hB).disc B.chain.points) (ψ ≫ f.map)
      ((z ≫ complementToNode A.points hl) ≫ nodeι A.points N) := by
    have e : (z ≫ complementToNode A.points hl) ≫ nodeι A.points N = discVia hx δ₂ :=
      (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (complementToNode_ι A.points hl)).trans hz')
    rw [e, ← hδ₂]
    exact isDiscToCurve_discVia δ₂
  have hi₀ := isDiscToCurve_discVia (x := fun i => A.points (l i)) (hx := hx) δ₀
  have hi₁ := isDiscToCurve_discVia (x := fun i => A.points (l i)) (hx := hx) δ₁
  rw [hδ₀] at hi₀
  rw [hδ₁] at hi₁
  have hr : ∀ {c : ChainNode B.chain.operation} {E : GlobalCut A'.operation}
      (h : E.1 ≤ f.operation.lift (B.node (aroundAll c ∅)))
      (h' : E.1 ≤ f.operation.lift (B.node (topNode hB))),
      (B.chain.restrict (le_topNode hB c ∅)).hom ≫ (discToCut f (aroundAll c ∅) h).hom =
        (discToCut f (topNode hB) h').hom := by
    intro c E h h'
    rw [discToCut_hom, discToCut_hom, ← Category.assoc,
      f.naturality (le_topNode hB c ∅) ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩, Category.assoc,
      restrict_nodeToCut]
  have hs := comp_viaDisc p (r := ChainNode.discHom B.chain.disjoint (le_topNode hB c₀ ∅))
    (g := δ₀) (g' := δ₂) ((Category.comp_id _).trans (hδ₀.trans hδ₂.symm))
    (B.chain.restrict (le_topNode hB c₀ ∅)) (tupleDiscToCurve_eq f hδ₀)
    (tupleDiscToCurve_eq f hδ₂) (hr hf₀.ge (hd'.trans hf₂.ge))
  have ht := comp_viaDisc q (r := ChainNode.discHom B.chain.disjoint (le_topNode hB c₁ ∅))
    (g := δ₁) (g' := δ₂) ((Category.comp_id _).trans (hδ₁.trans hδ₂.symm))
    (B.chain.restrict (le_topNode hB c₁ ∅)) (tupleDiscToCurve_eq f hδ₁)
    (tupleDiscToCurve_eq f hδ₂) (hr hf₁.ge (hc'.trans hf₂.ge))
  obtain ⟨g, hg, hg', -⟩ := exists_crossChain_of_maps hp hB (nodeToCut hd) (nodeToCut hc)
    (nodeToCut ho₀.ge) (nodeToCut ho₁.ge) (A.restrict ho₂.ge)
    (viaDisc p δ₀ (discToCut f (aroundAll c₀ ∅) hf₀.ge) (tupleDiscToCurve_eq f hδ₀))
    (viaDisc q δ₁ (discToCut f (aroundAll c₁ ∅) hf₁.ge) (tupleDiscToCurve_eq f hδ₁)) w h₀₁ hi₀ hi₁
    hj (fun h => (restrict_nodeToCut ho₀.ge h).trans (restrict_nodeToCut hd ho₂.ge).symm)
    (fun h => (restrict_nodeToCut ho₁.ge h).trans (restrict_nodeToCut hc ho₂.ge).symm)
    (restrictDomain_nodeι A.points ho₂.ge) (hs.trans hw₀.symm) (ht.trans hw₁.symm)
  exact ⟨g, hg, hg'⟩

/-- **A chain whose modification agrees near its points** with that of a chain that maps to one on
discs maps to it, too. -/
theorem exists_crossChain_of_restriction
    (m : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl))
      (HeckePoint.toLocal (chainPoint hd' hc' hl')))
    (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    {c₀ c₁ : ChainNode B.chain.operation}
    (h₀₁ : ∀ c : ChainNode B.chain.operation, aroundAll c ∅ = aroundAll c₀ ∅ ∨
      aroundAll c ∅ = aroundAll c₁ ∅)
    (hφ : Function.Surjective φ) (hb : Function.Surjective B.label)
    {o : CrossMap A.operation B.operation} (ho : ∀ i, o.labelMap (φ i) = l ⟨i⟩)
    (f : CrossChain A' B) (hf : ∀ i, f.operation.labelMap (φ i) = l' ⟨i⟩)
    (ho₀ : o.lift (B.node (aroundAll c₀ ∅)) = d.1) (ho₁ : o.lift (B.node (aroundAll c₁ ∅)) = c.1)
    (ho₂ : o.lift (B.node (topNode hB)) = N)
    (hf₀ : f.operation.lift (B.node (aroundAll c₀ ∅)) = d'.1)
    (hf₁ : f.operation.lift (B.node (aroundAll c₁ ∅)) = c'.1)
    (hf₂ : f.operation.lift (B.node (topNode hB)) = N') :
    ∃ g : CrossChain A B, g.operation = o ∧ g.map = m.map ≫ f.map :=
  exists_crossChain_of_viaDisc (l := l) (l' := l') (ψ := m.map) (hx := m.points_eq)
    (p := m.source) (q := m.target) m.modification_eq hB h₀₁ hφ hb ho f hf ho₀ ho₁ ho₂ hf₀ hf₁ hf₂

end Source

end SatakeTheory.MainEquivalence

end
