import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriTranslates
import Canon.Lemmas.SatakeTheory.SchubertCells.ClosureOrder

/-!
# The paving of the lattice model by Iwahori orbits

The Iwahori orbits of the translations of level `N` are locally closed cells.  The jets of Iwahori
arcs move any closed point of one to any other, so they are strata, and a closed set of classes that
is a union of orbits gives a closed union of strata; a Schubert variety is one.

## Main results

* `SatakeTheory.subset_biUnion_of_closedPoints`: closed points decide inclusions of cells.
* `SatakeTheory.exists_iwahoriStrata`: the strata.
* `SatakeTheory.mem_closure_arcOrbit_of_mem_cell`: closures of orbits are unions of cells.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

open HopfAlgebra TopologicalSpace

open Multiplicative (ofAdd)

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints sectionsAlgebra

/-- In a Jacobson space a locally closed set lies in a finite union of locally closed sets as soon
as its closed points do. -/
theorem subset_biUnion_of_closedPoints {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    {Λ : Type*} (C : Λ → Set T) (hC : ∀ a, IsLocallyClosed (C a)) (s : Finset Λ) :
    ∀ {Z : Set T}, IsLocallyClosed Z → Z ∩ closedPoints T ⊆ ⋃ a ∈ s, C a →
      Z ⊆ ⋃ a ∈ s, C a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Z hZ h x hx
    obtain ⟨y, hy⟩ := nonempty_inter_closedPoints (Z := Z) ⟨x, hx⟩ hZ
    simpa using h hy
  | insert a s _ ih =>
    intro Z hZ h x hx
    obtain ⟨O, K, hO, hK, hOK⟩ := hC a
    simp only [Finset.set_biUnion_insert] at h ⊢
    refine or_iff_not_imp_left.2 fun hxa => ?_
    by_cases hxO : x ∈ O
    · have hxK : x ∉ K := fun hxK => hxa (hOK ▸ ⟨hxO, hxK⟩)
      refine ih (hZ.inter (hO.inter hK.isOpen_compl).isLocallyClosed) (fun y hy => ?_)
        ⟨hx, hxO, hxK⟩
      exact (h ⟨hy.1.1, hy.2⟩).resolve_left fun hya => hy.1.2.2 ((hOK ▸ hya : y ∈ O ∩ K)).2
    · refine ih (hZ.inter hO.isClosed_compl.isLocallyClosed) (fun y hy => ?_) ⟨hx, hxO⟩
      exact (h ⟨hy.1.1, hy.2⟩).resolve_left fun hya => hy.1.2 ((hOK ▸ hya : y ∈ O ∩ K)).1

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}
  {ι : Type u} [Finite ι] {D : HopfAlgebra.CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hev htor in
/-- The classes of a cell are those of the Iwahori orbit of its translation. -/
theorem image_cell_eq_image_iwahori (l : X →+ ℤ) :
    loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l =
      (fun g => loopQuotientPoint k H (CommAlgCat.of k k) (g * P.loopPoint l)) ''
        (D.iwahori b : Set (LoopGroup k H k)) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha, he⟩ := exists_arc_of_mem_cell P hev htor hg
    exact ⟨_, ha, he.symm⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨_, DoubleCoset.mem_doubleCoset.2 ⟨g, hg, 1, one_mem _, ?_⟩, rfl⟩
    simp [HopfAlgebra.CellDatum.iwahoriDatum, HopfAlgebra.BorelTorus.loopPoint_eq_tpow hev htor]

variable (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve)
  (hsurj : Function.Surjective D.torus)
  (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))

include hG hev htor hroot hsurj in
/-- **The Iwahori orbits of level `N` are strata, and cells; closed sets of classes that are
unions of orbits give closed unions of them**, and smaller strata lie in the closures of larger
ones. -/
theorem exists_iwahoriStrata_le :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (m : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)} → ℕ),
      (∀ a, IsCellChart (ρ.latticeAmbient N k) (S.stratum a) (m a)) ∧
      (∀ a, S.stratum a ⊆ cellOpen Fw a.1 N) ∧
      (∀ a, m a + {q : ι × ℕ | (q.2 : ℤ) < a.1 (D.P.root q.1) ∧
          D.IsPosAffine b q.1 q.2}.ncard =
        Fintype.card (Σ j, LatticeSlot Fw a.1 N j × OtherSlot Fw a.1 N j)) ∧
      (∀ a, S.stratum a ∩ closedPoints (ρ.latticeAmbient N k).left =
        ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
          (D.iwahoriDatum b).cell a.1)) ∧
      (∀ a a', a ≤ a' → S.stratum a ⊆ closure (S.stratum a')) ∧
      ∀ s : Set ((loopQuotient k H).obj (CommAlgCat.of k k)), IsClosed s →
        (∀ l, ∀ x ∈ loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l,
          x ∈ s → loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l ⊆ s) →
        ∃ T : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)},
          S.closedUnion T = closure (ρ.levelPoints N s) ∧
          ∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ s := by
  classical
  have := hG.1
  have := LanglandsStatement.jacobsonSpace_latticeAmbient ρ (N := N)
  let Λ := {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}
  have : Finite Λ := (ρ.finite_setOf_isBounded_loopPoint hG P).to_subtype
  have := Fintype.ofFinite Λ
  choose C m hloc hsub hchart hcount hclosed using fun a : Λ =>
    exists_iwahoriCellChart Fw a.1 N D F b hev hroot hG htor a.2
  simp only [← image_cell_eq_image_iwahori P hev htor] at hclosed
  have hmono : ∀ {s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}, s ⊆ t →
      ρ.levelPoints N s ⊆ ρ.levelPoints N t := fun h => Set.image_mono fun _ hg => ⟨hg.1, h hg.2⟩
  have hne : ∀ a, (C a).Nonempty := fun a =>
    (((hclosed a).symm ▸ (levelPoints_cell_nonempty_iff hG P ρ hev htor).2 a.2)).mono
      Set.inter_subset_left
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun a a' hne => by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, ⟨hy, hy'⟩, hyc⟩ := nonempty_inter_closedPoints (Z := C a ∩ C a') ⟨x, hx, hx'⟩
      ((hloc a).inter (hloc a'))
    exact Set.disjoint_left.1
      (disjoint_levelPoints_cell hG P ρ hsurj (fun h => hne (Subtype.ext h)))
      ((hclosed a).subset ⟨hy, hyc⟩) ((hclosed a').subset ⟨hy', hyc⟩)
  have hsubset : ∀ {Z : Set (ρ.latticeAmbient N k).left} {a}, IsLocallyClosed Z →
      Z ∩ closedPoints _ ⊆ C a → Z ⊆ C a := fun {Z a} hZ h => by
    simpa using subset_biUnion_of_closedPoints C hloc {a} hZ (by simpa using h)
  have hall : closure (ρ.levelPoints N Set.univ) ⊆ ⋃ a, C a := by
    have h := subset_biUnion_of_closedPoints C hloc Finset.univ
      (isClosed_closure (s := ρ.levelPoints N Set.univ)).isLocallyClosed ?_
    · simpa using h
    rw [ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_univ,
      levelPoints_univ_eq_iUnion_cells hG P ρ hev htor]
    refine Set.iUnion₂_subset fun l hl x hx => ?_
    exact Set.mem_biUnion (Finset.mem_univ (⟨l, hl⟩ : Λ)) ((hclosed ⟨l, hl⟩).superset hx).1
  have hcover : ∀ a, closure (C a) ⊆ ⋃ a', C a' := fun a =>
    (closure_minimal (fun x hx => by
      obtain ⟨O, K, hO, hK, hOK⟩ := hloc a
      by_contra hxu
      obtain ⟨y, ⟨hy, hyu⟩, hyc⟩ := nonempty_inter_closedPoints
        (Z := C a ∩ (closure (ρ.levelPoints N Set.univ))ᶜ) ⟨x, hx, hxu⟩
        ((hloc a).inter isClosed_closure.isOpen_compl.isLocallyClosed)
      exact hyu (subset_closure (hmono (Set.subset_univ _)
        ((hclosed a).subset ⟨hy, hyc⟩)))) isClosed_closure).trans hall
  have hmeet : ∀ a a', (closure (C a) ∩ C a').Nonempty → C a' ⊆ closure (C a) := fun a a' =>
    subset_closure_of_transitive (hloc a') fun x hx y hy => by
      obtain ⟨e, he, hcell⟩ := exists_homeomorph_of_mem_cell hG P ρ hev htor
        ((hclosed a').subset hx) ((hclosed a').subset hy)
      refine ⟨e, ?_, he⟩
      rw [e.image_eq_preimage_symm]
      refine hsubset ((hloc a).preimage e.symm.continuous) ?_
      rintro z ⟨hz, hzc⟩
      have hzc' : e.symm z ∈ closedPoints (ρ.latticeAmbient N k).left := by
        rw [mem_closedPoints_iff] at hzc ⊢
        simpa using e.symm.isClosedMap _ hzc
      refine ((hclosed a).superset (hcell a.1 ⟨e.symm z, (hclosed a).subset ⟨hz, hzc'⟩, ?_⟩)).1
      exact e.apply_symm_apply z
  obtain ⟨o, S, hS, hle, -⟩ := exists_strata_of_closure C hloc hne hdisj hcover hmeet
  refine ⟨inferInstance, o, S, m, hS ▸ hchart, hS ▸ hsub, hcount, hS ▸ hclosed,
    fun a a' h => hS ▸ (hle a a').1 h, fun s hs hsat => ?_⟩
  have hmem : ∀ a : Λ, P.grassmannianPoint a.1 ∈ s → ∀ x ∈ C a, x ∈ closure (ρ.levelPoints N s) :=
    fun a ha x hx => by
      by_contra hxs
      obtain ⟨y, ⟨hy, hys⟩, hyc⟩ := nonempty_inter_closedPoints
        (Z := C a ∩ (closure (ρ.levelPoints N s))ᶜ) ⟨x, hx, hxs⟩
        ((hloc a).inter isClosed_closure.isOpen_compl.isLocallyClosed)
      exact hys (subset_closure (hmono (hsat a.1 _ ⟨_, loopPoint_mem_cell P hev htor a.1, rfl⟩ ha)
        ((hclosed a).subset ⟨hy, hyc⟩)))
  have hpt : ∀ a : Λ, ∀ x ∈ C a, x ∈ closure (ρ.levelPoints N s) →
      P.grassmannianPoint a.1 ∈ s := fun a x hx hxs => by
    obtain ⟨y, ⟨hy, hys⟩, hyc⟩ := nonempty_inter_closedPoints
      (Z := C a ∩ closure (ρ.levelPoints N s)) ⟨x, hx, hxs⟩
      ((hloc a).inter isClosed_closure.isLocallyClosed)
    obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ := (hclosed a).subset ⟨hy, hyc⟩
    have hgs := (ρ.loopClosedPoint_mem_levelPoints hG P hg).1
      ((ρ.closure_levelPoints_inter_closedPoints_eq hG P hs).subset ⟨hys, hyc⟩)
    exact hsat a.1 _ hgc hgs ⟨_, loopPoint_mem_cell P hev htor a.1, rfl⟩
  let T : LowerSet Λ := ⟨{a | P.grassmannianPoint a.1 ∈ s}, fun a a' hle' ha => by
    obtain ⟨x, hx⟩ := hne a'
    exact hpt a' x hx (closure_minimal (hmem a ha) isClosed_closure ((hle a' a).1 hle' hx))⟩
  refine ⟨T, subset_antisymm (fun x hx => ?_) (fun x hx => ?_), fun _ => Iff.rfl⟩
  · obtain ⟨a, ha, hxa⟩ := S.mem_closedUnion.1 hx
    exact hmem a ha x (hS ▸ hxa)
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1
      (hall (closure_mono (hmono (Set.subset_univ _)) hx))
    exact S.mem_closedUnion.2 ⟨a, hpt a x ha hx, hS ▸ ha⟩

include hG hev htor hroot hsurj in
/-- **The Iwahori orbits of level `N` are strata, and cells; closed sets of classes that are
unions of orbits give closed unions of them.** -/
theorem exists_iwahoriStrata :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (m : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)} → ℕ),
      (∀ a, IsCellChart (ρ.latticeAmbient N k) (S.stratum a) (m a)) ∧
      (∀ a, S.stratum a ⊆ cellOpen Fw a.1 N) ∧
      (∀ a, m a + {q : ι × ℕ | (q.2 : ℤ) < a.1 (D.P.root q.1) ∧
          D.IsPosAffine b q.1 q.2}.ncard =
        Fintype.card (Σ j, LatticeSlot Fw a.1 N j × OtherSlot Fw a.1 N j)) ∧
      (∀ a, S.stratum a ∩ closedPoints (ρ.latticeAmbient N k).left =
        ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
          (D.iwahoriDatum b).cell a.1)) ∧
      ∀ s : Set ((loopQuotient k H).obj (CommAlgCat.of k k)), IsClosed s →
        (∀ l, ∀ x ∈ loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l,
          x ∈ s → loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l ⊆ s) →
        ∃ T : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)},
          S.closedUnion T = closure (ρ.levelPoints N s) ∧
          ∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ s := by
  obtain ⟨hfin, o, S, m, hcell, hsub, hcount, hpts, -, hunion⟩ :=
    exists_iwahoriStrata_le (N := N) (b := b) hG P ρ hev htor F hroot hsurj Fw
  exact ⟨hfin, o, S, m, hcell, hsub, hcount, hpts, hunion⟩

include hG hev htor in
/-- The closure of an orbit of the arcs is a union of cells. -/
theorem mem_closure_arcOrbit_of_mem_cell {μ : X →+ ℤ} (hμ : P.IsDominant μ) {l : X →+ ℤ}
    {x : (loopQuotient k H).obj (CommAlgCat.of k k)}
    (hx : x ∈ loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l)
    (hxμ : x ∈ closure (P.arcOrbit μ)) :
    loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l ⊆
      closure (P.arcOrbit μ) := by
  rw [P.closure_arcOrbit_eq hG hμ] at hxμ ⊢
  obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 hxμ
  refine fun y hy => Set.mem_biUnion hν ((image_cell_subset_iff P hev htor).2 ?_ hy)
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨a, -, ha⟩ := exists_arc_of_mem_cell P hev htor hg
  obtain ⟨c, hc⟩ := hxν
  refine ⟨a⁻¹ * c, loopQuotientPoint_ground_eq_iff.2 ?_⟩
  obtain ⟨e, he⟩ := loopQuotientPoint_ground_eq_iff.1 (hc.trans ha)
  refine ⟨e, ?_⟩
  rw [he, map_mul, map_inv]
  group

end SatakePackage.SatakeTheory
