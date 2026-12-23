import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellStrata

/-!
# The semi-infinite cells of a level decompose their closures

In the lattice ambient of level `N` the semi-infinite cells are disjoint and finitely many are
non-empty. The closed set of a cocharacter is the union of the cells below it in the dominance
order, in which the degrees `⟨2ρ, l⟩` of comparable cocharacters differ by two or more, and the
Schubert varieties are covered by cells.

## Main results

* `HopfAlgebra.BorelTorus.dominanceOrder`: the dominance order.
* `HopfAlgebra.BorelTorus.closure_semiInfiniteOrbit_eq`: the closure of an orbit.
* `LanglandsStatement.MatrixRealisation.semiInfiniteClosure_eq_iUnion_cells`: the closed sets.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

universe u

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)

include hG

/-- A sum of positive coroots pairs with `2ρ` to twice a natural number, zero only for zero. -/
theorem exists_twoRho_eq_two_mul {c : X →+ ℤ}
    (hc : c ∈ AddSubmonoid.closure P.positiveCoroots) :
    ∃ n : ℕ, c P.twoRho = 2 * n ∧ (n = 0 → c = 0) := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, -, -, -, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  have hC : c ∈ b.corootCone := by
    simpa [DominanceLE] using (dominanceLE_iff hev hbrd hpos (l := 0) (m := c)).1
      (by simpa [DominanceLE] using hc)
  induction hC using AddSubmonoid.closure_induction with
  | mem v h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨1, by rw [coroot_twoRho hev hpos hj]; rfl, fun h => absurd h one_ne_zero⟩
  | zero => exact ⟨0, rfl, fun _ => rfl⟩
  | add v w hv hw ihv ihw =>
    have hmem : ∀ {v}, v ∈ b.corootCone → v ∈ AddSubmonoid.closure P.positiveCoroots := fun h => by
      simpa [DominanceLE] using (dominanceLE_iff hev hbrd hpos (l := 0)).2 (by simpa using h)
    obtain ⟨m, hm, hm'⟩ := ihv (hmem hv)
    obtain ⟨n, hn, hn'⟩ := ihw (hmem hw)
    exact ⟨m + n, by rw [AddMonoidHom.add_apply, hm, hn]; push_cast; ring,
      fun h => by rw [hm' (by omega), hn' (by omega), add_zero]⟩

/-- The dominance order on cocharacters. -/
@[reducible]
def dominanceOrder : PartialOrder (X →+ ℤ) where
  le l m := P.DominanceLE l m
  le_refl l := by simp [DominanceLE]
  le_trans l m r hlm hmr := by
    have h := add_mem (s := AddSubmonoid.closure P.positiveCoroots) hmr hlm
    rwa [sub_add_sub_cancel] at h
  le_antisymm l m hlm hml := by
    obtain ⟨a, ha, ha'⟩ := P.exists_twoRho_eq_two_mul hG hlm
    obtain ⟨b, hb, -⟩ := P.exists_twoRho_eq_two_mul hG hml
    rw [AddMonoidHom.sub_apply] at ha hb
    exact (sub_eq_zero.1 (ha' (by omega))).symm

/-- Degrees of cocharacters in dominance are neither equal nor adjacent. -/
theorem twoRho_ne_of_dominanceLE {l m : X →+ ℤ} (h : P.DominanceLE m l) (hne : m ≠ l) :
    m P.twoRho ≠ l P.twoRho ∧ m P.twoRho + 1 ≠ l P.twoRho := by
  obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hG h
  rw [AddMonoidHom.sub_apply] at hn
  have : n ≠ 0 := fun h0 => hne (sub_eq_zero.1 (hn' h0)).symm
  omega

/-- **The closure of a semi-infinite orbit is the union of those below it.** -/
theorem closure_semiInfiniteOrbit_eq (l : X →+ ℤ) :
    closure (P.semiInfiniteOrbit l) =
      ⋃ m ∈ {m | P.DominanceLE m l}, P.semiInfiniteOrbit m := by
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  exact closure_semiInfiniteOrbit hev htor hlpos hrad hsurj hbrd hpos V hgen hμ l

/-- **A class lies in one semi-infinite orbit.** -/
theorem eq_of_mem_semiInfiniteOrbit {y : (loopQuotient k H).obj (CommAlgCat.of k k)}
    {l m : X →+ ℤ} (hl : y ∈ P.semiInfiniteOrbit l) (hm : y ∈ P.semiInfiniteOrbit m) : l = m := by
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, -, -, -, -⟩ :=
    P.exists_latticeModel hG
  rw [semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad] at hl hm
  obtain ⟨g, hg, rfl⟩ := hl
  exact D.semiOrbit_unique b hsurj hg
    ((WeightRep.mem_image_loopQuotientPoint_iff fun g hg c hc => D.mul_mem_semiOrbit b hg hc).1 hm)

end SatakePackage.HopfAlgebra.BorelTorus

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG P

/-- **The cells of different cocharacters are disjoint.** -/
theorem disjoint_semiInfiniteCell :
    Pairwise (Function.onFun Disjoint (ρ.semiInfiniteCell P N)) := fun l m hne => by
  refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun h => hne ?_)
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, ⟨h₁, h₂⟩, hc⟩ := nonempty_inter_closedPoints h
    ((ρ.isLocallyClosed_semiInfiniteCell P N l).inter (ρ.isLocallyClosed_semiInfiniteCell P N m))
  obtain ⟨g, ⟨hg, hgl⟩, rfl⟩ := (ρ.semiInfiniteCell_inter_closedPoints hG P l).subset ⟨h₁, hc⟩
  exact P.eq_of_mem_semiInfiniteOrbit hG hgl ((ρ.loopClosedPoint_mem_levelPoints hG P hg).1
    ((ρ.semiInfiniteCell_inter_closedPoints hG P m).subset ⟨h₂, hc⟩))

/-- If an orbit has a point of level `N`, so does its translation. -/
theorem isBounded_loopPoint_of_mem_semiInfiniteOrbit {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) {l : X →+ ℤ}
    (hl : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l) :
    ρ.IsBounded N (P.loopPoint l) := by
  obtain ⟨ν, ⟨hν, hgν⟩, -⟩ :=
    P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) g)
  obtain ⟨g', hg', he⟩ := ρ.exists_isBounded_of_mem_closure hG P ⟨_, g, ⟨hg, hgν⟩, rfl⟩
    ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hν).1.1 ⟨_, hl, subset_closure hgν⟩)
  exact ρ.isBounded_of_class_eq hG P he hg'

/-- Finitely many cells are non-empty. -/
theorem finite_setOf_semiInfiniteCell_nonempty :
    {l | (ρ.semiInfiniteCell P N l).Nonempty}.Finite := by
  refine (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).subset fun l hl => ?_
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, hx⟩ := nonempty_inter_closedPoints hl (ρ.isLocallyClosed_semiInfiniteCell P N l)
  obtain ⟨g, ⟨hg, hgl⟩, -⟩ := (ρ.semiInfiniteCell_inter_closedPoints hG P l).subset hx
  exact ρ.isBounded_loopPoint_of_mem_semiInfiniteOrbit hG P hg hgl

/-- A locally closed set whose closed points lie in cells of a set of cocharacters lies in the
union of those cells. -/
theorem subset_iUnion_cells_of_closedPoints {A : Set (ρ.latticeAmbient N k).left}
    (hA : IsLocallyClosed A) (s : Set (X →+ ℤ))
    (h : A ∩ closedPoints (ρ.latticeAmbient N k).left ⊆ ⋃ m ∈ s, ρ.semiInfiniteCell P N m) :
    A ⊆ ⋃ m ∈ s, ρ.semiInfiniteCell P N m := by
  classical
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  let t := (ρ.finite_setOf_semiInfiniteCell_nonempty hG P (N := N)).toFinset.filter (· ∈ s)
  refine (IsLocallyClosed.subset_biUnion_of_closedPoints (s := t)
    (fun m _ => ρ.isLocallyClosed_semiInfiniteCell P N m) hA fun x hx => ?_).trans
    (Set.iUnion₂_subset fun m hm =>
      Set.subset_biUnion_of_mem (u := ρ.semiInfiniteCell P N) (Finset.mem_filter.1 hm).2)
  obtain ⟨m, hms, hxm⟩ := Set.mem_iUnion₂.1 (h hx)
  exact Set.mem_biUnion (x := m)
    (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨x, hxm⟩, hms⟩) hxm

/-- **The closed set of a cocharacter is the union of the cells below it.** -/
theorem semiInfiniteClosure_eq_iUnion_cells (l : X →+ ℤ) :
    ρ.semiInfiniteClosure P N l = ⋃ m ∈ {m | P.DominanceLE m l}, ρ.semiInfiniteCell P N m := by
  refine subset_antisymm (ρ.subset_iUnion_cells_of_closedPoints hG P
    (ρ.isClosed_semiInfiniteClosure P N l).isLocallyClosed _ fun x hx => ?_)
    (Set.iUnion₂_subset fun m hm => Set.sdiff_subset.trans (closure_mono (Set.image_mono ?_)))
  · obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ :=
      (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_closure).subset hx
    rw [P.closure_semiInfiniteOrbit_eq hG] at hgc
    obtain ⟨m, hm, hgm⟩ := Set.mem_iUnion₂.1 hgc
    exact Set.mem_biUnion hm
      ((ρ.semiInfiniteCell_inter_closedPoints hG P m).superset ⟨g, ⟨hg, hgm⟩, rfl⟩).1
  · have h : P.semiInfiniteOrbit m ⊆ closure (P.semiInfiniteOrbit l) := by
      rw [P.closure_semiInfiniteOrbit_eq hG l]
      exact Set.subset_biUnion_of_mem (u := P.semiInfiniteOrbit) hm
    exact fun g hg => ⟨hg.1, closure_minimal h isClosed_closure hg.2⟩

/-- **Schubert varieties are covered by cells.** -/
theorem schubertVariety_subset_iUnion_cells (m : X →+ ℤ) :
    ρ.schubertVariety P N m ⊆ ⋃ l, ρ.semiInfiniteCell P N l := by
  refine (ρ.subset_iUnion_cells_of_closedPoints hG P isClosed_closure.isLocallyClosed Set.univ
    fun x hx => ?_).trans (Set.iUnion₂_subset fun l _ => Set.subset_iUnion _ l)
  obtain ⟨g, ⟨hg, -⟩, rfl⟩ := (ρ.closure_levelPoints_inter_closedPoints_eq hG P
    (isClosed_closure (s := P.arcOrbit m))).subset
    ⟨ρ.schubertVariety_subset_closure_levelPoints P m hx.1, hx.2⟩
  obtain ⟨l, hl⟩ := P.exists_mem_semiInfiniteOrbit hG
    (loopQuotientPoint k H (CommAlgCat.of k k) g)
  exact Set.mem_biUnion (Set.mem_univ l)
    ((ρ.semiInfiniteCell_inter_closedPoints hG P l).superset ⟨g, ⟨hg, hl⟩, rfl⟩).1

end SatakePackage.LanglandsStatement.MatrixRealisation
