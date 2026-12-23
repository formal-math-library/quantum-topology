/-
The decomposition of a triangulated space with tubes.
-/
import Canon.Lemmas.Supplements.CellDecomposition
import Canon.Lemmas.Supplements.TuraevViro.Circles
import Canon.Lemmas.Supplements.TuraevViro.DiscCell
import Canon.Lemmas.Supplements.TuraevViro.SimplexCell
import Canon.Lemmas.Triangulation.Realization

/-!
# The decomposition of a triangulated space with tubes

Let circles in a triangulated space run along its edges.  Closed by discs, the space is decomposed
into simplices and discs.  The cylinder over a part of it that contains the circles adds prisms and
tubes.

## Main result

* `Supplements.Tubes.exists_decomposition_withTubes`
-/

open Set Function Topology Metric

namespace Supplements.Tubes

/-- A point of a triangulated space lies in one open simplex. -/
theorem exists_mem_openSimplex {X N : Type} [TopologicalSpace X] {m : ℕ}
    {L : AbstractSimplicialComplex (Fin m)} (h : L.stdRealization ≃ₜ X) (x : X) :
    ∃ s ∈ L.faces, (Sum.inl x : X ⊕ N × unitInterval) ∈ openSimplex h s := by
  obtain ⟨z, rfl⟩ := h.surjective x
  obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 z.2
  refine ⟨Finset.univ.filter fun i => 0 < (z : Fin m → ℝ) i, (L.isRelLowerSet_faces ht).2
    (fun i hi => by_contra fun h' => ((Finset.mem_filter.1 hi).2).ne' (hz.2 i h')) ?_,
    z, fun i => by simp, rfl⟩
  by_contra h0
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
  exact one_ne_zero (hz.1.2.symm.trans (Finset.sum_eq_zero fun i _ =>
    le_antisymm (not_lt.1 (h0 (Finset.mem_univ i))) (hz.1.1 i)))

/-- **A triangulated space with tubes** is decomposed into the simplices, the products of those of
its part `B` with the interval, and the tubes with their end discs.  The circles run along edges of
`B`, and the marked points are vertices. -/
theorem exists_decomposition_withTubes {X N ι : Type} [TopologicalSpace X] [TopologicalSpace N]
    [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] {m n : ℕ}
    {L : AbstractSimplicialComplex (Fin m)} (h : L.stdRealization ≃ₜ X)
    {K : AbstractSimplicialComplex (Fin n)} {g : Fin n → Fin m} (hg : Injective g)
    (hK : ∀ s ∈ K.faces, s.image g ∈ L.faces) {B : Set X}
    (hB : ∀ x : L.stdRealization,
      h x ∈ B ↔ ∃ s ∈ K.faces, ∀ i, 0 < (x : Fin m → ℝ) i ↔ i ∈ s.image g)
    {c : N → X} (hc : Continuous c) (hi : Injective c) (e : ι × Circle ≃ₜ N) {p : ι → N}
    (hp : ∀ j, (e.symm (p j)).1 = j)
    (hcK : ∀ y, ∃ s ∈ K.faces, s.card ≤ 2 ∧
      (Sum.inl (c y) : X ⊕ N × unitInterval) ∈ openSimplex h (s.image g))
    (hpK : ∀ j, ∃ s ∈ K.faces, s.card = 1 ∧
      (Sum.inl (c (p j)) : X ⊕ N × unitInterval) ∈ openSimplex h (s.image g)) :
    ∃ D : CellDecomposition (WithTubes c B),
      D.cells = (⋃ s ∈ L.faces, {(s.card - 1, layer (openSimplex h s) {0})}) ∪
        (⋃ s ∈ K.faces, {(s.card, layer (openSimplex h (s.image g)) (Ioo 0 1)),
          (s.card - 1, layer (openSimplex h (s.image g)) {1})}) ∪
        (⋃ j : ι, {(3, layer (openDisc (p j)) (Ioo 0 1)), (2, layer (openDisc (p j)) {0}),
          (2, layer (openDisc (p j)) {1})}) ∧
      ∀ j : ι, ∀ t ∈ ({0, 1} : Set unitInterval), (0, layer {Sum.inl (c (p j))} {t}) ∈ D.cells := by
  have : CompactSpace X := h.compactSpace
  have : T2Space X := h.t2Space
  have : CompactSpace N := e.compactSpace
  have : T2Space N := e.t2Space
  have := t2Space_withDiscs hc hi
  let I := L.faces ⊕ ι
  let d : I → ℕ := Sum.elim (fun s => s.1.card - 1) fun _ => 2
  let E : I → Set (WithDiscs c) := Sum.elim (fun s => Quot.mk _ '' openSimplex h s)
    fun j => Quot.mk _ '' openDisc (p j)
  have hpos : ∀ {s : Finset (Fin m)}, s ∈ L.faces → 0 < s.card := fun hs =>
    (L.isRelLowerSet_faces hs).1.card_pos
  have hcomp : ∀ {y j}, y ∈ connectedComponent (p j) ↔ (e.symm y).1 = j := fun {y j} => by
    rw [← ConnectedComponents.coe_eq_coe', component_eq_iff e, hp]
  -- a point of a disc off its rim
  have hdisc : ∀ y t, t ≠ 1 → (Quot.mk _ (.inr (y, t)) : WithDiscs c) ∈ E (.inr (e.symm y).1) :=
    fun y t ht => ⟨_, ⟨(y, t), ⟨hcomp.2 rfl, lt_of_le_of_ne unitInterval.le_one' ht⟩, rfl⟩, rfl⟩
  have hrim : ∀ y, (Quot.mk _ (.inr (y, 1)) : WithDiscs c) = Quot.mk _ (.inl (c y)) := fun y =>
    (mk_inl_eq_inr.2 ⟨rfl, rfl⟩).symm
  have hd : Pairwise (Disjoint on E) := by
    refine fun i k hik => disjoint_left.2 fun x hi' hk => hik ?_
    rcases i with s | i <;> rcases k with s' | k <;> obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hi' <;>
      obtain ⟨_, ⟨z', hz', rfl⟩, h'⟩ := hk
    · obtain rfl := h.injective (mk_inl_eq_inl.1 h')
      exact congrArg _ (Subtype.ext (Finset.ext fun i => (hz i).symm.trans (hz' i)))
    · exact (hz'.2.ne (mk_inl_eq_inr.1 h'.symm).1).elim
    · exact (hz.2.ne (mk_inl_eq_inr.1 h').1).elim
    · obtain ⟨-, h1 | ⟨-, h1⟩⟩ := (mk_inr_eq_inr hi).1 h'
      · exact congrArg _ ((hcomp.1 hz.1).symm.trans
          ((congrArg (fun y => (e.symm y).1) h1.symm).trans (hcomp.1 hz'.1)))
      · exact congrArg _ ((hcomp.1 hz.1).symm.trans (((component_eq_iff e).1 h1).symm.trans
          (hcomp.1 hz'.1)))
  have hu : ⋃ i, E i = univ := by
    have hl : ∀ x, (Quot.mk _ (.inl x) : WithDiscs c) ∈ ⋃ i, E i := fun x => by
      obtain ⟨s, hs, hx⟩ := exists_mem_openSimplex (N := N) h x
      exact mem_iUnion.2 ⟨.inl ⟨s, hs⟩, _, hx, rfl⟩
    refine eq_univ_of_forall (Quot.ind ?_)
    rintro (x | ⟨y, t⟩)
    · exact hl x
    · by_cases ht : t = 1
      · rw [ht, hrim]
        exact hl _
      · exact mem_iUnion.2 ⟨_, hdisc y t ht⟩
  have hφ : ∀ i, ∃ φ : (Fin (d i) → ℝ) → WithDiscs c, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (ball 0 1) ∧ φ '' ball 0 1 = E i ∧
        ∀ x ∈ sphere (0 : Fin (d i) → ℝ) 1, ∃ k, d k < d i ∧ φ x ∈ E k := by
    rintro (s | j)
    · obtain ⟨φ, h1, h2, h3, h4⟩ := exists_simplex_map h c s.2
      refine ⟨φ, h1, h2, h3, fun x hx => ?_⟩
      obtain ⟨t, ht, hts, hx⟩ := h4 x hx
      have := Finset.card_lt_card hts
      have := hpos ht
      exact ⟨.inl ⟨t, ht⟩, show t.card - 1 < s.1.card - 1 by omega, hx⟩
    · obtain ⟨φ, h1, h2, h3, h4⟩ := exists_disc_map hi e (p j)
      refine ⟨φ, h1, h2, h3, fun x hx => ?_⟩
      obtain ⟨y, hy⟩ := h4 x hx
      obtain ⟨s, hs, hs2, hys⟩ := hcK y
      refine ⟨.inl ⟨_, hK s hs⟩, show (s.image g).card - 1 < 2 from ?_, _, hys, hy.symm⟩
      rw [Finset.card_image_of_injective s hg]
      omega
  let J : Set I := Sum.inl '' {s | ∃ t ∈ K.faces, s.1 = t.image g} ∪ range Sum.inr
  have hJ : ∀ s (hs : s ∈ K.faces), (.inl ⟨_, hK s hs⟩ : I) ∈ J := fun s hs =>
    Or.inl ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hA : Quot.mk _ '' (Sum.inl '' B ∪ range Sum.inr) = ⋃ i ∈ J, E i := by
    refine Subset.antisymm ?_ (iUnion₂_subset ?_)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩ | ⟨⟨y, t⟩, rfl⟩, rfl⟩
      · obtain ⟨z, rfl⟩ := h.surjective x
        obtain ⟨s, hs, hz⟩ := (hB z).1 hx
        exact mem_iUnion₂.2 ⟨_, hJ s hs, _, ⟨z, hz, rfl⟩, rfl⟩
      · by_cases ht : t = 1
        · obtain ⟨s, hs, -, hy⟩ := hcK y
          rw [ht, hrim]
          exact mem_iUnion₂.2 ⟨_, hJ s hs, _, hy, rfl⟩
        · exact mem_iUnion₂.2 ⟨_, Or.inr ⟨_, rfl⟩, hdisc y t ht⟩
    · rintro _ (⟨⟨_, _⟩, ⟨s, hs, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨_, Or.inl ⟨_, (hB z).2 ⟨s, hs, hz⟩, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
        exact ⟨_, Or.inr ⟨y, rfl⟩, rfl⟩
  have hAc : IsClosed (Quot.mk _ '' (Sum.inl '' B ∪ range Sum.inr) : Set (WithDiscs c)) := by
    have hBc : IsClosed B := by
      have hB' : B = h '' ⋃ s ∈ K.faces,
          Subtype.val ⁻¹' AbstractSimplicialComplex.closedFace (s.image g) := by
        ext x
        obtain ⟨z, rfl⟩ := h.surjective x
        obtain ⟨t, -, hz1, -⟩ := mem_iUnion₂.1 z.2
        rw [hB, h.injective.mem_set_image, mem_iUnion₂]
        constructor
        · rintro ⟨s, hs, hz⟩
          exact ⟨s, hs, hz1, fun i hi =>
            le_antisymm (not_lt.1 fun h' => hi ((hz i).1 h')) (hz1.1 i)⟩
        · rintro ⟨s, hs, -, hz⟩
          have hz' : ∀ i, 0 < (z : Fin m → ℝ) i ↔
              i ∈ (s.filter fun a => 0 < (z : Fin m → ℝ) (g a)).image g := fun i => by
            refine ⟨fun hi => ?_, fun hi => ?_⟩
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (by_contra fun h' => hi.ne' (hz i h'))
              exact Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨ha, hi⟩)
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
              exact (Finset.mem_filter.1 ha).2
          obtain ⟨i, hi⟩ : ∃ i, 0 < (z : Fin m → ℝ) i := by
            by_contra! h0
            exact one_ne_zero (hz1.2.symm.trans (Finset.sum_eq_zero fun i _ =>
              le_antisymm (h0 i) (hz1.1 i)))
          exact ⟨_, (K.isRelLowerSet_faces hs).2 (Finset.filter_subset _ s)
            (Finset.image_nonempty.1 ⟨i, (hz' i).1 hi⟩), hz'⟩
      rw [hB']
      exact h.isClosedMap _ ((toFinite _).isClosed_biUnion fun s _ =>
        (AbstractSimplicialComplex.isCompact_closedFace _).isClosed.preimage continuous_subtype_val)
    exact (((hBc.isCompact.image continuous_inl).union (isCompact_range continuous_inr)).image
      continuous_quot_mk).isClosed
  obtain ⟨D, hD⟩ := exists_decomposition_cylinder d E hd hu hφ J hA hAc
  have hD' : D.cells = (⋃ s ∈ L.faces, {(s.card - 1, layer (openSimplex h s) {0})}) ∪
      (⋃ s ∈ K.faces, {(s.card, layer (openSimplex h (s.image g)) (Ioo 0 1)),
        (s.card - 1, layer (openSimplex h (s.image g)) {1})}) ∪
      (⋃ j : ι, {(3, layer (openDisc (p j)) (Ioo 0 1)), (2, layer (openDisc (p j)) {0}),
        (2, layer (openDisc (p j)) {1})}) := by
    have hcard : ∀ s ∈ K.faces, (s.image g).card - 1 + 1 = s.card := fun s hs => by
      have := hpos (hK s hs)
      rw [← Finset.card_image_of_injective s hg]
      omega
    rw [hD]
    ext x
    simp only [mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨s | j, rfl⟩ | ⟨_, ⟨⟨_, _⟩, ⟨s, hs, rfl⟩, rfl⟩ | ⟨j, rfl⟩, rfl | rfl⟩)
      · exact Or.inl (Or.inl ⟨s, s.2, rfl⟩)
      · exact Or.inr ⟨j, Or.inr (Or.inl rfl)⟩
      · exact Or.inl (Or.inr ⟨s, hs, Or.inl (Prod.ext (hcard s hs) rfl)⟩)
      · exact Or.inl (Or.inr ⟨s, hs, Or.inr (Prod.ext
          (congrArg (· - 1) (Finset.card_image_of_injective s hg)) rfl)⟩)
      · exact Or.inr ⟨j, Or.inl rfl⟩
      · exact Or.inr ⟨j, Or.inr (Or.inr rfl)⟩
    · rintro ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl | rfl⟩) | ⟨j, rfl | rfl | rfl⟩)
      · exact Or.inl ⟨.inl ⟨s, hs⟩, rfl⟩
      · exact Or.inr ⟨_, hJ s hs, Or.inl (Prod.ext (hcard s hs).symm rfl)⟩
      · exact Or.inr ⟨_, hJ s hs, Or.inr (Prod.ext
          (congrArg (· - 1) (Finset.card_image_of_injective s hg).symm) rfl)⟩
      · exact Or.inr ⟨_, Or.inr ⟨j, rfl⟩, Or.inl rfl⟩
      · exact Or.inl ⟨.inr j, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨j, rfl⟩, Or.inr rfl⟩
  refine ⟨D, hD', fun j t ht => ?_⟩
  obtain ⟨s, hs, hs1, hj⟩ := hpK j
  have hj' : ({Sum.inl (c (p j))} : Set (X ⊕ N × unitInterval)) = openSimplex h (s.image g) := by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs1
    rw [Finset.image_singleton] at hj ⊢
    have key : ∀ z : L.stdRealization, (∀ i, 0 < (z : Fin m → ℝ) i ↔ i ∈ ({g a} : Finset _)) →
        (z : Fin m → ℝ) = Pi.single (g a) 1 := fun z hz => by
      obtain ⟨t, -, hz1, -⟩ := mem_iUnion₂.1 z.2
      have h0 : ∀ i, i ≠ g a → (z : Fin m → ℝ) i = 0 := fun i hi => le_antisymm
        (not_lt.1 fun h' => hi (Finset.mem_singleton.1 ((hz i).1 h'))) (hz1.1 i)
      ext i
      by_cases hi : i = g a
      · rw [hi, Pi.single_eq_same, ← hz1.2]
        exact (Finset.sum_eq_single _ (fun i _ => h0 i)
          fun h' => (h' (Finset.mem_univ _)).elim).symm
      · rw [Pi.single_eq_of_ne hi, h0 i hi]
    obtain ⟨z, hz, hzc⟩ := hj
    refine Subset.antisymm (singleton_subset_iff.2 ⟨z, hz, hzc⟩) ?_
    rintro _ ⟨z', hz', rfl⟩
    exact (congrArg (fun z => Sum.inl (h z))
      (Subtype.ext ((key z' hz').trans (key z hz).symm))).trans hzc
  rw [hD', hj']
  rcases ht with rfl | rfl
  · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, hK s hs, by
      rw [Finset.card_image_of_injective s hg, hs1]; rfl⟩))
  · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨s, hs, Or.inr (by rw [hs1]; rfl)⟩))

end Supplements.Tubes
