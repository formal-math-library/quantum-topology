import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling
import Canon.Topology.PiecewiseLinear.Collapse
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# Collapses of sets of triangles

The proofs about small cancellation describe a collapse of a finite set of triangles by an order of
the triangles and a free edge of each of them. This is the same as a sequence of elementary
simplicial collapses that removes every triangle together with its free edge, in a complex with
these triangles.

## Main results

* `Published3.Links.TriangleCollapse.exists_isCollapse_iff`: collapses of sets of triangles.
* `Published3.Links.TriangleCollapse.isFreeEdge_iff`: the free edges.
* `Published3.Links.TriangleCollapse.exists_hasTriangles`: every finite set of triangles is that of
  a complex.
-/

open Geometry SimplicialComplex LowDimensionalTopology.Tower Relation

namespace Published3.Links.TriangleCollapse

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*}

/-- An elementary collapse that removes a triangle of `K` together with its free edge; `φ` says
which points the vertices are. -/
def Removes (φ : α ↪ E) (K : Finset (Finset α)) (free : Finset α → Finset α)
    (M M' : SimplicialComplex ℝ E) : Prop :=
  IsElementaryCollapse M M' ∧ ∃ s ∈ K, M.faces \ M'.faces = {s.map φ, (free s).map φ}

/-- The complex `S` has the triangles `K` and no simplices of higher dimension. -/
structure HasTriangles (φ : α ↪ E) (K : Finset (Finset α)) (S : SimplicialComplex ℝ E) : Prop where
  card_le : ∀ x ∈ S.faces, x.card ≤ 3
  mem_iff : ∀ x, x ∈ S.faces ∧ x.card = 3 ↔ ∃ s ∈ K, s.map φ = x

variable {φ : α ↪ E} {K : Finset (Finset α)} {free : Finset α → Finset α}
  {S : SimplicialComplex ℝ E}

/-- A simplex and a free face of it can be removed from a complex. -/
theorem exists_isElementaryCollapse {σ τ : Finset E} (hσ : σ ∈ S.faces) (hτ : τ.Nonempty)
    (hτσ : τ ⊆ σ) (hcard : σ.card = τ.card + 1)
    (hfree : ∀ x ∈ S.faces, τ ⊆ x → x = τ ∨ x = σ) :
    ∃ M : SimplicialComplex ℝ E, M.faces = S.faces \ {σ, τ} ∧ IsElementaryCollapse S M := by
  refine ⟨⟨⟨S.faces \ {σ, τ}, fun x hx => ⟨S.nonempty_of_mem_faces hx.1, fun y hyx hy =>
    ⟨S.down_closed hx.1 hyx hy, fun hy' => hx.2 ?_⟩⟩⟩, fun hs => S.indep hs.1,
    fun hs ht => S.inter_subset_convexHull hs.1 ht.1⟩, rfl,
    σ, τ, hσ, S.down_closed hσ hτσ hτ, hτσ, hcard, hfree, rfl⟩
  rcases hy' with rfl | rfl
  · exact (hfree x hx.1 (hτσ.trans hyx)).symm
  · exact (hfree x hx.1 hyx).symm

/-- The complex that is left has the other triangles. -/
theorem HasTriangles.erase [DecidableEq (Finset α)] (hS : HasTriangles φ K S) {s : Finset α}
    {τ : Finset E} (hτ : τ.card = 2) {M : SimplicialComplex ℝ E}
    (hM : M.faces = S.faces \ {s.map φ, τ}) : HasTriangles φ (K.erase s) M where
  card_le x hx := hS.card_le x (hM ▸ hx : x ∈ S.faces \ _).1
  mem_iff x := by
    rw [hM]
    constructor
    · rintro ⟨⟨hx, hx'⟩, h3⟩
      obtain ⟨u, hu, rfl⟩ := (hS.mem_iff x).1 ⟨hx, h3⟩
      exact ⟨u, Finset.mem_erase.2 ⟨fun h => hx' (Or.inl (h ▸ rfl)), hu⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hus, hu⟩ := Finset.mem_erase.1 hu
      obtain ⟨h1, h3⟩ := (hS.mem_iff _).2 ⟨u, hu, rfl⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rintro (h | h)
      · exact hus (Finset.map_injective φ h)
      · rw [h] at h3
        omega

/-- An order of the triangles and free edges give a sequence of elementary collapses. -/
theorem exists_reflTransGen (rank : Finset α → ℕ) (hS : HasTriangles φ K S)
    (h : ∀ s ∈ K, free s ⊆ s ∧ (free s).card = 2 ∧
      ∀ u ∈ K, u ≠ s → free s ⊆ u → rank u < rank s) :
    ∃ L, ReflTransGen (Removes φ K free) S L ∧ ∀ x ∈ L.faces, x.card ≤ 2 := by
  classical
  induction hn : K.card generalizing K S with
  | zero =>
    refine ⟨S, .refl, fun x hx => ?_⟩
    by_contra h3
    obtain ⟨s, hs, -⟩ := (hS.mem_iff x).1 ⟨hx, by have := hS.card_le x hx; omega⟩
    rw [Finset.card_eq_zero.1 hn] at hs
    exact absurd hs (Finset.notMem_empty s)
  | succ n ih =>
    obtain ⟨s, hs, hmin⟩ := K.exists_min_image rank (Finset.card_pos.1 (by omega))
    obtain ⟨h1, h2, h3⟩ := h s hs
    obtain ⟨hsS, hs3⟩ := (hS.mem_iff _).2 ⟨s, hs, rfl⟩
    have hτ : (free s).map φ ⊆ s.map φ := Finset.map_subset_map.2 h1
    have hτ2 : ((free s).map φ).card = 2 := by rw [Finset.card_map, h2]
    have hτne : ((free s).map φ).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨M, hM, hSM⟩ := exists_isElementaryCollapse hsS hτne hτ (by omega) fun x hx hle => by
      have hle' := Finset.card_le_card hle
      have hx3 := hS.card_le x hx
      rcases Nat.lt_or_ge x.card 3 with h4 | h4
      · exact Or.inl (Finset.eq_of_subset_of_card_le hle (by omega)).symm
      · obtain ⟨u, hu, rfl⟩ := (hS.mem_iff x).1 ⟨hx, by omega⟩
        by_cases hus : u = s
        · exact Or.inr (hus ▸ rfl)
        · exact absurd (h3 u hu hus (Finset.map_subset_map.1 hle)) (hmin u hu).not_gt
    obtain ⟨L, hL, hL'⟩ := ih (hS.erase hτ2 hM)
      (fun u hu => (h u (Finset.mem_of_mem_erase hu)).imp_right fun h =>
        h.imp_right fun h v hv => h v (Finset.mem_of_mem_erase hv))
      (by rw [Finset.card_erase_of_mem hs]; omega)
    refine ⟨L, .head ⟨hSM, s, hs, ?_⟩ (ReflTransGen.mono (fun M M' ⟨h, u, hu, h'⟩ =>
      ⟨h, u, Finset.mem_of_mem_erase hu, h'⟩) _ _ hL), hL'⟩
    rw [hM, Set.sdiff_sdiff_cancel_left]
    exact Set.insert_subset hsS (Set.singleton_subset_iff.2 (S.down_closed hsS hτ hτne))

/-- What an elementary collapse that removes a triangle says about its free edge. -/
theorem Removes.exists_spec {M M' : SimplicialComplex ℝ E} {K' : Finset (Finset α)}
    (hK : ∀ s ∈ K, s.card = 3) (hM : HasTriangles φ K' M) (h : Removes φ K free M M') :
    ∃ s ∈ K, s ∈ K' ∧ M'.faces = M.faces \ {s.map φ, (free s).map φ} ∧ free s ⊆ s ∧
      (free s).card = 2 ∧ ∀ u ∈ K', free s ⊆ u → u = s := by
  obtain ⟨⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hM'⟩, s, hs, hdiff⟩ := h
  have hpair : ({σ, τ} : Set (Finset E)) = {s.map φ, (free s).map φ} := by
    rw [← hdiff, hM', Set.sdiff_sdiff_cancel_left]
    exact Set.insert_subset hσ (Set.singleton_subset_iff.2 hτ)
  have hσ3 := hM.card_le σ hσ
  have hs3 : (s.map φ).card = 3 := by rw [Finset.card_map, hK s hs]
  obtain rfl : s.map φ = σ := by
    rcases hpair.symm.subset (Or.inl rfl) with h | h
    · exact h
    · rw [← h, hs3] at hcard
      omega
  obtain rfl : τ = (free s).map φ := by
    rcases hpair.subset (Or.inr rfl) with h | h
    · rw [h] at hcard
      omega
    · exact h
  rw [hs3, Finset.card_map] at hcard
  obtain ⟨u, hu, hus⟩ := (hM.mem_iff _).1 ⟨hσ, hs3⟩
  obtain rfl := Finset.map_injective φ hus
  refine ⟨u, hs, hu, hM', Finset.map_subset_map.1 hτσ, by omega, fun v hv hle => ?_⟩
  obtain ⟨h1, h2⟩ := (hM.mem_iff _).2 ⟨v, hv, rfl⟩
  rcases hfree _ h1 (Finset.map_subset_map.2 hle) with h | h
  · rw [h, Finset.card_map] at h2
    omega
  · exact Finset.map_injective φ h

/-- A sequence of elementary collapses that removes all triangles gives an order of them. -/
theorem exists_isCollapse {L : SimplicialComplex ℝ E} (hS : HasTriangles φ K S)
    (hSL : ReflTransGen (Removes φ K free) S L) (hL : ∀ x ∈ L.faces, x.card ≤ 2) :
    ∃ rank, IsCollapse K rank free := by
  classical
  have hK (s) (hs : s ∈ K) : s.card = 3 :=
    (Finset.card_map φ).symm.trans ((hS.mem_iff _).2 ⟨s, hs, rfl⟩).2
  suffices h : ∀ K', HasTriangles φ K' S → ∃ rank, IsCollapse K' rank free from h K hS
  clear hS
  induction hSL using ReflTransGen.head_induction_on with
  | refl =>
    intro K' hK'
    have h (s) (hs : s ∈ K') : False := by
      obtain ⟨h1, h3⟩ := (hK'.mem_iff _).2 ⟨s, hs, rfl⟩
      have := hL _ h1
      omega
    exact ⟨0, fun s hs => (h s hs).elim, fun s hs => (h s hs).elim, fun s hs => (h s hs).elim⟩
  | head h _ ih =>
    intro K' hK'
    obtain ⟨s, -, hs, hM, h1, h2, h3⟩ := h.exists_spec hK hK'
    obtain ⟨rank, hrank⟩ := ih _ (hK'.erase (by rw [Finset.card_map, h2]) hM)
    have hpos : 0 < K'.card := Finset.card_pos.2 ⟨s, hs⟩
    refine ⟨fun u => if u = s then 0 else rank u + 1, fun u hu => ?_, fun u hu => ?_,
      fun u hu => ?_⟩
    · exact ((hK'.mem_iff _).2 ⟨u, hu, rfl⟩).2 ▸ (Finset.card_map φ).symm
    · split_ifs with hus
      · exact hpos
      · have := hrank.lt u (Finset.mem_erase.2 ⟨hus, hu⟩)
        rw [Finset.card_erase_of_mem hs] at this
        omega
    · by_cases hus : u = s
      · subst hus
        exact ⟨h1, h2, fun v hv hvu hle => absurd (h3 v hv hle) hvu⟩
      · obtain ⟨h4, h5, h6⟩ := hrank.free_spec u (Finset.mem_erase.2 ⟨hus, hu⟩)
        refine ⟨h4, h5, fun v hv hvu hle => ?_⟩
        rw [if_neg hus]
        split_ifs with hvs
        · exact Nat.succ_pos _
        · exact Nat.succ_lt_succ (h6 v (Finset.mem_erase.2 ⟨hvs, hv⟩) hvu hle)

/-- **Collapses of sets of triangles.** The triangles `K` of a complex without simplices of higher
dimension have an order in which they can be removed together with their edges `free s`, in the
sense of the proofs, exactly when a sequence of elementary collapses that remove a triangle `s`
together with the edge `free s` leaves a graph. -/
theorem exists_isCollapse_iff (hS : HasTriangles φ K S) : (∃ rank, IsCollapse K rank free) ↔
    ∃ L, ReflTransGen (fun M M' => IsElementaryCollapse M M' ∧
      ∃ s ∈ K, M.faces \ M'.faces = {s.map φ, (free s).map φ}) S L ∧ ∀ x ∈ L.faces, x.card ≤ 2 :=
  ⟨fun ⟨rank, h⟩ => exists_reflTransGen rank hS h.free_spec,
    fun ⟨_, h, hL⟩ => exists_isCollapse hS h hL⟩

/-- A property that is lost along a sequence of steps is lost at one of them. -/
theorem exists_step {β : Type*} {r : β → β → Prop} {P : β → Prop} {x y : β}
    (h : ReflTransGen r x y) (hx : P x) (hy : ¬P y) :
    ∃ z w, ReflTransGen r x z ∧ r z w ∧ P z ∧ ¬P w := by
  induction h with
  | refl => exact absurd hx hy
  | @tail z w h h' ih =>
    by_cases hz : P z
    · exact ⟨z, w, h, h', hz, hy⟩
    · exact ih hz

/-- **Free edges.** In a collapse, `a b` is the free edge of the triangle `a b c` exactly when an
elementary collapse removes these two simplices. -/
theorem isFreeEdge_iff [LinearOrder α] {rank : Finset α → ℕ} (hS : HasTriangles φ K S)
    (hK : IsCollapse K rank free) (a b c : α) : IsFreeEdge K free a b c ↔
      ∃ M M', ReflTransGen (Removes φ K free) S M ∧ IsElementaryCollapse M M' ∧
        (∃ s ∈ K, M.faces \ M'.faces = {s.map φ, (free s).map φ}) ∧
          M.faces \ M'.faces = {({a, b, c} : Finset α).map φ, ({a, b} : Finset α).map φ} := by
  constructor
  · rintro ⟨hs, -, -, -, hfree⟩
    obtain ⟨L, hL, hL'⟩ := exists_reflTransGen rank hS hK.free_spec
    obtain ⟨h1, h3⟩ := (hS.mem_iff _).2 ⟨_, hs, rfl⟩
    obtain ⟨M, M', h, hM, h4, h5⟩ := exists_step
      (P := fun M => ({a, b, c} : Finset α).map φ ∈ M.faces) hL h1 fun h => by
        have := hL' _ h
        omega
    refine ⟨M, M', h, hM.1, hM.2, ?_⟩
    obtain ⟨-, u, hu, hdiff⟩ := hM
    rcases hdiff.subset ⟨h4, h5⟩ with h | h
    · obtain rfl := Finset.map_injective φ h
      rw [hdiff, hfree]
    · rw [h, Finset.card_map, (hK.free_spec u hu).2.1] at h3
      omega
  · rintro ⟨M, M', -, -, ⟨u, hu, hdiff⟩, h⟩
    rw [hdiff] at h
    have hu3 := hK.card u hu
    have hab : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
    have hne : ({a, b} : Finset α).map φ ≠ u.map φ := fun h => by
      rw [← Finset.map_injective φ h] at hu3
      omega
    obtain rfl : u = {a, b, c} := by
      rcases h.subset (Or.inl rfl) with h | h
      · exact Finset.map_injective φ h
      · exact absurd h.symm hne
    have hfree : free {a, b, c} = {a, b} := by
      rcases h.symm.subset (Or.inr rfl) with h | h
      · exact absurd h hne
      · exact (Finset.map_injective φ h).symm
    have h2 (x y : α) (h : ({a, b, c} : Finset α) ⊆ {x, y}) : False := by
      have := (Finset.card_le_card h).trans Finset.card_le_two
      omega
    refine ⟨hu, ?_, ?_, ?_, hfree⟩ <;> rintro rfl
    · exact h2 a c (by simp)
    · exact h2 a b (by simp [Finset.insert_subset_iff])
    · exact h2 a b (by simp)

/-- Every finite set of triangles is the set of triangles of a complex. -/
theorem exists_hasTriangles (hK : ∀ s ∈ K, s.card = 3) :
    ∃ (φ : α ↪ α →₀ ℝ) (S : SimplicialComplex ℝ (α →₀ ℝ)), HasTriangles φ K S := by
  classical
  let P : PreAbstractSimplicialComplex α :=
    { faces := {t | t.Nonempty ∧ ∃ s ∈ K, t ⊆ s}
      isRelLowerSet_faces := fun t ht => ⟨ht.1, fun u hut hu =>
        ⟨hu, ht.2.imp fun s hs => hs.imp_right hut.trans⟩⟩ }
  let φ : α ↪ α →₀ ℝ := ⟨fun a => .single a 1, Finsupp.single_left_injective one_ne_zero⟩
  have hmem (x) : x ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ ∃ t ∈ P.faces, t.map φ = x := by
    simp only [Finset.map_eq_image]
    exact Iff.rfl
  refine ⟨φ, onFinsupp P, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨t, ⟨-, s, hs, hts⟩, rfl⟩ := (hmem x).1 hx
    rw [Finset.card_map, ← hK s hs]
    exact Finset.card_le_card hts
  · rw [hmem]
    constructor
    · rintro ⟨⟨t, ⟨-, s, hs, hts⟩, rfl⟩, h3⟩
      rw [Finset.card_map] at h3
      exact ⟨t, Finset.eq_of_subset_of_card_le hts (by rw [hK s hs, h3]) ▸ hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, ⟨Finset.card_pos.1 (by rw [hK s hs]; omega), s, hs, subset_rfl⟩, rfl⟩,
        (Finset.card_map φ).trans (hK s hs)⟩

end Published3.Links.TriangleCollapse
