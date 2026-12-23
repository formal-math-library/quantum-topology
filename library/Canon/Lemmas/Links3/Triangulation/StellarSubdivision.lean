import Canon.SimplicialComplex.Stellar
import Canon.Triangulation.Basic
import Mathlib.Tactic

/-!
# Points of a stellar subdivision

Let `s` be a simplex of the complex `K` on the vertices `0, …, n - 1`, and take the vertex `n` for
the new vertex of the stellar subdivision at `s`. The map that sends the new vertex to the
barycentre of `s` and is linear on every simplex carries the realisation of the subdivision to that
of `K`. Its inverse takes the least coordinate of a vertex of `s` away from all vertices of `s` and
gives their sum to the new vertex.
-/

open Finset

namespace AbstractSimplicialComplex

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)}

/-- The simplices of the stellar subdivision with the new vertex `n`. -/
theorem mem_stellarSubdivision_iff (t : Finset (Fin (n + 1))) :
    t ∈ ((K.toPreAbstractSimplicialComplex.map Fin.castSucc).stellarSubdivisionB
        (s.image Fin.castSucc) (Fin.last n)).faces ↔
      (∃ u ∈ K.faces, ¬ s ⊆ u ∧ t = u.image Fin.castSucc) ∨
        ∃ u, u ∪ s ∈ K.faces ∧ ¬ s ⊆ u ∧ t = insert (Fin.last n) (u.image Fin.castSucc) := by
  have hi {u v : Finset (Fin n)} : u.image Fin.castSucc ⊆ v.image Fin.castSucc ↔ u ⊆ v :=
    image_subset_image_iff (Fin.castSucc_injective n)
  have hl (u : Finset (Fin n)) : Fin.last n ∉ u.image Fin.castSucc := by
    simp [Fin.castSucc_ne_last]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu, rfl⟩, hs⟩
    exact ⟨u, hu, fun h => hs (hi.2 h), rfl⟩
  · rintro ⟨u, hu, hs, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun h => hs (hi.1 h)⟩
  · rintro ⟨ht, hs, w, hw, hwt⟩
    have hu : (univ.filter fun i : Fin n => i.castSucc ∈ t).image Fin.castSucc =
        t.erase (Fin.last n) := by
      ext j
      refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun i => ?_) j
      simp [Fin.castSucc_ne_last]
    refine ⟨univ.filter fun i : Fin n => i.castSucc ∈ t, ?_, fun h => hs (hu ▸ hi.2 h), ?_⟩
    · rw [← hu, ← image_union] at hwt
      rwa [← image_injective (Fin.castSucc_injective n) hwt]
    · rw [hu, insert_erase ht]
  · rintro ⟨u, hu, hs, rfl⟩
    refine ⟨mem_insert_self _ _, ?_, u ∪ s, hu, ?_⟩ <;> rw [erase_insert (hl u)]
    · exact fun h => hs (hi.1 h)
    · exact image_union _ _

variable (K s) in
/-- The realisation of the stellar subdivision. -/
def stellarRealization : Set (Fin (n + 1) → ℝ) :=
  ⋃ t ∈ ((K.toPreAbstractSimplicialComplex.map Fin.castSucc).stellarSubdivisionB
    (s.image Fin.castSucc) (Fin.last n)).faces, closedFace t

/-- On a point of the subdivision some coordinate of a vertex of `s` is zero. -/
theorem exists_eq_zero {y : Fin (n + 1) → ℝ} (hy : y ∈ stellarRealization K s) :
    ∃ i ∈ s, y i.castSucc = 0 := by
  obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.1 hy
  have h (u : Finset (Fin n)) (hu : ¬ s ⊆ u) (hut : ∀ i : Fin n, i.castSucc ∈ t → i ∈ u) :
      ∃ i ∈ s, y i.castSucc = 0 := by
    obtain ⟨i, hi, hiu⟩ := not_subset.1 hu
    exact ⟨i, hi, hy.2 _ fun h => hiu (hut i h)⟩
  rcases (mem_stellarSubdivision_iff t).1 ht with ⟨u, -, hu, rfl⟩ | ⟨u, -, hu, rfl⟩
  · exact h u hu fun i hi => by simpa using hi
  · exact h u hu fun i hi => by simpa [Fin.castSucc_ne_last] using hi

/-- The least coordinate of a vertex of `s` at the image of a point of the subdivision. -/
theorem inf'_stellar (hs : s.Nonempty) {y : Fin (n + 1) → ℝ} (hy : y ∈ stellarRealization K s)
    (c : ℝ) : (s.inf' hs fun i => y i.castSucc + if i ∈ s then c else 0) = c := by
  obtain ⟨i₀, hi₀, h0⟩ := exists_eq_zero hy
  obtain ⟨t, -, hy⟩ := Set.mem_iUnion₂.1 hy
  refine le_antisymm ((inf'_le _ hi₀).trans ?_) (le_inf' _ _ fun i hi => ?_)
  · rw [h0, if_pos hi₀, zero_add]
  · rw [if_pos hi]
    exact le_add_of_nonneg_left (hy.1.1 _)

/-- The image of a simplex of the subdivision lies in a simplex of the complex. -/
theorem exists_closedFace (hs : s ∈ K.faces) {t : Finset (Fin (n + 1))}
    (ht : t ∈ ((K.toPreAbstractSimplicialComplex.map Fin.castSucc).stellarSubdivisionB
      (s.image Fin.castSucc) (Fin.last n)).faces) : ∃ w ∈ K.faces, ∀ y ∈ closedFace t,
        (fun i => y i.castSucc + if i ∈ s then y (Fin.last n) / s.card else 0) ∈ closedFace w := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 (K.isRelLowerSet_faces hs).1).ne'
  obtain ⟨w, hw, hwt⟩ : ∃ w ∈ K.faces, ∀ i, i ∉ w → i.castSucc ∉ t ∧
      (i ∈ s → Fin.last n ∉ t) := by
    rcases (mem_stellarSubdivision_iff t).1 ht with ⟨u, hu, -, rfl⟩ | ⟨u, hu, -, rfl⟩
    · exact ⟨u, hu, fun i hi => ⟨by simpa using hi, fun _ => by simp [Fin.castSucc_ne_last]⟩⟩
    · refine ⟨u ∪ s, hu, fun i hi => ?_⟩
      rw [notMem_union] at hi
      exact ⟨by simpa [Fin.castSucc_ne_last] using hi.1, fun h => absurd h hi.2⟩
  refine ⟨w, hw, fun y hy => ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩⟩
  · have h1 := hy.1.1 i.castSucc
    have h2 := hy.1.1 (Fin.last n)
    dsimp only
    split_ifs <;> positivity
  · rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc,
      ← Fin.sum_univ_castSucc]
    exact hy.1.2
  · dsimp only
    rw [hy.2 _ (hwt i hi).1]
    split_ifs with h
    · rw [hy.2 _ ((hwt i hi).2 h), zero_div, add_zero]
    · exact add_zero 0

/-- The image of a point of the subdivision. -/
theorem stellar_mem (hs : s ∈ K.faces) {y : Fin (n + 1) → ℝ} (hy : y ∈ stellarRealization K s) :
    (fun i => y i.castSucc + if i ∈ s then y (Fin.last n) / s.card else 0) ∈ K.stdRealization := by
  obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨w, hw, h⟩ := exists_closedFace hs ht
  exact Set.mem_iUnion₂.2 ⟨w, hw, h y hy⟩

/-- The point of the subdivision over a point of the complex. -/
theorem stellar_symm_mem (hs : s ∈ K.faces) {x : Fin n → ℝ} (hx : x ∈ K.stdRealization) :
    Fin.snoc (α := fun _ => ℝ)
      (fun i => x i - if i ∈ s then s.inf' (K.isRelLowerSet_faces hs).1 x else 0)
      (s.card * s.inf' (K.isRelLowerSet_faces hs).1 x) ∈ stellarRealization K s := by
  obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨i₀, hi₀, hm₀⟩ := exists_mem_eq_inf' (K.isRelLowerSet_faces hs).1 x
  have hle (i) (hi : i ∈ s) : s.inf' (K.isRelLowerSet_faces hs).1 x ≤ x i := inf'_le _ hi
  obtain ⟨m, hm⟩ : ∃ m, m = s.inf' (K.isRelLowerSet_faces hs).1 x := ⟨_, rfl⟩
  rw [← hm] at hm₀ ⊢
  simp only [← hm] at hle
  have hm' : 0 ≤ m := hm₀ ▸ hx.1.1 i₀
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, z = fun i => x i - if i ∈ s then m else 0 := ⟨_, rfl⟩
  rw [← hz]
  have hstd : Fin.snoc (α := fun _ => ℝ) z (s.card * m) ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        positivity
      · rw [Fin.snoc_castSucc, hz]
        dsimp only
        split_ifs with h
        · exact sub_nonneg.2 (hle i h)
        · exact (sub_zero (x i)).symm ▸ hx.1.1 i
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc, hz, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const,
        nsmul_eq_mul, sub_add_cancel]
      exact hx.1.2
  have hu : ¬ s ⊆ univ.filter fun i => z i ≠ 0 := fun h =>
    (mem_filter.1 (h hi₀)).2 (by rw [hz]; simp [hi₀, hm₀])
  have hut : (univ.filter fun i => z i ≠ 0) ⊆ t := by
    intro i hi
    by_contra hit
    have h1 := hx.2 i hit
    refine (mem_filter.1 hi).2 ?_
    rw [hz]
    dsimp only
    split_ifs with h
    · linarith [hle i h]
    · rw [h1, sub_zero]
  refine Set.mem_iUnion₂.2 ?_
  rcases hm'.eq_or_lt with h0 | h0
  · refine ⟨_, (mem_stellarSubdivision_iff _).2 (.inl ⟨_, (K.isRelLowerSet_faces ht).2 hut ?_, hu,
      rfl⟩), hstd, fun i => ?_⟩
    · by_contra h
      have h1 := hstd.2
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, ← h0, mul_zero, add_zero] at h1
      refine zero_ne_one ((sum_eq_zero fun i _ => ?_).symm.trans h1)
      by_contra hi
      exact h ⟨i, mem_filter.2 ⟨mem_univ i, by simpa using hi⟩⟩
    · refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) i
      · rw [Fin.snoc_last, ← h0, mul_zero]
      · rw [Fin.snoc_castSucc]
        simpa using hi
  · have hst : s ⊆ t := fun i hi => by
      by_contra hit
      linarith [hle i hi, hx.2 i hit]
    refine ⟨_, (mem_stellarSubdivision_iff _).2 (.inr ⟨_, (K.isRelLowerSet_faces ht).2
      (union_subset hut hst) ((K.isRelLowerSet_faces hs).1.mono subset_union_right), hu, rfl⟩),
      hstd, fun i => ?_⟩
    refine Fin.lastCases (fun h => ?_) (fun i hi => ?_) i
    · exact absurd (mem_insert_self _ _) h
    · rw [Fin.snoc_castSucc]
      simpa [Fin.castSucc_ne_last] using hi

end AbstractSimplicialComplex
