import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldSubdivision

/-!
# Rates of the fields of a simplex in the coordinates of its barycentric subdivision

In the coordinates of a simplex of the barycentric subdivision the field of a simplex multiplies
the coordinate of each vertex by a rate which decreases strictly along the flag in the opposite
order. So this field and the field of the subdivision both increase the weight off a set of
vertices where it is small, and their opposites, respectively the field of the subdivision, both
increase the share of the lower vertices against at most two upper ones.

## Main results

* `Canon.simplexField_sum_simplexBarycentre`;
* `Canon.sum_flagRate_pos`, `Canon.sum_simplexField_pos`;
* `Canon.share_flagRate_neg`, `Canon.share_simplexField_pos`.
-/

noncomputable section

open Finset

namespace Canon

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The weight, per point, of the vertices of a flag from a given one on. -/
def upperWeight (F : ι → Finset κ) (y : ι → ℝ) (v : ι) : ℝ :=
  ∑ w with F v ⊆ F w, y w / (F w).card

/-- The rate at which the field of a simplex multiplies the coordinate of a vertex of a flag, for
the sum of squares `Q` of the coordinates in the simplex. -/
def flagRate (F : ι → Finset κ) (Q : ℝ) (y : ι → ℝ) (v : ι) : ℝ :=
  Q + y v / (F v).card - 2 * upperWeight F y v

variable {F : ι → Finset κ} {y : ι → ℝ} {s : Finset ι} {Q : ℝ}

omit [Fintype ι] in
/-- A square of a sum along a chain is the sum of each term times twice the sum above it less
itself. -/
theorem sq_sum_eq_sum_mul_chain {U : Finset ι} (c : ι → ℝ)
    (hch : ∀ v ∈ U, ∀ w ∈ U, F v ⊆ F w ∨ F w ⊆ F v) (hinj : Set.InjOn F U) :
    (∑ v ∈ U, c v) ^ 2 = ∑ v ∈ U, c v * (2 * (∑ w ∈ U with F v ⊆ F w, c w) - c v) := by
  classical
  have key : ∀ v ∈ U, ∑ w ∈ U, c v * c w = (∑ w ∈ U with F v ⊆ F w, c v * c w) +
      (∑ w ∈ U with F w ⊆ F v, c v * c w) - c v * c v := fun v hv => by
    rw [eq_sub_iff_add_eq, sum_filter, sum_filter, ← sum_add_distrib,
      ← Finset.sum_ite_eq' U v (fun w => c v * c w) |>.trans (if_pos hv), ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rcases hch v hv w hw with h | h <;> by_cases e : w = v
    · subst e; simp
    · have hn : ¬F w ⊆ F v := fun h' => e (hinj hw hv (h'.antisymm h))
      simp [h, hn, e]
    · subst e; simp
    · have hn : ¬F v ⊆ F w := fun h' => e (hinj hw hv (h.antisymm h'))
      simp [h, hn, e]
  have swap : ∑ v ∈ U, (∑ w ∈ U with F w ⊆ F v, c v * c w) =
      ∑ v ∈ U, (∑ w ∈ U with F v ⊆ F w, c v * c w) := by
    simp only [sum_filter]
    rw [sum_comm]
    simp only [mul_comm (c _) (c _)]
  rw [sq, sum_mul_sum, sum_congr rfl key, sum_sub_distrib, sum_add_distrib, swap, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum]
  ring

/-- In the coordinates of a flag the field of a simplex multiplies each coordinate by its rate. -/
theorem simplexField_sum_simplexBarycentre [Fintype κ] (hy : y ∈ closedSimplex s)
    (hch : ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v) (hinj : Set.InjOn F s) :
    simplexField (∑ v, y v • simplexBarycentre (F v)) =
      ∑ v, (y v * flagRate F (∑ i, (∑ v, y v • simplexBarycentre (F v)) i ^ 2) y v) •
        simplexBarycentre (F v) := by
  classical
  set x := ∑ v, y v • simplexBarycentre (F v) with hx
  funext i
  let U := s.filter fun v => i ∈ F v
  have hcoord : ∀ g : ι → ℝ, (∀ v ∉ s, g v = 0) →
      (∑ v, g v • simplexBarycentre (F v)) i = ∑ v ∈ U, g v / (F v).card := fun g hg => by
    rw [Finset.sum_apply, sum_filter, ← Finset.sum_subset (subset_univ s)]
    · refine sum_congr rfl fun v _ => ?_
      by_cases h : i ∈ F v <;> simp [simplexBarycentre, h, div_eq_mul_inv]
    · exact fun v _ hv => by simp [hg v hv]
  have hxi : x i = ∑ v ∈ U, y v / (F v).card := hcoord y hy.2
  have hup : ∀ v ∈ U, upperWeight F y v = ∑ w ∈ U with F v ⊆ F w, y w / (F w).card := fun v hv => by
    refine (sum_subset (fun w hw => by simp_all) fun w hw hwU => ?_).symm
    have hvw := (mem_filter.1 hw).2
    rw [hy.2 w fun hws => hwU (mem_filter.2 ⟨mem_filter.2 ⟨hws, hvw (mem_filter.1 hv).2⟩, hvw⟩),
      zero_div]
  show x i * (∑ j, x j ^ 2 - x i) = _
  rw [hcoord _ fun v hv => by rw [hy.2 v hv, zero_mul]]
  have hsq := sq_sum_eq_sum_mul_chain (U := U) (fun v => y v / (F v).card)
    (fun v hv w hw => hch v (mem_filter.1 hv).1 w (mem_filter.1 hw).1)
    (hinj.mono fun v hv => (mem_filter.1 hv).1)
  rw [mul_sub, ← sq, hxi, hsq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [flagRate, hup v hv]
  ring

/-- The rates decrease strictly against the order of a flag. -/
theorem flagRate_add_le {v w : ι} (hy : ∀ u, 0 ≤ y u) (hvw : F v ⊂ F w) :
    flagRate F Q y v + (y v / (F v).card + y w / (F w).card) ≤ flagRate F Q y w := by
  classical
  have h : y v / (F v).card + upperWeight F y w ≤ upperWeight F y v := by
    have hv : v ∉ univ.filter (F w ⊆ F ·) := fun h => hvw.not_subset (mem_filter.1 h).2
    rw [upperWeight, upperWeight]
    refine le_of_eq_of_le (sum_insert (f := fun u => y u / ((F u).card : ℝ)) hv).symm ?_
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ =>
      div_nonneg (hy u) (Nat.cast_nonneg _)
    rcases mem_insert.1 hu with rfl | hu
    · simp
    · exact mem_filter.2 ⟨mem_univ u, hvw.subset.trans (mem_filter.1 hu).2⟩
  simp only [flagRate]
  linarith

/-- Off a set of vertices that is closed downwards the field of a simplex increases the weight
where it is small. -/
theorem sum_flagRate_pos {D : Finset ι} (hy : y ∈ closedSimplex s)
    (hD : ∀ v ∈ D, ∀ w ∈ s, F v ⊆ F w → w ∈ D) (hpos : 0 < ∑ v ∈ D, y v)
    (hsmall : 2 * ∑ v ∈ D, y v < Q) :
    0 < ∑ v ∈ D, y v * flagRate F Q y v := by
  classical
  have hrate : ∀ v ∈ D, y v * (Q - 2 * ∑ w ∈ D, y w) ≤ y v * flagRate F Q y v := fun v hv => by
    refine mul_le_mul_of_nonneg_left ?_ (hy.1.1 v)
    have h : upperWeight F y v ≤ ∑ w ∈ D, y w := calc
      upperWeight F y v ≤ ∑ w with F v ⊆ F w, y w := sum_le_sum fun w _ => by
        rcases Nat.eq_zero_or_pos (F w).card with h | h
        · simp [h, hy.1.1 w]
        · exact div_le_self (hy.1.1 w) (by exact_mod_cast h)
      _ ≤ ∑ w ∈ D, y w := by
        rw [sum_filter, ← Finset.sum_subset (subset_univ D) (f := fun w => ite _ (y w) 0)]
        · refine sum_le_sum fun w _ => ?_
          split_ifs
          exacts [le_rfl, hy.1.1 w]
        · intro w _ hwD
          split_ifs with hw
          · exact hy.2 w fun hws => hwD (hD v hv w hws hw)
          · rfl
    simp only [flagRate]
    linarith [div_nonneg (hy.1.1 v) (Nat.cast_nonneg (F v).card)]
  refine lt_of_lt_of_le ?_ (sum_le_sum hrate)
  rw [← sum_mul]
  exact mul_pos hpos (by linarith)

/-- The field of a simplex increases the weight off a face where it is small. -/
theorem sum_simplexField_pos {D : Finset ι} (hy : y ∈ closedSimplex s) (hpos : 0 < ∑ v ∈ D, y v)
    (hsmall : (s.card : ℝ) * ∑ v ∈ D, y v < 1) : 0 < ∑ v ∈ D, simplexField y v := by
  have hQ := one_le_card_mul_sum_sq hy
  have hle : ∀ v ∈ D, y v * (∑ j, y j ^ 2 - ∑ w ∈ D, y w) ≤ simplexField y v := fun v hv =>
    mul_le_mul_of_nonneg_left
      (sub_le_sub_left (single_le_sum (fun w _ => hy.1.1 w) hv) _) (hy.1.1 v)
  refine lt_of_lt_of_le ?_ (sum_le_sum hle)
  rw [← sum_mul]
  refine mul_pos hpos (sub_pos.2 (lt_of_not_ge fun h => ?_))
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s.card)]

/-- Against the order of a flag the opposite of the field of a simplex increases the share of the
lower vertices. -/
theorem share_flagRate_neg {P G : Finset ι} (hy : ∀ u, 0 ≤ y u)
    (hPG : ∀ v ∈ P, ∀ w ∈ G, y v ≠ 0 → y w ≠ 0 → F v ⊂ F w) (hne : ∀ v ∈ P, (F v).Nonempty)
    (hP : 0 < ∑ v ∈ P, y v) (hG : 0 < ∑ w ∈ G, y w) :
    (∑ v ∈ P, y v * flagRate F Q y v) * (∑ w ∈ G, y w) -
      (∑ v ∈ P, y v) * (∑ w ∈ G, y w * flagRate F Q y w) < 0 := by
  have e : (∑ v ∈ P, y v * flagRate F Q y v) * (∑ w ∈ G, y w) -
      (∑ v ∈ P, y v) * (∑ w ∈ G, y w * flagRate F Q y w) =
      ∑ v ∈ P, ∑ w ∈ G, y v * y w * (flagRate F Q y v - flagRate F Q y w) := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  obtain ⟨v₀, hv₀, hv₀0⟩ := exists_lt_of_sum_lt (s := P) (f := fun _ => (0 : ℝ)) (g := y)
    (by simpa using hP)
  obtain ⟨w₀, hw₀, hw₀0⟩ := exists_lt_of_sum_lt (s := G) (f := fun _ => (0 : ℝ)) (g := y)
    (by simpa using hG)
  have hterm : ∀ v ∈ P, ∀ w ∈ G, y v * y w * (flagRate F Q y v - flagRate F Q y w) ≤ 0 ∧
      (0 < y v → 0 < y w → y v * y w * (flagRate F Q y v - flagRate F Q y w) < 0) := by
    intro v hv w hw
    by_cases h : y v ≠ 0 ∧ y w ≠ 0
    · have hle := flagRate_add_le (Q := Q) hy (hPG v hv w hw h.1 h.2)
      have hpos : 0 < y v / (F v).card := div_pos ((hy v).lt_of_ne' h.1)
        (by exact_mod_cast (hne v hv).card_pos)
      have hlt : flagRate F Q y v < flagRate F Q y w := by
        linarith [div_nonneg (hy w) (Nat.cast_nonneg (α := ℝ) (F w).card)]
      have hlt' := mul_neg_of_pos_of_neg
        (mul_pos ((hy v).lt_of_ne' h.1) ((hy w).lt_of_ne' h.2)) (sub_neg.2 hlt)
      exact ⟨hlt'.le, fun _ _ => hlt'⟩
    · rcases not_and_or.1 h with h | h <;>
        simp only [ne_eq, not_not] at h <;> exact ⟨by simp [h], fun a b => absurd h (by linarith)⟩
  rw [e]
  refine sum_neg' (fun v hv => sum_nonpos fun w hw => (hterm v hv w hw).1) ⟨v₀, hv₀, ?_⟩
  exact sum_neg' (fun w hw => (hterm v₀ hv₀ w hw).1)
    ⟨w₀, hw₀, (hterm v₀ hv₀ w₀ hw₀).2 hv₀0 hw₀0⟩

/-- Against at most two others the field of a simplex increases the share of some vertices when it
is less than a third. -/
theorem share_simplexField_pos {P G : Finset ι} (hy : ∀ u, 0 ≤ y u) (hG : G.card ≤ 2)
    (hP : 0 < ∑ v ∈ P, y v) (hPG : 2 * ∑ v ∈ P, y v < ∑ w ∈ G, y w) :
    0 < (∑ v ∈ P, simplexField y v) * (∑ w ∈ G, y w) -
      (∑ v ∈ P, y v) * (∑ w ∈ G, simplexField y w) := by
  set p := ∑ v ∈ P, y v
  set g := ∑ w ∈ G, y w
  have e : ∀ S : Finset ι, ∑ v ∈ S, simplexField y v =
      (∑ v ∈ S, y v) * ∑ j, y j ^ 2 - ∑ v ∈ S, y v ^ 2 := fun S => by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by simp only [simplexField]; ring
  have h2 : g ^ 2 ≤ 2 * ∑ w ∈ G, y w ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := G) (f := y)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (sum_nonneg fun _ _ => sq_nonneg _))
  have hp2 : ∑ v ∈ P, y v ^ 2 ≤ p ^ 2 := sum_sq_le_sq_sum_of_nonneg fun v _ => hy v
  rw [e, e]
  nlinarith [mul_le_mul_of_nonneg_left h2 hP.le,
    mul_le_mul_of_nonneg_left hp2 (by linarith : 0 ≤ g),
    mul_pos (mul_pos hP (by linarith : (0 : ℝ) < g)) (sub_pos.2 hPG)]

end Canon

end
