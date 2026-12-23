import Canon.Other.Proofs.Lemmas.Knot.Polygon.KnotType

/-!
# Triangle moves

Replacing the edge `a b` of an embedded polygon by `a c`, `c b` keeps it embedded and keeps its
type when the triangle `a b c` is not degenerate and meets the other edges in `a b` only.
The edge is taken to be the last one; `Canon.Polygon.rotate` brings any edge there.
-/

noncomputable section

open Set

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {p : ℕ → E} {c : E}

/-- The triangle on the last edge with apex `c` is not degenerate and meets the other edges of
the polygon in the last edge only. -/
structure IsFreeTriangle (m : ℕ) (p : ℕ → E) (c : E) : Prop where
  indep : ∀ s t : ℝ, s • (p m - p (m - 1)) + t • (c - p (m - 1)) = 0 → s = 0 ∧ t = 0
  disjoint : ∀ i < m - 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, 0 ≤ s → 0 < t → s + t ≤ 1 →
    p i + r • (p (i + 1) - p i) ≠
      p (m - 1) + s • (p m - p (m - 1)) + t • (c - p (m - 1))

/-- The apex may move straight to the middle of the last edge through free triangles. -/
theorem IsFreeTriangle.toMiddle (hc : IsFreeTriangle m p c) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    IsFreeTriangle m p
      ((1 - u) • (p (m - 1) + (1 / 2 : ℝ) • (p m - p (m - 1))) + u • c) := by
  have e : (1 - u) • (p (m - 1) + (1 / 2 : ℝ) • (p m - p (m - 1))) + u • c - p (m - 1) =
      ((1 - u) / 2) • (p m - p (m - 1)) + u • (c - p (m - 1)) := by module
  refine ⟨fun s t h => ?_, fun i hi r hr s t hs ht hst h => ?_⟩
  · rw [e] at h
    obtain ⟨h1, h2⟩ := hc.indep (s + t * ((1 - u) / 2)) (t * u) (by rw [← h]; module)
    obtain rfl : t = 0 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact ⟨by simpa using h1, rfl⟩
  · rw [e] at h
    exact hc.disjoint i hi r hr (s + t * ((1 - u) / 2)) (t * u) (by nlinarith)
      (mul_pos ht hu) (by nlinarith) (h.trans (by module))

/-- A free triangle gives an embedded polygon. -/
theorem IsFreeTriangle.isEmbedded (hc : IsFreeTriangle m p c) (h : IsEmbedded m p) :
    IsEmbedded (m + 1) (insertLast m p c) := by
  have hm := h.pos
  have hml : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have old : ∀ i < m - 1, insertLast m p c i = p i ∧ insertLast m p c (i + 1) = p (i + 1) :=
    fun i hi => ⟨if_pos (by omega), if_pos (by omega)⟩
  have first : ∀ r : ℝ, insertLast m p c (m - 1) +
      r • (insertLast m p c (m - 1 + 1) - insertLast m p c (m - 1)) =
      p (m - 1) + (0 : ℝ) • (p m - p (m - 1)) + r • (c - p (m - 1)) := fun r => by
    rw [hml]
    simp [insertLast, show m - 1 < m by omega]
  have second : ∀ r : ℝ, insertLast m p c m + r • (insertLast m p c (m + 1) - insertLast m p c m) =
      p (m - 1) + r • (p m - p (m - 1)) + (1 - r) • (c - p (m - 1)) := fun r => by
    simp only [insertLast, lt_irrefl, if_false, if_true, show ¬ m + 1 < m by omega,
      show ¬ m + 1 = m by omega, ← h.closed]
    module
  -- an edge of the old polygon misses both new edges
  have miss : ∀ i < m - 1, ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1,
      (p i + a • (p (i + 1) - p i) ≠
        p (m - 1) + (0 : ℝ) • (p m - p (m - 1)) + b • (c - p (m - 1))) ∧
      (p i + a • (p (i + 1) - p i) ≠
        p (m - 1) + b • (p m - p (m - 1)) + (1 - b) • (c - p (m - 1))) := fun i hi a ha b hb => by
    refine ⟨fun e => ?_, hc.disjoint i hi a (Ico_subset_Icc_self ha) b (1 - b) hb.1
      (by linarith [hb.2]) (by linarith)⟩
    rcases hb.1.lt_or_eq with hb0 | rfl
    · exact hc.disjoint i hi a (Ico_subset_Icc_self ha) 0 b le_rfl hb0 (by linarith [hb.2]) e
    · have := (h.injective i (by omega) (m - 1) (by omega) a ha 0 ⟨le_rfl, one_pos⟩
        (by rw [e]; module)).1
      omega
  refine ⟨Nat.succ_pos m, by simp [insertLast, hm], fun i hi j hj a ha b hb e => ?_⟩
  obtain hi' | hi' | hi' : i < m - 1 ∨ i = m - 1 ∨ i = m := by omega
  all_goals obtain hj' | hj' | hj' : j < m - 1 ∨ j = m - 1 ∨ j = m := by omega
  · rw [(old i hi').1, (old i hi').2, (old j hj').1, (old j hj').2] at e
    exact h.injective i (by omega) j (by omega) a ha b hb e
  · rw [(old i hi').1, (old i hi').2, hj', first] at e
    exact absurd e (miss i hi' a ha b hb).1
  · rw [(old i hi').1, (old i hi').2, hj', second] at e
    exact absurd e (miss i hi' a ha b hb).2
  · rw [(old j hj').1, (old j hj').2, hi', first] at e
    exact absurd e.symm (miss j hj' b hb a ha).1
  · rw [hi', hj', first, first] at e
    obtain ⟨-, h2⟩ := hc.indep 0 (a - b) (by linear_combination (norm := module) e)
    exact ⟨by omega, by linarith⟩
  · rw [hi', hj', first, second] at e
    obtain ⟨h1, h2⟩ := hc.indep (-b) (a - (1 - b)) (by linear_combination (norm := module) e)
    exact absurd ha.2 (by linarith)
  · rw [(old j hj').1, (old j hj').2, hi', second] at e
    exact absurd e.symm (miss j hj' b hb a ha).2
  · rw [hi', hj', second, first] at e
    obtain ⟨h1, h2⟩ := hc.indep a (1 - a - b) (by linear_combination (norm := module) e)
    exact absurd hb.2 (by linarith)
  · rw [hi', hj', second, second] at e
    obtain ⟨h1, -⟩ := hc.indep (a - b) (b - a) (by linear_combination (norm := module) e)
    exact ⟨by omega, by linarith⟩

/-- A triangle move does not change the type. -/
theorem type_triangleMove (h : IsEmbedded m p) (hc : IsFreeTriangle m p c) :
    type (insertLast m p c) (hc.isEmbedded h) = type p h := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine Eq.trans ?_ (type_insertLast_inEdge h hθ)
  symm
  refine type_eq_of_motion _ _ fun u hu => ?_
  have e : (fun k => (1 - u) • insertLast m p (p (m - 1) + (1 / 2 : ℝ) • (p m - p (m - 1))) k +
      u • insertLast m p c k) = insertLast m p
        ((1 - u) • (p (m - 1) + (1 / 2 : ℝ) • (p m - p (m - 1))) + u • c) := funext fun k => by
    simp only [insertLast]
    split_ifs <;> simp [← add_smul]
  rw [e]
  rcases hu.1.lt_or_eq with hu0 | rfl
  · exact (hc.toMiddle hu0 hu.2).isEmbedded h
  · simpa using h.insertLast_inEdge hθ

end Canon.Polygon
