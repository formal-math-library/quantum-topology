/-
Loops through the regions of the picture of a tangle.
-/
import Canon.Lemmas.Tangle.EdgeClass
import Canon.Lemmas.Tangle.WallLoop

/-!
# Loops through the regions of the picture of a tangle

Over a point `(x, z)` of the plane that is not on the picture of a tangle there is a loop in its
complement: from the base point along the front wall of the box to `(x, -1, z)`, straight to the
back wall, and home along the back, the left and the front wall.  It is the same for the points of a
region of the picture.  Around a crossing the loops of the four regions satisfy one relation, since
one half of the way to the back meets only the front strand, and the other half only the back one.

## Main definitions and results

* `TangleB.regionLoop`: the class of the loop over a point of the plane.
* `TangleB.regionLoop_eq`: it is constant on a rectangle that misses the picture.
* `TangleB.regionLoop_cross`: the relation at a crossing.
-/

open Set unitInterval MulOpposite

noncomputable section

namespace TangleB

variable {a c : ℕ} (T : TangleB a c)

/-! ### Boxes -/

/-- The points of the box with the opposite corners `p` and `p'`. -/
theorem mem_uIcc_iff {p p' q : ℝ × ℝ × ℝ} : q ∈ uIcc p p' ↔
    q.1 ∈ uIcc p.1 p'.1 ∧ q.2.1 ∈ uIcc p.2.1 p'.2.1 ∧ q.2.2 ∈ uIcc p.2.2 p'.2.2 := by
  rw [uIcc_prod_eq, uIcc_prod_eq, mem_prod, mem_prod]

theorem convex_uIcc_prod (p p' : ℝ × ℝ × ℝ) : Convex ℝ (uIcc p p') := by
  rw [uIcc_prod_eq, uIcc_prod_eq]
  exact (convex_uIcc _ _).prod ((convex_uIcc _ _).prod (convex_uIcc _ _))

variable {T} {x x' y m z z' : ℝ}

/-- The triangle rule in a box that misses the tangle. -/
theorem edge_mul_edge_of_box {b : T.complement} {p q r s t : ℝ × ℝ × ℝ}
    (h : uIcc p q ⊆ T.complement) (hr : r ∈ uIcc p q) (hs : s ∈ uIcc p q) (ht : t ∈ uIcc p q) :
    edge b r s * edge b s t = edge b r t :=
  edge_mul_edge (convex_uIcc_prod _ _) h hr hs ht

theorem uIcc_wall_subset (hy : y = -1 ∨ y = 1) :
    uIcc (0, y, 0) (T.width, y, T.height) ⊆ T.complement := by
  intro q hq
  rw [mem_uIcc_iff, uIcc_of_le T.width_pos.le, uIcc_self, uIcc_of_le T.height_pos.le,
    mem_singleton_iff] at hq
  obtain ⟨hx, hq, hz⟩ := hq
  refine T.mem_complement_of_wall ⟨hx, ?_, hz⟩ ?_
  · rcases hy with rfl | rfl <;> rw [hq] <;> norm_num
  · rw [hq]; exact Or.inr (Or.inr hy)

theorem mem_uIcc_wall {q : T.complement} (hq : q.1.2.1 = y) :
    q.1 ∈ uIcc (0, y, 0) (T.width, y, T.height) := by
  rw [mem_uIcc_iff, uIcc_of_le T.width_pos.le, uIcc_self, uIcc_of_le T.height_pos.le]
  exact ⟨q.2.1.1, hq, q.2.1.2.2⟩

/-! ### The loops -/

variable (T)

/-- The way home from the point `(x, 1, z)` of the back wall: to its upper left corner, to the
front, and to the base point. -/
def wayHome (x z : ℝ) : (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ :=
  edge T.basePoint (x, 1, z) (0, 1, T.height) *
    (edge T.basePoint (0, 1, T.height) (0, -1, T.height) *
      edge T.basePoint (0, -1, T.height) T.basePoint.1)

/-- The way from the base point along the front wall and straight to the depth `y`. -/
def wayIn (y x z : ℝ) : (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ :=
  edge T.basePoint T.basePoint.1 (x, -1, z) * edge T.basePoint (x, -1, z) (x, y, z)

/-- The way from the depth `y` straight to the back wall and home. -/
def wayOut (y x z : ℝ) : (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ :=
  edge T.basePoint (x, y, z) (x, 1, z) * wayHome T x z

/-- The class of the loop over the point `(x, z)` of the plane: along the front wall to the point,
straight to the back wall, and home along the back, the left and the front wall. -/
def regionLoop (x z : ℝ) : (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ :=
  wayIn T 1 x z * wayHome T x z

variable {T}

theorem wayIn_mul_wayOut (h : uIcc (x, -1, z) (x, 1, z) ⊆ T.complement)
    (hm : m ∈ Icc (-1 : ℝ) 1) : wayIn T m x z * wayOut T m x z = regionLoop T x z := by
  rw [regionLoop, wayIn, wayIn, wayOut, ← mul_assoc, mul_assoc (edge _ _ _),
    edge_mul_edge_of_box h left_mem_uIcc _ right_mem_uIcc]
  simpa [mem_uIcc_iff] using hm

theorem edge_mul_wayHome (h : (x, 1, z) ∈ T.complement) (h' : (x', 1, z') ∈ T.complement) :
    edge T.basePoint (x, 1, z) (x', 1, z') * wayHome T x' z' = wayHome T x z := by
  rw [wayHome, ← mul_assoc, edge_mul_edge_of_box (uIcc_wall_subset (Or.inr rfl))
    (mem_uIcc_wall (q := ⟨_, h⟩) rfl) (mem_uIcc_wall (q := ⟨_, h'⟩) rfl), wayHome]
  simp [mem_uIcc_iff, T.height_pos.le]

/-- In front of the tangle the way in may be moved. -/
theorem wayIn_mul_edge (h : uIcc (x, -1, z) (x', m, z') ⊆ T.complement) :
    wayIn T m x z * edge T.basePoint (x, m, z) (x', m, z') = wayIn T m x' z' := by
  have h₁ : (x, -1, z) ∈ uIcc (x, -1, z) (x', m, z') := left_mem_uIcc
  have h₂ : (x', -1, z') ∈ uIcc (x, -1, z) (x', m, z') := by simp [mem_uIcc_iff]
  have h₃ : (x, m, z) ∈ uIcc (x, -1, z) (x', m, z') := by simp [mem_uIcc_iff]
  rw [wayIn, mul_assoc, edge_mul_edge_of_box h h₁ h₃ right_mem_uIcc,
    ← edge_mul_edge_of_box h h₁ h₂ right_mem_uIcc, ← mul_assoc,
    edge_mul_edge_of_box (uIcc_wall_subset (Or.inl rfl)) (mem_uIcc_wall (q := T.basePoint) rfl)
      (mem_uIcc_wall (q := ⟨_, h h₁⟩) rfl) (mem_uIcc_wall (q := ⟨_, h h₂⟩) rfl), wayIn]

/-- Behind the tangle the way out may be moved. -/
theorem edge_mul_wayOut (h : uIcc (x, m, z) (x', 1, z') ⊆ T.complement) :
    edge T.basePoint (x, m, z) (x', m, z') * wayOut T m x' z' = wayOut T m x z := by
  have h₁ : (x, 1, z) ∈ uIcc (x, m, z) (x', 1, z') := by simp [mem_uIcc_iff]
  have h₂ : (x', m, z') ∈ uIcc (x, m, z) (x', 1, z') := by simp [mem_uIcc_iff]
  rw [wayOut, wayOut, ← edge_mul_wayHome (h h₁) (h right_mem_uIcc), ← mul_assoc, ← mul_assoc,
    edge_mul_edge_of_box h left_mem_uIcc h₂ right_mem_uIcc,
    edge_mul_edge_of_box h left_mem_uIcc h₁ right_mem_uIcc]

/-- **Region loops are constant on a rectangle that misses the picture.** -/
theorem regionLoop_eq (h : uIcc (x, -1, z) (x', 1, z') ⊆ T.complement) :
    regionLoop T x z = regionLoop T x' z' := by
  rw [regionLoop, regionLoop, ← wayIn_mul_edge h, mul_assoc, edge_mul_wayHome]
  · exact h (by simp [mem_uIcc_iff])
  · exact h right_mem_uIcc

/-- On the left of the picture the loop is trivial. -/
theorem regionLoop_zero (hz : z ∈ Icc 0 T.height) : regionLoop T 0 z = 1 := by
  have hl : uIcc (0, -1, 0) (0, 1, T.height) ⊆ T.complement := by
    intro q hq
    rw [mem_uIcc_iff, uIcc_self, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      uIcc_of_le T.height_pos.le, mem_singleton_iff] at hq
    exact T.mem_complement_of_wall ⟨by rw [hq.1]; exact ⟨le_rfl, T.width_pos.le⟩, hq.2⟩
      (Or.inl hq.1)
  have hc : ∀ {y w : ℝ}, y ∈ Icc (-1 : ℝ) 1 → w ∈ Icc 0 T.height →
      (0, y, w) ∈ uIcc ((0, -1, 0) : ℝ × ℝ × ℝ) (0, 1, T.height) := fun hy hw => by
    rw [mem_uIcc_iff, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le T.height_pos.le]
    exact ⟨left_mem_uIcc, hy, hw⟩
  have hH : T.height ∈ Icc 0 T.height := ⟨T.height_pos.le, le_rfl⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h0 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hf := hl (hc h0 hz)
  have hf' := hl (hc h0 hH)
  rw [regionLoop, wayIn, wayHome, mul_assoc, ← mul_assoc (edge _ (0, 1, z) _),
    edge_mul_edge_of_box hl (hc h1 hz) (hc h1 hH) (hc h0 hH), ← mul_assoc (edge _ (0, -1, z) _),
    edge_mul_edge_of_box hl (hc h0 hz) (hc h1 hz) (hc h0 hH),
    edge_mul_edge_of_box (uIcc_wall_subset (Or.inl rfl)) (mem_uIcc_wall (q := ⟨_, hf⟩) rfl)
      (mem_uIcc_wall (q := ⟨_, hf'⟩) rfl) (mem_uIcc_wall (q := T.basePoint) rfl),
    edge_mul_edge_of_box (uIcc_wall_subset (Or.inl rfl)) (mem_uIcc_wall (q := T.basePoint) rfl)
      (mem_uIcc_wall (q := ⟨_, hf⟩) rfl) (mem_uIcc_wall (q := T.basePoint) rfl),
    edge_self T.basePoint.2]

/-- Two region loops which part at the depth `m`: the way in, across, and back out in front. -/
theorem regionLoop_mul_inv (hm : m ∈ Icc (-1 : ℝ) 1)
    (h : uIcc (x, -1, z) (x, 1, z) ⊆ T.complement)
    (h' : uIcc (x', -1, z') (x', 1, z') ⊆ T.complement)
    (hb : uIcc (x, m, z) (x', 1, z') ⊆ T.complement) :
    regionLoop T x z * (regionLoop T x' z')⁻¹ =
      wayIn T m x z * edge T.basePoint (x, m, z) (x', m, z') * (wayIn T m x' z')⁻¹ := by
  rw [← wayIn_mul_wayOut h hm, ← wayIn_mul_wayOut h' hm, ← edge_mul_wayOut hb]
  group

/-- **The region loops around a crossing.**  At the height `z'` above a crossing and `z` below it
there are points at `n` and `s` between the strands and points at `w` and `e` on their two sides;
the plane of depth `m` parts the strands, and the front strand runs between `n` and `e` and between
`w` and `s`.  The meridian of the front strand, with its way in front of the tangle, is the same
above the crossing and below it. -/
theorem regionLoop_cross {w e n s : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (hn : n ∈ uIcc w e) (hs : s ∈ uIcc w e)
    (hplane : uIcc (w, m, z) (e, m, z') ⊆ T.complement)
    (hw : uIcc (w, -1, z) (w, 1, z') ⊆ T.complement)
    (he : uIcc (e, -1, z) (e, 1, z') ⊆ T.complement)
    (hN : uIcc (w, -1, z') (n, m, z') ⊆ T.complement)
    (hN' : uIcc (n, m, z') (e, 1, z') ⊆ T.complement)
    (hS : uIcc (e, -1, z) (s, m, z) ⊆ T.complement)
    (hS' : uIcc (s, m, z) (w, 1, z) ⊆ T.complement) :
    regionLoop T n z' * (regionLoop T e z)⁻¹ = regionLoop T w z' * (regionLoop T s z)⁻¹ := by
  have hline : ∀ {x y : ℝ}, uIcc (x, -1, y) (x, m, y) ⊆ T.complement →
      uIcc (x, m, y) (x, 1, y) ⊆ T.complement →
      wayIn T m x y * wayOut T m x y = regionLoop T x y := by
    refine fun {x y} h h' => wayIn_mul_wayOut (fun q hq => ?_) hm
    rw [mem_uIcc_iff, uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] at hq
    rcases le_total q.2.1 m with hle | hle
    · exact h (mem_uIcc_iff.2 ⟨hq.1, by rw [uIcc_of_le hm.1]; exact ⟨hq.2.1.1, hle⟩, hq.2.2⟩)
    · exact h' (mem_uIcc_iff.2 ⟨hq.1, by rw [uIcc_of_le hm.2]; exact ⟨hle, hq.2.1.2⟩, hq.2.2⟩)
  have hsub : ∀ {p p' q q' : ℝ × ℝ × ℝ}, uIcc p p' ⊆ T.complement → q ∈ uIcc p p' →
      q' ∈ uIcc p p' → uIcc q q' ⊆ T.complement := fun h hq hq' => (uIcc_subset_uIcc hq hq').trans h
  -- the points of the middle plane
  have hp : ∀ {r t q : ℝ × ℝ × ℝ}, r ∈ uIcc (w, m, z) (e, m, z') →
      t ∈ uIcc (w, m, z) (e, m, z') → q ∈ uIcc (w, m, z) (e, m, z') →
      edge T.basePoint r q * edge T.basePoint q t = edge T.basePoint r t :=
    fun hr ht hq => edge_mul_edge_of_box hplane hr hq ht
  have hn' : (n, m, z') ∈ uIcc (w, m, z) (e, m, z') := by simpa [mem_uIcc_iff] using hn
  have hs' : (s, m, z) ∈ uIcc (w, m, z) (e, m, z') := by simpa [mem_uIcc_iff] using hs
  have hw₀ : (w, m, z) ∈ uIcc (w, m, z) (e, m, z') := left_mem_uIcc
  have hw₁ : (w, m, z') ∈ uIcc (w, m, z) (e, m, z') := by simp [mem_uIcc_iff]
  have he₀ : (e, m, z) ∈ uIcc (w, m, z) (e, m, z') := by simp [mem_uIcc_iff]
  have he₁ : (e, m, z') ∈ uIcc (w, m, z) (e, m, z') := right_mem_uIcc
  -- the four loops
  have rn : regionLoop T n z' = wayIn T m w z' * edge T.basePoint (w, m, z') (e, m, z) *
      wayOut T m e z := by
    rw [← hline (hsub hN (by simp [mem_uIcc_iff]) (by simp))
      (hsub hN' (by simp) (by simp [mem_uIcc_iff])), ← wayIn_mul_edge hN, ← edge_mul_wayOut hN',
      ← edge_mul_wayOut (x := e) (x' := e) (z := z') (z' := z) (m := m)
        (hsub he (by simp [mem_uIcc_iff, hm.1, hm.2]) (by simp [mem_uIcc_iff])), ← hp hw₁ he₀ he₁,
      ← hp hw₁ he₁ hn']
    simp only [mul_assoc]
  have rs : regionLoop T s z = wayIn T m e z * edge T.basePoint (e, m, z) (w, m, z) *
      wayOut T m w z := by
    rw [← hline (hsub hS (by simp [mem_uIcc_iff]) (by simp))
      (hsub hS' (by simp) (by simp [mem_uIcc_iff])), ← wayIn_mul_edge hS, ← edge_mul_wayOut hS',
      ← hp he₀ hw₀ hs']
    simp only [mul_assoc]
  have re : regionLoop T e z = wayIn T m e z * wayOut T m e z :=
    (hline (hsub he (by simp) (by simp [mem_uIcc_iff, hm.1, hm.2]))
      (hsub he (by simp [mem_uIcc_iff, hm.1, hm.2]) (by simp [mem_uIcc_iff]))).symm
  have rw' : regionLoop T w z' = wayIn T m w z' * edge T.basePoint (w, m, z') (w, m, z) *
      wayOut T m w z := by
    rw [← hline (hsub hw (by simp [mem_uIcc_iff]) (by simp [mem_uIcc_iff, hm.1, hm.2]))
      (hsub hw (by simp [mem_uIcc_iff, hm.1, hm.2]) (by simp)),
      ← edge_mul_wayOut (x := w) (x' := w) (z := z') (z' := z) (m := m)
        (hsub hw (by simp [mem_uIcc_iff, hm.1, hm.2]) (by simp [mem_uIcc_iff]))]
    simp only [mul_assoc]
  have hinv : (edge T.basePoint (e, m, z) (w, m, z))⁻¹ = edge T.basePoint (w, m, z) (e, m, z) :=
    inv_edge (convex_uIcc_prod _ _) hplane he₀ hw₀
  rw [rn, rs, re, rw', mul_inv_rev, mul_inv_rev, mul_inv_rev, hinv, ← hp hw₁ he₀ hw₀]
  group

end TangleB
