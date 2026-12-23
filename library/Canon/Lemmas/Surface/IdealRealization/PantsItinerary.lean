/-
The wall itinerary of a normal curve in the triangulation of a pants pattern.
-/
import Canon.Lemmas.Order.PeriodicEnumeration
import Canon.Lemmas.Surface.NormalCurve.Strips
import Canon.Lemmas.Surface.PantsPattern.TriangularArc
import Canon.Lemmas.Surface.VertexSlide.States
import Canon.Lemmas.Surface.WallCrossing

/-!
# Normal curves of a pants pattern cross the pants curves without backtracking

Let `Q` be a pants pattern (`Surface.PantsPattern`) and `lam` an ideal triangulation with the
side labelling `Q.side`: the pants curves are the loop edges `inl c`.  Let `μ c` be the mass at
the vertex of the curve `c` (on every triangle the sum of the barycentric coordinates at the
corners on `c`) and `s c` a side function of the curve, given near the curve by `1 - μ c` up to
the sign of the colour of the pair of pants.

A normal curve system of `lam`, cut at the edges, meets the pants curves exactly at its cut
times on the loop edges, and it crosses them there, from one pair of pants into the pair of
pants of the other colour.  When the numbers of points of the system on the sides are such that
the itinerary steps (`Surface.IsItineraryStep`) lead from every loop of a pair of pants to the
loop of another curve of the same pair of pants, the cut times on the loops, with the curves
and the directions of the crossings, are a wall itinerary (`Surface.IsWallItinerary`) of each
curve of the system: two consecutive crossings are never on the same pants curve.

## Main statements

* `Surface.IsItineraryStep.eq_of_chain`: a chain of itinerary steps follows the sequence of
  states it starts on.
* `Surface.PantsPattern.side_eq_inl_iff`, `Surface.PantsPattern.mass_eq_one_iff`,
  `Surface.PantsPattern.mass_lt_one`, `Surface.PantsPattern.mass_hole`: the loops of a pants
  pattern and the mass at a curve on the triangles.
* `Surface.IdealTriangulation.IsCutStructure.mass_eq_one_iff`,
  `Surface.IdealTriangulation.IsCutStructure.eventually_pos_iff_right`,
  `Surface.IdealTriangulation.IsCutStructure.eventually_pos_iff_left`: a cut curve meets the
  pants curves at its cut times on the loops, and the sign of the side function on both sides.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary_forall_ne`,
  `Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary`: the wall itinerary of a
  curve of a normal system.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary_forall_ne_of_cone`,
  `Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary_of_cone`: the wall itinerary
  of a triangular curve of the cone.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

noncomputable section

namespace Surface

section Step

variable {F E : Type*} {side : F → Fin 3 → E} {N : F → Fin 3 → ℕ}

/-- A chain of itinerary steps which starts at a state of a sequence of itinerary steps follows
the sequence. -/
theorem IsItineraryStep.eq_of_chain (hs : SideLeTwo side) {St : ℤ → F × Fin 3 × ℕ}
    (hSt : ∀ k, IsItineraryStep side N (St k) (St (k + 1))) {k : ℤ} {L : ℕ}
    {A : ℕ → F × Fin 3 × ℕ} (h0 : A 0 = St k)
    (hA : ∀ l < L, IsItineraryStep side N (A l) (A (l + 1))) :
    ∀ l ≤ L, A l = St (k + l) := by
  intro l
  induction l with
  | zero =>
    intro _
    rw [h0, Nat.cast_zero, add_zero]
  | succ l ih =>
    intro hl
    have h1 := hA l (by omega)
    rw [ih (by omega)] at h1
    have h2 := hSt (k + l)
    rw [Nat.cast_succ, ← add_assoc]
    exact h1.unique hs h2

end Step

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ}

/-- Two corners of a triangle of a pair of pants which follow each other at the same port are
the ends of a boundary curve. -/
theorem exists_localSide_eq_inl_of_localPort_eq :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k : Fin 3), localPort c t k = localPort c t (k + 1) →
      ∃ j, localSide c t k = inl j := by
  decide

/-- The corners `0` and `2` of a triangle of a pair of pants lie at different ports. -/
theorem localPort_zero_ne_localPort_two :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3), localPort c t 0 ≠ localPort c t 2 := by
  decide

/-- The corners `0` and `2` of a triangle of the pattern lie on different curves. -/
theorem vert_zero_ne_vert_two (Q : PantsPattern P Γ) (f : P × (Bool ⊕ Fin 3)) :
    Q.vert f 0 ≠ Q.vert f 2 := by
  rw [vert_eq, vert_eq]
  exact fun h => localPort_zero_ne_localPort_two _ _ (Q.curve_injective rfl h).2

/-- A side of a triangle of the pattern is the loop on the curve `c` exactly when its two ends
lie on `c`. -/
theorem side_eq_inl_iff {f : P × (Bool ⊕ Fin 3)} {k : Fin 3} {c : Γ} :
    Q.side f k = inl c ↔ Q.vert f k = c ∧ Q.vert f (k + 1) = c := by
  rw [vert_eq, vert_eq]
  constructor
  · intro h
    rw [side_eq] at h
    rcases hl : localSide (Q.colour f.1) f.2 k with j | x
    · rw [hl, Sum.map_inl, inl.injEq] at h
      obtain ⟨h1, h2⟩ := localPort_of_localSide_eq_inl _ _ k j hl
      rw [h1, h2]
      exact ⟨h, h⟩
    · rw [hl, Sum.map_inr] at h
      exact absurd h (by simp)
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := exists_localSide_eq_inl_of_localPort_eq _ _ k
      (Q.curve_injective rfl (h1.trans h2.symm)).2
    rw [side_eq_inl hj, ← h1, (localPort_of_localSide_eq_inl _ _ k j hj).1]

/-- A side of a triangle of the pattern which is a loop is the side `1` of a hole triangle. -/
theorem eq_of_side_eq_inl {f : P × (Bool ⊕ Fin 3)} {k : Fin 3} {c : Γ} (h : Q.side f k = inl c) :
    ∃ j, f = (f.1, inr j) ∧ k = 1 ∧ Q.curve f.1 j = c := by
  obtain ⟨p, b | j⟩ := f
  · exact absurd h (by simp [side])
  · refine ⟨j, rfl, ?_⟩
    simp only [side] at h
    split_ifs at h with h0 h1
    · exact ⟨h1, inl.inj h⟩

/-- The two sides on a loop lie in pairs of pants of different colours. -/
theorem colour_ne_of_side_eq_inl {f f' : P × (Bool ⊕ Fin 3)} {k k' : Fin 3} {c : Γ}
    (h : Q.side f k = inl c) (h' : Q.side f' k' = inl c) (hne : (f, k) ≠ (f', k')) :
    Q.colour f.1 ≠ Q.colour f'.1 := by
  intro hc
  obtain ⟨j, hf, rfl, hj⟩ := eq_of_side_eq_inl h
  obtain ⟨j', hf', rfl, hj'⟩ := eq_of_side_eq_inl h'
  obtain ⟨h1, h2⟩ := Q.curve_injective hc (hj.trans hj'.symm)
  refine hne ?_
  rw [hf, hf', h1, h2]

variable [DecidableEq Γ]

/-- The mass at a curve of a point in the interior of a triangle is less than `1`. -/
theorem mass_lt_one (Q : PantsPattern P Γ) (f : P × (Bool ⊕ Fin 3)) (c : Γ) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) (hpos : ∀ i, 0 < x i) :
    (∑ i, if Q.vert f i = c then x i else 0) < 1 := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    have := hx.2
    rwa [Fin.sum_univ_three] at this
  rw [Fin.sum_univ_three]
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have hne := Q.vert_zero_ne_vert_two f
  by_cases hc0 : Q.vert f 0 = c
  · have hc2 : Q.vert f 2 ≠ c := fun h => hne (hc0.trans h.symm)
    rw [if_neg hc2]
    split_ifs <;> linarith
  · rw [if_neg hc0]
    split_ifs <;> linarith

/-- The mass at a curve of a point of a side of a triangle, not a corner, is `1` exactly when
the side is the loop on this curve. -/
theorem mass_eq_one_iff (Q : PantsPattern P Γ) (f : P × (Bool ⊕ Fin 3)) (c : Γ) {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) {k : Fin 3} (hk : x (k + 2) = 0) :
    (∑ i, if Q.vert f i = c then x i else 0) = 1 ↔ Q.side f k = inl c := by
  have hsum : x k + x (k + 1) = 1 := by
    have h := hx.1.2
    rw [Fin.sum_univ_three] at h
    fin_cases k <;> simp at hk ⊢ <;> linarith
  have e : (∑ i, if Q.vert f i = c then x i else 0) =
      (if Q.vert f k = c then x k else 0) + (if Q.vert f (k + 1) = c then x (k + 1) else 0) := by
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp at hk ⊢ <;> simp [hk]
    ring
  have hk1 : x k ≠ 1 := hx.2 k
  have hk2 : x (k + 1) ≠ 1 := hx.2 (k + 1)
  rw [e, side_eq_inl_iff]
  constructor
  · intro h
    by_cases h1 : Q.vert f k = c <;> by_cases h2 : Q.vert f (k + 1) = c
    · exact ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2, add_zero] at h
      exact absurd h hk1
    · rw [if_neg h1, if_pos h2, zero_add] at h
      exact absurd h hk2
    · rw [if_neg h1, if_neg h2, add_zero] at h
      exact absurd h zero_ne_one
  · rintro ⟨h1, h2⟩
    rw [if_pos h1, if_pos h2, hsum]

/-- The mass of a point of a hole triangle at the curve of its hole. -/
theorem mass_hole (Q : PantsPattern P Γ) (p : P) (j : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (∑ i, if Q.vert (p, inr j) i = Q.curve p j then x i else 0) = 1 - x 0 := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    have := hx.2
    rwa [Fin.sum_univ_three] at this
  have h0 : Q.vert (p, inr j) 0 ≠ Q.curve p j := by
    intro h
    have := (Q.curve_injective rfl h).2
    simp at this
  have h1 : Q.vert (p, inr j) 1 = Q.curve p j := by simp [vert]
  have h2 : Q.vert (p, inr j) 2 = Q.curve p j := by simp [vert]
  rw [Fin.sum_univ_three, if_neg h0, if_pos h1, if_pos h2]
  linarith

end PantsPattern

namespace IdealTriangulation

section Pants

variable {P Γ : Type*} [DecidableEq Γ] {S : Type*} [TopologicalSpace S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {μ s : Γ → S → ℝ}

section Piece

variable {γ : ℝ → U} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → P × (Bool ⊕ Fin 3)}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- On a piece of a cut curve in the triangulation of a pants pattern, the mass at a curve is
`1` only at the start of the piece, when the piece starts on the loop of this curve. -/
theorem IsCutStructure.mass_eq_one_iff (h : lam.IsCutStructure γ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (c : Γ) {j : ℤ} {x : ℝ} (hx : x ∈ Ico (t j) (t (j + 1))) :
    μ c (γ x : S) = 1 ↔ x = t j ∧ lam.side (f j) (a j) = inl c := by
  obtain ⟨hmem, hγ⟩ := h.lift j x ⟨hx.1, hx.2.le⟩
  rw [← hγ, hμ, hlam]
  rcases hx.1.eq_or_lt with heq | hlt
  · subst heq
    rw [Q.mass_eq_one_iff (f j) c hmem (h.start j)]
    simp
  · have h1 := Q.mass_lt_one (f j) c hmem.1 (h.pos_of_mem_Ioo j x ⟨hlt, hx.2⟩)
    constructor
    · intro h2
      exact absurd h2 h1.ne
    · rintro ⟨h2, -⟩
      exact absurd h2 hlt.ne'

/-- In the open piece of a cut curve in a hole triangle, near the loop of the hole, the side
function of the loop is positive exactly when the pair of pants has the colour `false`. -/
private theorem IsCutStructure.pos_iff_of_hole (h : lam.IsCutStructure γ m t f a b y)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    {j : ℤ} {p : P} {jj : Fin 3} (hf : f j = (p, inr jj)) {x : ℝ}
    (hx : x ∈ Ioo (t j) (t (j + 1))) (hlt : y j x 0 < 1 / 2) :
    0 < s (Q.curve p jj) (γ x : S) ↔ Q.colour p = false := by
  obtain ⟨hmem, hγ⟩ := h.lift j x ⟨hx.1.le, hx.2.le⟩
  have hpos := h.pos_of_mem_Ioo j x hx 0
  have hmass : μ (Q.curve p jj) (γ x : S) = 1 - y j x 0 := by
    rw [← hγ, hμ, hf]
    exact Q.mass_hole p jj hmem.1
  have hsx : s (Q.curve p jj) (γ x : S) = (if Q.colour p then -1 else 1) * y j x 0 := by
    have h1 := hs (Q.curve p jj) (f j) ⟨y j x, hmem⟩
    rw [hγ, hmass, hf] at h1
    rw [h1 (by linarith), sub_sub_cancel]
  rw [hsx]
  cases Q.colour p
  · simpa using hpos
  · simp only [if_true, neg_one_mul, Left.neg_pos_iff]
    constructor
    · intro h1
      exact absurd h1 (not_lt.2 hpos.le)
    · intro h1
      exact absurd h1 (by simp)

/-- Just after a cut time at which a cut curve crosses the loop of a curve of a pants pattern,
the side function of the loop is positive exactly when the curve enters a pair of pants of the
colour `false`. -/
theorem IsCutStructure.eventually_pos_iff_right (h : lam.IsCutStructure γ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    {c : Γ} {j : ℤ} (hj : lam.side (f j) (a j) = inl c) :
    ∀ᶠ x in 𝓝[>] (t j), (0 < s c (γ x : S) ↔ Q.colour (f j).1 = false) := by
  rw [hlam] at hj
  obtain ⟨jj, hf, ha, rfl⟩ := PantsPattern.eq_of_side_eq_inl hj
  have hlt := h.strictMono (lt_add_one j)
  have h0 : y j (t j) 0 = 0 := by
    have := h.start j
    rwa [ha] at this
  have hcont : ContinuousWithinAt (fun x => y j x 0) (Icc (t j) (t (j + 1))) (t j) :=
    (continuous_apply 0).continuousAt.comp_continuousWithinAt
      ((h.contDiffOn j).continuousOn (t j) ⟨le_rfl, hlt.le⟩)
  have hev : ∀ᶠ x in 𝓝[Icc (t j) (t (j + 1))] (t j), y j x 0 < 1 / 2 :=
    hcont.eventually (gt_mem_nhds (show y j (t j) 0 < 1 / 2 by rw [h0]; norm_num))
  have hev' : ∀ᶠ x in 𝓝[>] (t j), y j x 0 < 1 / 2 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
    exact hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
  filter_upwards [Ioo_mem_nhdsGT hlt, hev'] with x hx hx2
  exact h.pos_iff_of_hole hμ hs hf hx hx2

/-- Just before a cut time at which a cut curve crosses the loop of a curve of a pants pattern,
the side function of the loop is positive exactly when the curve leaves a pair of pants of the
colour `false`. -/
theorem IsCutStructure.eventually_pos_iff_left (h : lam.IsCutStructure γ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    {c : Γ} {j : ℤ} (hj : lam.side (f j) (b j) = inl c) :
    ∀ᶠ x in 𝓝[<] (t (j + 1)), (0 < s c (γ x : S) ↔ Q.colour (f j).1 = false) := by
  rw [hlam] at hj
  obtain ⟨jj, hf, hb, rfl⟩ := PantsPattern.eq_of_side_eq_inl hj
  have hlt := h.strictMono (lt_add_one j)
  have h0 : y j (t (j + 1)) 0 = 0 := by
    have := h.stop j
    rwa [hb] at this
  have hcont : ContinuousWithinAt (fun x => y j x 0) (Icc (t j) (t (j + 1))) (t (j + 1)) :=
    (continuous_apply 0).continuousAt.comp_continuousWithinAt
      ((h.contDiffOn j).continuousOn (t (j + 1)) ⟨hlt.le, le_rfl⟩)
  have hev : ∀ᶠ x in 𝓝[Icc (t j) (t (j + 1))] (t (j + 1)), y j x 0 < 1 / 2 :=
    hcont.eventually (gt_mem_nhds (show y j (t (j + 1)) 0 < 1 / 2 by rw [h0]; norm_num))
  have hev' : ∀ᶠ x in 𝓝[<] (t (j + 1)), y j x 0 < 1 / 2 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hlt]
    exact hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
  filter_upwards [Ioo_mem_nhdsLT hlt, hev'] with x hx hx2
  exact h.pos_iff_of_hole hμ hs hf hx hx2


end Piece

variable [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {γ : Fin n → ℝ → U} {m : Fin n → ℕ}
  {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → P × (Bool ⊕ Fin 3)} {a b : Fin n → ℤ → Fin 3}
  {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **The wall itinerary of a normal curve in the triangulation of a pants pattern.**  Let a
normal curve system of the triangulation of a pants pattern be cut at the edges, and let `μ`
and `s` be the masses and the side functions of the pants curves.  Assume that, for the numbers
of points of the system on the sides, every point on a side is followed, along the itinerary
steps, by a point on a loop (`hflow`), and that after a point on the loop of a pair of pants
the itinerary stays in this pair of pants until it reaches the loop of another of its curves
(`harc`).  Then every curve of the system has a wall itinerary for the pants curves, whose wall
times are the cut times on the loops; two consecutive crossings are on different pants curves,
and the curve crosses every pants curve as often as it has cut times on its loop in a
period. -/
theorem IsNormalSystem.exists_isWallItinerary_forall_ne (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    (harc : ∀ (p : P) (j : Fin 3) (ρ : ℕ),
      ρ < (lam.sideParams (⋃ i, range (γ i)) (p, inr j) 1).ncard →
      ∃ (j' : Fin 3) (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), j' ≠ j ∧
        A 0 = ((p, inr j), 1, ρ) ∧
        (∀ l < L, IsItineraryStep Q.side
          (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) (A l) (A (l + 1))) ∧
        (∀ l < L, (A l).1.1 = p) ∧ Q.side (A L).1 (A L).2.1 = inl (Q.curve p j'))
    (hflow : ∀ B : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ,
      B.2.2 < (lam.sideParams (⋃ i, range (γ i)) B.1 B.2.1).ncard →
      ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = B ∧
        (∀ l < L, IsItineraryStep Q.side
          (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) (A l) (A (l + 1))) ∧
        (Q.side (A L).1 (A L).2.1).isLeft)
    (i : Fin n) :
    ∃ (m' : ℕ) (t' : ℤ → ℝ) (j : ℤ → Γ) (ε : ℤ → Bool),
      IsWallItinerary (fun c => {z | μ c z = 1}) s (fun τ => (γ i τ : S)) m' t' j ε ∧
      (∀ k, j (k + 1) ≠ j k) ∧
      ∀ c : Γ, {k : ℤ | 0 ≤ k ∧ k < m' ∧ j k = c}.ncard =
        {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard := by
  have hfin := IsNormalSystem.finite_sideParams hcs
  have h := hcs i
  have hS2 : SideLeTwo Q.side := Q.sideLeTwo_side
  -- the states of the pieces
  let St : ℤ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ := fun k => (f i k, a i k,
    lam.sideRank (⋃ i, range (γ i)) (f i k) (a i k) (y i k (t i k) (a i k + 1)))
  have hstep : ∀ k, IsItineraryStep Q.side
      (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) (St k) (St (k + 1)) :=
    fun k => by
      have h1 := hn.isItineraryStep hcs i k
      rw [hlam] at h1
      exact h1
  have hrank : ∀ k, (St k).2.2 < (lam.sideParams (⋃ i, range (γ i)) (f i k) (a i k)).ncard :=
    fun k => sideRank_lt (hfin _ _)
      ⟨γ i (t i k), mem_iUnion.2 ⟨i, mem_range_self _⟩, h.isSidePoint_start k⟩
  -- the cut times on the loops
  let A : Set ℤ := {k | (lam.side (f i k) (a i k)).isLeft}
  have hAper : ∀ k, k ∈ A ↔ k + m i ∈ A := fun k => by
    change (lam.side (f i k) (a i k)).isLeft ↔ (lam.side (f i (k + m i)) (a i (k + m i))).isLeft
    rw [h.f_add, h.a_add]
  have hAne : A.Nonempty := by
    obtain ⟨L, B, hB0, hBstep, hBL⟩ := hflow (St 0) (hrank 0)
    have h1 := IsItineraryStep.eq_of_chain hS2 hstep hB0 hBstep L le_rfl
    refine ⟨0 + L, ?_⟩
    change (lam.side (f i (0 + L)) (a i (0 + L))).isLeft
    rw [h1] at hBL
    rw [hlam]
    exact hBL
  obtain ⟨m', e, hm', he, hre, hen⟩ :=
    Int.exists_strictMono_range_eq_of_periodic h.pos hAper hAne
  have hleft : ∀ k, (lam.side (f i (e k)) (a i (e k))).isLeft := fun k => by
    have h1 : e k ∈ A := by
      rw [← hre]
      exact mem_range_self k
    exact h1
  let j : ℤ → Γ := fun k => (lam.side (f i (e k)) (a i (e k))).getLeft (hleft k)
  have hj : ∀ k, lam.side (f i (e k)) (a i (e k)) = inl (j k) := fun k =>
    (Sum.inl_getLeft _ _).symm
  -- consecutive loops are on different curves
  have hjne : ∀ k, j (k + 1) ≠ j k := by
    intro k hk
    have hjk := hj k
    rw [hlam] at hjk
    rcases hfe : f i (e k) with ⟨p, g⟩
    rw [hfe] at hjk
    obtain ⟨jj, hf, ha, hcurve⟩ := PantsPattern.eq_of_side_eq_inl hjk
    obtain rfl : g = inr jj := (Prod.mk.inj hf).2
    have hrk := hrank (e k)
    rw [hfe, ha] at hrk
    obtain ⟨j', L, B, hj', hB0, hBstep, hBface, hBL⟩ := harc p jj (St (e k)).2.2 hrk
    have hB0' : B 0 = St (e k) := by
      rw [hB0]
      exact Prod.ext hfe.symm (Prod.ext ha.symm rfl)
    have hchain := IsItineraryStep.eq_of_chain hS2 hstep hB0' hBstep
    -- the side reached at the end of the chain
    have hend : lam.side (f i (e k + L)) (a i (e k + L)) = inl (Q.curve p j') := by
      rw [hchain L le_rfl] at hBL
      rw [hlam]
      exact hBL
    -- no loop in between
    have hmid : ∀ l : ℕ, 0 < l → l < L → e k + l ∉ A := by
      intro l hl0 hlL hmem
      obtain ⟨c', hc'⟩ : ∃ c', lam.side (f i (e k + l)) (a i (e k + l)) = inl c' :=
        ⟨_, (Sum.inl_getLeft _ hmem).symm⟩
      have h1 := h.side_eq (e k + l - 1)
      have h2 := h.side_ne (e k + l - 1)
      rw [sub_add_cancel] at h1 h2
      rw [hc'] at h1
      rw [hlam] at h1 hc'
      have h3 := PantsPattern.colour_ne_of_side_eq_inl h1 hc' h2
      have h4 : (f i (e k + l)).1 = p := by
        have := hBface l hlL
        rwa [hchain l hlL.le] at this
      have h5 : (f i (e k + l - 1)).1 = p := by
        have := hBface (l - 1) (by omega)
        rw [hchain (l - 1) (by omega)] at this
        have h6 : e k + ((l - 1 : ℕ) : ℤ) = e k + l - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rwa [h6] at this
      rw [h4, h5] at h3
      exact h3 rfl
    -- the next loop is the end of the chain
    have hL : e (k + 1) = e k + L := by
      have hlt : e k < e (k + 1) := he (lt_add_one k)
      have hmemL : e k + L ∈ A := by
        change (lam.side (f i (e k + L)) (a i (e k + L))).isLeft
        rw [hend]
        rfl
      have hL0 : L ≠ 0 := by
        rintro rfl
        rw [Nat.cast_zero, add_zero, hj k, hcurve.symm, inl.injEq] at hend
        exact hj' (Q.curve_injective rfl hend).2.symm
      rw [← hre] at hmemL
      obtain ⟨k', hk'⟩ := hmemL
      have hkk' : k < k' := by
        rw [← he.lt_iff_lt, hk']
        have : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
        omega
      have hle : e (k + 1) ≤ e k + L := by
        rw [← hk']
        exact he.monotone (by omega)
      by_contra hne
      have hmem1 : e (k + 1) ∈ A := by
        rw [← hre]
        exact mem_range_self _
      have h6 : e k + ((e (k + 1) - e k).toNat : ℤ) = e (k + 1) := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      refine hmid (e (k + 1) - e k).toNat (by omega) (by omega) ?_
      rw [h6]
      exact hmem1
    have h7 := hj (k + 1)
    rw [hL, hend, hk, ← hcurve, inl.injEq] at h7
    exact hj' (Q.curve_injective rfl h7).2
  refine ⟨m', fun k => t i (e k), j, fun k => !Q.colour (f i (e k)).1, ?_, hjne, fun c => ?_⟩
  · refine ⟨fun k k' hkk => h.strictMono (he hkk), fun k => ?_, fun k => ?_, fun k => ?_,
      fun x => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k hk => absurd hk (hjne k)⟩
    · rw [hen, h.t_add]
    · have h1 := hj (k + m')
      rw [hen, h.f_add, h.a_add, hj k] at h1
      exact (inl.inj h1).symm
    · rw [hen, h.f_add]
    · constructor
      · intro hx
        obtain ⟨c, hc⟩ := mem_iUnion.1 hx
        obtain ⟨J, hJ, -⟩ := existsUnique_mem_Ico_of_add h.pos h.strictMono h.t_add x
        obtain ⟨rfl, hside⟩ := (h.mass_eq_one_iff hlam hμ c hJ).1 hc
        have hJA : J ∈ A := by
          change (lam.side (f i J) (a i J)).isLeft
          rw [hside]
          rfl
        rw [← hre] at hJA
        obtain ⟨k, rfl⟩ := hJA
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact mem_iUnion.2 ⟨j k, (h.mass_eq_one_iff hlam hμ (j k)
          ⟨le_rfl, h.strictMono (lt_add_one _)⟩).2 ⟨rfl, hj k⟩⟩
    · exact (h.mass_eq_one_iff hlam hμ (j k) ⟨le_rfl, h.strictMono (lt_add_one _)⟩).2
        ⟨rfl, hj k⟩
    · have hside : lam.side (f i (e k - 1)) (b i (e k - 1)) = inl (j k) := by
        have h1 := h.side_eq (e k - 1)
        rw [sub_add_cancel] at h1
        rw [h1, hj k]
      have hne := h.side_ne (e k - 1)
      rw [sub_add_cancel] at hne
      have hcol : Q.colour (f i (e k - 1)).1 ≠ Q.colour (f i (e k)).1 :=
        PantsPattern.colour_ne_of_side_eq_inl (by rw [← hlam]; exact hside)
          (by rw [← hlam]; exact hj k) hne
      have hev := h.eventually_pos_iff_left hlam hμ hs hside
      rw [sub_add_cancel] at hev
      filter_upwards [hev] with x hx
      rw [hx]
      exact (by decide : ∀ u v : Bool, u ≠ v → (u = false ↔ (!v) = false)) _ _ hcol
    · filter_upwards [h.eventually_pos_iff_right hlam hμ hs (hj k)] with x hx
      rw [hx]
      cases Q.colour (f i (e k)).1 <;> simp
  · have h1 := Int.ncard_setOf_enumeration h.pos he hre hen
      (fun k => lam.side (f i k) (a i k) = inl c) (fun k => by rw [h.f_add, h.a_add])
    have h2 : {k : ℤ | 0 ≤ k ∧ k < m' ∧ j k = c} =
        {k : ℤ | 0 ≤ k ∧ k < m' ∧ lam.side (f i (e k)) (a i (e k)) = inl c} := by
      ext k
      simp only [Set.mem_ofPred_eq, hj k, inl.injEq]
    have h3 : {k : ℤ | 0 ≤ k ∧ k < m i ∧ k ∈ A ∧ lam.side (f i k) (a i k) = inl c} =
        {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h4, h5, -, h6⟩
        exact ⟨h4, h5, h6⟩
      · rintro ⟨h4, h5, h6⟩
        refine ⟨h4, h5, ?_, h6⟩
        change (lam.side (f i k) (a i k)).isLeft
        rw [h6]
        rfl
    rw [h2, h1, h3]

/-- The wall itinerary of a normal curve in the triangulation of a pants pattern: the statement
of `IsNormalSystem.exists_isWallItinerary_forall_ne` without the clause on consecutive
crossings. -/
theorem IsNormalSystem.exists_isWallItinerary (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    (harc : ∀ (p : P) (j : Fin 3) (ρ : ℕ),
      ρ < (lam.sideParams (⋃ i, range (γ i)) (p, inr j) 1).ncard →
      ∃ (j' : Fin 3) (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), j' ≠ j ∧
        A 0 = ((p, inr j), 1, ρ) ∧
        (∀ l < L, IsItineraryStep Q.side
          (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) (A l) (A (l + 1))) ∧
        (∀ l < L, (A l).1.1 = p) ∧ Q.side (A L).1 (A L).2.1 = inl (Q.curve p j'))
    (hflow : ∀ B : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ,
      B.2.2 < (lam.sideParams (⋃ i, range (γ i)) B.1 B.2.1).ncard →
      ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = B ∧
        (∀ l < L, IsItineraryStep Q.side
          (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) (A l) (A (l + 1))) ∧
        (Q.side (A L).1 (A L).2.1).isLeft)
    (i : Fin n) :
    ∃ (m' : ℕ) (t' : ℤ → ℝ) (j : ℤ → Γ) (ε : ℤ → Bool),
      IsWallItinerary (fun c => {z | μ c z = 1}) s (fun τ => (γ i τ : S)) m' t' j ε ∧
      ∀ c : Γ, {k : ℤ | 0 ≤ k ∧ k < m' ∧ j k = c}.ncard =
        {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard := by
  obtain ⟨m', t', j, ε, hI, -, hc⟩ :=
    hn.exists_isWallItinerary_forall_ne hcs hlam hμ hs harc hflow i
  exact ⟨m', t', j, ε, hI, hc⟩

/-- **The wall itinerary of a triangular curve of the cone.**  Let a normal curve system of the
triangulation of a pants pattern, cut at the edges, have corner numbers `x` in the cone (no arc
around the corner of a hole triangle between the loop and the front side), positive on the
loops and with the triangle inequalities in every pair of pants.  Then every curve of the
system has a wall itinerary for the pants curves, whose wall times are its cut times on the
loops: it never crosses a pants curve twice in a row, and it crosses every pants curve as often
as it has cut times on its loop in a period. -/
theorem IsNormalSystem.exists_isWallItinerary_forall_ne_of_cone (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2))
    (i : Fin n) :
    ∃ (m' : ℕ) (t' : ℤ → ℝ) (j : ℤ → Γ) (ε : ℤ → Bool),
      IsWallItinerary (fun c => {z | μ c z = 1}) s (fun τ => (γ i τ : S)) m' t' j ε ∧
      (∀ k, j (k + 1) ≠ j k) ∧
      ∀ c : Γ, {k : ℤ | 0 ≤ k ∧ k < m' ∧ j k = c}.ncard =
        {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard := by
  have hNf : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hN g k
  have hb : ∀ g k, ¬ IdealRealization.IsBoundarySide lam.side g k := by
    rw [hlam]
    exact Q.not_isBoundarySide_side
  have hx : ∀ g k, x g k + x g (k + 1) =
      x (IdealRealization.partner Q.side g k).1 (IdealRealization.partner Q.side g k).2 +
        x (IdealRealization.partner Q.side g k).1
          ((IdealRealization.partner Q.side g k).2 + 1) := by
    intro g k
    rw [← hN, ← hN, ← hlam]
    exact (ncard_sideParams_partner hb _ g k).symm
  refine hn.exists_isWallItinerary_forall_ne hcs hlam hμ hs (fun p j ρ hρ => ?_) (fun B hB => ?_) i
  · rw [hNf]
    rw [hN] at hρ
    have hρ' : ρ < x (p, inr j) (if Q.colour p then 1 else 2) := by
      have h0 := hcone p j
      have h12 : (1 : Fin 3) + 1 = 2 := rfl
      rw [h12] at hρ
      cases hc : Q.colour p
      · rw [hc] at h0
        simp only [Bool.false_eq_true, if_false] at h0 ⊢
        omega
      · rw [hc] at h0
        simp only [if_true] at h0 ⊢
        omega
    obtain ⟨j', r, s', A, hj', hA0, hAs, hAf, hAT⟩ := Q.exists_arc hx hcone hpos htri p j hρ'
    exact ⟨j', 4 * r + 4 * s' + 3, A, hj', hA0, hAs,
      fun l hl => by rw [hAf l hl, PantsPattern.arcFace_fst], hAT⟩
  · rw [hNf]
    rw [hN] at hB
    obtain ⟨L, A, hA0, hAs, -, hAT⟩ := Q.exists_chain_inl hx hcone hpos htri hB
    exact ⟨L + 1, A, hA0, hAs, hAT⟩

/-- The wall itinerary of a triangular curve of the cone: the statement of
`IsNormalSystem.exists_isWallItinerary_forall_ne_of_cone` without the clause on consecutive
crossings. -/
theorem IsNormalSystem.exists_isWallItinerary_of_cone (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, inr j) (if Q.colour p then 1 else 2) ≤
      x (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, inr (j + 2)) (if Q.colour p then 1 else 2))
    (i : Fin n) :
    ∃ (m' : ℕ) (t' : ℤ → ℝ) (j : ℤ → Γ) (ε : ℤ → Bool),
      IsWallItinerary (fun c => {z | μ c z = 1}) s (fun τ => (γ i τ : S)) m' t' j ε ∧
      ∀ c : Γ, {k : ℤ | 0 ≤ k ∧ k < m' ∧ j k = c}.ncard =
        {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard := by
  obtain ⟨m', t', j, ε, hI, -, hc⟩ :=
    hn.exists_isWallItinerary_forall_ne_of_cone hcs hlam hμ hs hN hcone hpos htri i
  exact ⟨m', t', j, ε, hI, hc⟩

end Pants

end IdealTriangulation

end Surface
