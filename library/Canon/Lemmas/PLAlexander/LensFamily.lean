/-
Braiding a lens family of polygonal links: all corners are braided by the same moves.
-/
import Canon.Lemmas.PLAlexander.Avoiding
import Canon.Lemmas.PLAlexander.LensFamilyDefs

/-!
# Braiding a lens family

A lens family is a polygonal link `P` in general position together with vertical shifts
`D l` of the vertices of `k` lenses, such that all `2 ^ k` corners
`P.mapVertices (lensShift D ε)` are embedded (`PolyLink.IsLensFamily`).  Alexander's braiding
argument away from the curtains of the lenses (`PolyLink.exists_braided_avoiding`) braids the
corner with all lenses at rest by moves on clockwise edges, none of which touches a lens; the
same moves braid every corner (`PolyLink.mapVertices_of_negMoves`).  The result is a marked
family (`PolyLink.IsMarkedFamily`): a link all of whose edges run counterclockwise, with the
vertex maps of the corners, whose projections have the same crossings with the same heights
in all corners, apart from the `k` marked crossings.

## Main results

* `PolyLink.IsLensFamily.exists_isMarkedFamily_negMoves`: a lens family is braided to a marked
  family by moves on clockwise edges that avoid the curtains, every corner by moves.
* `PolyLink.IsLensFamily.exists_isMarkedFamily`: the same without the moves of the link itself.
-/

namespace PolyLink

variable {n k : ℕ}

/-! ### Vertex maps and edges -/

/-- A vertex map that fixes all points does not change the link. -/
theorem mapVertices_of_forall_eq {S : R3 → R3} (hS : ∀ p, S p = p) (P : PolyLink n) :
    P.mapVertices S = P := by
  funext i
  rw [mapVertices_apply, (funext hS : S = id), List.map_id]

/-! ### Points of segments by their parameter -/

/-- The coordinates of the point with parameter `s` of the line through `A` and `B`. -/
theorem lineMap_coord (A B : R3) (s : ℝ) (i : Fin 3) :
    (AffineMap.lineMap A B s : R3) i = (1 - s) * A i + s * B i := by
  simp [AffineMap.lineMap_apply_module]

/-- An end point of a segment, given by its parameter, is mapped by a vertex map to the point
with the same parameter of the image segment. -/
theorem lineMap_map_of_eq (S : R3 → R3) {A B : R3} (hAB : A ≠ B) {s : ℝ}
    (h : (AffineMap.lineMap A B s : R3) = A ∨ (AffineMap.lineMap A B s : R3) = B) :
    (AffineMap.lineMap (S A) (S B) s : R3) = S (AffineMap.lineMap A B s) := by
  rcases h with h | h
  · rcases AffineMap.lineMap_eq_left_iff.1 h with h' | rfl
    · exact absurd h' hAB
    · simp
  · rcases AffineMap.lineMap_eq_right_iff.1 h with h' | rfl
    · exact absurd h' hAB
    · simp

/-- A vertex map gives a well defined map of the points of an embedded polygonal link: a point
given on two edges by its parameters has the same image on both. -/
theorem Embedded.lineMap_map_eq {P : PolyLink n} (hP : P.Embedded) (S : R3 → R3)
    {e e' : R3 × R3} (he : e ∈ P.edges) (he' : e' ∈ P.edges) {s s' : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hss : (AffineMap.lineMap e.1 e.2 s : R3) = AffineMap.lineMap e'.1 e'.2 s') :
    (AffineMap.lineMap (S e.1) (S e.2) s : R3) = AffineMap.lineMap (S e'.1) (S e'.2) s' := by
  by_cases hee : e = e'
  · subst hee
    rcases AffineMap.lineMap_eq_lineMap_iff.1 hss with h | h
    · exact absurd h (hP.fst_ne_snd he)
    · rw [h]
  · have hx : (AffineMap.lineMap e.1 e.2 s : R3) ∈ segment ℝ e.1 e.2 :=
      lineMap_mem_segment ℝ _ _ hs
    have hx' : (AffineMap.lineMap e.1 e.2 s : R3) ∈ segment ℝ e'.1 e'.2 := by
      rw [hss]
      exact lineMap_mem_segment ℝ _ _ hs'
    obtain ⟨h1, h2⟩ := hP.inter e he e' he' hee _ hx hx'
    rw [hss] at h2
    rw [lineMap_map_of_eq S (hP.fst_ne_snd he) h1, lineMap_map_of_eq S (hP.fst_ne_snd he') h2,
      hss]

/-! ### Heights -/

/-- The point over `p` at the height of `p` is `p`. -/
theorem withHeight_self (p : R3) : withHeight p (p 2) = p :=
  ext3 (by simp) (by simp) (by simp)

/-- The point over `f a` at the height `g a` depends continuously on `a`. -/
theorem continuous_withHeight {α : Type*} [TopologicalSpace α] {f : α → R3} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => withHeight (f a) (g a) := by
  unfold withHeight
  fun_prop

/-- If the product of two of the numbers `u`, `u - δ` is not positive, then `u` lies between
`0` and `δ`. -/
theorem mul_sub_nonpos_of_mul_nonpos {u δ a a' : ℝ} (ha : a = 0 ∨ a = 1)
    (ha' : a' = 0 ∨ a' = 1) (h : (u - a * δ) * (u - a' * δ) ≤ 0) : u * (u - δ) ≤ 0 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
  · rw [zero_mul, sub_zero] at h
    rw [mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg u)), zero_mul]
  · rwa [zero_mul, sub_zero, one_mul] at h
  · rwa [zero_mul, sub_zero, one_mul, mul_comm] at h
  · rw [one_mul] at h
    rw [mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg (u - δ))), mul_zero]

/-! ### The vertical shifts of the corners -/

/-- A vertical shift keeps the first coordinate. -/
@[simp] theorem lensShift_zero (D : Fin k → R3 → ℝ) (ε : Fin k → Bool) (p : R3) :
    lensShift D ε p 0 = p 0 := by
  simp [lensShift]

/-- A vertical shift keeps the second coordinate. -/
@[simp] theorem lensShift_one (D : Fin k → R3 → ℝ) (ε : Fin k → Bool) (p : R3) :
    lensShift D ε p 1 = p 1 := by
  simp [lensShift]

/-- The height of a shifted point. -/
theorem lensShift_two (D : Fin k → R3 → ℝ) (ε : Fin k → Bool) (p : R3) :
    lensShift D ε p 2 = p 2 + ∑ l, if ε l then 0 else D l p := by
  simp [lensShift]

/-- A point that no lens moves is fixed by the shifts of all corners. -/
theorem lensShift_of_forall_eq_zero {D : Fin k → R3 → ℝ} {p : R3} (hp : ∀ l, D l p = 0)
    (ε : Fin k → Bool) : lensShift D ε p = p := by
  refine ext3 (by simp) (by simp) ?_
  rw [lensShift_two, Finset.sum_eq_zero, add_zero]
  intro l _
  rw [hp l, ite_self]

/-- The shift of the corner with all lenses at rest is the identity. -/
theorem lensShift_true (D : Fin k → R3 → ℝ) (p : R3) : lensShift D (fun _ => true) p = p := by
  refine ext3 (by simp) (by simp) ?_
  rw [lensShift_two]
  simp

/-- The shift of a point that is moved by the lens `l` only. -/
theorem lensShift_of_forall_ne {D : Fin k → R3 → ℝ} {p : R3} {l : Fin k}
    (hp : ∀ l', l' ≠ l → D l' p = 0) (ε : Fin k → Bool) :
    lensShift D ε p = withHeight p (p 2 + if ε l then 0 else D l p) := by
  unfold lensShift
  rw [Finset.sum_eq_single l]
  · intro l' _ hl'
    rw [hp l' hl', ite_self]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-! ### Curtains -/

/-- The curtain of a lens is compact. -/
theorem isCompact_curtain (P : PolyLink n) (D : Fin k → R3 → ℝ) (l : Fin k) :
    IsCompact (P.curtain D l) := by
  have key : P.curtain D l = ⋃ e ∈ {e ∈ P.edges | D l e.1 ≠ 0 ∨ D l e.2 ≠ 0},
      (fun p : ℝ × ℝ => withHeight (AffineMap.lineMap e.1 e.2 p.1)
        ((AffineMap.lineMap e.1 e.2 p.1 : R3) 2 +
          p.2 * ((1 - p.1) * D l e.1 + p.1 * D l e.2))) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext q
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he, hl, s, hs, τ, hτ, rfl⟩
      exact ⟨e, ⟨he, hl⟩, (s, τ), ⟨hs, hτ⟩, rfl⟩
    · rintro ⟨e, ⟨he, hl⟩, ⟨s, τ⟩, ⟨hs, hτ⟩, rfl⟩
      exact ⟨e, he, hl, s, hs, τ, hτ, rfl⟩
  rw [key]
  refine (P.finite_edges.subset fun e he => he.1).isCompact_biUnion fun e _ => ?_
  refine (isCompact_Icc.prod isCompact_Icc).image (continuous_withHeight ?_ ?_)
  · exact AffineMap.lineMap_continuous.comp continuous_fst
  · have h1 : Continuous fun p : ℝ × ℝ => (AffineMap.lineMap e.1 e.2 p.1 : R3) 2 := by
      simp only [lineMap_coord]
      fun_prop
    fun_prop

/-- The edges of a lens lie in its curtain. -/
theorem segment_subset_curtain {P : PolyLink n} {D : Fin k → R3 → ℝ} {l : Fin k}
    {e : R3 × R3} (he : e ∈ P.edges) (hl : D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) :
    segment ℝ e.1 e.2 ⊆ P.curtain D l := by
  intro x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨e, he, hl, s, hs, 0, ⟨le_refl 0, zero_le_one⟩,
    by rw [zero_mul, add_zero, withHeight_self]⟩

/-- A point on the vertical line through a point of an edge of a lens, at a height between this
point and its shifted copy, lies in the curtain of the lens. -/
theorem mem_curtain_of_between {P : PolyLink n} {D : Fin k → R3 → ℝ} {l : Fin k}
    {e : R3 × R3} (he : e ∈ P.edges) (hl : D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {y : R3} (hy : SameProj y (AffineMap.lineMap e.1 e.2 s))
    (hb : (y 2 - (AffineMap.lineMap e.1 e.2 s : R3) 2) *
      (y 2 - (AffineMap.lineMap e.1 e.2 s : R3) 2 - ((1 - s) * D l e.1 + s * D l e.2)) ≤ 0) :
    y ∈ P.curtain D l := by
  set δ : ℝ := (1 - s) * D l e.1 + s * D l e.2 with hδ
  set u : ℝ := y 2 - (AffineMap.lineMap e.1 e.2 s : R3) 2 with hu
  by_cases hδ0 : δ = 0
  · have hu0 : u = 0 := by
      rw [hδ0, sub_zero] at hb
      exact mul_self_eq_zero.1 (le_antisymm hb (mul_self_nonneg u))
    rw [hy.eq_of_height (sub_eq_zero.1 hu0)]
    exact segment_subset_curtain he hl (lineMap_mem_segment ℝ _ _ hs)
  · have hτ : u / δ * (u / δ - 1) ≤ 0 := by
      have h1 : u / δ * (u / δ - 1) = u * (u - δ) / δ ^ 2 := by
        field_simp
      rw [h1]
      exact div_nonpos_of_nonpos_of_nonneg hb (sq_nonneg δ)
    have h0 : 0 ≤ u / δ := by
      by_contra hneg
      exact absurd hτ (not_le.2 (mul_pos_of_neg_of_neg (not_le.1 hneg)
        (by linarith [not_le.1 hneg])))
    have h1 : u / δ ≤ 1 := by
      by_contra hgt
      exact absurd hτ (not_le.2 (mul_pos (by linarith [not_le.1 hgt])
        (by linarith [not_le.1 hgt])))
    refine ⟨e, he, hl, s, hs, u / δ, ⟨h0, h1⟩, ext3 ?_ ?_ ?_⟩
    · rw [withHeight_zero]
      exact hy.1
    · rw [withHeight_one]
      exact hy.2
    · rw [withHeight_two, ← hδ, div_mul_cancel₀ _ hδ0, hu]
      ring

/-! ### Lens families -/

namespace IsLensFamily

variable {P : PolyLink n} {D : Fin k → R3 → ℝ} {X c : Fin k → R3} {up : Fin k → Bool}

/-- The link of a lens family is embedded: it is the corner with all lenses at rest. -/
theorem embedded_self (h : P.IsLensFamily D X c up) : P.Embedded := by
  have := h.embedded (fun _ => true)
  rwa [mapVertices_of_forall_eq (lensShift_true D)] at this

/-- The edges of the lenses run counterclockwise. -/
theorem pos_of_ne (h : P.IsLensFamily D X c up) {l : Fin k} {e : R3 × R3} (he : e ∈ P.edges)
    (hl : D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) : 0 < cross2 e.1 e.2 :=
  h.pos_of_sameProj l e.1 (segment_subset_curtain he hl (left_mem_segment ℝ _ _)) e he e.1
    (left_mem_segment ℝ _ _) (SameProj.refl _)

/-- The end points of an edge of the lens `l` are not moved by the other lenses. -/
theorem eq_zero_of_ne (h : P.IsLensFamily D X c up) {l l' : Fin k} {e : R3 × R3}
    (he : e ∈ P.edges) (hl : D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) (hne : l' ≠ l) :
    D l' e.1 = 0 ∧ D l' e.2 = 0 := by
  by_contra hcon
  exact hne (h.eq_of_ne l' l e he (not_and_or.1 hcon) hl)

/-- A point outside of the curtains is not moved by the lenses. -/
theorem eq_zero_of_notMem (h : P.IsLensFamily D X c up) {p : R3}
    (hp : p ∉ ⋃ l, P.curtain D l) (l : Fin k) : D l p = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ := h.mem_of_ne l p hne
  obtain ⟨w, hw⟩ := exists_mem_edges_of_mem hi
  exact hp (Set.mem_iUnion.2
    ⟨l, segment_subset_curtain hw (Or.inl hne) (left_mem_segment ℝ _ _)⟩)

/-- The point of a corner on an edge of the lens `l`: the point of the edge, shifted in the
corners with `ε l` false. -/
theorem lineMap_lensShift (h : P.IsLensFamily D X c up) {l : Fin k} {e : R3 × R3}
    (he : e ∈ P.edges) (hl : D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) (ε : Fin k → Bool) (s : ℝ) :
    (AffineMap.lineMap (lensShift D ε e.1) (lensShift D ε e.2) s : R3) =
      withHeight (AffineMap.lineMap e.1 e.2 s) ((AffineMap.lineMap e.1 e.2 s : R3) 2 +
        (if ε l then 0 else 1) * ((1 - s) * D l e.1 + s * D l e.2)) := by
  rw [lensShift_of_forall_ne (fun l' hl' => (h.eq_zero_of_ne he hl hl').1) ε,
    lensShift_of_forall_ne (fun l' hl' => (h.eq_zero_of_ne he hl hl').2) ε]
  refine ext3 ?_ ?_ ?_
  · simp [lineMap_coord]
  · simp [lineMap_coord]
  · simp only [lineMap_coord, withHeight_two]
    split_ifs <;> ring

/-- The two points of a marked crossing are distinct. -/
theorem X_ne_c (h : P.IsLensFamily D X c up) (l : Fin k) : X l ≠ c l := by
  obtain ⟨-, -, e, he, hl, s, hs, hX, hcase⟩ := h.center l
  intro heq
  have h2 : (X l) 2 = (c l) 2 := by rw [heq]
  split_ifs at hcase <;> linarith [hcase.1]

/-- The point `X l` of a marked crossing lies in the curtain of its lens. -/
theorem X_mem_curtain (h : P.IsLensFamily D X c up) (l : Fin k) : X l ∈ P.curtain D l := by
  obtain ⟨-, -, e, he, hl, s, hs, hX, -⟩ := h.center l
  rw [hX]
  exact segment_subset_curtain he hl (lineMap_mem_segment ℝ _ _ hs)

/-- The point `c l` of a marked crossing lies in the curtain of its lens. -/
theorem c_mem_curtain (h : P.IsLensFamily D X c up) (l : Fin k) : c l ∈ P.curtain D l := by
  obtain ⟨-, hXc, e, he, hl, s, hs, hX, hcase⟩ := h.center l
  refine mem_curtain_of_between he hl hs (hX ▸ hXc.symm) ?_
  rw [← hX]
  split_ifs at hcase
  · exact (mul_neg_of_neg_of_pos (by linarith [hcase.1]) (by linarith [hcase.2])).le
  · exact (mul_neg_of_pos_of_neg (by linarith [hcase.1]) (by linarith [hcase.2])).le

/-- **Braiding a lens family, with the moves.**  The link of a lens family is changed by
moves on clockwise edges that avoid a set `Q`, the union of the curtains of the lenses, into a
link `P'` all of whose edges run counterclockwise; the same moves change every corner of the
family into the corner of `P'`, and `P'` with the vertex maps of the corners is a marked
family. -/
theorem exists_isMarkedFamily_negMoves {P : PolyLink n} {D : Fin k → R3 → ℝ}
    {X c : Fin k → R3} {up : Fin k → Bool} (h : P.IsLensFamily D X c up) :
    ∃ (P' : PolyLink n) (Q : Set R3), P'.IsMarkedFamily (lensShift D) X c up ∧
      Relation.ReflTransGen (NegMove Q) P P' ∧
      ∀ ε, Relation.ReflTransGen Move (P.mapVertices (lensShift D ε))
        (P'.mapVertices (lensShift D ε)) := by
  have hE : P.Embedded := h.embedded_self
  have hQ : IsCompact (⋃ l, P.curtain D l) := isCompact_iUnion fun l => isCompact_curtain P D l
  have hneg : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → ∀ x ∈ segment ℝ e.1 e.2,
      ∀ q ∈ ⋃ l, P.curtain D l, ¬ SameProj x q := by
    intro e he hcw x hx q hq hs
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hq
    exact lt_asymm hcw (h.pos_of_sameProj l q hl e he x hx hs)
  obtain ⟨P', hmoves, hE', hG', hpos', hkeep, hnew, hcap⟩ :=
    exists_braided_avoiding P hE h.generic hQ hneg
  -- the moves braid every corner
  have hcorner : ∀ ε, Relation.ReflTransGen Move (P.mapVertices (lensShift D ε))
      (P'.mapVertices (lensShift D ε)) ∧ (P'.mapVertices (lensShift D ε)).Embedded := by
    intro ε
    have hS : ∀ p, lensShift D ε p ≠ p → ∃ i, p ∈ P i := by
      intro p hp
      by_contra hno
      refine hp (lensShift_of_forall_eq_zero (fun l => ?_) ε)
      by_contra hl
      exact hno (h.mem_of_ne l p hl)
    have hfix : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 →
        lensShift D ε e.1 = e.1 ∧ lensShift D ε e.2 = e.2 := by
      intro e he hcw
      have hz : ∀ l, D l e.1 = 0 ∧ D l e.2 = 0 := by
        intro l
        by_contra hcon
        exact lt_asymm hcw (h.pos_of_ne he (not_and_or.1 hcon))
      exact ⟨lensShift_of_forall_eq_zero (fun l => (hz l).1) ε,
        lensShift_of_forall_eq_zero (fun l => (hz l).2) ε⟩
    have hcar : (P.mapVertices (lensShift D ε)).carrier ⊆
        P.carrier ∪ ⋃ l, P.curtain D l := by
      rintro x ⟨e, he, hx⟩
      obtain ⟨e₀, he₀, rfl⟩ := mem_edges_mapVertices.1 he
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      by_cases hz : ∀ l, D l e₀.1 = 0 ∧ D l e₀.2 = 0
      · left
        rw [lensShift_of_forall_eq_zero (fun l => (hz l).1) ε,
          lensShift_of_forall_eq_zero (fun l => (hz l).2) ε]
        exact ⟨e₀, he₀, lineMap_mem_segment ℝ _ _ hs⟩
      · right
        obtain ⟨l, hl⟩ := not_forall.1 hz
        have hl' : D l e₀.1 ≠ 0 ∨ D l e₀.2 ≠ 0 := not_and_or.1 hl
        refine Set.mem_iUnion.2 ⟨l, e₀, he₀, hl', s, hs, (if ε l then 0 else 1), ?_,
          h.lineMap_lensShift he₀ hl' ε s⟩
        constructor <;> split_ifs <;> norm_num
    have := mapVertices_of_negMoves hmoves hE hS hfix (h.embedded ε) hcar
    exact ⟨this.1, this.2.1⟩
  -- an edge of the new link is not moved by the lenses or is an edge of a lens
  have hclass : ∀ e ∈ P'.edges, (∀ l, D l e.1 = 0 ∧ D l e.2 = 0) ∨
      (e ∈ P.edges ∧ ∃ l, D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) := by
    intro e he
    by_cases hz : ∀ l, D l e.1 = 0 ∧ D l e.2 = 0
    · exact Or.inl hz
    · right
      obtain ⟨l, hl⟩ := not_forall.1 hz
      have hl' : D l e.1 ≠ 0 ∨ D l e.2 ≠ 0 := not_and_or.1 hl
      rcases hnew e he with h1 | h1
      · exact ⟨h1, l, hl'⟩
      · exfalso
        rcases hl' with h2 | h2
        · exact h2 (h.eq_zero_of_notMem (h1 _ (left_mem_segment ℝ _ _)) l)
        · exact h2 (h.eq_zero_of_notMem (h1 _ (right_mem_segment ℝ _ _)) l)
  have hfixed : ∀ e : R3 × R3, (∀ l, D l e.1 = 0 ∧ D l e.2 = 0) →
      ∀ (ε : Fin k → Bool) (s : ℝ),
        (AffineMap.lineMap (lensShift D ε e.1) (lensShift D ε e.2) s : R3) =
          AffineMap.lineMap e.1 e.2 s := by
    intro e hz ε s
    rw [lensShift_of_forall_eq_zero (fun l => (hz l).1) ε,
      lensShift_of_forall_eq_zero (fun l => (hz l).2) ε]
  -- the edges of the new link through the points of the marked crossings are edges of `P`
  have hXe : ∀ l, ∀ e ∈ P'.edges, X l ∈ segment ℝ e.1 e.2 → e ∈ P.edges := fun l e he hX =>
    (hnew e he).resolve_right fun hno =>
      hno (X l) hX (Set.mem_iUnion.2 ⟨l, h.X_mem_curtain l⟩)
  have hce : ∀ l, ∀ e ∈ P'.edges, c l ∈ segment ℝ e.1 e.2 → e ∈ P.edges := fun l e he hc =>
    (hnew e he).resolve_right fun hno =>
      hno (c l) hc (Set.mem_iUnion.2 ⟨l, h.c_mem_curtain l⟩)
  -- the points of the marked crossings are points of the new link
  have hXP' : ∀ l, X l ∈ P'.carrier := by
    intro l
    obtain ⟨-, -, e, he, hl, s, hs, hX, -⟩ := h.center l
    rw [hX]
    exact ⟨e, hkeep e he (h.pos_of_ne he hl), lineMap_mem_segment ℝ _ _ hs⟩
  have hcP' : ∀ l, c l ∈ P'.carrier := by
    intro l
    obtain ⟨e, he, hc⟩ := (h.center l).1
    exact ⟨e, hkeep e he (h.pos_of_sameProj l (c l) (h.c_mem_curtain l) e he (c l) hc
      (SameProj.refl _)), hc⟩
  refine ⟨P', ⋃ l, P.curtain D l, ?_, hmoves, fun ε => (hcorner ε).1⟩
  refine
    { embedded := hE'
      pos := hpos'
      sameProj := fun ε p => sameProj_withHeight _ _
      embedded_corner := fun ε => (hcorner ε).2
      mem_X := hXP'
      mem_c := hcP'
      sameProj_X := fun l => (h.center l).2.1
      ne := h.X_ne_c
      eq_or_eq := ?_
      det := fun l e he hX e' he' hc => h.det l e (hXe l e he hX) hX e' (hce l e' he' hc) hc
      height := ?_
      angle := h.angle
      tie := ?_ }
  · -- no third point on the vertical line of a marked crossing
    intro l y hy hs
    rcases hG'.noTriple y hy (X l) (hXP' l) (c l) (hcP' l) hs (h.center l).2.1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1 (h.X_ne_c l)
    · exact Or.inr h1
  · -- the heights at a marked crossing
    intro ε l e he s hs hX e' he' s' hs' hc
    obtain ⟨-, hXc, e₀, he₀, hl₀, s₀, hs₀, hX₀, hcase⟩ := h.center l
    have hcmem : c l ∈ segment ℝ e'.1 e'.2 := hc ▸ lineMap_mem_segment ℝ _ _ hs'
    have heP : e ∈ P.edges := hXe l e he (hX ▸ lineMap_mem_segment ℝ _ _ hs)
    have heP' : e' ∈ P.edges := hce l e' he' hcmem
    -- the edge through `c l` is not an edge of a lens
    have hz' : ∀ l', D l' e'.1 = 0 ∧ D l' e'.2 = 0 := by
      intro l'
      by_contra hcon
      exact h.X_ne_c l (h.eq_of_sameProj l l' e₀ he₀ hl₀ e' heP' (not_and_or.1 hcon) (X l)
        (hX₀ ▸ lineMap_mem_segment ℝ _ _ hs₀) (c l) hcmem hXc)
    rw [hfixed e' hz' ε s', hc, hE.lineMap_map_eq (lensShift D ε) heP he₀ hs hs₀ (hX.trans hX₀),
      h.lineMap_lensShift he₀ hl₀ ε s₀, withHeight_two, ← hX₀]
    cases hε : ε l <;> cases hu : up l <;> simp [hu] at hcase ⊢ <;>
      linarith [hcase.1, hcase.2]
  · -- the other crossings
    intro ε ε' e he s hs e' he' s' hs' hsp hne hX
    have hne2 : (AffineMap.lineMap e.1 e.2 s : R3) 2 ≠
        (AffineMap.lineMap e'.1 e'.2 s' : R3) 2 := fun h2 => hne (hsp.eq_of_height h2)
    have hmem : (AffineMap.lineMap e.1 e.2 s : R3) ∈ segment ℝ e.1 e.2 :=
      lineMap_mem_segment ℝ _ _ hs
    have hmem' : (AffineMap.lineMap e'.1 e'.2 s' : R3) ∈ segment ℝ e'.1 e'.2 :=
      lineMap_mem_segment ℝ _ _ hs'
    have h01 : ∀ b : Bool, (if b then 0 else 1 : ℝ) = 0 ∨ (if b then 0 else 1 : ℝ) = 1 := by
      intro b
      cases b <;> simp
    rcases hclass e he with hz | ⟨heP, l, hl⟩ <;>
      rcases hclass e' he' with hz' | ⟨heP', l', hl'⟩
    · -- both edges are not moved
      rw [hfixed e hz ε s, hfixed e hz ε' s, hfixed e' hz' ε s', hfixed e' hz' ε' s']
      exact mul_self_pos.2 (sub_ne_zero.2 hne2)
    · -- the second edge is an edge of a lens
      rw [hfixed e hz ε s, hfixed e hz ε' s, h.lineMap_lensShift heP' hl' ε s',
        h.lineMap_lensShift heP' hl' ε' s', withHeight_two, withHeight_two]
      by_contra hcon
      have hb := mul_sub_nonpos_of_mul_nonpos (h01 (ε l')) (h01 (ε' l'))
        (u := (AffineMap.lineMap e.1 e.2 s : R3) 2 - (AffineMap.lineMap e'.1 e'.2 s' : R3) 2)
        (δ := (1 - s') * D l' e'.1 + s' * D l' e'.2) (by linarith [not_lt.1 hcon])
      have hcur : (AffineMap.lineMap e.1 e.2 s : R3) ∈ P.curtain D l' :=
        mem_curtain_of_between heP' hl' hs' hsp hb
      have hcar : (AffineMap.lineMap e.1 e.2 s : R3) ∈ P.carrier :=
        hcap ⟨⟨e, he, hmem⟩, Set.mem_iUnion.2 ⟨l', hcur⟩⟩
      rcases h.mem_curtain l' _ hcar hcur with h1 | ⟨e'', he'', hl'', hx''⟩
      · exact hX l' (h1 ▸ (h.center l').2.1.symm)
      · exact hne (h.eq_of_sameProj l' l' e'' he'' hl'' e' heP' hl' _ hx'' _ hmem' hsp)
    · -- the first edge is an edge of a lens
      rw [hfixed e' hz' ε s', hfixed e' hz' ε' s', h.lineMap_lensShift heP hl ε s,
        h.lineMap_lensShift heP hl ε' s, withHeight_two, withHeight_two]
      by_contra hcon
      have hb := mul_sub_nonpos_of_mul_nonpos (h01 (ε l)) (h01 (ε' l))
        (u := (AffineMap.lineMap e'.1 e'.2 s' : R3) 2 - (AffineMap.lineMap e.1 e.2 s : R3) 2)
        (δ := (1 - s) * D l e.1 + s * D l e.2) (by linarith [not_lt.1 hcon])
      have hcur : (AffineMap.lineMap e'.1 e'.2 s' : R3) ∈ P.curtain D l :=
        mem_curtain_of_between heP hl hs hsp.symm hb
      have hcar : (AffineMap.lineMap e'.1 e'.2 s' : R3) ∈ P.carrier :=
        hcap ⟨⟨e', he', hmem'⟩, Set.mem_iUnion.2 ⟨l, hcur⟩⟩
      rcases h.mem_curtain l _ hcar hcur with h1 | ⟨e'', he'', hl'', hx''⟩
      · exact hX l (hsp.trans (h1 ▸ (h.center l).2.1.symm))
      · exact hne (h.eq_of_sameProj l l e heP hl e'' he'' hl'' _ hmem _ hx'' hsp)
    · -- both edges are edges of lenses
      exact absurd (h.eq_of_sameProj l l' e heP hl e' heP' hl' _ hmem _ hmem' hsp) hne

/-- **Braiding a lens family.**  The link of a lens family is braided to a link `P'` that is,
with the vertex maps of the corners, a marked family; every corner of the family is changed
into the corner of `P'` by moves. -/
theorem exists_isMarkedFamily {P : PolyLink n} {D : Fin k → R3 → ℝ}
    {X c : Fin k → R3} {up : Fin k → Bool} (h : P.IsLensFamily D X c up) :
    ∃ P' : PolyLink n, P'.IsMarkedFamily (lensShift D) X c up ∧
      ∀ ε, Relation.ReflTransGen Move (P.mapVertices (lensShift D ε))
        (P'.mapVertices (lensShift D ε)) := by
  obtain ⟨P', -, hP', -, hmoves⟩ := h.exists_isMarkedFamily_negMoves
  exact ⟨P', hP', hmoves⟩

end IsLensFamily

end PolyLink
