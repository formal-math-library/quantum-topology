/-
The edges of a trivalent diagram drawn in the lower half plane.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Strands
import Mathlib.Data.Int.Order.Units

/-!
# The edges of a trivalent diagram

The pieces of a diagram in the lower half plane are cups, caps, and vertices with three upper ends.
The strands at the levels between the pieces are joined beside the pieces, at the cups and at the
caps. The edges, which are the components of the drawing without the vertices, are thus given by
colours of the strands that go on.

## Main definitions

* `Skein.WebDrawing.Numbers.IsEdgeColouring`: colours of the strands which go on.
* `Skein.WebDrawing.Numbers.edge`: the edge of a strand.

## Main results

* `Skein.WebDrawing.Numbers.IsEdgeColouring.eq_of_edge_eq`,
  `Skein.WebDrawing.Numbers.isEdgeColouring_edge`: colours and edges.
* `Skein.WebDrawing.Numbers.not_of_forall_sign_eq`: the signs of the ends of an edge.
* `Skein.WebDrawing.Numbers.injOn_edge`: different edges begin at the vertices of one sign.
* `Skein.WebDrawing.Numbers.six_le_ncard_edges`: a face with six vertices has six edges.
-/

open Set Topology

namespace Skein.WebDrawing.Numbers

variable {C : Type*} {W : Numbers}

variable (W) in
/-- The pieces have two ends, or are vertices with three upper ends. -/
def IsTrivalent : Prop :=
  ∀ j < W.length, W.lower j = 0 ∧ W.upper j = 2 ∨ W.lower j = 2 ∧ W.upper j = 0 ∨
    W.lower j = 0 ∧ W.upper j = 3

variable (W) in
/-- The vertices. -/
def vertices : Set ℂ := {z | ∃ j < W.length, W.upper j = 3 ∧ z = W.point j}

variable (W) in
/-- Colours of the strands at all levels which go on beside the pieces, and are changed by `τ` from
one end of a piece with two ends to the other. -/
def IsEdgeColouring (τ : C → C) (g : ℕ → ℕ → C) : Prop :=
  ∀ j < W.length, (∀ i < W.left j, g (j + 1) i = g j i) ∧
    (∀ i, W.left j ≤ i → g (j + 1) (i + W.upper j) = g j (i + W.lower j)) ∧
    (W.upper j = 2 → g (j + 1) (W.left j + 1) = τ (g (j + 1) (W.left j))) ∧
    (W.lower j = 2 → g j (W.left j + 1) = τ (g j (W.left j)))

/-- A function of the colours. -/
theorem IsEdgeColouring.comp {C' : Type*} {g : ℕ → ℕ → C} (hg : W.IsEdgeColouring id g)
    (f : C → C') : W.IsEdgeColouring id fun L i => f (g L i) := fun j hj => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg j hj
  exact ⟨fun i hi => congrArg f (h₁ i hi), fun i hi => congrArg f (h₂ i hi),
    fun hu => congrArg f (h₃ hu), fun hl => congrArg f (h₄ hl)⟩

/-- A trivalent diagram has vertices without lower ends, cups and caps. -/
theorem IsTrivalent.isGraph (hW : W.IsTrivalent) : W.IsGraph {j | W.upper j = 3} := fun j hj => by
  simp only [mem_ofPred_eq]
  rcases hW j hj with h | h | h <;> omega

/-- The colours go on. -/
theorem IsEdgeColouring.goesOn {g : ℕ → ℕ → C} (hg : W.IsEdgeColouring id g) :
    W.GoesOn {j | W.upper j = 3} g := fun j hj =>
  ⟨(hg j hj).1, (hg j hj).2.1, fun _ => (hg j hj).2.2⟩

/-- The drawing consists of the strands. -/
theorem IsTrivalent.exists_strandSet (hW : W.IsTrivalent) {z : ℂ} (hz : z ∈ W.drawing) :
    ∃ L ≤ W.length, ∃ i < W.width L, z ∈ W.strandSet L i := by
  obtain ⟨h, j, hj, i, hi, h'⟩ :=
    exists_mem_region (fun j hj => by rcases hW j hj with h | h | h <;> omega) hz
  exact ⟨j + 1, hj, i, hi, h, h'⟩

/-- A connected set of points of the drawing without vertices has one colour. -/
theorem IsEdgeColouring.eq_of_isPreconnected {g : ℕ → ℕ → C} (hW : W.IsTrivalent)
    (hg : W.IsEdgeColouring id g) {F : Set ℂ} (hF : IsPreconnected F)
    (hsub : F ⊆ W.drawing \ W.vertices) {L L' i i' : ℕ} {z z' : ℂ} (hL : L ≤ W.length)
    (hL' : L' ≤ W.length) (hi : i < W.width L) (hi' : i' < W.width L') (hz : z ∈ F) (hz' : z' ∈ F)
    (h : z ∈ W.strandSet L i) (h' : z' ∈ W.strandSet L' i') : g L i = g L' i' :=
  hg.goesOn.eq_of_isPreconnected hW.isGraph hF hsub (x := (L, i)) (y := (L', i')) ⟨hL, hi⟩
    ⟨hL', hi'⟩ hz hz' h h'

variable (W) in
/-- The strand joined to the lower end of a strand. -/
def below : ℕ × ℕ → Option (ℕ × ℕ)
  | (0, _) => none
  | (j + 1, i) =>
    if i < W.left j then some (j, i)
    else if W.left j + W.upper j ≤ i then some (j, i - W.upper j + W.lower j)
    else if W.upper j = 2 then some (j + 1, 2 * W.left j + 1 - i) else none

variable (W) in
/-- The strand joined to the upper end of a strand. -/
def above (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if W.length ≤ x.1 then none
  else if x.2 < W.left x.1 then some (x.1 + 1, x.2)
  else if W.left x.1 + W.lower x.1 ≤ x.2 then some (x.1 + 1, x.2 - W.lower x.1 + W.upper x.1)
  else some (x.1, 2 * W.left x.1 + 1 - x.2)

variable (W) in
/-- The strand before a strand, where the strands with the sign one go up. -/
def before (s : ℕ → ℕ → ℤˣ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if s x.1 x.2 = 1 then W.below x else W.above x

/-- An edge has one first strand at most. -/
theorem exists_isEdgeColouring {s : ℕ → ℕ → ℤˣ} (hs : W.IsEdgeColouring Neg.neg s) {a b : ℕ × ℕ}
    (ha : W.before s a = none) (hb : W.before s b = none) (hab : a ≠ b) :
    ∃ g : ℕ → ℕ → Prop, W.IsEdgeColouring id g ∧ g a.1 a.2 ∧ ¬ g b.1 b.2 := by
  let f (x : Option (ℕ × ℕ)) := x.bind (W.before s)
  have hf (x : ℕ × ℕ) : f (some x) = W.before s x := rfl
  have key {x y : ℕ × ℕ} (h : W.before s y = some x) :
      (∃ n, f^[n] (some y) = some a) = ∃ n, f^[n] (some x) = some a := by
    refine propext ⟨?_, fun ⟨n, hn⟩ => ⟨n + 1, by rwa [Function.iterate_succ_apply, hf, h]⟩⟩
    rintro ⟨- | n, hn⟩
    · obtain rfl : y = a := Option.some_injective _ hn
      simp [ha] at h
    · rw [Function.iterate_succ_apply, hf, h] at hn
      exact ⟨n, hn⟩
  refine ⟨fun L i => ∃ n, f^[n] (some (L, i)) = some a, fun j hj => ?_, ⟨0, rfl⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hs j hj
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun hu => ?_, fun hl => ?_⟩
    · by_cases e : s j i = 1
      · exact key (by simp [before, below, h₁ i hi, e, hi])
      · exact (key (by simp [before, above, e, hi, hj])).symm
    · have e₁ : i + W.upper j - W.upper j + W.lower j = i + W.lower j := by omega
      have e₂ : i + W.lower j - W.lower j + W.upper j = i + W.upper j := by omega
      by_cases e : s j (i + W.lower j) = 1
      · refine key ?_
        rw [before, if_pos ((h₂ i hi).trans e), below, if_neg (by omega), if_pos (by omega), e₁]
      · refine (key ?_).symm
        rw [before, if_neg e, above, if_neg (by simpa using hj), if_neg (by simp; omega),
          if_pos (by simp; omega), e₂]
    · have h₃ := h₃ hu
      have e₁ : 2 * W.left j + 1 - W.left j = W.left j + 1 := by omega
      have e₂ : 2 * W.left j + 1 - (W.left j + 1) = W.left j := by omega
      by_cases e : s (j + 1) (W.left j) = 1
      · refine (key ?_).symm
        rw [before, if_pos e, below, if_neg (by omega), if_neg (by omega), if_pos hu, e₁]
      · refine key ?_
        rw [before, if_pos (by rw [h₃, Int.units_ne_iff_eq_neg.1 e, neg_neg]), below,
          if_neg (by omega), if_neg (by omega), if_pos hu, e₂]
    · have h₄ := h₄ hl
      have e₁ : 2 * W.left j + 1 - W.left j = W.left j + 1 := by omega
      have e₂ : 2 * W.left j + 1 - (W.left j + 1) = W.left j := by omega
      by_cases e : s j (W.left j) = 1
      · refine key ?_
        rw [before, if_neg (by rw [h₄, e]; decide), above, if_neg (by simpa using hj),
          if_neg (by simp), if_neg (by simp; omega), e₂]
      · refine (key ?_).symm
        rw [before, if_neg e, above, if_neg (by simpa using hj), if_neg (by simp),
          if_neg (by simp; omega), e₁]
  · rintro ⟨- | n, hn⟩
    · exact hab (Option.some_injective _ hn).symm
    · rw [Function.iterate_succ_apply, hf, hb] at hn
      have : f^[n] none = none := Function.iterate_fixed rfl n
      simp [this] at hn

/-- The signs of the strands with a property add up to those of the ends at vertices. -/
theorem sum_signs_succ (hW : W.IsTrivalent) {s : ℕ → ℕ → ℤˣ} (hs : W.IsEdgeColouring Neg.neg s)
    {g : ℕ → ℕ → Prop} [∀ L i, Decidable (g L i)] (hg : W.IsEdgeColouring id g) {j : ℕ}
    (hj : j < W.length) :
    ∑ i ∈ Finset.range (W.width (j + 1)), (if g (j + 1) i then (s (j + 1) i : ℤ) else 0) =
      ∑ i ∈ Finset.range (W.width j), (if g j i then (s j i : ℤ) else 0) +
        if W.upper j = 3 then ∑ r ∈ Finset.range 3,
          if g (j + 1) (W.left j + r) then (s (j + 1) (W.left j + r) : ℤ) else 0 else 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs j hj
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := hg j hj
  rw [W.width_eq j hj, W.width_succ j hj]
  simp only [Finset.sum_range_add]
  have e₁ : ∑ i ∈ Finset.range (W.left j), (if g (j + 1) i then (s (j + 1) i : ℤ) else 0) =
      ∑ i ∈ Finset.range (W.left j), (if g j i then (s j i : ℤ) else 0) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      simp only [h₁ i hi, h₁' i hi]
  have e₂ : ∑ i ∈ Finset.range (W.right j), (if g (j + 1) (W.left j + W.upper j + i) then
      (s (j + 1) (W.left j + W.upper j + i) : ℤ) else 0) =
      ∑ i ∈ Finset.range (W.right j), (if g j (W.left j + W.lower j + i) then
        (s j (W.left j + W.lower j + i) : ℤ) else 0) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      have e := h₂ (W.left j + i) (by omega)
      have e' := h₂' (W.left j + i) (by omega)
      simp only [Nat.add_right_comm (W.left j) i] at e e'
      simp only [e, e']
  rw [e₁, e₂]
  rcases hW j hj with ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩
  · simp [hl, hu, Finset.sum_range_succ, h₃ hu, h₃' hu]
    split_ifs <;> simp
  · simp [hl, hu, Finset.sum_range_succ, h₄ hl, h₄' hl]
    split_ifs <;> simp
  · simp [hl, hu]
    ring

/-- An edge with an end has an end of the opposite sign: a sign at a vertex counts as it is, one at
the top changes. -/
theorem not_of_forall_sign_eq (hW : W.IsTrivalent) {s : ℕ → ℕ → ℤˣ}
    (hs : W.IsEdgeColouring Neg.neg s) {g : ℕ → ℕ → Prop} (hg : W.IsEdgeColouring id g) {ε : ℤˣ}
    (hv : ∀ j < W.length, W.upper j = 3 → ∀ r < 3, g (j + 1) (W.left j + r) →
      s (j + 1) (W.left j + r) = ε)
    (ht : ∀ i < W.width W.length, g W.length i → s W.length i = -ε) :
    (∀ j < W.length, W.upper j = 3 → ∀ r < 3, ¬ g (j + 1) (W.left j + r)) ∧
      ∀ i < W.width W.length, ¬ g W.length i := by
  classical
  let n (L : ℕ) : ℤ := ε * ∑ i ∈ Finset.range (W.width L), if g L i then (s L i : ℤ) else 0
  let c (j : ℕ) : ℤ := if W.upper j = 3 then ∑ r ∈ Finset.range 3,
    if g (j + 1) (W.left j + r) then 1 else 0 else 0
  have hε : (ε : ℤ) * ε = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hc (j : ℕ) : 0 ≤ c j := by
    dsimp only [c]
    split_ifs
    · exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
    · exact le_rfl
  have hn {j : ℕ} (hj : j < W.length) : n (j + 1) = n j + c j := by
    dsimp only [n, c]
    rw [sum_signs_succ hW hs hg hj, mul_add]
    congr 1
    split_ifs with hu
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      split_ifs with h
      · rw [hv j hj hu r (Finset.mem_range.1 hr) h, hε]
      · rw [mul_zero]
    · rw [mul_zero]
  have h0 : n 0 = 0 := by simp [n, W.width_zero]
  have hmono {L L' : ℕ} (h : L ≤ L') (hL : L' ≤ W.length) : n L ≤ n L' := by
    induction L', h using Nat.le_induction with
    | base => exact le_rfl
    | succ L' _ ih => exact (ih (by omega)).trans (by rw [hn (by omega)]; linarith [hc L'])
  have htop : n W.length =
      -∑ i ∈ Finset.range (W.width W.length), if g W.length i then 1 else 0 := by
    dsimp only [n]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with h
    · rw [ht i (Finset.mem_range.1 hi) h, Units.val_neg, mul_neg, hε]
    · simp
  have hsum : 0 ≤ ∑ i ∈ Finset.range (W.width W.length), if g W.length i then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hle := hmono (Nat.zero_le _) le_rfl
  refine ⟨fun j hj hu r hr h => ?_, fun i hi h => ?_⟩
  · have h₁ := hmono (Nat.zero_le j) hj.le
    have h₂ := hmono (Nat.succ_le_of_lt hj) le_rfl
    rw [Nat.succ_eq_add_one, hn hj] at h₂
    have h₃ : 0 < c j := by
      dsimp only [c]
      rw [if_pos hu]
      exact Finset.sum_pos' (fun r _ => by split_ifs <;> norm_num)
        ⟨r, Finset.mem_range.2 hr, by rw [if_pos h]; norm_num⟩
    linarith
  · have : 0 < ∑ i ∈ Finset.range (W.width W.length), if g W.length i then (1 : ℤ) else 0 :=
      Finset.sum_pos' (fun r _ => by split_ifs <;> norm_num)
        ⟨i, Finset.mem_range.2 hi, by rw [if_pos h]; norm_num⟩
    linarith

/-! ### Edges as sets -/

variable (W) in
/-- The edge of a strand. -/
def edge (x : ℕ × ℕ) : Set ℂ := W.component {j | W.upper j = 3} x

/-- The middle of a strand is no vertex. -/
theorem mid_mem {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) : W.mid x ∈ W.drawing \ W.vertices :=
  mid_mem_diff hx

/-- Every edge is the edge of a strand. -/
theorem IsTrivalent.exists_edge_eq (hW : W.IsTrivalent) {z : ℂ}
    (hz : z ∈ W.drawing \ W.vertices) : ∃ x ∈ W.strandIndex, z ∈ W.strandSet x.1 x.2 ∧
      connectedComponentIn (W.drawing \ W.vertices) z = W.edge x := by
  obtain ⟨x, hx, h⟩ := hW.isGraph.exists_strandSet hz
  exact ⟨x, hx, h, (connectedComponentIn_eq (hW.isGraph.mem_component hx h hz.2)).symm⟩

/-- Strands of one edge have one colour. -/
theorem IsEdgeColouring.eq_of_edge_eq (hW : W.IsTrivalent) {g : ℕ → ℕ → C}
    (hg : W.IsEdgeColouring id g) {x y : ℕ × ℕ} (hx : x ∈ W.strandIndex) (hy : y ∈ W.strandIndex)
    (h : W.edge x = W.edge y) : g x.1 x.2 = g y.1 y.2 := by
  have hy' : W.mid y ∈ W.edge y := mem_connectedComponentIn (mid_mem hy)
  exact hg.eq_of_isPreconnected hW isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hx.1 hy.1 hx.2 hy.2 (mem_connectedComponentIn (mid_mem hx))
    (h.symm.subset hy') (mid_mem_strandSet hx) (mid_mem_strandSet hy)

/-- The strands of an edge on the boundary of regions. -/
theorem IsColouring.isEdgeColouring (hW : W.IsTrivalent) {g : ℕ → ℕ → Bool} (hg : W.IsColouring g) :
    W.IsEdgeColouring id fun L i => g L i = true ∨ g L (i + 1) = true := by
  intro j hj
  obtain ⟨h₁, h₂⟩ := hg j hj
  have h₃ := h₁ _ le_rfl
  have h₄ := h₂ _ le_rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun hu => ?_, fun hl => ?_⟩
  · beta_reduce
    rw [h₁ i hi.le, h₁ (i + 1) hi]
  · beta_reduce
    rw [h₂ i hi, Nat.add_right_comm, h₂ (i + 1) (by omega), Nat.add_right_comm]
  · have hl : W.lower j = 0 := by rcases hW j hj with h | h | h <;> omega
    rw [hu, hl, add_zero, ← h₃] at h₄
    exact propext (by rw [id]; beta_reduce; rw [Nat.add_assoc, h₄, or_comm])
  · have hu : W.upper j = 0 := by rcases hW j hj with h | h | h <;> omega
    rw [hu, hl, add_zero, h₃] at h₄
    exact propext (by rw [id]; beta_reduce; rw [Nat.add_assoc, ← h₄, or_comm])

/-- An edge beside a gap of a face is on its boundary. -/
theorem edge_subset_frontier (hW : W.IsTrivalent) {p : ℂ} {x : ℕ × ℕ} (hx : x ∈ W.strandIndex)
    (h : W.colour (W.face p) x.1 x.2 = true ∨ W.colour (W.face p) x.1 (x.2 + 1) = true) :
    W.edge x ⊆ frontier (W.face p) := by
  intro z hz
  have hzd := connectedComponentIn_subset _ _ hz
  refine ⟨?_, fun hi => ((connectedComponentIn_subset _ _ (interior_subset hi)).2 hzd.1)⟩
  obtain ⟨L, hL, i, hi, hzs⟩ := hW.exists_strandSet hzd.1
  have h' := (isColouring_face (W := W) (p := p)).isEdgeColouring hW
  have h' := (h'.eq_of_isPreconnected hW isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hx.1 hL hx.2 hi (mem_connectedComponentIn (mid_mem hx)) hz
    (mid_mem_strandSet hx) hzs).mp h
  simp only [colour_eq_true_iff, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] at h'
  rcases h' with h' | h'
  · exact mem_closure_face hL h' hzs.2.1 hzs.1
  · exact mem_closure_face hL h' hzs.2.2 hzs.1

variable (W) in
/-- The strands above vertices where the sign is `ε`. -/
def legs (s : ℕ → ℕ → ℤˣ) (ε : ℤˣ) : Set (ℕ × ℕ) :=
  {x | ∃ j < W.length, W.upper j = 3 ∧ ∃ r < 3, x = (j + 1, W.left j + r) ∧ s x.1 x.2 = ε}

/-- Strands above vertices are strands. -/
theorem legs_subset (s : ℕ → ℕ → ℤˣ) (ε : ℤˣ) : W.legs s ε ⊆ W.strandIndex := by
  rintro _ ⟨j, hj, hu, r, hr, rfl, -⟩
  exact ⟨hj, by simp only [W.width_succ j hj]; omega⟩

/-- An edge begins at one end and ends at one end at most. An end is given by a strand and the sign
of the direction in which the strand leaves it. -/
theorem eq_of_edge_eq (hW : W.IsTrivalent) {s : ℕ → ℕ → ℤˣ} (hs : W.IsEdgeColouring Neg.neg s)
    {x y : ℕ × ℕ} (hx : x ∈ W.strandIndex) (hy : y ∈ W.strandIndex) {δ δ' : ℤˣ}
    (hδ : W.before (fun _ _ => δ) x = none) (hδ' : W.before (fun _ _ => δ') y = none)
    (h : W.edge x = W.edge y) (h' : δ * s x.1 x.2 = δ' * s y.1 y.2) : x = y := by
  set u := δ * s x.1 x.2 with hu
  have hs' : W.IsEdgeColouring Neg.neg fun L i => u * s L i := fun j hj => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs j hj
    exact ⟨fun i hi => by simp only [h₁ i hi], fun i hi => by simp only [h₂ i hi],
      fun hu => by simp only [h₃ hu, mul_neg], fun hl => by simp only [h₄ hl, mul_neg]⟩
  have hb {z : ℕ × ℕ} {ε : ℤˣ} (hz : W.before (fun _ _ => ε) z = none) (h : u = ε * s z.1 z.2) :
      W.before (fun L i => u * s L i) z = none := by
    rwa [before, h, mul_assoc, Int.units_mul_self, mul_one]
  by_contra hne
  obtain ⟨g, hg, h₁, h₂⟩ := exists_isEdgeColouring hs' (hb hδ hu) (hb hδ' h') hne
  exact h₂ ((hg.eq_of_edge_eq hW hx hy h).mp h₁)

/-- At vertices of one sign different edges begin. -/
theorem injOn_edge (hW : W.IsTrivalent) {s : ℕ → ℕ → ℤˣ} (hs : W.IsEdgeColouring Neg.neg s)
    (ε : ℤˣ) : InjOn W.edge (W.legs s ε) := by
  have hb {x : ℕ × ℕ} (hx : x ∈ W.legs s ε) : W.before (fun _ _ => 1) x = none := by
    obtain ⟨j, hj, hu, r, hr, rfl, -⟩ := hx
    rw [before, if_pos rfl, below, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hs₁ {x : ℕ × ℕ} (hx : x ∈ W.legs s ε) : s x.1 x.2 = ε := by
    obtain ⟨j, hj, hu, r, hr, rfl, h⟩ := hx
    exact h
  exact fun x hx y hy h => eq_of_edge_eq hW hs (legs_subset _ _ hx) (legs_subset _ _ hy) (hb hx)
    (hb hy) h (by rw [hs₁ hx, hs₁ hy])

/-- A face has a corner at each vertex on its boundary, between two edges. -/
theorem exists_edges (hW : W.IsTrivalent) {p : ℂ} (hp : p ∈ W.outside)
    (hF : Disjoint (W.face p) {z | z.im = 0}) {j : ℕ} (hj : j < W.length) (hu : W.upper j = 3)
    (h : W.point j ∈ closure (W.face p)) : ∃ r < 3, ∃ r' < 3, r ≠ r' ∧
      W.edge (j + 1, W.left j + r) ⊆ frontier (W.face p) ∧
        W.edge (j + 1, W.left j + r') ⊆ frontier (W.face p) := by
  obtain ⟨h₀, h₁, ⟨L, hL, i, hi⟩, -⟩ := colour_face hp hF
  have hg := isColouring_face (W := W) (p := p)
  have hgap := colour_eq_true_iff.1 hi
  have hi' : W.colour (W.face p) L (min i (W.width L)) = true := by
    rw [colour_eq_true_iff, min_eq_left (min_le_right _ _)]
    exact hgap
  have hw := W.width_succ j hj
  have hl : W.lower j = 0 := by rcases hW j hj with h | h | h <;> omega
  obtain ⟨h₂, h₃⟩ := hg j hj
  have h₂ := h₂ _ le_rfl
  have h₃ := h₃ _ le_rfl
  rw [hu, hl, add_zero, ← h₂] at h₃
  have key {r : ℕ} (hr : r < 3) (h : W.colour (W.face p) (j + 1) (W.left j + r) = true ∨
      W.colour (W.face p) (j + 1) (W.left j + r + 1) = true) :
      W.edge (j + 1, W.left j + r) ⊆ frontier (W.face p) :=
    edge_subset_frontier hW ⟨hj, by simp only [hw]; omega⟩ h
  obtain ⟨r, hr, h⟩ : ∃ r < 3, W.colour (W.face p) (j + 1) (W.left j + r) = true := by
    rw [face_eq hgap] at h
    obtain ⟨s, hs, hs', h⟩ | ⟨s, hs, hs', h⟩ := (hg.face h₀ h₁ hL hi').2.2 j hj h
    · obtain rfl : s = W.left j := by omega
      exact ⟨0, by norm_num, h₂.trans h⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
      obtain hr | rfl : r < 3 ∨ r = 3 := by omega
      exacts [⟨r, hr, h⟩, ⟨0, by norm_num, h₃.symm.trans h⟩]
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact ⟨0, by norm_num, 2, by norm_num, by norm_num, key (by norm_num) (.inl h),
      key (by norm_num) (.inr (h₃.trans h))⟩
  · exact ⟨0, by norm_num, 1, by norm_num, by norm_num, key (by norm_num) (.inr h),
      key (by norm_num) (.inl h)⟩
  · exact ⟨1, by norm_num, 2, by norm_num, by norm_num, key (by norm_num) (.inr h),
      key (by norm_num) (.inl h)⟩

variable (W) in
/-- The edges of the drawing. -/
def edges : Set (Set ℂ) :=
  {E | ∃ z ∈ W.drawing \ W.vertices, E = connectedComponentIn (W.drawing \ W.vertices) z}

/-- There are finitely many edges. -/
theorem finite_edges (hW : W.IsTrivalent) : W.edges.Finite := by
  refine ((finite_strandIndex (W := W)).image W.edge).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, -, h⟩ := hW.exists_edge_eq hz
  exact ⟨x, hx, h.symm⟩

/-- A face with six vertices on its boundary has six edges there. -/
theorem six_le_ncard_edges (hW : W.IsTrivalent) {s : ℕ → ℕ → ℤˣ} (hs : W.IsEdgeColouring Neg.neg s)
    (hv : ∀ j < W.length, W.upper j = 3 → ∀ r < 3,
      s (j + 1) (W.left j + r) = s (j + 1) (W.left j)) {p : ℂ} (hp : p ∈ W.outside)
    (hF : Disjoint (W.face p) {z | z.im = 0})
    (h : 6 ≤ (W.vertices ∩ closure (W.face p)).encard) :
    6 ≤ {E ∈ W.edges | E ⊆ frontier (W.face p)}.ncard := by
  let J (ε : ℤˣ) : Set ℕ :=
    {j | j < W.length ∧ W.upper j = 3 ∧ s (j + 1) (W.left j) = ε ∧ W.point j ∈ closure (W.face p)}
  have hJ (ε : ℤˣ) : (J ε).Finite := (finite_Iio W.length).subset fun j hj => hj.1
  obtain ⟨ε, hε⟩ : ∃ ε, 3 ≤ (J ε).ncard := by
    by_contra! hlt
    have hsub : W.vertices ∩ closure (W.face p) ⊆ W.point '' J 1 ∪ W.point '' J (-1) := by
      rintro _ ⟨⟨j, hj, hu, rfl⟩, hc⟩
      rcases Int.units_eq_one_or (s (j + 1) (W.left j)) with h | h
      exacts [.inl ⟨j, ⟨hj, hu, h, hc⟩, rfl⟩, .inr ⟨j, ⟨hj, hu, h, hc⟩, rfl⟩]
    have h₁ := (h.trans (encard_le_encard hsub)).trans ((encard_union_le _ _).trans
      (add_le_add (encard_image_le _ _) (encard_image_le _ _)))
    rw [← (hJ 1).cast_ncard_eq, ← (hJ (-1)).cast_ncard_eq] at h₁
    have h₂ : 6 ≤ (J 1).ncard + (J (-1)).ncard := by exact_mod_cast h₁
    have h₃ := hlt 1
    have h₄ := hlt (-1)
    omega
  have hex (j : ℕ) : ∃ r r' : ℕ, j ∈ J ε → r < 3 ∧ r' < 3 ∧ r ≠ r' ∧
      W.edge (j + 1, W.left j + r) ⊆ frontier (W.face p) ∧
        W.edge (j + 1, W.left j + r') ⊆ frontier (W.face p) := by
    by_cases hj : j ∈ J ε
    · obtain ⟨r, hr, r', hr', h⟩ := exists_edges hW hp hF hj.1 hj.2.1 hj.2.2.2
      exact ⟨r, r', fun _ => ⟨hr, hr', h⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose r r' hr using hex
  let f (x : ℕ × Bool) : ℕ × ℕ := (x.1 + 1, W.left x.1 + if x.2 then r x.1 else r' x.1)
  have hf : MapsTo f (J ε ×ˢ univ) (W.legs s ε) := by
    rintro ⟨j, b⟩ ⟨hj, -⟩
    obtain ⟨h₁, h₂, -⟩ := hr j hj
    have h₃ : (if b then r j else r' j) < 3 := by split_ifs <;> assumption
    exact ⟨j, hj.1, hj.2.1, _, h₃, rfl, (hv j hj.1 hj.2.1 _ h₃).trans hj.2.2.1⟩
  have hinj : InjOn f (J ε ×ˢ univ) := by
    rintro ⟨j, b⟩ ⟨hj, -⟩ ⟨j', b'⟩ - h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl : j = j' := by simpa using h₁
    have h₃ := (hr j hj).2.2.1
    cases b <;> cases b' <;> simp_all [eq_comm]
  have h₁ := ncard_le_ncard_of_injOn (W.edge ∘ f) (s := J ε ×ˢ univ)
    (t := {E ∈ W.edges | E ⊆ frontier (W.face p)}) ?_ ((injOn_edge hW hs ε).comp hinj hf)
    ((finite_edges hW).subset fun _ h => h.1)
  · rw [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h₁
    omega
  · rintro ⟨j, b⟩ ⟨hj, hb⟩
    refine ⟨⟨_, mid_mem (legs_subset _ _ (hf ⟨hj, hb⟩)), rfl⟩, ?_⟩
    obtain ⟨-, -, -, h₁, h₂⟩ := hr j hj
    cases b
    exacts [h₂, h₁]

/-- The points of a strand which are no vertices lie on its edge. -/
theorem IsTrivalent.mem_edge (hW : W.IsTrivalent) {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) {z : ℂ}
    (hz : z ∈ W.strandSet x.1 x.2) (hv : z ∉ W.vertices) : z ∈ W.edge x :=
  hW.isGraph.mem_component hx hz hv

/-- The edges of the strands go on. -/
theorem isEdgeColouring_edge (hW : W.IsTrivalent) :
    W.IsEdgeColouring id fun L i => W.edge (L, i) := fun j hj => by
  obtain ⟨h₁, h₂, h₃⟩ := goesOn_component hW.isGraph j hj
  refine ⟨h₁, h₂, fun hu => (h₃ ?_).1 hu, fun hl => (h₃ ?_).2 hl⟩ <;> rw [mem_ofPred_eq] <;>
    rcases hW j hj with h | h | h <;> omega

/-- A drawing lies in the half plane. -/
theorem IsTrivalent.drawing_subset (hW : W.IsTrivalent) : W.drawing ⊆ {z | z.im ≤ 0} :=
  fun _ hz => by
    obtain ⟨L, -, i, -, h⟩ := hW.exists_strandSet hz
    exact h.1

/-- A drawing is compact. -/
theorem IsTrivalent.isCompact_drawing (hW : W.IsTrivalent) : IsCompact W.drawing := by
  have e : W.drawing = ⋃ x ∈ W.strandIndex, W.strandSet x.1 x.2 := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion₂_subset fun x hx => strandSet_subset_drawing hx)
    obtain ⟨L, hL, i, hi, h⟩ := hW.exists_strandSet hz
    exact mem_biUnion (x := (L, i)) ⟨hL, hi⟩ h
  rw [e]
  refine finite_strandIndex.isCompact_biUnion fun x hx => ?_
  have hs : Continuous (W.strand x.1 x.2) := continuous_strand
  refine (isCompact_Icc.image (f := fun y : ℝ => (W.strand x.1 x.2 y : ℂ) +
    (W.height x.1 + y : ℝ) * Complex.I) (by fun_prop)).of_isClosed_subset
    (s := _ '' Icc (-1) 1) (isClosed_strandSet _ _) fun z hz => ?_
  obtain ⟨h₁, h₂, h₃⟩ := re_eq_of_mem_strandSet hx.2 hz
  exact ⟨_, ⟨h₁, h₂⟩, Complex.ext (by simp [h₃]) (by simp)⟩

/-- Edges are part of the drawing. -/
theorem subset_drawing_of_mem_edges {E : Set ℂ} (hE : E ∈ W.edges) : E ⊆ W.drawing := by
  obtain ⟨z, -, rfl⟩ := hE
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-! ### The ends of an edge -/

/-- A vertex lies only on the strands above it. -/
theorem IsTrivalent.exists_leg (hW : W.IsTrivalent) {j L i : ℕ} (hj : j < W.length)
    (hu : W.upper j = 3) (hi : i < W.width L) (h : W.point j ∈ W.strandSet L i) :
    L = j + 1 ∧ ∃ r < 3, i = W.left j + r := by
  obtain ⟨h₁, h₂, h₃⟩ := re_eq_of_mem_strandSet hi h
  simp only [point] at h₁ h₂ h₃
  have e₁ : W.height j ≤ W.height L := by linarith
  have e₂ : W.height L ≤ W.height (j + 1) := by rw [height_succ]; linarith
  rw [height_le_height] at e₁ e₂
  obtain rfl | rfl : L = j ∨ L = j + 1 := by omega
  · rw [add_sub_cancel_left, strand, strand_of_nonneg zero_le_one, sub_self, zero_mul, zero_add,
      one_mul] at h₃
    have hm := (place_strictMono L).injective h₃
    unfold merge at hm
    rcases hW L hj with h | h | h <;> omega
  · rw [height_succ, show W.height j + 1 - (W.height j + 2) = -1 by ring, strand,
      strand_of_nonpos (by norm_num), add_neg_cancel, zero_mul, zero_sub, neg_one_mul, neg_neg,
      Nat.add_sub_cancel] at h₃
    have hm := (place_strictMono j).injective h₃
    refine ⟨rfl, i - W.left j, ?_⟩
    unfold merge at hm
    omega

/-- The ends of an edge at vertices. -/
theorem exists_leg_of_mem_closure (hW : W.IsTrivalent) {E : Set ℂ} (hE : E ∈ W.edges) {z : ℂ}
    (hz : z ∈ closure E) (hz' : z ∉ E) : ∃ j < W.length, W.upper j = 3 ∧ z = W.point j ∧
      ∃ r < 3, W.edge (j + 1, W.left j + r) = E := by
  have hsub : E ⊆ W.strands fun L i => W.edge (L, i) = E := by
    intro w hw
    have hwG : w ∈ W.drawing \ W.vertices := by
      obtain ⟨z₀, -, rfl⟩ := hE
      exact connectedComponentIn_subset _ _ hw
    obtain ⟨x, hx, hwx, e⟩ := hW.exists_edge_eq hwG
    refine mem_strands_iff.2 ⟨x.1, hx.1, x.2, hx.2, ?_, hwx⟩
    rw [← e]
    obtain ⟨z₀, -, rfl⟩ := hE
    exact (connectedComponentIn_eq hw).symm
  obtain ⟨L, hL, i, hi, e, h⟩ := mem_strands_iff.1 (closure_minimal hsub (isClosed_strands _) hz)
  by_cases hv : z ∈ W.vertices
  · obtain ⟨j, hj, hu, rfl⟩ := hv
    obtain ⟨rfl, r, hr, rfl⟩ := hW.exists_leg hj hu hi h
    exact ⟨j, hj, hu, rfl, r, hr, e⟩
  · exact absurd (e ▸ hW.mem_edge (x := (L, i)) ⟨hL, hi⟩ h hv) hz'

/-- Vertices are ends of the edges above them. -/
theorem point_mem_closure_edge (hW : W.IsTrivalent) {j r : ℕ} (hj : j < W.length)
    (hu : W.upper j = 3) (hr : r < 3) : W.point j ∈ closure (W.edge (j + 1, W.left j + r)) := by
  have hw := W.width_succ j hj
  have hx : (j + 1, W.left j + r) ∈ W.strandIndex := ⟨hj, by simp only [hw]; omega⟩
  have hup : W.up j (W.left j + r) = W.place j (W.left j) := by
    rw [up, hu, merge_of_le (by omega) (by omega)]
  have hl : Continuous (AffineMap.lineMap (k := ℝ) (W.point j) (W.mid (j + 1, W.left j + r))) :=
    (ContinuousAffineMap.lineMap (R := ℝ) _ _).continuous
  have hmem : AffineMap.lineMap (W.point j) (W.mid (j + 1, W.left j + r)) '' Ioc (0 : ℝ) 1 ⊆
      W.edge (j + 1, W.left j + r) := by
    rintro _ ⟨t, ht, rfl⟩
    have him : (AffineMap.lineMap (W.point j) (W.mid (j + 1, W.left j + r)) t).im =
        W.height j + 1 + t := by
      simp [AffineMap.lineMap_apply_module, point, mid, height_succ]
      ring
    have hre : (AffineMap.lineMap (W.point j) (W.mid (j + 1, W.left j + r)) t).re =
        (1 - t) * W.place j (W.left j) + t * (W.left j + r) := by
      simp [AffineMap.lineMap_apply_module, point, mid]
    have e : W.height j + 1 + t - W.height (j + 1) = t - 1 := by rw [height_succ]; ring
    refine hW.mem_edge hx ((mem_strandSet_iff hx.2).2 ?_) ?_
    · rw [him, e, hre]
      refine ⟨?_, by linarith [ht.1], by linarith [ht.2], ?_⟩
      · have h : W.height (j + 1) ≤ W.height W.length := height_le_height.2 hj
        rw [height_succ, height_length] at h
        linarith [ht.2]
      · rw [strand, strand_of_nonpos (by linarith [ht.2]), Nat.add_sub_cancel, hup]
        push_cast
        ring
    · rintro ⟨l, -, -, h⟩
      have h := congrArg Complex.im h
      rw [him] at h
      have h : W.height l = W.height j + t := by
        have : W.height j + 1 + t = W.height l + 1 := h
        linarith
      have h₁ : W.height j < W.height l := by linarith [ht.1]
      have h₂ : W.height l < W.height (j + 1) := by rw [height_succ]; linarith [ht.2]
      rw [height_lt_height] at h₁ h₂
      omega
  refine closure_mono hmem (image_closure_subset_closure_image hl ⟨0, ?_, by simp⟩)
  rw [closure_Ioc zero_ne_one]
  exact left_mem_Icc.2 zero_le_one

/-- The ends of an edge on the real line. -/
theorem exists_top_of_mem (hW : W.IsTrivalent) {E : Set ℂ} (hE : E ∈ W.edges) {z : ℂ} (hz : z ∈ E)
    (h0 : z.im = 0) : ∃ k < W.width W.length, z = k ∧ W.edge (W.length, k) = E := by
  have hwG : z ∈ W.drawing \ W.vertices := by
    obtain ⟨z₀, -, rfl⟩ := hE
    exact connectedComponentIn_subset _ _ hz
  obtain ⟨⟨L, i⟩, hx, hwx, e⟩ := hW.exists_edge_eq hwG
  obtain ⟨-, h₂, h₃⟩ := re_eq_of_mem_strandSet hx.2 hwx
  have hL : W.height W.length < W.height (L + 1) := by
    rw [height_length, height_succ]
    linarith
  rw [height_lt_height] at hL
  obtain rfl : L = W.length := le_antisymm hx.1 (by omega)
  rw [h0, height_length, sub_zero, strand, strand_of_nonneg le_rfl, sub_zero, one_mul, zero_mul,
    add_zero] at h₃
  refine ⟨i, hx.2, Complex.ext h₃ h0, ?_⟩
  rw [← e]
  obtain ⟨z₀, -, rfl⟩ := hE
  exact (connectedComponentIn_eq hz).symm

end Skein.WebDrawing.Numbers
