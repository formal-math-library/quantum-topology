/-
A vertex whose first leg turns round to the last place, as a sliced picture.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.DoubleStar
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Strands

/-!
# The picture of a rotation

The first leg of a vertex is moved to the last place when it turns below the vertex on the left,
passes over it and leaves on the right of the other legs. A graph in the square of this form is cut
into three slabs, with a birth, the vertex and a death. The value of the picture is the rotation of
the colour of the vertex.

## Main definitions

* `Links5.StringNet.turnedStar`: the points of the figure in the square.
* `Links5.StringNet.IsTurnedStar`: a graph has the form of the figure in a square.

## Main results

* `Links5.StringNet.IsTurnedStar.exists_isDrawn`: the picture and its value.
-/

open CategoryTheory MonoidalCategory Set Function Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (GraphData castLine opposite rotateLine)
open Canon (TangleEnd)
open Canon.StringNet (SlicedNet unitSquare)
open Canon.StringNet.SlicedNet (endSegment squeeze)

universe s v u

/-! ### The figure -/

/-- The place of leg number `i` on the bottom side, when `n` legs go straight and one more leg turns
round. -/
def legPlace (n i : ℕ) : ℝ :=
  if i < n then 1 / 2 + (i + 1) / (4 * (n + 1)) else 7 / 8

/-- The places of the strands on the line below the vertex. -/
def lowRow (n : ℕ) : ℕ → ℝ
  | 0 => 13 / 36
  | 1 => 5 / 12
  | i + 2 => if i < n then 2 / 5 + legPlace n i / 5 else 67 / 104

/-- The places of the strands on the line above the vertex. -/
def highRow : ℕ → ℝ
  | 0 => 17 / 36
  | _ => 55 / 104

/-- The points of the leg that turns round. -/
def turn : Set ℂ :=
  segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨1 / 4, 1 / 4⟩ ∪ segment ℝ ⟨1 / 2, 13 / 16⟩ ⟨1 / 4, 1 / 4⟩ ∪
    segment ℝ ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩

/-- The points of the figure. -/
def turnedStar (n : ℕ) : Set ℂ :=
  turn ∪ ⋃ i < n, segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨legPlace n i, 0⟩

theorem legPlace_mem {n i : ℕ} (hi : i < n) : legPlace n i ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
  have h1 : (i : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ hi
  rw [legPlace, if_pos hi]
  have h2 : ((i : ℝ) + 1) / (4 * (n + 1)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 : 0 < ((i : ℝ) + 1) / (4 * (n + 1)) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem legPlace_self (n : ℕ) : legPlace n n = 7 / 8 :=
  if_neg (lt_irrefl n)

theorem legPlace_lt {n i j : ℕ} (hij : i < j) (hj : j < n + 1) : legPlace n i < legPlace n j := by
  rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
  · rw [legPlace, legPlace, if_pos (hij.trans hj), if_pos hj]
    have : (i : ℝ) < j := by exact_mod_cast hij
    gcongr
  · rw [legPlace_self]
    linarith [(legPlace_mem hij).2]

theorem isRow_legPlace (n : ℕ) : IsRow (n + 1) (legPlace n) := by
  refine ⟨fun i hi => ?_, fun i j => legPlace_lt⟩
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
  · have := legPlace_mem hi
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [legPlace_self]
    norm_num

/-- Positions that increase from each to the next. -/
theorem isRow_of_step {n : ℕ} {b : ℕ → ℝ} (h0 : 0 < b 0) (hn : ∀ i < n, b i < 1)
    (h : ∀ i, i + 1 < n → b i < b (i + 1)) : IsRow n b := by
  have hlt : ∀ i j, i < j → j < n → b i < b j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact h i hj
    | succ j _ ih => exact (ih (by omega)).trans (h j hj)
  refine ⟨fun i hi => ⟨?_, hn i hi⟩, hlt⟩
  rcases Nat.eq_zero_or_pos i with rfl | h'
  · exact h0
  · exact h0.trans (hlt 0 i h' hi)

theorem isRow_lowRow (n : ℕ) : IsRow (n + 3) (lowRow n) := by
  refine isRow_of_step (by norm_num [lowRow]) ?_ ?_
  · rintro (_ | _ | i) hi
    · norm_num [lowRow]
    · norm_num [lowRow]
    · rw [lowRow]
      split_ifs with h
      · linarith [(legPlace_mem h).2]
      · norm_num
  · rintro (_ | _ | i) hi
    · norm_num [lowRow]
    · simp only [lowRow]
      split_ifs with h
      · linarith [(legPlace_mem h).1]
      · norm_num
    · rw [lowRow, lowRow, if_pos (by omega)]
      split_ifs with h
      · linarith [legPlace_lt (n := n) (Nat.lt_succ_self i) (by omega)]
      · linarith [(legPlace_mem (n := n) (i := i) (by omega)).2]

theorem isRow_highRow : IsRow 2 highRow := by
  refine isRow_of_step (by norm_num [highRow]) ?_ ?_
  · rintro (_ | i) hi <;> norm_num [highRow]
  · rintro (_ | i) hi
    · norm_num [highRow]
    · omega

/-! ### Its slabs -/

theorem isCut_down_low : IsCut 0 1 ⟨1 / 2, 5 / 8⟩ ⟨1 / 4, 1 / 4⟩ ⟨5 / 12, 1 / 2⟩ ⟨1 / 4, 1 / 4⟩
    (1 / 3) 1 := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_up_low : IsCut 0 1 ⟨1 / 2, 13 / 16⟩ ⟨1 / 4, 1 / 4⟩ ⟨13 / 36, 1 / 2⟩ ⟨1 / 4, 1 / 4⟩
    (5 / 9) 1 := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_out_low : IsCut 0 1 ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩ ⟨67 / 104, 1 / 2⟩ ⟨7 / 8, 0⟩
    (5 / 13) 1 := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_leg_low (x : ℝ) : IsCut 0 1 ⟨1 / 2, 5 / 8⟩ ⟨x, 0⟩ ⟨2 / 5 + x / 5, 1 / 2⟩ ⟨x, 0⟩
    (1 / 5) 1 := by
  constructor <;> norm_num [strip, Complex.ext_iff]
  ring

theorem isCut_down_mid : IsCut (1 / 2) (1 / 2) ⟨1 / 2, 5 / 8⟩ ⟨1 / 4, 1 / 4⟩ ⟨1 / 2, 1 / 4⟩
    ⟨5 / 12, 0⟩ 0 (1 / 3) := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_up_mid : IsCut (1 / 2) (1 / 2) ⟨1 / 2, 13 / 16⟩ ⟨1 / 4, 1 / 4⟩ ⟨17 / 36, 1 / 2⟩
    ⟨13 / 36, 0⟩ (1 / 9) (5 / 9) := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_out_mid : IsCut (1 / 2) (1 / 2) ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩ ⟨55 / 104, 1 / 2⟩
    ⟨67 / 104, 0⟩ (1 / 13) (5 / 13) := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_leg_mid (x : ℝ) : IsCut (1 / 2) (1 / 2) ⟨1 / 2, 5 / 8⟩ ⟨x, 0⟩ ⟨1 / 2, 1 / 4⟩
    ⟨2 / 5 + x / 5, 0⟩ 0 (1 / 5) := by
  constructor <;> norm_num [strip, Complex.ext_iff]
  ring

theorem isCut_up_high : IsCut (3 / 4) (1 / 4) ⟨1 / 2, 13 / 16⟩ ⟨1 / 4, 1 / 4⟩ ⟨1 / 2, 1 / 4⟩
    ⟨17 / 36, 0⟩ 0 (1 / 9) := by
  constructor <;> norm_num [strip, Complex.ext_iff]

theorem isCut_out_high : IsCut (3 / 4) (1 / 4) ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩ ⟨1 / 2, 1 / 4⟩
    ⟨55 / 104, 0⟩ 0 (1 / 13) := by
  constructor <;> norm_num [strip, Complex.ext_iff]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S]

/-- In the square `g` the graph is a vertex `v` whose legs `H` go down. One more leg `x` turns below
the vertex on the left, passes over it and leaves on the right. -/
structure IsTurnedStar (D : GraphData C S) (g : ℂ → S) (v : Fin D.numVertices)
    (x : Fin D.numEdges × Bool) (H : List (Fin D.numEdges × Bool)) : Prop where
  /-- The half-edges, in their order. -/
  halfEdges_eq : D.halfEdges v = x :: H
  /-- The place of the vertex. -/
  vertex_eq : D.vertex v = g ⟨1 / 2, 5 / 8⟩
  /-- There is no other vertex. -/
  eq_of_mem : ∀ w, D.vertex w ∈ g '' unitSquare → w = v
  /-- The first leg goes down. -/
  down : ∃ ψ, IsStrand (topData D) g x ⟨1 / 2, 5 / 8⟩ ⟨1 / 4, 1 / 4⟩ ψ ∧ ψ 0 = 0
  /-- Then it goes up. -/
  up : ∃ ψ, IsStrand (topData D) g (TangleEnd.flip x) ⟨1 / 2, 13 / 16⟩ ⟨1 / 4, 1 / 4⟩ ψ
  /-- Then it leaves. -/
  out : ∃ ψ, IsStrand (topData D) g x ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩ ψ
  /-- The other legs go straight. -/
  leg : ∀ (i : ℕ) y, H[i]? = some y → ∃ ψ,
    IsStrand (topData D) g y ⟨1 / 2, 5 / 8⟩ ⟨legPlace H.length i, 0⟩ ψ ∧ ψ 0 = 0
  /-- There are no other points of edges. -/
  edge_mem : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ g '' unitSquare →
    D.edge e t ∈ g '' turnedStar H.length

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem segment_endSegment (p q : ℂ) (a : C × Bool) :
    segment ℝ (endSegment p q a).start (endSegment p q a).finish = segment ℝ p q := by
  obtain ⟨X, _ | _⟩ := a
  · exact segment_symm ℝ q p
  · rfl

theorem turnedStar_subset (n : ℕ) : turnedStar n ⊆ unitSquare := by
  have h : Convex ℝ unitSquare := BordismPresentation.StringNets.isPiece_unitSquare.convex
  have h1 : (⟨1 / 2, 5 / 8⟩ : ℂ) ∈ unitSquare := ⟨by norm_num, by norm_num⟩
  have h2 : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ unitSquare := ⟨by norm_num, by norm_num⟩
  have h3 : (⟨1 / 2, 13 / 16⟩ : ℂ) ∈ unitSquare := ⟨by norm_num, by norm_num⟩
  refine union_subset (union_subset (union_subset (h.segment_subset h1 h2) (h.segment_subset h3 h2))
    (h.segment_subset h3 ⟨by norm_num, by norm_num⟩)) (iUnion₂_subset fun i hi =>
      h.segment_subset h1 ⟨?_, by norm_num⟩)
  have := legPlace_mem hi
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

namespace IsTurnedStar

variable {D : GraphData C S} {g : ℂ → S} {v : Fin D.numVertices} {x : Fin D.numEdges × Bool}
  {H : List (Fin D.numEdges × Bool)}

/-- The place of a vertex in the square. -/
theorem eq_of_vertex_eq (h : IsTurnedStar D g v x H) (hg : InjOn g unitSquare)
    {w : Fin D.numVertices} {z : ℂ} (hz : z ∈ unitSquare) (hw : D.vertex w = g z) :
    w = v ∧ z = ⟨1 / 2, 5 / 8⟩ := by
  obtain rfl := h.eq_of_mem w ⟨z, hz, hw.symm⟩
  exact ⟨rfl, hg hz ⟨by norm_num, by norm_num⟩ (hw.symm.trans h.vertex_eq)⟩

/-- The lowest slab has the lower turn. -/
theorem isSlab_low (h : IsTurnedStar D g v x H) (hg : InjOn g unitSquare) :
    IsSlab (topData D) g (besides [] (H.map (fun y => (D.colour y.1, y.2)) ++ [(D.colour x.1, x.2)])
      2 0 (lowRow H.length) (legPlace H.length) ++ List.ofFn (entering 0 (1 / 4) (lowRow H.length)
        [(D.colour x.1, !x.2), TangleEnd.flip (D.colour x.1, !x.2)])) [] := by
  have hx : TangleEnd.flip (D.colour x.1, !x.2) = (D.colour x.1, x.2) := by simp [TangleEnd.flip]
  have e : g ∘ strip 0 1 = g := by rw [strip_zero_one, Function.comp_id]
  refine e ▸ isSlab_of_strands hg (turnedStar_subset H.length) h.edge_mem le_rfl zero_le_one
    (by norm_num) (fun s hs => ?_) (fun w h0 h1 hw => ?_) (by simp) fun v' w h0 h1 hw hv => ?_
  · simp only [besides, List.mapIdx_nil, List.nil_append, List.mem_append, List.mem_mapIdx,
      List.mem_ofFn'] at hs
    obtain ⟨i, hi, rfl⟩ | ⟨i, rfl⟩ := hs
    · by_cases hi' : i < H.length
      · obtain ⟨ψ, hψ, -⟩ := h.leg i H[i] (List.getElem?_eq_getElem hi')
        obtain ⟨φ, hφ, -⟩ := (hψ.cut (isCut_leg_low _)).exists_runsAlong
        refine ⟨H[i].1, φ, ?_⟩
        rw [List.getElem_append_left (by simpa using hi'), List.getElem_map]
        simp only [List.length_nil, zero_add, add_comm 2 i, lowRow, if_pos hi']
        exact hφ
      · obtain ⟨ψ, hψ⟩ := h.out
        obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_out_low).exists_runsAlong
        refine ⟨x.1, φ, ?_⟩
        rw [List.getElem_append_right (by simpa using hi'), List.getElem_singleton]
        simp only [List.length_nil, zero_add, add_comm 2 i, lowRow, legPlace, if_neg hi']
        exact hφ
    · rw [entering]
      fin_cases i
      · obtain ⟨ψ, hψ⟩ := h.up
        obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_up_low).exists_runsAlong
        exact ⟨x.1, φ, hφ⟩
      · obtain ⟨ψ, hψ, -⟩ := h.down
        obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_down_low).exists_runsAlong
        refine ⟨x.1, φ, ?_⟩
        rw [hx]
        exact hφ
  · rcases hw with ((hw | hw) | hw) | hw
    · refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨1, rfl⟩), ?_⟩
      rw [entering, segment_endSegment]
      exact isCut_down_low.mem_segment hw h0 h1
    · refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨0, rfl⟩), ?_⟩
      rw [entering, segment_endSegment]
      exact isCut_up_low.mem_segment hw h0 h1
    · refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_mapIdx.2
        ⟨H.length, by simp, rfl⟩)), ?_⟩
      rw [segment_endSegment]
      simpa [lowRow, legPlace, add_comm] using isCut_out_low.mem_segment hw h0 h1
    · obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 hw
      refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_mapIdx.2
        ⟨i, by simp; omega, rfl⟩)), ?_⟩
      rw [segment_endSegment]
      simpa [lowRow, hi, add_comm] using (isCut_leg_low _).mem_segment hw h0 h1
  · have := congrArg Complex.im (h.eq_of_vertex_eq hg hw hv).2
    norm_num [strip] at this
    linarith

/-- The middle slab has the vertex. -/
theorem isSlab_mid (h : IsTurnedStar D g v x H) (hg : InjOn g unitSquare) :
    IsSlab (topData D) (g ∘ squeeze) (besides [(D.colour x.1, !x.2)] [(D.colour x.1, x.2)] 0
      (D.ends v).length highRow (lowRow H.length) ++
        List.ofFn (leaving 1 (1 / 2) (lowRow H.length) (D.ends v)))
      [⟨⟨1 / 2, 1 / 4⟩, D.ends v, D.vertexColour v ≫ toEnds _,
        leaving 1 (1 / 2) (lowRow H.length) (D.ends v)⟩] := by
  have hl : (D.ends v).length = H.length + 1 := by simp [GraphData.ends, h.halfEdges_eq]
  have hlegs : ∀ i : Fin (D.ends v).length, ∃ a φ, (D.halfEdges v)[i.1]? = some a ∧
      (topData D).RunsAlong (g ∘ strip (1 / 2) (1 / 2)) (leaving 1 (1 / 2) (lowRow H.length)
        (D.ends v) i) a.1 φ ∧ cond a.2 (φ 0 = 0) (φ 1 = 1) := by
    rintro ⟨i, hi⟩
    have hget : ∀ a, (D.halfEdges v)[i]? = some a →
        (D.ends v).get ⟨i, hi⟩ = (D.colour a.1, a.2) := fun a ha =>
      (List.getElem?_eq_some_iff.1 (by simp [GraphData.ends, ha])).2
    rcases i with _ | i
    · have h0 : (D.halfEdges v)[0]? = some x := by simp [h.halfEdges_eq]
      obtain ⟨ψ, hψ, hψ0⟩ := h.down
      obtain ⟨φ, hφ, hφ0⟩ := (hψ.cut isCut_down_mid).exists_runsAlong
      refine ⟨x, φ, h0, ?_, hφ0 (by simpa using hψ0)⟩
      rw [leaving, hget x h0]
      exact hφ
    · have hi' : i < H.length := by omega
      have h0 : (D.halfEdges v)[i + 1]? = some H[i] := by simp [h.halfEdges_eq, hi']
      obtain ⟨ψ, hψ, hψ0⟩ := h.leg i H[i] (List.getElem?_eq_getElem hi')
      obtain ⟨φ, hφ, hφ0⟩ := (hψ.cut (isCut_leg_mid _)).exists_runsAlong
      refine ⟨H[i], φ, h0, ?_, hφ0 (by simpa using hψ0)⟩
      rw [leaving, hget _ h0]
      simp only [add_comm 1 (i + 1), lowRow, if_pos hi']
      exact hφ
  refine strip_half ▸ isSlab_of_strands hg (turnedStar_subset H.length) h.edge_mem (by norm_num)
    (by norm_num) (by norm_num) (fun s hs => ?_) (fun w h0 h1 hw => ?_) (fun w hw => ?_)
    fun v' w h0 h1 hw hv => ?_
  · simp only [besides, List.mapIdx_cons, List.mapIdx_nil, List.mem_append, List.mem_ofFn',
      List.mem_singleton] at hs
    obtain (rfl | rfl) | ⟨i, rfl⟩ := hs
    · obtain ⟨ψ, hψ⟩ := h.up
      obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_up_mid).exists_runsAlong
      exact ⟨x.1, φ, hφ⟩
    · obtain ⟨ψ, hψ⟩ := h.out
      obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_out_mid).exists_runsAlong
      refine ⟨x.1, φ, ?_⟩
      simp only [List.length_singleton, hl, show 1 + (H.length + 1) + 0 = H.length + 2 by omega,
        lowRow, if_neg (lt_irrefl _)]
      exact hφ
    · obtain ⟨a, φ, -, h1, -⟩ := hlegs i
      exact ⟨a.1, φ, h1⟩
  · rcases hw with ((hw | hw) | hw) | hw
    · refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨⟨0, by omega⟩, rfl⟩), ?_⟩
      rw [leaving, segment_endSegment]
      exact isCut_down_mid.mem_segment hw h0 h1
    · refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_mapIdx.2
        ⟨0, zero_lt_one, rfl⟩)), ?_⟩
      rw [segment_endSegment]
      exact isCut_up_mid.mem_segment hw h0 h1
    · refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_mapIdx.2
        ⟨0, zero_lt_one, rfl⟩)), ?_⟩
      rw [segment_endSegment]
      simp only [List.length_singleton, hl, show 1 + (H.length + 1) + 0 = H.length + 2 by omega,
        lowRow, if_neg (lt_irrefl _)]
      exact isCut_out_mid.mem_segment hw h0 h1
    · obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 hw
      refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨⟨i + 1, by omega⟩, rfl⟩), ?_⟩
      rw [leaving, segment_endSegment]
      simp only [add_comm 1 (i + 1), lowRow, if_pos hi]
      exact (isCut_leg_mid _).mem_segment hw h0 h1
  · obtain rfl := List.mem_singleton.1 hw
    refine ⟨v, h.vertex_eq.trans (congrArg g ?_), rfl, Category.comp_id _, hlegs⟩
    apply Complex.ext <;> norm_num [strip]
  · refine ⟨_, List.mem_singleton_self _, strip_injective (α := 1 / 2) (β := 1 / 2) (by norm_num)
      ((h.eq_of_vertex_eq hg hw hv).2.trans ?_)⟩
    apply Complex.ext <;> norm_num [strip]

/-- The next slab has the upper turn. -/
theorem isSlab_high (h : IsTurnedStar D g v x H) (hg : InjOn g unitSquare) (b : ℕ → ℝ) :
    IsSlab (topData D) ((g ∘ squeeze) ∘ squeeze) (besides [] [] 0 2 b highRow ++
      List.ofFn (leaving 0 (1 / 2) highRow
        [(D.colour x.1, !x.2), TangleEnd.flip (D.colour x.1, !x.2)])) [] := by
  have hx : TangleEnd.flip (D.colour x.1, !x.2) = (D.colour x.1, x.2) := by simp [TangleEnd.flip]
  have himm : ∀ {p q w : ℂ}, w ∈ segment ℝ p q → p.im ≤ 5 / 8 → q.im ≤ 5 / 8 → w.im ≤ 5 / 8 :=
    fun hw hp hq => (convex_halfSpace_im_le (5 / 8)).segment_subset hp hq hw
  rw [Function.comp_assoc, ← strip_quarter]
  refine isSlab_of_strands hg (turnedStar_subset H.length) h.edge_mem (by norm_num)
    (by norm_num) (by norm_num) (fun s hs => ?_) (fun w h0 h1 hw => ?_) (by simp)
    fun v' w h0 h1 hw hv => ?_
  · simp only [besides, List.mapIdx_nil, List.nil_append, List.mem_ofFn'] at hs
    obtain ⟨i, rfl⟩ := hs
    rw [leaving]
    fin_cases i
    · obtain ⟨ψ, hψ⟩ := h.up
      obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_up_high).exists_runsAlong
      exact ⟨x.1, φ, hφ⟩
    · obtain ⟨ψ, hψ⟩ := h.out
      obtain ⟨φ, hφ, -⟩ := (hψ.cut isCut_out_high).exists_runsAlong
      refine ⟨x.1, φ, ?_⟩
      rw [hx]
      exact hφ
  · rcases hw with ((hw | hw) | hw) | hw
    · have := himm hw (by norm_num) (by norm_num)
      norm_num [strip] at this
      linarith
    · refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨0, rfl⟩), ?_⟩
      rw [leaving, segment_endSegment]
      exact isCut_up_high.mem_segment hw h0 h1
    · refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨1, rfl⟩), ?_⟩
      rw [leaving, segment_endSegment]
      exact isCut_out_high.mem_segment hw h0 h1
    · obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 hw
      have := himm hw (by norm_num) (by norm_num)
      norm_num [strip] at this
      linarith
  · have := congrArg Complex.im (h.eq_of_vertex_eq hg hw hv).2
    norm_num [strip] at this
    linarith

/-- Above it there is nothing. -/
theorem isDrawn_top (h : IsTurnedStar D g v x H) (hg : InjOn g unitSquare) (b : ℕ → ℝ) :
    IsDrawn (topData D) (((g ∘ squeeze) ∘ squeeze) ∘ squeeze) (.empty : SlicedNet C []) b := by
  have hm : ∀ w ∈ unitSquare, squeeze (squeeze (squeeze w)) ∈ unitSquare ∧
      7 / 8 ≤ (squeeze (squeeze (squeeze w))).im := fun w hw => by
    have h0 := hw.2.1
    have h1 := hw.2.2
    refine ⟨⟨hw.1, ?_, ?_⟩, ?_⟩ <;> simp only [squeeze] <;> linarith
  have himm : ∀ {p q w : ℂ}, w ∈ segment ℝ p q → p.im ≤ 13 / 16 → q.im ≤ 13 / 16 →
      w.im ≤ 13 / 16 :=
    fun hw hp hq => (convex_halfSpace_im_le (13 / 16)).segment_subset hp hq hw
  refine isDrawn_empty ?_ ?_ b
  · rintro e t ht ⟨w, hw, hwe⟩
    obtain ⟨y, hy, hye⟩ := h.edge_mem e t ht ⟨_, (hm w hw).1, hwe⟩
    have hyw := hg (turnedStar_subset _ hy) (hm w hw).1 (hye.trans hwe.symm)
    have h1 := hyw ▸ (hm w hw).2
    rcases hy with ((hy | hy) | hy) | hy
    · linarith [himm hy (by norm_num) (by norm_num)]
    · linarith [himm hy (by norm_num) (by norm_num)]
    · linarith [himm hy (by norm_num) (by norm_num)]
    · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
      linarith [himm hy (by norm_num) (by norm_num)]
  · rintro w ⟨z, hz, hzw⟩
    have h1 := (h.eq_of_vertex_eq hg (hm z hz).1 hzw.symm).2 ▸ (hm z hz).2
    norm_num at h1

end IsTurnedStar

/-! ### Its picture -/

section Value

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

variable {D : GraphData C S} {g : ℂ → S} {v : Fin D.numVertices} {x : Fin D.numEdges × Bool}
  {H : List (Fin D.numEdges × Bool)}

/-- **The picture of a rotation.** -/
theorem IsTurnedStar.exists_isDrawn (h : IsTurnedStar D g v x H) (hg : InjOn g unitSquare)
    {a : C × Bool} {L : List (C × Bool)} (e : D.ends v = a :: L) :
    ∃ N : SlicedNet C (L ++ [a]), IsDrawn (topData D) g N (legPlace L.length) ∧
      N.value = rotateLine a L (D.vertexColour v ≫ castLine e) ≫ toEnds _ := by
  have hl : (D.ends v).length = H.length + 1 := by simp [GraphData.ends, h.halfEdges_eq]
  obtain ⟨rfl, rfl⟩ : a = (D.colour x.1, x.2) ∧ L = H.map fun y => (D.colour y.1, y.2) := by
    simpa [GraphData.ends, h.halfEdges_eq, eq_comm] using e
  rw [List.length_map]
  -- the upper turn
  obtain ⟨N₁, hN₁, hv₁⟩ := exists_isDrawn_cast
    (L := [] ++ ([(D.colour x.1, !x.2), opposite (D.colour x.1, !x.2)] ++ []))
    (L' := [(D.colour x.1, !x.2)] ++ [(D.colour x.1, x.2)]) (by simp)
    (IsDrawn.birth (l := []) (r := []) (a := (D.colour x.1, !x.2)) (x := 1 / 2)
      (h.isDrawn_top hg fun _ => 0) ⟨by simp, by simp⟩ isRow_highRow
      ⟨by norm_num, by simp, by simp⟩ (h.isSlab_high hg fun _ => 0))
    (value_birth [] [] .empty _ (f := 𝟙 _) (Category.comp_id _).symm)
  -- the vertex
  obtain ⟨N₂, hN₂, hv₂⟩ := exists_isDrawn_cast (L' := [] ++ ([(D.colour x.1, !x.2),
      opposite (D.colour x.1, !x.2)] ++ ((H.map fun y => (D.colour y.1, y.2)) ++
        [(D.colour x.1, x.2)]))) (by simp [e])
    (IsDrawn.vertex (x := 1 / 2) hN₁ isRow_highRow
      (by simpa [hl, add_comm, add_left_comm] using isRow_lowRow H.length)
      ⟨by norm_num, by norm_num [highRow, lowRow], fun i hi => by
        obtain rfl : i = 0 := by simpa using hi
        simp only [List.length_singleton, hl, highRow, lowRow, if_neg (lt_irrefl _),
          show 1 + (H.length + 1) + 0 = H.length + 2 by omega]
        norm_num⟩
      (h.isSlab_mid hg)) (value_vertex _ _ N₁ _ hv₁ (D.vertexColour v))
  -- the lower turn
  refine ⟨_, IsDrawn.death (l := []) (x := 1 / 4) hN₂
    (by simpa [add_comm] using isRow_lowRow H.length) (by simpa using isRow_legPlace H.length)
    ⟨by norm_num, by simp, fun i hi => ?_⟩ (h.isSlab_low hg),
    (value_death [] _ _ N₂ hv₂).trans (congrArg (· ≫ toEnds _) ?_)⟩
  · simp only [List.length_nil, zero_add, add_comm 2 i, lowRow]
    split_ifs with h'
    · linarith [(legPlace_mem h').1]
    · rw [legPlace, if_neg h']
      norm_num
  · have h' := (Category.id_comp _).symm.trans (castLine_insertLine (l := [(D.colour x.1, !x.2)])
      (r := [(D.colour x.1, x.2)]) rfl e (D.vertexColour v))
    rw [rotateLine, h', insertLine_nil]
    simp

end Value

end Links5.StringNet

end
