/-
Two stars with common legs as a picture.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Drawn
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceValue
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.StarLegs

/-!
# Two stars with common legs are pictured

The halves of a square contain one vertex each, with straight legs to the bottom side and to common
points of the wall between the halves. When the vertices are high enough, this is a sliced picture:
two vertices, the left one first, and below them a death for each of the common legs. Its value is
the composition of the colours of the vertices along the common legs.

## Main results

* `Links5.StringNet.exists_isDrawn_doubleStar`: the picture of two stars with common legs.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (lineObj castLine opposite oppositeLine contractLines glueLines
  turnOff insertLine removeLine GraphData)
open BordismPresentation.StringNets (insertLine_eq inWord_whole)
open Canon.StringNet (SlicedNet unitSquare)
open Canon.StringNet.SlicedNet (squeeze)

universe s v u

/-! ### Heights and positions -/

/-- The height of the event number `j` of a picture, from below. -/
def level (j : ℕ) : ℝ :=
  1 - 3 / 4 / 2 ^ j

theorem level_zero : level 0 = 1 / 4 := by
  norm_num [level]

theorem level_succ (j : ℕ) : level (j + 1) = (1 + level j) / 2 := by
  simp only [level, pow_succ]
  field_simp
  ring

theorem level_lt_one (j : ℕ) : level j < 1 := by
  have : (0 : ℝ) < 3 / 4 / 2 ^ j := by positivity
  linarith [show level j = 1 - 3 / 4 / 2 ^ j from rfl]

theorem level_pos : ∀ j, 0 < level j
  | 0 => by norm_num [level_zero]
  | j + 1 => by linarith [level_succ j, level_pos j]

theorem level_strictMono : StrictMono level :=
  strictMono_nat_of_lt_succ fun j => by linarith [level_succ j, level_lt_one j]

/-- Squeezing raises an event to the next height. -/
theorem squeeze_level (x : ℝ) (j : ℕ) : squeeze ⟨x, level j⟩ = ⟨x, level (j + 1)⟩ := by
  rw [level_succ]
  rfl

/-- A segment between points on the left of `c` passes the middle line there. -/
theorem crossing_lt {a z : ℂ} {c : ℝ} (ha : 1 / 2 < a.im) (hz : z.im < 1 / 2) (h : a.re < c)
    (h' : z.re ≤ c) : crossing a z < c := by
  have h0 : 0 < a.im - z.im := by linarith
  have h1 : (a.im - 1 / 2) / (a.im - z.im) < 1 := (div_lt_one h0).2 (by linarith)
  have h2 : 0 < (a.im - 1 / 2) / (a.im - z.im) := div_pos (sub_pos.2 ha) h0
  rw [crossing]
  nlinarith

/-- A segment between points on the right of `c` passes the middle line there. -/
theorem lt_crossing {a z : ℂ} {c : ℝ} (ha : 1 / 2 < a.im) (hz : z.im < 1 / 2) (h : c < a.re)
    (h' : c ≤ z.re) : c < crossing a z := by
  have h0 : 0 < a.im - z.im := by linarith
  have h1 : (a.im - 1 / 2) / (a.im - z.im) < 1 := (div_lt_one h0).2 (by linarith)
  have h2 : 0 < (a.im - 1 / 2) / (a.im - z.im) := div_pos (sub_pos.2 ha) h0
  rw [crossing]
  nlinarith

/-- Legs to the bottom side keep their order on the middle line. -/
theorem crossing_lt_crossing {a : ℂ} {x y : ℝ} (ha : 1 / 2 < a.im) (h : x < y) :
    crossing a ⟨x, 0⟩ < crossing a ⟨y, 0⟩ := by
  have h2 : 0 < (a.im - 1 / 2) / (a.im - 0) := div_pos (sub_pos.2 ha) (by linarith)
  simp only [crossing]
  nlinarith

theorem div_lt_div_quarter {y : ℝ} (h : 1 / 2 < y) :
    (y - 1 / 2) / (y - 0) < (y - 1 / 2) / (y - 1 / 4) :=
  div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

/-- A leg to the wall is on the right of the legs to the bottom side on the left of it. -/
theorem crossing_lt_quarter {a : ℂ} {x c : ℝ} (ha : 1 / 2 < a.im) (h : a.re < c) (h' : x < c) :
    crossing a ⟨x, 0⟩ < crossing a ⟨c, 1 / 4⟩ := by
  refine (crossing_lt_crossing ha h').trans ?_
  have h2 := div_lt_div_quarter ha
  simp only [crossing]
  nlinarith

/-- A leg to the wall is on the left of the legs to the bottom side on the right of it. -/
theorem quarter_lt_crossing {a : ℂ} {x c : ℝ} (ha : 1 / 2 < a.im) (h : c < a.re) (h' : c < x) :
    crossing a ⟨c, 1 / 4⟩ < crossing a ⟨x, 0⟩ := by
  refine LT.lt.trans ?_ (crossing_lt_crossing ha h')
  have h2 := div_lt_div_quarter ha
  simp only [crossing]
  nlinarith

/-- Two rows beside one another are a row. -/
theorem IsRow.append {n m : ℕ} {b : ℕ → ℝ} {c : ℝ} (h : IsRow n b)
    (h' : IsRow m fun i => b (n + i)) (hc : ∀ i < n, b i < c) (hc' : ∀ i < m, c < b (n + i)) :
    IsRow (n + m) b := by
  have hk : ∀ i, n ≤ i → i < n + m → ∃ j < m, i = n + j := fun i h1 h2 =>
    ⟨i - n, by omega, by omega⟩
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · rcases lt_or_ge i n with hn | hn
    · exact h.1 i hn
    · obtain ⟨j, hj, rfl⟩ := hk i hn hi
      exact h'.1 j hj
  · rcases lt_or_ge j n with hn | hn
    · exact h.2 i j hij hn
    · obtain ⟨j, hj', rfl⟩ := hk j hn hj
      rcases lt_or_ge i n with hi | hi
      · exact (hc i hi).trans (hc' j hj')
      · obtain ⟨i, -, rfl⟩ := hk i hi (by omega)
        exact h'.2 i j (by omega) hj'

/-- The ends of the legs of the left star: `n` points `b` of the bottom side and `k` points of the
wall. -/
def leftPoints (n k : ℕ) (c : ℝ) (b : ℕ → ℝ) : List ℂ :=
  (List.range n).map (fun i : ℕ => (⟨b i, 0⟩ : ℂ)) ++
    (List.range k).map fun i : ℕ => (⟨c, level i⟩ : ℂ)

/-- The ends of the legs of the right star: `k` points of the wall and `m` points `b` of the bottom
side. -/
def rightPoints (k m : ℕ) (c : ℝ) (b : ℕ → ℝ) : List ℂ :=
  ((List.range k).map fun i : ℕ => (⟨c, level i⟩ : ℂ)).reverse ++
    (List.range m).map fun i : ℕ => (⟨b i, 0⟩ : ℂ)

theorem leftPoints_getElem? {n k i : ℕ} {c : ℝ} {b : ℕ → ℝ} (hi : i < n) :
    (leftPoints n k c b)[i]? = some ⟨b i, 0⟩ := by
  simp [leftPoints, List.getElem?_append_left, hi]

theorem leftPoints_getElem?_add {n k j : ℕ} {c : ℝ} {b : ℕ → ℝ} (hj : j < k) :
    (leftPoints n k c b)[n + j]? = some ⟨c, level j⟩ := by
  simp [leftPoints, hj]

theorem mem_leftPoints {n k : ℕ} {c : ℝ} {b : ℕ → ℝ} {z : ℂ} :
    z ∈ leftPoints n k c b ↔ (∃ i < n, z = ⟨b i, 0⟩) ∨ ∃ j < k, z = ⟨c, level j⟩ := by
  simp [leftPoints, eq_comm]

theorem rightPoints_getElem? {m k j : ℕ} {c : ℝ} {b : ℕ → ℝ} (hj : j < k) :
    (rightPoints k m c b)[k - 1 - j]? = some ⟨c, level j⟩ := by
  rw [rightPoints, List.getElem?_append_left (by simp; omega),
    List.getElem?_reverse (by simp; omega)]
  simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range,
    show k - 1 - (k - 1 - j) = j by omega, hj, Option.map_some]

theorem rightPoints_getElem?_add {m k i : ℕ} {c : ℝ} {b : ℕ → ℝ} (hi : i < m) :
    (rightPoints k m c b)[k + i]? = some ⟨b i, 0⟩ := by
  simp [rightPoints, hi]

theorem mem_rightPoints {m k : ℕ} {c : ℝ} {b : ℕ → ℝ} {z : ℂ} :
    z ∈ rightPoints k m c b ↔ (∃ j < k, z = ⟨c, level j⟩) ∨ ∃ i < m, z = ⟨b i, 0⟩ := by
  simp [rightPoints, eq_comm]

/-- The legs of the left star and their ends on the middle line. -/
theorem forall₂_leftPoints {P : ℂ → ℂ → Prop} {n k : ℕ} {c : ℝ} {b b' : ℕ → ℝ}
    (h : ∀ i < n, P ⟨b i, 0⟩ ⟨b' i, 0⟩) (h0 : P ⟨c, level 0⟩ ⟨b' n, 0⟩)
    (hk : ∀ j < k, P ⟨c, level (j + 1)⟩ ⟨c, level j⟩) :
    List.Forall₂ P (leftPoints n (k + 1) c b) (leftPoints (n + 1) k c b') := by
  rw [leftPoints, leftPoints, List.range_succ_eq_map, List.range_succ, List.map_append,
    List.append_assoc]
  refine List.rel_append ?_ (List.Forall₂.cons h0 ?_)
  · simpa [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using h
  · simpa [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using hk

/-- The legs of the right star and their ends on the middle line. -/
theorem forall₂_rightPoints {P : ℂ → ℂ → Prop} {m k : ℕ} {c : ℝ} {b b' : ℕ → ℝ}
    (h : ∀ i < m, P ⟨b i, 0⟩ ⟨b' (i + 1), 0⟩) (h0 : P ⟨c, level 0⟩ ⟨b' 0, 0⟩)
    (hk : ∀ j < k, P ⟨c, level (j + 1)⟩ ⟨c, level j⟩) :
    List.Forall₂ P (rightPoints (k + 1) m c b) (rightPoints k (m + 1) c b') := by
  rw [rightPoints, rightPoints, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons,
    List.reverse_cons, List.append_assoc]
  refine List.rel_append ?_ (List.Forall₂.cons h0 ?_)
  · rw [List.forall₂_reverse_iff]
    simpa [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using hk
  · simpa [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using h

/-- The points where the legs of two stars with a common strand pass the middle line. -/
theorem exists_crossings {a₁ a₂ : ℂ} {c : ℝ} {n m : ℕ} {b : ℕ → ℝ} (ha₁ : 1 / 2 < a₁.im)
    (ha₂ : 1 / 2 < a₂.im) (hx₁ : a₁.re ∈ Ioo 0 c) (hx₂ : a₂.re ∈ Ioo c 1) (hb : IsRow (n + m) b)
    (hbV : ∀ i < n, b i < c) (hbW : ∀ i < m, c < b (n + i)) :
    ∃ b₀ : ℕ → ℝ, (∀ i < n, b₀ i = crossing a₁ ⟨b i, 0⟩) ∧ b₀ n = crossing a₁ ⟨c, 1 / 4⟩ ∧
      b₀ (n + 1) = crossing a₂ ⟨c, 1 / 4⟩ ∧ (∀ i, b₀ (n + 2 + i) = crossing a₂ ⟨b (n + i), 0⟩) ∧
      (∀ i < n + 1, b₀ i ∈ Ioo 0 c) ∧ (∀ i < m + 1, b₀ (n + 1 + i) ∈ Ioo c 1) ∧
      IsRow (n + 1 + (m + 1)) b₀ := by
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨hx₁.1.trans hx₁.2, hx₂.1.trans hx₂.2⟩
  obtain ⟨b₀, h₁, h₂, h₃, h₄⟩ : ∃ b₀ : ℕ → ℝ, (∀ i < n, b₀ i = crossing a₁ ⟨b i, 0⟩) ∧
      b₀ n = crossing a₁ ⟨c, 1 / 4⟩ ∧ b₀ (n + 1) = crossing a₂ ⟨c, 1 / 4⟩ ∧
      ∀ i, b₀ (n + 2 + i) = crossing a₂ ⟨b (n + i), 0⟩ :=
    ⟨fun i => if i < n then crossing a₁ ⟨b i, 0⟩ else if i = n then crossing a₁ ⟨c, 1 / 4⟩ else
      if i = n + 1 then crossing a₂ ⟨c, 1 / 4⟩ else crossing a₂ ⟨b (i - 2), 0⟩,
      fun i hi => if_pos hi, by simp, by simp, fun i => by
        beta_reduce
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show n + 2 + i - 2 = n + i by omega]⟩
  have hL : ∀ i < n + 1, b₀ i ∈ Ioo 0 c := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [h₁ i hi]
      exact ⟨lt_crossing ha₁ (by norm_num) hx₁.1 (hb.1 i (by omega)).1.le,
        crossing_lt ha₁ (by norm_num) hx₁.2 (hbV i hi).le⟩
    · rw [h₂]
      exact ⟨lt_crossing ha₁ (by norm_num) hx₁.1 hc.1.le,
        crossing_lt ha₁ (by norm_num) hx₁.2 le_rfl⟩
  have hR : ∀ i < m + 1, b₀ (n + 1 + i) ∈ Ioo c 1 := fun i hi => by
    rcases i with _ | i
    · rw [Nat.add_zero, h₃]
      exact ⟨lt_crossing ha₂ (by norm_num) hx₂.1 le_rfl,
        crossing_lt ha₂ (by norm_num) hx₂.2 hc.2.le⟩
    · rw [show n + 1 + (i + 1) = n + 2 + i by omega, h₄]
      exact ⟨lt_crossing ha₂ (by norm_num) hx₂.1 (hbW i (by omega)).le,
        crossing_lt ha₂ (by norm_num) hx₂.2 (hb.1 (n + i) (by omega)).2.le⟩
  refine ⟨b₀, h₁, h₂, h₃, h₄, hL, hR, IsRow.append
    ⟨fun i hi => ⟨(hL i hi).1, (hL i hi).2.trans hc.2⟩, fun i j hij hj => ?_⟩
    ⟨fun i hi => ⟨hc.1.trans (hR i hi).1, (hR i hi).2⟩, fun i j hij hj => ?_⟩
    (fun i hi => (hL i hi).2) fun i hi => (hR i hi).1⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [h₁ i (by omega), h₁ j hj]
      exact crossing_lt_crossing ha₁ (hb.2 i j hij (by omega))
    · rw [h₁ i hij, h₂]
      exact crossing_lt_quarter ha₁ hx₁.2 (hbV i hij)
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    beta_reduce
    rw [show n + 1 + (j + 1) = n + 2 + j by omega, h₄]
    rcases i with _ | i
    · rw [Nat.add_zero, h₃]
      exact quarter_lt_crossing ha₂ hx₂.1 (hbW j (by omega))
    · rw [show n + 1 + (i + 1) = n + 2 + i by omega, h₄]
      exact crossing_lt_crossing ha₂ (hb.2 _ _ (by omega) (by omega))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] {D : GraphData C S} {g : ℂ → S}

/-! ### Slices -/

variable {c x₁ x₂ : ℝ} {v₁ v₂ : Fin D.numVertices} {V X W : List (C × Bool)} {b b₀ : ℕ → ℝ}

/-- Below the middle line two stars with a common leg `a` at the height `1/4` are strands and a
death. -/
theorem isSlab_death {a : C × Bool} {a₁ a₂ : ℂ} (hc : c ∈ Ioo (0 : ℝ) 1) (ha₁ : 1 / 2 < a₁.im)
    (ha₂ : 1 / 2 < a₂.im) (e₁ : D.ends v₁ = V ++ a :: X)
    (e₂ : D.ends v₂ = oppositeLine (a :: X) ++ W)
    (hg : InjOn g unitSquare) (hs₁ : D.IsStar g (Icc 0 c ×ℂ Icc 0 1) v₁ a₁
      (leftPoints V.length (X.length + 1) c b))
    (hs₂ : D.IsStar g (Icc c 1 ×ℂ Icc 0 1) v₂ a₂
      (rightPoints (X.length + 1) W.length c fun i => b (V.length + i)))
    (h₁ : ∀ i < V.length, b₀ i = crossing a₁ ⟨b i, 0⟩)
    (h₂ : b₀ V.length = crossing a₁ ⟨c, 1 / 4⟩) (h₃ : b₀ (V.length + 1) = crossing a₂ ⟨c, 1 / 4⟩)
    (h₄ : ∀ i, b₀ (V.length + 2 + i) = crossing a₂ ⟨b (V.length + i), 0⟩) :
    IsSlab (topData D) g (besides V W 2 0 b₀ b ++
      List.ofFn (entering V.length c b₀ [a, Canon.TangleEnd.flip a])) [] := by
  have hv₁ : ∀ i (hi : i < V.length), (D.ends v₁)[i]? = some V[i] := fun i hi => by
    rw [e₁, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hv₁' : (D.ends v₁)[V.length]? = some a := by simp [e₁]
  have hv₂ : ∀ i (hi : i < W.length), (D.ends v₂)[X.length + 1 + i]? = some W[i] := fun i hi => by
    rw [e₂, List.getElem?_append_right (by simp), ← List.getElem?_eq_getElem hi]
    congr 1
    simp
  have hv₂' : (D.ends v₂)[X.length]? = some (opposite a) := by simp [e₂, oppositeLine]
  have hQ₁ := isPiece_column le_rfl hc.2.le le_rfl
  have hQ₂ := isPiece_column hc.1.le le_rfl le_rfl
  refine ⟨fun s hs => ?_, fun e t ht he => ?_, by simp, fun v hv => ?_⟩
  · simp only [besides, List.mem_append, List.mem_mapIdx, List.mem_ofFn'] at hs
    rcases hs with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, rfl⟩
    · rw [h₁ i hi]
      exact exists_runsAlong_low hs₁ (hv₁ i hi) (leftPoints_getElem? hi) ha₁ (by norm_num)
    · rw [h₄ i]
      exact exists_runsAlong_low hs₂ (hv₂ i hi) (rightPoints_getElem?_add hi) ha₂ (by norm_num)
    · fin_cases i
      · have h := exists_runsAlong_low hs₁ hv₁' (leftPoints_getElem?_add (Nat.succ_pos X.length))
          ha₁ (by norm_num [level_zero])
        rw [level_zero, ← h₂] at h
        exact h
      · have h := exists_runsAlong_low hs₂ hv₂' (rightPoints_getElem? (Nat.succ_pos X.length)) ha₂
          (by norm_num [level_zero])
        rw [level_zero, ← h₃] at h
        exact h
  · obtain ⟨x, hx, hxe⟩ := he
    have hx' : x ∈ unitSquare := ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    have hj0 : ∀ {a₀ : ℂ} {j : ℕ}, 1 / 2 < a₀.im → x ∈ segment ℝ a₀ ⟨c, level j⟩ → j = 0 := by
      rintro a₀ (_ | j) ha₀ hxj
      · rfl
      · exact absurd hx.2.2 (not_le.2 ((convex_halfSpace_im_gt (1 / 2)).segment_subset ha₀
          (by linarith [level_succ j, level_pos j] : 1 / 2 < level (j + 1)) hxj))
    rcases le_total x.re c with hxc | hxc
    · obtain ⟨z, hz, hxz⟩ := exists_mem_segment_of_isStar hg hQ₁ hs₁ ht
        ⟨⟨hx.1.1, hxc⟩, hx'.2⟩ hxe.symm
      rcases mem_leftPoints.1 hz with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨u, hu, hxu⟩ := exists_path_eq ha₁ (by norm_num) hxz hx.2.2 V[i]
        refine ⟨_, ?_, u, hu, hxe.symm.trans (congrArg g hxu)⟩
        rw [← h₁ i hi]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩))
      · obtain rfl := hj0 ha₁ hxz
        obtain ⟨u, hu, hxu⟩ := exists_path_eq ha₁ (by norm_num [level_zero]) hxz hx.2.2 a
        refine ⟨_, ?_, u, hu, hxe.symm.trans (congrArg g hxu)⟩
        rw [level_zero, ← h₂]
        exact List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨0, rfl⟩)
    · obtain ⟨z, hz, hxz⟩ := exists_mem_segment_of_isStar hg hQ₂ hs₂ ht
        ⟨⟨hxc, hx.1.2⟩, hx'.2⟩ hxe.symm
      rcases mem_rightPoints.1 hz with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
      · obtain rfl := hj0 ha₂ hxz
        obtain ⟨u, hu, hxu⟩ := exists_path_eq ha₂ (by norm_num [level_zero]) hxz hx.2.2 (opposite a)
        refine ⟨_, ?_, u, hu, hxe.symm.trans (congrArg g hxu)⟩
        rw [level_zero, ← h₃]
        exact List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨1, rfl⟩)
      · obtain ⟨u, hu, hxu⟩ := exists_path_eq ha₂ (by norm_num) hxz hx.2.2 W[i]
        refine ⟨_, ?_, u, hu, hxe.symm.trans (congrArg g hxu)⟩
        rw [← h₄ i]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩))
  · obtain ⟨x, hx, hxe⟩ := hv
    exfalso
    have hx' : x ∈ unitSquare := ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    rcases le_total x.re c with hxc | hxc
    · obtain ⟨-, rfl⟩ := eq_of_isStar_of_vertex_eq hg hQ₁ hs₁
        ⟨⟨hx.1.1, hxc⟩, hx'.2⟩ hxe.symm
      exact ha₁.not_ge hx.2.2
    · obtain ⟨-, rfl⟩ := eq_of_isStar_of_vertex_eq hg hQ₂ hs₂
        ⟨⟨hxc, hx.1.2⟩, hx'.2⟩ hxe.symm
      exact ha₂.not_ge hx.2.2

/-- A vertex with legs that go down, and nothing else in the square. -/
theorem isDrawn_single {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ 1) {v : Fin D.numVertices}
    {m : List (C × Bool)} (e₀ : D.ends v = m) (hg : InjOn g unitSquare) {x₀ : ℝ} {b : ℕ → ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hb : IsRow m.length b) {p : List ℂ}
    (hs : D.IsStar g (Icc u w ×ℂ Icc 0 1) v ⟨x₀, 1 / 4⟩ p)
    (hp : ∀ i < m.length, p[i]? = some ⟨b i, 0⟩) (hp' : ∀ z ∈ p, ∃ i < m.length, z = ⟨b i, 0⟩)
    (hout : ∀ x ∈ unitSquare, x.re ∉ Icc u w → g x ∉ D.support) :
    IsDrawn (topData D) g
      (.vertex [] [] .empty m ((D.vertexColour v ≫ castLine e₀) ≫ toEnds m)) b := by
  have hsupp : ∀ x ∈ unitSquare, g (squeeze x) ∉ D.support := fun x hx h => by
    have hx' : squeeze x ∈ unitSquare := ⟨hx.1, by show 0 ≤ (1 + x.im) / 2; linarith [hx.2.1],
      by show (1 + x.im) / 2 ≤ 1; linarith [hx.2.2]⟩
    by_cases hxQ : x.re ∈ Icc u w
    · have := im_le_of_isStar hg (isPiece_column hu hw le_rfl) hs (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hp' z hz
        norm_num) (x := squeeze x) ⟨hxQ, hx'.2⟩ h
      have h1 : (1 + x.im) / 2 ≤ 1 / 4 := this
      linarith [hx.2.1]
    · exact hout _ hx' hxQ h
  refine IsDrawn.vertex (b₀ := b) (x := x₀)
    (isDrawn_empty (fun e t ht h => ?_) (fun v h => ?_) _)
    ⟨fun i hi => absurd hi (by simp), fun i j _ hj => absurd hj (by simp)⟩ (by simpa using hb)
    ⟨hx₀, by simp, by simp⟩ (isSlab_vertex hu hw e₀ hg hs (by simpa using hp) (by simpa using hp')
      (by simp) (fun e t ht x hx hxQ he => ?_) fun v x hx hxQ he => ?_)
  · obtain ⟨x, hx, hxe⟩ := h
    exact hsupp x hx (Or.inr (mem_iUnion.2 ⟨e, t, ht, hxe.symm⟩))
  · obtain ⟨x, hx, hxe⟩ := h
    exact hsupp x hx (Or.inl ⟨v, hxe.symm⟩)
  · exact (hout x ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩ hxQ
      (he ▸ Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))).elim
  · exact hout x ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩ hxQ (he ▸ Or.inl (mem_range_self v))

/-- Two stars without common legs. -/
theorem isDrawn_pair (hx₁ : x₁ ∈ Ioo 0 c) (hx₂ : x₂ ∈ Ioo c 1) (hb : IsRow (V.length + W.length) b)
    (hbV : ∀ i < V.length, b i < c) (e₁ : D.ends v₁ = V) (e₂ : D.ends v₂ = W)
    (hg : InjOn g unitSquare)
    (hs₁ : D.IsStar g (Icc 0 c ×ℂ Icc 0 1) v₁ ⟨x₁, level 1⟩ (leftPoints V.length 0 c b))
    (hs₂ : D.IsStar g (Icc c 1 ×ℂ Icc 0 1) v₂ ⟨x₂, level 0⟩
      (rightPoints 0 W.length c fun i => b (V.length + i))) :
    IsDrawn (topData D) g (.vertex V [] (.vertex [] [] .empty V
      ((D.vertexColour v₁ ≫ castLine e₁) ≫ toEnds V)) W
        ((D.vertexColour v₂ ≫ castLine e₂) ≫ toEnds W)) b := by
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨hx₁.1.trans hx₁.2, hx₂.1.trans hx₂.2⟩
  have hl : (1 / 2 : ℝ) < level 1 := by norm_num [level_succ, level_zero]
  have hQ₁ := isPiece_column le_rfl hc.2.le le_rfl
  have hQ₂ := isPiece_column hc.1.le le_rfl le_rfl
  rw [level_zero] at hs₂
  have hp₂ : ∀ i < W.length, (rightPoints 0 W.length c fun i => b (V.length + i))[i]? =
      some ⟨b (V.length + i), 0⟩ := fun i hi => by
    simpa using rightPoints_getElem?_add (k := 0) (c := c) (b := fun i => b (V.length + i)) hi
  have hp₂' : ∀ z ∈ rightPoints 0 W.length c fun i => b (V.length + i),
      ∃ i < W.length, z = ⟨b (V.length + i), 0⟩ := fun z hz => by
    simpa using mem_rightPoints.1 hz
  have hlow : ∀ x : ℂ, c ≤ x.re → x ∈ unitSquare → 1 / 2 ≤ x.im → g x ∉ D.support :=
    fun x hxc hx hx' h => by
      have := im_le_of_isStar hg hQ₂ hs₂ (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hp₂' z hz
        norm_num) ⟨⟨hxc, hx.1.2⟩, hx.2⟩ h
      have h1 : x.im ≤ 1 / 4 := this
      linarith
  have hcr : ∀ i < V.length, crossing ⟨x₁, level 1⟩ ⟨b i, 0⟩ ∈ Ioo 0 c := fun i hi =>
    ⟨lt_crossing hl (by norm_num) hx₁.1 (hb.1 i (by omega)).1.le,
      crossing_lt hl (by norm_num) hx₁.2 (hbV i hi).le⟩
  have hb₀ : IsRow V.length fun i => crossing ⟨x₁, level 1⟩ ⟨b i, 0⟩ :=
    ⟨fun i hi => ⟨(hcr i hi).1, (hcr i hi).2.trans hc.2⟩,
      fun i j hij hj => crossing_lt_crossing hl (hb.2 i j hij (by omega))⟩
  have s₁ : D.IsStar (g ∘ squeeze) (Icc 0 c ×ℂ Icc 0 1) v₁ ⟨x₁, level 0⟩
      (leftPoints V.length 0 c fun i => crossing ⟨x₁, level 1⟩ ⟨b i, 0⟩) := by
    refine isStar_squeeze hg le_rfl hc.2.le (by rwa [squeeze_level])
      ⟨level_pos 0, level_lt_one 0⟩ ?_
    simp only [leftPoints, List.range_zero, List.map_nil, List.append_nil,
      List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, List.mem_range,
      squeeze_level]
    exact fun i hi => ⟨mem_frontier_column ⟨⟨(hcr i hi).1.le, (hcr i hi).2.le⟩, le_rfl,
      zero_le_one⟩ (.inl rfl), squeeze_crossing_mem hl (by norm_num)⟩
  rw [level_zero] at s₁
  refine IsDrawn.vertex (r := []) (x := x₂) (isDrawn_single le_rfl hc.2.le e₁ (injOn_squeeze hg)
    ⟨hx₁.1, hx₁.2.trans hc.2⟩ hb₀ s₁ (fun i hi => leftPoints_getElem? hi)
    (fun z hz => by simpa using mem_leftPoints.1 hz) fun x hx hxc => ?_) (by simpa using hb₀)
    (by simpa using hb) ⟨⟨hc.1.trans hx₂.1, hx₂.2⟩, fun i hi => ?_, by simp⟩
    (isSlab_vertex hc.1.le le_rfl e₂ hg hs₂ hp₂ hp₂' (fun i hi => ?_) (fun e t ht x hx hxc he => ?_)
      fun v x hx hxc he => ?_)
  · exact hlow (squeeze x) (not_lt.1 fun h => hxc ⟨hx.1.1, h.le⟩) ⟨hx.1,
      by show 0 ≤ (1 + x.im) / 2; linarith [hx.2.1], by show (1 + x.im) / 2 ≤ 1; linarith [hx.2.2]⟩
      (by show 1 / 2 ≤ (1 + x.im) / 2; linarith [hx.2.1])
  · linarith [(hcr i hi).2, hbV i hi, hx₂.1]
  · exact exists_runsAlong_low hs₁ (by rw [e₁]; exact List.getElem?_eq_getElem hi)
      (leftPoints_getElem? hi) hl (by norm_num)
  · have hx' : x.re ≤ c := not_lt.1 fun h => hxc ⟨h.le, hx.1.2⟩
    obtain ⟨z, hz, hxz⟩ := exists_mem_segment_of_isStar hg hQ₁ hs₁ ht
      ⟨⟨hx.1.1, hx'⟩, hx.2.1, by linarith [hx.2.2]⟩ he
    obtain ⟨i, hi, rfl⟩ : ∃ i < V.length, z = ⟨b i, 0⟩ := by simpa using mem_leftPoints.1 hz
    exact ⟨i, hi, exists_path_eq hl (by norm_num) hxz hx.2.2 _⟩
  · have hx' : x.re ≤ c := not_lt.1 fun h => hxc ⟨h.le, hx.1.2⟩
    have h := (eq_of_isStar_of_vertex_eq hg hQ₁ hs₁
      ⟨⟨hx.1.1, hx'⟩, hx.2.1, by linarith [hx.2.2]⟩ he).2
    rw [h] at hx
    exact hl.not_ge hx.2.2

/-! ### Values -/

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

omit [PivotalCategoryB C] in
/-- Inserting a value and transport along equalities of lines. -/
theorem castLine_insertLine {l l' m m' r : List (C × Bool)} (hl : l = l') (hm : m = m')
    (f : 𝟙_ C ⟶ lineObj m) :
    castLine (congrArg (· ++ r) hl) ≫ insertLine l' r (f ≫ castLine hm) =
      insertLine l r f ≫ castLine (by rw [hl, hm]) := by
  subst hl hm
  simp

/-- The composition along `a :: X` is the one along `X`, followed by the evaluation of `a`. -/
theorem glueLines_cons (V X W : List (C × Bool)) (a : C × Bool)
    (f : 𝟙_ C ⟶ lineObj (V ++ a :: X)) (g : 𝟙_ C ⟶ lineObj (oppositeLine (a :: X) ++ W))
    (e₁ : V ++ a :: X = (V ++ [a]) ++ X)
    (e₂ : oppositeLine (a :: X) ++ W = oppositeLine X ++ opposite a :: W) :
    glueLines V (a :: X) W f g =
      (glueLines (V ++ [a]) X (opposite a :: W) (f ≫ castLine e₁) (g ≫ castLine e₂) ≫
        castLine (by simp)) ≫ removeLine V W (turnOff a) := by
  have h := castLine_insertLine (r := []) e₁ e₂ g
  have h' : insertLine (V ++ a :: X) [] g = (castLine (congrArg (· ++ []) e₁) ≫
      insertLine ((V ++ [a]) ++ X) [] (g ≫ castLine e₂)) ≫ castLine (by rw [e₁, e₂]) := by
    rw [h]; simp
  rw [glueLines, h', glueLines, contractLines]
  simp only [Category.assoc, eqToHom_trans_assoc]

omit [PivotalCategoryB C] in
/-- A value inserted into the empty line. -/
theorem insertLine_nil_nil {m : List (C × Bool)} (f : 𝟙_ C ⟶ lineObj m) :
    insertLine [] [] f = f ≫ castLine (List.append_nil m).symm := by
  rw [insertLine_eq, inWord_whole]
  exact Category.id_comp _

/-- The composition along no legs is the product. -/
theorem glueLines_nil (V W : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (V ++ []))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine [] ++ W)) (e : V ++ (W ++ []) = V ++ W)
    (e' : oppositeLine [] ++ W = W) :
    glueLines V [] W f g = (insertLine [] [] (f ≫ castLine (List.append_nil V)) ≫
      insertLine V [] (g ≫ castLine e')) ≫ castLine e := by
  have h := castLine_insertLine (r := []) (List.append_nil V) e' g
  have h' : insertLine (V ++ []) [] g = (castLine (congrArg (· ++ []) (List.append_nil V)) ≫
      insertLine V [] (g ≫ castLine e')) ≫ castLine (by rw [e', List.append_nil V]) := by
    rw [h]
    simp
  rw [glueLines, contractLines, insertLine_nil_nil, h']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

omit [TopologicalSpace S] in
/-- A picture with an equal line of ends. -/
theorem exists_isDrawn_cast
    {G : Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C)} {L L' : List (C × Bool)}
    (h : L = L') {N : SlicedNet C L} {b : ℕ → ℝ} (hN : IsDrawn G g N b) {f : 𝟙_ C ⟶ lineObj L}
    (hf : N.value = f ≫ toEnds L) : ∃ N' : SlicedNet C L', IsDrawn G g N' b ∧
      N'.value = (f ≫ castLine h) ≫ toEnds L' := by
  subst h
  exact ⟨N, hN, by simpa using hf⟩

/-- **Two stars with common legs**, at the heights of the events of a picture. -/
theorem exists_isDrawn_stars (hx₁ : x₁ ∈ Ioo 0 c) (hx₂ : x₂ ∈ Ioo c 1) :
    ∀ (X V W : List (C × Bool)) {b : ℕ → ℝ} {g : ℂ → S}, IsRow (V.length + W.length) b →
      (∀ i < V.length, b i < c) → (∀ i < W.length, c < b (V.length + i)) →
      ∀ (e₁ : D.ends v₁ = V ++ X) (e₂ : D.ends v₂ = oppositeLine X ++ W), InjOn g unitSquare →
      D.IsStar g (Icc 0 c ×ℂ Icc 0 1) v₁ ⟨x₁, level (X.length + 1)⟩
        (leftPoints V.length X.length c b) →
      D.IsStar g (Icc c 1 ×ℂ Icc 0 1) v₂ ⟨x₂, level X.length⟩
        (rightPoints X.length W.length c fun i => b (V.length + i)) →
      ∃ N : SlicedNet C (V ++ W), IsDrawn (topData D) g N b ∧
        N.value = glueLines V X W (D.vertexColour v₁ ≫ castLine e₁)
          (D.vertexColour v₂ ≫ castLine e₂) ≫ toEnds _
  | [], V, W, b, g, hb, hbV, hbW, e₁, e₂, hg, hs₁, hs₂ => by
    have e : oppositeLine [] ++ W = W := rfl
    have h := isDrawn_pair hx₁ hx₂ hb hbV (e₁.trans (List.append_nil V)) (e₂.trans e) hg hs₁ hs₂
    have hf₁ := value_vertex [] [] SlicedNet.empty V (f := 𝟙 (𝟙_ C)) (Category.comp_id _).symm
      (D.vertexColour v₁ ≫ castLine (e₁.trans (List.append_nil V)))
    have hf₂ := value_vertex V [] _ W hf₁ (D.vertexColour v₂ ≫ castLine (e₂.trans e))
    obtain ⟨N, hN, hv⟩ := exists_isDrawn_cast (by simp : V ++ (W ++ []) = V ++ W) h hf₂
    refine ⟨N, hN, hv.trans ?_⟩
    rw [glueLines_nil V W _ _ (by simp) e]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans]
  | a :: X, V, W, b, g, hb, hbV, hbW, e₁, e₂, hg, hs₁, hs₂ => by
    have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨hx₁.1.trans hx₁.2, hx₂.1.trans hx₂.2⟩
    have hhalf : ∀ j, (1 / 2 : ℝ) < level (j + 1) := fun j => by
      linarith [level_succ j, level_pos j]
    obtain ⟨b₀, h₁, h₂, h₃, h₄, hL, hR, hb₀⟩ := exists_crossings
      (a₁ := ⟨x₁, level (X.length + 1 + 1)⟩) (a₂ := ⟨x₂, level (X.length + 1)⟩) (hhalf _) (hhalf _)
      hx₁ hx₂ hb hbV hbW
    have s₁ : D.IsStar (g ∘ squeeze) (Icc 0 c ×ℂ Icc 0 1) v₁ ⟨x₁, level (X.length + 1)⟩
        (leftPoints (V.length + 1) X.length c b₀) := by
      refine isStar_squeeze hg le_rfl hc.2.le (by rw [squeeze_level]; exact hs₁)
        ⟨level_pos _, level_lt_one _⟩ ?_
      rw [squeeze_level]
      refine forall₂_leftPoints (fun i hi => ⟨mem_frontier_column ⟨⟨(hL i (by omega)).1.le,
        (hL i (by omega)).2.le⟩, le_rfl, zero_le_one⟩ (.inl rfl), ?_⟩) ⟨mem_frontier_column
        ⟨⟨(hL _ (Nat.lt_succ_self _)).1.le, (hL _ (Nat.lt_succ_self _)).2.le⟩, le_rfl, zero_le_one⟩
        (.inl rfl), ?_⟩ fun j _ => ⟨mem_frontier_column ⟨⟨hc.1.le, le_rfl⟩, (level_pos j).le,
        (level_lt_one j).le⟩ (.inr (.inr rfl)), ?_⟩
      · rw [h₁ i hi]
        exact squeeze_crossing_mem (hhalf _) (by norm_num)
      · rw [h₂, level_zero]
        exact squeeze_crossing_mem (hhalf _) (by norm_num)
      · rw [squeeze_level]
        exact right_mem_segment _ _ _
    have s₂ : D.IsStar (g ∘ squeeze) (Icc c 1 ×ℂ Icc 0 1) v₂ ⟨x₂, level X.length⟩
        (rightPoints X.length (W.length + 1) c fun i => b₀ (V.length + 1 + i)) := by
      refine isStar_squeeze hg hc.1.le le_rfl (by rw [squeeze_level]; exact hs₂)
        ⟨level_pos _, level_lt_one _⟩ ?_
      rw [squeeze_level]
      refine forall₂_rightPoints (fun i hi => ⟨mem_frontier_column ⟨⟨(hR _ (by omega)).1.le,
        (hR _ (by omega)).2.le⟩, le_rfl, zero_le_one⟩ (.inl rfl), ?_⟩) ⟨mem_frontier_column
        ⟨⟨(hR _ (Nat.succ_pos _)).1.le, (hR _ (Nat.succ_pos _)).2.le⟩, le_rfl, zero_le_one⟩
        (.inl rfl), ?_⟩ fun j _ => ⟨mem_frontier_column ⟨⟨le_rfl, hc.2.le⟩, (level_pos j).le,
        (level_lt_one j).le⟩ (.inr (.inl rfl)), ?_⟩
      · rw [show V.length + 1 + (i + 1) = V.length + 2 + i by omega, h₄]
        exact squeeze_crossing_mem (hhalf _) (by norm_num)
      · rw [Nat.add_zero, h₃, level_zero]
        exact squeeze_crossing_mem (hhalf _) (by norm_num)
      · rw [squeeze_level]
        exact right_mem_segment _ _ _
    have hV : (V ++ [a]).length = V.length + 1 := by simp
    obtain ⟨N, hN, hv⟩ := exists_isDrawn_stars hx₁ hx₂ X (V ++ [a]) (opposite a :: W) (b := b₀)
      (by rw [hV]; exact hb₀) (by rw [hV]; exact fun i hi => (hL i hi).2)
      (by rw [hV]; exact fun i hi => (hR i hi).1) (e₁.trans (by simp))
      (e₂.trans (by simp [oppositeLine])) (injOn_squeeze hg) (by rw [hV]; exact s₁)
      (by rw [hV]; exact s₂)
    obtain ⟨N', hN', hv'⟩ := exists_isDrawn_cast
      (by simp : (V ++ [a]) ++ opposite a :: W = V ++ ([a, opposite a] ++ W)) hN hv
    refine ⟨_, IsDrawn.death (x := c) hN' ?_ hb ?_
      (isSlab_death hc (hhalf _) (hhalf _) e₁ e₂ hg hs₁ hs₂ h₁ h₂ h₃ h₄),
      (value_death V W a N' hv').trans ?_⟩
    · rwa [show V.length + 2 + W.length = V.length + 1 + (W.length + 1) by omega]
    · refine ⟨hc, fun i hi => ?_, fun i hi => ?_⟩
      · linarith [(hL i (by omega)).2, hbV i hi]
      · have h := (hR (i + 1) (by omega)).1
        rw [show V.length + 1 + (i + 1) = V.length + 2 + i by omega] at h
        show c < (b₀ (V.length + 2 + i) + b (V.length + i)) / 2
        linarith [hbW i hi]
    · rw [glueLines_cons V X W a _ _ (by simp) (by simp [oppositeLine])]
      simp only [Category.assoc, eqToHom_trans]

/-- **Two stars in the halves of a disc with a common part `X` of their legs** are drawn by two
vertices and deaths, with the composition along `X` as value. The places of the wall between the
halves, of the centres, of the crossings with the wall and of the legs may be chosen. -/
theorem exists_isDrawn_doubleStar (V X W : List (C × Bool)) :
    ∃ (c : ℝ) (a₁ a₂ : ℂ) (y b : ℕ → ℝ), a₁ ∈ Ioo 0 c ×ℂ Ioo (0 : ℝ) 1 ∧
      a₂ ∈ Ioo c 1 ×ℂ Ioo (0 : ℝ) 1 ∧ IsRow X.length y ∧ IsRow (V.length + W.length) b ∧
      (∀ i < V.length, b i < c) ∧ (∀ i < W.length, c < b (V.length + i)) ∧
      ∀ (D : GraphData C S) (g : ℂ → S) (v₁ v₂ : Fin D.numVertices) (e₁ : D.ends v₁ = V ++ X)
        (e₂ : D.ends v₂ = oppositeLine X ++ W), InjOn g unitSquare →
      D.IsStar g (Icc 0 c ×ℂ Icc (0 : ℝ) 1) v₁ a₁
        ((List.range V.length).map (fun i : ℕ => (⟨b i, 0⟩ : ℂ)) ++
          (List.range X.length).map fun i : ℕ => (⟨c, y i⟩ : ℂ)) →
      D.IsStar g (Icc c 1 ×ℂ Icc (0 : ℝ) 1) v₂ a₂
        (((List.range X.length).map fun i : ℕ => (⟨c, y i⟩ : ℂ)).reverse ++
          (List.range W.length).map fun i : ℕ => (⟨b (V.length + i), 0⟩ : ℂ)) →
      ∃ N : SlicedNet C (V ++ W), IsDrawn (topData D) g N b ∧
        N.value = glueLines V X W (D.vertexColour v₁ ≫ castLine e₁)
          (D.vertexColour v₂ ≫ castLine e₂) ≫ toEnds _ := by
  let K : ℝ := 2 * (V.length + W.length + 1)
  have hK : 0 < K := by positivity
  have hb : IsRow (V.length + W.length) fun i => 1 / 2 + ((i : ℝ) - V.length + 1 / 2) / K := by
    refine ⟨fun i hi => ?_, fun i j hij _ => ?_⟩
    · have hi' : (i : ℝ) + 1 ≤ V.length + W.length := by exact_mod_cast hi
      have h1 : ((i : ℝ) - V.length + 1 / 2) / K < 1 / 2 := by
        rw [div_lt_iff₀ hK]
        simp only [K]
        linarith [(Nat.cast_nonneg V.length : (0 : ℝ) ≤ _)]
      have h2 : -(1 / 2) < ((i : ℝ) - V.length + 1 / 2) / K := by
        rw [lt_div_iff₀ hK]
        simp only [K]
        linarith [(Nat.cast_nonneg W.length : (0 : ℝ) ≤ _), (Nat.cast_nonneg i : (0 : ℝ) ≤ _)]
      constructor <;> linarith
    · have : (i : ℝ) < j := by exact_mod_cast hij
      beta_reduce
      gcongr
  have hbV : ∀ i < V.length, 1 / 2 + ((i : ℝ) - V.length + 1 / 2) / K < 1 / 2 := fun i hi => by
    have hi' : (i : ℝ) + 1 ≤ V.length := by exact_mod_cast hi
    linarith [div_neg_of_neg_of_pos (by linarith : (i : ℝ) - V.length + 1 / 2 < 0) hK]
  have hbW : ∀ i < W.length,
      1 / 2 < 1 / 2 + (((V.length + i : ℕ) : ℝ) - V.length + 1 / 2) / K := fun i _ => by
    have : 0 < (((V.length + i : ℕ) : ℝ) - V.length + 1 / 2) / K := by
      rw [Nat.cast_add, add_sub_cancel_left]
      positivity
    linarith
  refine ⟨1 / 2, ⟨1 / 4, level (X.length + 1)⟩, ⟨3 / 4, level X.length⟩, level, _,
    ⟨by norm_num, level_pos _, level_lt_one _⟩, ⟨by norm_num, level_pos _, level_lt_one _⟩,
    ⟨fun i _ => ⟨level_pos i, level_lt_one i⟩, fun _ _ h _ => level_strictMono h⟩, hb, hbV, hbW,
    fun D g v₁ v₂ e₁ e₂ hg hs₁ hs₂ => ?_⟩
  exact exists_isDrawn_stars (by norm_num) (by norm_num) X V W hb hbV hbW e₁ e₂ hg hs₁ hs₂

end Links5.StringNet

end
