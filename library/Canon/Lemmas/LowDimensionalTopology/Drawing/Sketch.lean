/-
Rectilinear drawings of the states of the sweep of a code.
-/
import Canon.Lemmas.Diagram.Realization.Sweep
import Canon.Lemmas.LowDimensionalTopology.Drawing.Board
import Canon.Lemmas.LowDimensionalTopology.Drawing.RectPath
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic

/-!
# Sketches

A sketch of a state of the sweep draws the code below a line by rectilinear paths: the corners of
the path of every dart, the point of every crossing, and which dart points north.  The strand in
the north–south direction passes over.  The corners number at most eight for each crossing and
one for each dart on the line, and every crossing gives a row that ends two columns from below.

## Main definitions and results

* `LowDimensionalTopology.Sketch`, `LowDimensionalTopology.Sketch.IsValid`: sketches of states.
* `LowDimensionalTopology.Sketch.capRows`: the rows that end two columns from below.
* `LowDimensionalTopology.Sketch.IsValid.extend`: an extension by new first parts of the paths.
-/

open Diagram.Realization

noncomputable section

namespace LowDimensionalTopology

/-- The data of a sketch: its height, its corners, the column of a dart on the line, the inner
corners of the path of every dart, the crossing points and the darts pointing north. -/
structure Sketch (n : ℕ) where
  /-- The height of the line. -/
  height : ℝ
  /-- All corners. -/
  pts : Multiset (ℝ × ℝ)
  /-- The column of a dart on the line. -/
  col : Fin n × ZMod 4 → ℝ
  /-- The inner corners of the path leaving along a dart. -/
  path : Fin n × ZMod 4 → List (ℝ × ℝ)
  /-- The point of a crossing. -/
  pos : Fin n → ℝ × ℝ
  /-- The dart that points north. -/
  top : Fin n → ZMod 4

namespace Sketch

variable {n : ℕ}

open Classical in
/-- The end of a path at a dart: the crossing, or the point at height `T` over its column. -/
def start (s : Sketch n) (A : Finset (Fin n)) (d : Fin n × ZMod 4) (T : ℝ) : ℝ × ℝ :=
  if d.1 ∈ A then s.pos d.1 else (s.col d, T)

open Classical in
/-- The direction in which a path leaves its end. -/
def dir (s : Sketch n) (A : Finset (Fin n)) (d : Fin n × ZMod 4) : ℝ × ℝ :=
  if d.1 ∈ A then dirVec (d.2 - s.top d.1) else dirVec 2

open Classical in
/-- The heights of the rows each corner of which has a corner of its column below it. -/
def capRows (s : Sketch n) : Finset ℝ :=
  (s.pts.map Prod.snd).toFinset.filter fun y =>
    ∀ P ∈ s.pts, P.2 = y → ∃ Q ∈ s.pts, Q.1 = P.1 ∧ Q.2 < y

variable (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (over : Fin n → Bool)

/-- The sketch `s` draws the state `(A, L)` of the code with arcs `edge` and overcrossings
`over`. -/
structure IsValid (A : Finset (Fin n)) (L : List (Fin n × ZMod 4)) (s : Sketch n) : Prop where
  /-- The columns of the line stand in the order of the line. -/
  pairwise : L.Pairwise fun d d' => s.col d < s.col d'
  /-- The corners form a board. -/
  board : IsBoard s.pts (L.map s.col).toFinset s.height (s.pos '' A)
  /-- The crossings lie below the line. -/
  pos_le : ∀ c ∈ A, (s.pos c).2 ≤ s.height
  /-- The crossings have different points. -/
  pos_injOn : Set.InjOn s.pos A
  /-- The north–south strand passes over. -/
  over_eq : ∀ c ∈ A, over c = decide (s.top c = 1 ∨ s.top c = 3)
  /-- Darts that are not active have no corners. -/
  path_eq_nil : ∀ d, ¬ Active A L d → s.path d = []
  /-- The other end of an arc has the same path backwards. -/
  path_edge : ∀ d, s.path (edge d) = (s.path d).reverse
  /-- Every corner is met by two darts. -/
  sum_path : ∑ d, (↑(s.path d) : Multiset (ℝ × ℝ)) = 2 • s.pts
  /-- The number of corners. -/
  card_le : Multiset.card s.pts ≤ 8 * A.card + L.length
  /-- An open column starts at a corner. -/
  open_corner : ∀ d ∈ L, s.col d ∈ s.pts.map Prod.fst
  /-- There is a cap for every crossing. -/
  card_le_capRows : A.card ≤ s.capRows.card
  /-- The paths are runs that leave their ends in the right directions. -/
  leaves : ∀ d, Active A L d → ∀ T T', s.height < T → s.height < T' →
    Leaves (s.dir A d) (s.start A d T :: (s.path d ++ [s.start A (edge d) T']))

variable {edge over}

/-- A single step in one of the four directions is a run. -/
theorem leaves_step (P : ℝ × ℝ) (r : ZMod 4) : Leaves (dirVec r) [P, P + dirVec r] := by
  refine ⟨?_, P, _, [], rfl, 1, one_pos, by rw [one_smul]⟩
  show Axis _ _
  unfold Axis dirVec
  split_ifs <;> simp

/-- The sum of the new parts when one of them is updated. -/
theorem sum_update_coe {pre : Fin n × ZMod 4 → List (ℝ × ℝ)} {a : Fin n × ZMod 4}
    (l : List (ℝ × ℝ)) (h : pre a = []) :
    ∑ d, (↑(Function.update pre a l d) : Multiset (ℝ × ℝ)) = ↑l + ∑ d, ↑(pre d) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
    (Finset.mem_univ a), Function.update_self, h, Multiset.coe_nil, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]

/-- The empty sketch draws the empty state. -/
theorem isValid_nil : IsValid edge over ∅ []
    { height := 0, pts := 0, col := fun _ => 0, path := fun _ => [], pos := fun _ => 0,
      top := fun _ => 0 } where
  pairwise := List.Pairwise.nil
  board := by simpa using isBoard_zero 0 _
  pos_le := by simp
  pos_injOn := by simp
  over_eq := by simp
  path_eq_nil := fun _ _ => rfl
  path_edge := fun _ => rfl
  sum_path := by simp
  card_le := by simp
  open_corner := by simp
  card_le_capRows := by simp
  leaves := fun d hd => by simp [Active] at hd

variable {A₀ A : Finset (Fin n)} {L₀ L : List (Fin n × ZMod 4)} {s s' : Sketch n}
  {pre : Fin n × ZMod 4 → List (ℝ × ℝ)}

/-- An open column has a corner below the line. -/
theorem IsValid.exists_corner (h : s.IsValid edge over A L) {d : Fin n × ZMod 4} (hd : d ∈ L) :
    ∃ Q ∈ s.pts, Q.1 = s.col d ∧ Q.2 ≤ s.height := by
  obtain ⟨Q, hQ, e⟩ := Multiset.mem_map.1 (h.open_corner d hd)
  exact ⟨Q, hQ, e, h.board.le_height Q hQ⟩

/-- Rows above the top keep the caps. -/
theorem IsValid.capRows_subset (h : s.IsValid edge over A L) (hsub : ∀ P ∈ s.pts, P ∈ s'.pts)
    (habove : ∀ P ∈ s'.pts, P ∈ s.pts ∨ s.height < P.2) : s.capRows ⊆ s'.capRows := by
  intro y hy
  simp only [capRows, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_map] at hy ⊢
  obtain ⟨⟨P, hP, rfl⟩, hy⟩ := hy
  refine ⟨⟨P, hsub P hP, rfl⟩, fun R hR e => ?_⟩
  rcases habove R hR with hR' | hR'
  · obtain ⟨Q, hQ, h1, h2⟩ := hy R hR' e
    exact ⟨Q, hsub Q hQ, h1, h2⟩
  · linarith [h.board.le_height P hP]

/-- A row above the top with corners of both its columns below it is one more cap. -/
theorem IsValid.card_capRows_lt (h : s.IsValid edge over A L) (hsub : ∀ P ∈ s.pts, P ∈ s'.pts)
    (habove : ∀ P ∈ s'.pts, P ∈ s.pts ∨ s.height < P.2) {y : ℝ} (hy : s.height < y)
    (hmem : ∃ P ∈ s'.pts, P.2 = y)
    (hlow : ∀ P ∈ s'.pts, P.2 = y → ∃ Q ∈ s'.pts, Q.1 = P.1 ∧ Q.2 < y) :
    s.capRows.card < s'.capRows.card := by
  refine Finset.card_lt_card ⟨h.capRows_subset hsub habove, fun hback => ?_⟩
  have hy' : y ∈ s.capRows := hback (by
    simpa only [capRows, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_map] using
      And.intro hmem hlow)
  simp only [capRows, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_map] at hy'
  obtain ⟨⟨P, hP, rfl⟩, -⟩ := hy'
  linarith [h.board.le_height P hP]

/-- **An extension.**  New first parts of the paths give a sketch of a larger state when they
continue every old path from a point above the old line and join every new arc. -/
theorem IsValid.extend (hs : IsState edge A L) (hee : ∀ d, edge (edge d) = d)
    (hs₀ : IsState edge A₀ L₀) (h : s.IsValid edge over A₀ L₀)
    (hpath : ∀ d, s'.path d = pre d ++ s.path d ++ (pre (edge d)).reverse)
    (hpts : s'.pts = s.pts + ∑ d, ↑(pre d))
    (hpw : L.Pairwise fun d d' => s'.col d < s'.col d')
    (hboard : IsBoard s'.pts (L.map s'.col).toFinset s'.height (s'.pos '' A))
    (hpos : ∀ c ∈ A, (s'.pos c).2 ≤ s'.height) (hinj : Set.InjOn s'.pos A)
    (hover : ∀ c ∈ A, over c = decide (s'.top c = 1 ∨ s'.top c = 3))
    (hcard : Multiset.card s'.pts ≤ 8 * A.card + L.length)
    (hopen : ∀ d ∈ L, s'.col d ∈ s'.pts.map Prod.fst) (hcaps : A.card ≤ s'.capRows.card)
    (hnil : ∀ d, ¬ Active A L d → pre d = [])
    (hact : ∀ d, Active A₀ L₀ d → Active A L d)
    (hold : ∀ d, Active A₀ L₀ d → ∀ T, s'.height < T → ∃ y, s.height < y ∧ ∃ l,
      s'.start A d T :: pre d = l ++ [s.start A₀ d y] ∧
        Leaves (s'.dir A d) (l ++ [s.start A₀ d y, s.start A₀ d y + s.dir A₀ d]))
    (hnew : ∀ d, Active A L d → ¬ Active A₀ L₀ d → ∀ T T', s'.height < T → s'.height < T' →
      Leaves (s'.dir A d)
        (s'.start A d T :: (pre d ++ (pre (edge d)).reverse ++ [s'.start A (edge d) T']))) :
    s'.IsValid edge over A L where
  pairwise := hpw
  board := hboard
  pos_le := hpos
  pos_injOn := hinj
  over_eq := hover
  card_le := hcard
  open_corner := hopen
  card_le_capRows := hcaps
  path_eq_nil d hd := by
    have hd' : ¬ Active A L (edge d) := fun h' => hd (hee d ▸ hs.active_edge _ h')
    rw [hpath, hnil d hd, hnil _ hd', h.path_eq_nil d fun h' => hd (hact d h')]
    rfl
  path_edge d := by
    rw [hpath, hpath, h.path_edge, hee]
    simp
  sum_path := by
    have e : Function.Bijective edge :=
      Function.Involutive.bijective hee
    simp only [hpath, ← Multiset.coe_add, Multiset.coe_reverse, Finset.sum_add_distrib]
    rw [h.sum_path, hpts, e.sum_comp (g := fun d => (↑(pre d) : Multiset (ℝ × ℝ)))]
    rw [nsmul_add, two_nsmul (∑ d, _)]
    abel
  leaves d hd T T' hT hT' := by
    by_cases hd₀ : Active A₀ L₀ d
    · obtain ⟨y, hy, l, hl, hlv⟩ := hold d hd₀ T hT
      obtain ⟨y', hy', l', hl', hlv'⟩ := hold _ (hs₀.active_edge d hd₀) T' hT'
      have hF := h.leaves d hd₀ y y' hy hy'
      have hF' := h.leaves _ (hs₀.active_edge d hd₀) y' y hy' hy
      rw [hee, h.path_edge] at hF'
      have e : s'.start A d T :: (s'.path d ++ [s'.start A (edge d) T']) =
          l ++ s.start A₀ d y :: (s.path d ++ s.start A₀ (edge d) y' :: l'.reverse) := by
        have e' := congrArg List.reverse hl'
        simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
          List.cons_append] at e'
        rw [hpath, List.append_assoc _ _ [_], e',
          show l ++ s.start A₀ d y :: (s.path d ++ s.start A₀ (edge d) y' :: l'.reverse) =
            (l ++ [s.start A₀ d y]) ++ (s.path d ++ s.start A₀ (edge d) y' :: l'.reverse) by simp,
          ← hl]
        simp
      rw [e]
      exact hF.join_both hF' hlv hlv'
    · rw [hpath, h.path_eq_nil d hd₀, List.append_nil]
      exact hnew d hd hd₀ T T' hT hT'

end Sketch

end LowDimensionalTopology
