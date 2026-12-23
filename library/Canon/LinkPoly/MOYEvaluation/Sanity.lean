/-
Tests for the MOY evaluation of plane webs.
-/
import Canon.LinkPoly.MOYEvaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigon
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchEvaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegerWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamWebColouring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the MOY evaluation

Circles directed both ways with the Pascal rule of their values, the digon of two thin edges, the
empty web and webs that are too thick.  For every web and colouring the curves of two colours turn
round when the colours are exchanged, add up over parts without common points, and keep their
rotation number under subdivision.  The evaluation is multiplicative, obeys the associativity
relation, the digon relations on bricks and on closed digons of any thicknesses and the square
relation with rungs of thickness `1` on strands of any thicknesses, and is unchanged by cycle moves on all webs, by renaming colours in the
opposite order and by `q ↦ q⁻¹`; the circles have the quantum binomials as values.
-/

namespace GlFoam

namespace MOYEvaluationSanity

open LaurentPolynomial IntegerWebs

/-- A circle of thickness `k` directed anticlockwise, drawn as a triangle. -/
abbrev circle (k : ℕ) (hk : 0 < k) : PlaneWeb where
  numEdges := 3
  tail := ![(0, 0), (2, 0), (0, 2)]
  head := ![(2, 0), (0, 2), (0, 0)]
  thickness _ := k
  thickness_pos _ := hk
  tail_ne_head e := by fin_cases e <;> simp
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  degree p hp := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;> simp [Prod.ext_iff]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    by_cases h0 : ((0, 0) : ℝ × ℝ) = p <;> by_cases h1 : ((2, 0) : ℝ × ℝ) = p <;>
      by_cases h2 : ((0, 2) : ℝ × ℝ) = p <;> simp_all [add_comm]

/-- What a pair of colours `i`, `j` adds to the degree of a colouring of a circle by `S`. -/
def circlePair {N : ℕ} (S : Finset (Fin N)) (i j : Fin N) : ℤ :=
  if i ∈ S ∧ j ∉ S then 1 else if j ∈ S ∧ i ∉ S then -1 else 0

/-- A colouring of a circle gives one set of colours, of its thickness, to all segments. -/
theorem circle_isColouring_iff {N k : ℕ} (hk : 0 < k) (c : Fin 3 → Finset (Fin N)) :
    (circle k hk).IsColouring c ↔ ∃ S : Finset (Fin N), S.card = k ∧ c = fun _ => S := by
  constructor
  · rintro ⟨hcard, -, -, hflow⟩
    have h01 : c 0 = c 1 := by
      ext i
      have := hflow (2, 0) i
      simpa [circle, Fin.exists_fin_succ, Prod.ext_iff] using this
    have h12 : c 1 = c 2 := by
      ext i
      have := hflow (0, 2) i
      simpa [circle, Fin.exists_fin_succ, Prod.ext_iff] using this
    refine ⟨c 0, hcard 0, funext fun e => ?_⟩
    fin_cases e <;> simp [h01, h12]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun _ => hS, fun e e' h he => ?_, fun e e' h he => ?_, fun p i => ?_⟩
    · fin_cases e <;> fin_cases e' <;> simp [circle, Prod.ext_iff] at h he
    · fin_cases e <;> fin_cases e' <;> simp [circle, Prod.ext_iff] at h he
    · simp [circle, Fin.exists_fin_succ]
      tauto

theorem circle_colourings {N k : ℕ} (hk : 0 < k) :
    (circle k hk).colourings N =
      (Finset.powersetCard k Finset.univ).image fun S _ => S := by
  ext c
  simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ]
  rw [circle_isColouring_iff hk]
  exact ⟨fun ⟨S, h, e⟩ => ⟨S, h, e.symm⟩, fun ⟨S, h, e⟩ => ⟨S, h, e.symm⟩⟩

/-- A circle directed anticlockwise turns once, to the left for the colour it carries. -/
theorem circle_rotation {N k : ℕ} (hk : 0 < k) (S : Finset (Fin N)) (i j : Fin N) :
    (circle k hk).bichromeRotation (fun _ => S) i j = circlePair S i j := by
  show (∑ e : Fin 3, ∑ e' : Fin 3, _) = _
  simp only [Fin.sum_univ_three]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [circlePair, PlaneWeb.IsBichrome, PlaneWeb.bichromeSource,
      PlaneWeb.bichromeTarget, passage, PointsDown, planeCross, Prod.ext_iff, hi, hj]
  all_goals norm_num

/-- The value of a circle: a sum over the sets of colours of its thickness. -/
theorem circle_value {N k : ℕ} (hk : 0 < k) :
    (circle k hk).moyEvaluation N = ∑ S ∈ Finset.powersetCard k Finset.univ,
      T (∑ i : Fin N, ∑ j : Fin N, if i < j then circlePair S i j else 0) := by
  rw [PlaneWeb.moyEvaluation, circle_colourings, Finset.sum_image]
  · simp [PlaneWeb.colouringDegree, circle_rotation]
  · exact fun S _ S' _ h => congrFun h 0

/-- The same circle directed clockwise. -/
abbrev circleBack (k : ℕ) (hk : 0 < k) : PlaneWeb where
  numEdges := 3
  tail := ![(0, 0), (0, 2), (2, 0)]
  head := ![(0, 2), (2, 0), (0, 0)]
  thickness _ := k
  thickness_pos _ := hk
  tail_ne_head e := by fin_cases e <;> simp
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  degree p hp := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;> simp [Prod.ext_iff]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    by_cases h0 : ((0, 0) : ℝ × ℝ) = p <;> by_cases h1 : ((2, 0) : ℝ × ℝ) = p <;>
      by_cases h2 : ((0, 2) : ℝ × ℝ) = p <;> simp_all [add_comm]

/-- Turning the circle round turns the curves of two colours round. -/
theorem circleBack_rotation {N k : ℕ} (hk : 0 < k) (S : Finset (Fin N)) (i j : Fin N) :
    (circleBack k hk).bichromeRotation (fun _ => S) i j = -circlePair S i j := by
  show (∑ e : Fin 3, ∑ e' : Fin 3, _) = _
  simp only [Fin.sum_univ_three]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [circlePair, PlaneWeb.IsBichrome, PlaneWeb.bichromeSource, PlaneWeb.bichromeTarget,
      passage, PointsDown, planeCross, Prod.ext_iff, hi, hj]
  all_goals norm_num

/-- For `gl_2` the circle of thickness `1` has the value `q + q⁻¹`. -/
theorem circle_value_two : (circle 1 one_pos).moyEvaluation 2 = T 1 + T (-1) := by
  have h : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
  rw [circle_value, h]
  simp [Fin.sum_univ_two, circlePair]

/-- For `gl_3` the circle of thickness `1` has the value `q² + 1 + q⁻²`. -/
theorem circle_value_three : (circle 1 one_pos).moyEvaluation 3 = T 2 + T 0 + T (-2) := by
  have h : Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) = {{0}, {1}, {2}} := by decide
  rw [circle_value, h]
  simp [Fin.sum_univ_three, circlePair, add_assoc]

/-- For `gl_4` the circle of thickness `2` has the value `[4 choose 2]`. -/
theorem circle_value_four :
    (circle 2 two_pos).moyEvaluation 4 =
      T 4 + T 2 + T 0 + T 0 + T (-2) + T (-4) := by
  have h : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [circle_value, h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [Fin.sum_univ_four, circlePair, add_assoc]

/-- A circle of the greatest thickness `N` has the value `1`. -/
theorem circle_value_full {N : ℕ} (hN : 0 < N) : (circle N hN).moyEvaluation N = 1 := by
  have h : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by
    ext S
    simp [Finset.mem_powersetCard, ← Finset.card_eq_iff_eq_univ]
  rw [circle_value, h]
  simp [circlePair, T_zero]

/-- The empty web has the value `1`. -/
theorem empty_value (N : ℕ) : PlaneWeb.empty.moyEvaluation N = 1 := by
  have h : ∀ c : Fin PlaneWeb.empty.numEdges → Finset (Fin N),
      PlaneWeb.empty.IsColouring c := by
    refine fun c => ⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun p i => ?_⟩
    exact ⟨fun ⟨e, _⟩ => e.elim0, fun ⟨e, _⟩ => e.elim0⟩
  classical
  rw [PlaneWeb.moyEvaluation, PlaneWeb.colourings, Finset.filter_true_of_mem fun c _ => h c]
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := Fin.isEmpty
  simp [PlaneWeb.colouringDegree, PlaneWeb.bichromeRotation, T_zero]

/-- A web with a thickness above `N` has the value `0`. -/
theorem thick_value (Γ : PlaneWeb) (N : ℕ) (e : Fin Γ.numEdges) (h : N < Γ.thickness e) :
    Γ.moyEvaluation N = 0 := by
  classical
  have : Γ.colourings N = ∅ := by
    rw [PlaneWeb.colourings, Finset.filter_eq_empty_iff]
    intro c _ hc
    have := (c e).card_le_univ
    rw [hc.1 e, Fintype.card_fin] at this
    omega
  rw [PlaneWeb.moyEvaluation, this, Finset.sum_empty]

/-- A digon: two edges of thickness `1` leave a point, meet again, and an edge of thickness `2`
goes back round. -/
abbrev digon : PlaneWeb where
  numEdges := 6
  tail := ![(0, 0), (-1, 1), (0, 0), (1, 1), (0, 2), (3, 1)]
  head := ![(-1, 1), (0, 2), (1, 1), (0, 2), (3, 1), (0, 0)]
  thickness := ![1, 1, 1, 1, 2, 2]
  thickness_pos e := by fin_cases e <;> simp
  tail_ne_head e := by fin_cases e <;> simp
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  degree p hp := by
    rw [Finset.card_filter, Fin.sum_univ_six]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;> simp [Prod.ext_iff] <;> norm_num
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_six]
    by_cases h0 : p = (0, 0)
    · subst h0; simp [Prod.ext_iff]
    by_cases h1 : p = (-1, 1)
    · subst h1; simp [Prod.ext_iff]
    by_cases h2 : p = (1, 1)
    · subst h2; simp [Prod.ext_iff]
    by_cases h3 : p = (0, 2)
    · subst h3; simp [Prod.ext_iff]
    by_cases h4 : p = (3, 1)
    · subst h4; simp [Prod.ext_iff]
    simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

/-- The flow through a digon fixes the colours of its segments by those of the first of each side. -/
theorem digon_flow_constant {N : ℕ} {c : Fin 6 → Finset (Fin N)}
    (hflow : ∀ p i, (∃ e, digon.head e = p ∧ i ∈ c e) ↔ ∃ e, digon.tail e = p ∧ i ∈ c e) :
    c 1 = c 0 ∧ c 3 = c 2 ∧ c 5 = c 4 ∧ c 4 = c 0 ∪ c 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i
  · have := (hflow (-1, 1) i).symm
    simp [Fin.exists_fin_succ, Prod.ext_iff] at this
    norm_num at this
    exact this
  · have := (hflow (1, 1) i).symm
    simp [Fin.exists_fin_succ, Prod.ext_iff] at this
    norm_num at this
    exact this
  · have := (hflow (3, 1) i).symm
    simp [Fin.exists_fin_succ, Prod.ext_iff] at this
    norm_num at this
    exact this
  · have h1 := hflow (-1, 1) i
    have h2 := hflow (1, 1) i
    have h4 := hflow (0, 2) i
    simp [Fin.exists_fin_succ, Prod.ext_iff] at h1 h2 h4
    norm_num at h1 h2 h4
    simp [← h4, h1, h2]

/-- A colouring of a digon is constant on each side and joins them on the thick edge. -/
theorem digon_colour_constant {N : ℕ} {c : Fin 6 → Finset (Fin N)} (h : digon.IsColouring c) :
    c 1 = c 0 ∧ c 3 = c 2 ∧ c 5 = c 4 ∧ c 4 = c 0 ∪ c 2 :=
  digon_flow_constant h.2.2.2

/-- Two thin edges out of one point cannot have the same colour. -/
theorem digon_not_isColouring :
    ¬ digon.IsColouring (N := 2) ![{0}, {0}, {0}, {0}, {0, 1}, {0, 1}] := fun h => by
  simpa using h.2.2.1 0 2 (by decide) rfl

theorem digon_colourings : digon.colourings 2 =
    {![{0}, {0}, {1}, {1}, {0, 1}, {0, 1}], ![{1}, {1}, {0}, {0}, {0, 1}, {0, 1}]} := by
  ext c
  simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨h1, h3, h5, h4⟩ := digon_colour_constant h
    have hd : Disjoint (c 0) (c 2) := h.2.2.1 0 2 (by decide) rfl
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.1 0)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (h.1 2)
    rw [ha, hb, Finset.disjoint_singleton] at hd
    fin_cases a <;> fin_cases b <;> simp at hd
    · left
      funext e
      fin_cases e <;> simp [h1, h3, h5, h4, ha, hb]
    · right
      funext e
      fin_cases e <;> simp [h1, h3, h5, h4, ha, hb] <;> decide
  · rintro (rfl | rfl)
    · refine ⟨fun e => ?_, fun e e' he h => ?_, fun e e' he h => ?_, fun p i => ?_⟩
      · fin_cases e <;> simp
      · fin_cases e <;> fin_cases e' <;> simp [Prod.ext_iff] at he h ⊢ <;> norm_num at h
      · fin_cases e <;> fin_cases e' <;> simp [Prod.ext_iff] at he h ⊢ <;> norm_num at h
      · fin_cases i <;> simp [Fin.exists_fin_succ] <;> tauto
    · refine ⟨fun e => ?_, fun e e' he h => ?_, fun e e' he h => ?_, fun p i => ?_⟩
      · fin_cases e <;> simp
      · fin_cases e <;> fin_cases e' <;> simp [Prod.ext_iff] at he h ⊢ <;> norm_num at h
      · fin_cases e <;> fin_cases e' <;> simp [Prod.ext_iff] at he h ⊢ <;> norm_num at h
      · fin_cases i <;> simp [Fin.exists_fin_succ] <;> tauto

theorem digon_degree_left :
    digon.colouringDegree (N := 2) ![{0}, {0}, {1}, {1}, {0, 1}, {0, 1}] = -1 := by
  simp [PlaneWeb.colouringDegree, PlaneWeb.bichromeRotation, Fin.sum_univ_two, Fin.sum_univ_six,
    PlaneWeb.IsBichrome, PlaneWeb.bichromeSource, PlaneWeb.bichromeTarget, passage, PointsDown,
    planeCross, Prod.ext_iff]
  norm_num

theorem digon_degree_right :
    digon.colouringDegree (N := 2) ![{1}, {1}, {0}, {0}, {0, 1}, {0, 1}] = 1 := by
  simp [PlaneWeb.colouringDegree, PlaneWeb.bichromeRotation, Fin.sum_univ_two, Fin.sum_univ_six,
    PlaneWeb.IsBichrome, PlaneWeb.bichromeSource, PlaneWeb.bichromeTarget, passage, PointsDown,
    planeCross, Prod.ext_iff]
  norm_num

/-- The digon relation: for `gl_2` the digon is `[2]` times a circle of thickness `2`. -/
theorem digon_value : digon.moyEvaluation 2 = (T 1 + T (-1)) * (circle 2 two_pos).moyEvaluation 2 := by
  rw [circle_value_full two_pos, mul_one, PlaneWeb.moyEvaluation, digon_colourings,
    Finset.sum_pair, digon_degree_left, digon_degree_right, add_comm]
  intro h
  simpa using congrFun h 0

/-- An anticlockwise circle of the first of two colours has degree `1`. -/
theorem circle_degree :
    (circle 1 one_pos).colouringDegree (N := 2) (fun _ => {0}) = 1 := by
  simp [PlaneWeb.colouringDegree, circle_rotation, circlePair, Fin.sum_univ_two]

/-- A circle of thickness `1` has the value `[N] = q^(N-1) + q^(N-3) + ⋯ + q^(1-N)`. -/
theorem circle_value_one (N : ℕ) :
    (circle 1 one_pos).moyEvaluation N = ∑ i : Fin N, T ((N : ℤ) - 1 - 2 * (i : ℕ)) := by
  rw [circle_value, Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => congrArg T ?_
  have h : ∀ i j : Fin N, (if i < j then circlePair ({a} : Finset (Fin N)) i j else 0) =
      (if i = a then (if a < j then (1 : ℤ) else 0) else 0) -
        (if j = a then (if i < a then 1 else 0) else 0) := by
    intro i j
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [circlePair, hi, hj]
    split_ifs <;> simp
  simp [h, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_gt_eq_Iio,
    Finset.filter_lt_eq_Ioi]
  have := a.isLt
  omega

/-- The digon again, over `ℤ`, for counting. -/
theorem digon_int {N : ℕ} (c : Fin 6 → Finset (Fin N)) :
    (digon.IsColouring c ↔ IntIsColouring ![(0, 0), (-2, 2), (0, 0), (2, 2), (0, 4), (6, 2)] ![(-2, 2), (0, 4), (2, 2), (0, 4), (6, 2), (0, 0)] ![1, 1, 1, 1, 2, 2] c) ∧
      digon.colouringDegree c = intDegree ![(0, 0), (-2, 2), (0, 0), (2, 2), (0, 4), (6, 2)] ![(-2, 2), (0, 4), (2, 2), (0, 4), (6, 2), (0, 0)] c := by
  have ht : ∀ i, digon.tail i = halfPoint ((![(0, 0), (-2, 2), (0, 0), (2, 2), (0, 4), (6, 2)] : Fin 6 → ℤ × ℤ) i) := fun i => by
    fin_cases i <;> simp [halfPoint, Prod.ext_iff] <;> norm_num
  have hh : ∀ i, digon.head i = halfPoint ((![(-2, 2), (0, 4), (2, 2), (0, 4), (6, 2), (0, 0)] : Fin 6 → ℤ × ℤ) i) := fun i => by
    fin_cases i <;> simp [halfPoint, Prod.ext_iff] <;> norm_num
  exact ⟨isColouring_int digon _ _ ht hh c, colouringDegree_int digon _ _ ht hh c⟩

/-- For `gl_3` the digon, which is also a circle of thickness `1` with a digon of the other kind
in it, has the value `[2] [3 choose 2] = [3 - 1] [3]`. -/
theorem digon_value_three :
    digon.moyEvaluation 3 = (T 1 + T (-1)) * (T 2 + T 0 + T (-2)) := by
  classical
  have hc : ∀ c : Fin 6 → Finset (Fin 3), digon.IsColouring c ↔
      ∃ x y : Fin 3, x ≠ y ∧ c = ![{x}, {x}, {y}, {y}, {x, y}, {x, y}] := by
    intro c
    constructor
    · intro h
      obtain ⟨h1, h3, h5, h4⟩ := digon_colour_constant h
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (h.1 0)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (h.1 2)
      have hd : Disjoint (c 0) (c 2) := h.2.2.1 0 2 (by decide) rfl
      rw [hx, hy, Finset.disjoint_singleton] at hd
      refine ⟨x, y, hd, funext fun i => ?_⟩
      fin_cases i <;> simp [hx, hy, h1, h3, h5, h4, Finset.singleton_union]
    · rintro ⟨x, y, hxy, rfl⟩
      rw [(digon_int _).1]
      revert hxy x y
      decide +kernel
  have hset : digon.colourings 3 =
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun z => z.1 ≠ z.2).image
        fun z => ![{z.1}, {z.1}, {z.2}, {z.2}, {z.1, z.2}, {z.1, z.2}] := by
    ext c
    simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and, hc,
      Finset.mem_image, Prod.exists, eq_comm (a := c)]
  have hs : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun z => z.1 ≠ z.2) =
      {(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)} := by decide
  rw [PlaneWeb.moyEvaluation, hset, Finset.sum_image]
  · have hd : ∀ z : Fin 3 × Fin 3, z.1 ≠ z.2 →
        intDegree (N := 3) ![(0, 0), (-2, 2), (0, 0), (2, 2), (0, 4), (6, 2)] ![(-2, 2), (0, 4), (2, 2), (0, 4), (6, 2), (0, 0)]
          ![{z.1}, {z.1}, {z.2}, {z.2}, {z.1, z.2}, {z.1, z.2}] =
        (if z.1 < z.2 then -1 else 1) - 2 * (3 - ((z.1 : ℕ) + z.2 : ℤ) - 1) := by
      decide +kernel
    rw [Finset.sum_congr rfl fun z hz => congrArg T
      ((digon_int _).2.trans (hd z (Finset.mem_filter.1 hz).2)), hs]
    simp only [mul_add, add_mul, ← T_add]
    simp
    abel
  · intro z _ z' _ h
    have h1 := congrFun h 0
    have h2 := congrFun h 2
    simp at h1 h2
    exact Prod.ext h1 h2

section Laws

open PlaneWeb

variable {N : ℕ}

open Classical in
/-- Whether a direction points down, as a number. -/
noncomputable def downPart (u : ℝ × ℝ) : ℤ :=
  if PointsDown u then 1 else 0

/-- Turning round exchanges the half planes. -/
theorem pointsDown_neg {u : ℝ × ℝ} (hu : u ≠ 0) : PointsDown (-u) ↔ ¬ PointsDown u := by
  obtain ⟨a, b⟩ := u
  simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and] at hu
  simp only [PointsDown, Prod.neg_mk, neg_lt_zero, neg_eq_zero, not_or, not_and, not_lt]
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · rcases h with h | ⟨h, h'⟩
    · exact ⟨h.le, fun e => absurd e h.ne'⟩
    · exact ⟨h.ge, fun _ => h'.le⟩
  · rcases h₁.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, (h₂ h.symm).lt_of_ne fun e => hu e.symm h.symm⟩

/-- The passages of the two ends of the horizontal differ by the change of the half plane. -/
theorem passage_add_passage_neg {u v : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hcr : planeCross u v = 0 → (PointsDown u ↔ PointsDown v)) :
    passage u v + passage (-v) (-u) = downPart u - downPart v := by
  have hc : planeCross (-v) (-u) = -planeCross u v := by
    simp [planeCross]; ring
  have nu := pointsDown_neg hu
  have nv := pointsDown_neg hv
  rcases lt_trichotomy (planeCross u v) 0 with h | h | h
  · by_cases a : PointsDown u <;> by_cases b : PointsDown v <;>
      simp [passage, downPart, nu, nv, hc, a, b, h, h.not_gt]
  · by_cases a : PointsDown u <;> simp [passage, downPart, nu, nv, hc, h, a, ← hcr h]
  · by_cases a : PointsDown u <;> by_cases b : PointsDown v <;>
      simp [passage, downPart, nu, nv, hc, a, b, h, h.not_gt]

/-- Directions along one ray lie in one half plane. -/
theorem pointsDown_smul {u : ℝ × ℝ} {t : ℝ} (ht : 0 < t) :
    PointsDown (t • u) ↔ PointsDown u := by
  simp [PointsDown, mul_neg_iff, ht, ht.not_gt, ht.ne']

open Classical in
/-- Consecutive segments of the curves of two colours telescope: what a function of the segments
gains from each one to the next comes to zero over closed curves. -/
theorem sum_turns_eq_zero {Γ : PlaneWeb} {c : Fin Γ.numEdges → Finset (Fin N)}
    (h : Γ.IsColouring c) (i j : Fin N) (g : Fin Γ.numEdges → ℤ) :
    (∑ e, ∑ e', if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
      Γ.bichromeTarget c i e = Γ.bichromeSource c i e' then g e - g e' else 0) = 0 := by
  classical
  set P : Fin Γ.numEdges → Fin Γ.numEdges → Prop := fun e e' =>
    e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
      Γ.bichromeTarget c i e = Γ.bichromeSource c i e' with hP
  have hnext : (∑ e, ∑ e', if P e e' then g e else 0) =
      ∑ e, if Γ.IsBichrome c i j e then g e else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : Γ.IsBichrome c i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_next he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, he, hx.2.1, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.1]
  have hprev : (∑ e, ∑ e', if P e e' then g e' else 0) =
      ∑ e, if Γ.IsBichrome c i j e then g e else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : Γ.IsBichrome c i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_previous he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, hx.2.1, he, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.2.1]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_)
    (show ∑ e, ∑ e', ((if P e e' then g e else 0) - if P e e' then g e' else 0) = 0 by
      simp only [Finset.sum_sub_distrib, hnext, hprev, sub_self])
  simp only [hP]
  split_ifs <;> simp

/-- Consecutive segments of the curves of two colours do not turn straight back: where the cross
product of their directions vanishes, the second is a positive multiple of the first. -/
theorem exists_pos_smul_of_planeCross_eq_zero {Γ : PlaneWeb}
    {c : Fin Γ.numEdges → Finset (Fin N)} {i : Fin N} {e e' : Fin Γ.numEdges} (hne : e ≠ e')
    (hadj : Γ.bichromeTarget c i e = Γ.bichromeSource c i e')
    (hcr : planeCross (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)
      (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e') = 0) :
    ∃ t : ℝ, 0 < t ∧ Γ.bichromeTarget c i e' - Γ.bichromeSource c i e' =
      t • (Γ.bichromeTarget c i e - Γ.bichromeSource c i e) := by
  set w := fun e => Γ.bichromeTarget c i e - Γ.bichromeSource c i e with hw
  change planeCross (w e) (w e') = 0 at hcr
  change ∃ t : ℝ, 0 < t ∧ w e' = t • w e
  have hw0 : ∀ e, w e ≠ 0 := fun e => by
    by_cases hi : i ∈ c e <;>
      simp [hw, bichromeTarget, bichromeSource, hi, sub_eq_zero, Γ.tail_ne_head e,
        (Γ.tail_ne_head e).symm]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, w e' = t • w e := by
    simp only [planeCross] at hcr
    by_cases h1 : (w e).1 = 0
    · have h2 : (w e).2 ≠ 0 := fun h2 => hw0 e (Prod.ext h1 h2)
      refine ⟨(w e').2 / (w e).2, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at hcr
        exact (mul_eq_zero.1 hcr).resolve_left h2
      · simp [h2]
    · refine ⟨(w e').1 / (w e).1, Prod.ext ?_ ?_⟩
      · simp [h1]
      · simp only [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]
        linarith
  rcases lt_trichotomy 0 t with h1 | h1 | h1
  · exact ⟨t, h1, ht⟩
  · exact absurd (by rw [ht, ← h1, zero_smul]) (hw0 e')
  · exact absurd (show w e' = -((-t) • w e) by rw [ht, neg_smul, neg_neg])
      (not_opposite hne hadj (neg_pos.2 h1))

/-- **Exchanging the colours turns the curves round**: the rotation number changes its sign. -/
theorem bichromeRotation_swap {Γ : PlaneWeb} {c : Fin Γ.numEdges → Finset (Fin N)}
    (h : Γ.IsColouring c) (i j : Fin N) :
    Γ.bichromeRotation c j i = -Γ.bichromeRotation c i j := by
  classical
  set w := fun e => Γ.bichromeTarget c i e - Γ.bichromeSource c i e with hw
  set P : Fin Γ.numEdges → Fin Γ.numEdges → Prop := fun e e' =>
    e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
      Γ.bichromeTarget c i e = Γ.bichromeSource c i e' with hP
  have hends : ∀ e, Γ.IsBichrome c i j e → Γ.bichromeSource c j e = Γ.bichromeTarget c i e ∧
      Γ.bichromeTarget c j e = Γ.bichromeSource c i e := fun e he => by
    by_cases hi : i ∈ c e <;> by_cases hj : j ∈ c e <;>
      simp_all [IsBichrome, bichromeSource, bichromeTarget]
  have hw0 : ∀ e, w e ≠ 0 := fun e => by
    by_cases hi : i ∈ c e <;>
      simp [hw, bichromeTarget, bichromeSource, hi, sub_eq_zero, Γ.tail_ne_head e,
        (Γ.tail_ne_head e).symm]
  have hpair : ∀ e e', P e e' →
      passage (w e) (w e') + passage (-w e') (-w e) = downPart (w e) - downPart (w e') := by
    intro e e' hPe
    refine passage_add_passage_neg (hw0 e) (hw0 e') fun hcr => ?_
    obtain ⟨t, ht, he⟩ := exists_pos_smul_of_planeCross_eq_zero hPe.1 hPe.2.2.2 hcr
    simp only [hw]
    rw [he, pointsDown_smul ht]
  have hswap : Γ.bichromeRotation c j i =
      ∑ e, ∑ e', if P e e' then passage (-w e') (-w e) else 0 := by
    rw [bichromeRotation, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    by_cases hb : Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e'
    · rw [(hends e hb.1).1, (hends e hb.1).2, (hends e' hb.2).1, (hends e' hb.2).2]
      refine if_congr ?_ (by simp only [hw, neg_sub]) rfl
      simp only [hP, IsBichrome, iff_comm (a := j ∈ _)]
      exact ⟨fun ⟨a, b, d, f⟩ => ⟨a.symm, d, b, f.symm⟩, fun ⟨a, b, d, f⟩ => ⟨a.symm, d, b, f.symm⟩⟩
    · rw [if_neg, if_neg]
      · exact fun hPe => hb ⟨hPe.2.1, hPe.2.2.1⟩
      · rintro ⟨-, b, d, -⟩
        exact hb ⟨fun x => d x.symm, fun x => b x.symm⟩
  rw [eq_neg_iff_add_eq_zero, hswap, bichromeRotation, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
    (sum_turns_eq_zero h i j fun e => downPart (w e))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases hPe : P e e'
  · rw [if_pos hPe, if_pos hPe, if_pos (show _ ∧ _ ∧ _ ∧ _ from hPe), add_comm]
    exact hpair e e' hPe
  · rw [if_neg hPe, if_neg hPe, if_neg (show ¬ (_ ∧ _ ∧ _ ∧ _) from hPe)]
    rfl

open Classical in
/-- **The rotation number does not depend on the angle that is counted**: the passages of the
angle of a half turn, which are those of `0` by the opposite directions, come to the same number. -/
theorem bichromeRotation_eq_half_turn {Γ : PlaneWeb} {c : Fin Γ.numEdges → Finset (Fin N)}
    (h : Γ.IsColouring c) (i j : Fin N) :
    Γ.bichromeRotation c i j = ∑ e, ∑ e',
      if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
          Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
      then passage (-(Γ.bichromeTarget c i e - Γ.bichromeSource c i e))
        (-(Γ.bichromeTarget c i e' - Γ.bichromeSource c i e'))
      else 0 := by
  set w := fun e => Γ.bichromeTarget c i e - Γ.bichromeSource c i e with hw
  have hw0 : ∀ e, w e ≠ 0 := fun e => by
    by_cases hi : i ∈ c e <;>
      simp [hw, bichromeTarget, bichromeSource, hi, sub_eq_zero, Γ.tail_ne_head e,
        (Γ.tail_ne_head e).symm]
  rw [bichromeRotation, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
    (sum_turns_eq_zero h i j fun e => downPart (w e))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  split_ifs with hP
  · have nu := pointsDown_neg (hw0 e)
    have nv := pointsDown_neg (hw0 e')
    have hc : planeCross (-w e) (-w e') = planeCross (w e) (w e') := by
      simp [planeCross]
    show passage (w e) (w e') - passage (-w e) (-w e') = _
    rcases lt_trichotomy (planeCross (w e) (w e')) 0 with g | g | g
    rotate_left
    · obtain ⟨t, ht, he⟩ := exists_pos_smul_of_planeCross_eq_zero hP.1 hP.2.2.2 g
      have hsame : PointsDown (w e') ↔ PointsDown (w e) := by
        simp only [hw]
        rw [he, pointsDown_smul ht]
      by_cases a : PointsDown (w e) <;> simp [passage, downPart, nu, nv, hc, g, a, hsame]
    all_goals
      by_cases a : PointsDown (w e) <;> by_cases b : PointsDown (w e') <;>
        simp [passage, downPart, nu, nv, hc, a, b, g, g.not_gt]
  · rfl

/-- A permutation of the colours, applied to a colouring. -/
def recolour (π : Equiv.Perm (Fin N)) {Γ : PlaneWeb} (c : Fin Γ.numEdges → Finset (Fin N)) :
    Fin Γ.numEdges → Finset (Fin N) :=
  fun e => (c e).map π.toEmbedding

/-- A colour lies in a recoloured set exactly when its old name lies in the old one. -/
theorem mem_recolour (π : Equiv.Perm (Fin N)) {Γ : PlaneWeb}
    (c : Fin Γ.numEdges → Finset (Fin N)) (e : Fin Γ.numEdges) (i : Fin N) :
    i ∈ recolour π c e ↔ π.symm i ∈ c e :=
  Finset.mem_map_equiv

/-- Recolouring takes colourings to colourings. -/
theorem isColouring_recolour (π : Equiv.Perm (Fin N)) {Γ : PlaneWeb}
    {c : Fin Γ.numEdges → Finset (Fin N)} (h : Γ.IsColouring c) :
    Γ.IsColouring (recolour π c) := by
  refine ⟨fun e => by simp [recolour, h.1 e], fun e e' he hp => ?_, fun e e' he hp => ?_,
    fun p i => by simpa only [mem_recolour] using h.2.2.2 p (π.symm i)⟩
  · exact (Finset.disjoint_map _).2 (h.2.1 e e' he hp)
  · exact (Finset.disjoint_map _).2 (h.2.2.1 e e' he hp)

/-- Recolouring renames the curves of two colours. -/
theorem bichromeRotation_recolour (π : Equiv.Perm (Fin N)) {Γ : PlaneWeb}
    (c : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Γ.bichromeRotation (recolour π c) i j = Γ.bichromeRotation c (π.symm i) (π.symm j) := by
  simp only [bichromeRotation, IsBichrome, bichromeSource, bichromeTarget, mem_recolour]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  congr

/-- **The order of the colours does not matter**: taking the pairs with the larger colour first
gives the same evaluation, as the colours may be renamed in the opposite order. -/
theorem moyEvaluation_larger_first (Γ : PlaneWeb) (N : ℕ) :
    Γ.moyEvaluation N = ∑ c ∈ Γ.colourings N,
      T (∑ i, ∑ j, if j < i then Γ.bichromeRotation c i j else 0) := by
  classical
  have hinv : ∀ c : Fin Γ.numEdges → Finset (Fin N),
      recolour Fin.revPerm (recolour Fin.revPerm c) = c := fun c =>
    funext fun e => Finset.ext fun i => by simp [mem_recolour]
  refine Finset.sum_nbij' (recolour Fin.revPerm) (recolour Fin.revPerm)
    (fun c hc => by simpa [colourings] using isColouring_recolour _ (Finset.mem_filter.1 hc).2)
    (fun c hc => by simpa [colourings] using isColouring_recolour _ (Finset.mem_filter.1 hc).2)
    (fun c _ => hinv c) (fun c _ => hinv c) fun c _ => congrArg T ?_
  simp only [colouringDegree, bichromeRotation_recolour, Fin.revPerm_symm, Fin.revPerm_apply]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]; enter [2, i]; rw [← Equiv.sum_comp Fin.revPerm]
  simp [Fin.rev_lt_rev]

/-- **The evaluation is unchanged by `q ↦ q⁻¹`**, as the quantum binomials are. -/
theorem moyEvaluation_invert (Γ : PlaneWeb) (N : ℕ) :
    LaurentPolynomial.invert (Γ.moyEvaluation N) = Γ.moyEvaluation N := by
  classical
  conv_rhs => rw [moyEvaluation_larger_first]
  rw [moyEvaluation, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [invert_T, colouringDegree, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine congrArg T (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [bichromeRotation_swap (Finset.mem_filter.1 hc).2, neg_neg]
  · rfl

/-- `Γ'` arises from `Γ` by a cycle move along the segments `C`, which form oriented cycles:
they are turned round, and their thickness `a` becomes `N - a`. -/
structure IsCycleMove (N : ℕ) (Γ Γ' : PlaneWeb) (C : Finset (Fin Γ.numEdges))
    (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges) : Prop where
  tail_eq : ∀ e, Γ'.tail (σ e) = if e ∈ C then Γ.head e else Γ.tail e
  head_eq : ∀ e, Γ'.head (σ e) = if e ∈ C then Γ.tail e else Γ.head e
  thickness_eq : ∀ e ∈ C, Γ.thickness e + Γ'.thickness (σ e) = N
  thickness_same : ∀ e, e ∉ C → Γ'.thickness (σ e) = Γ.thickness e
  cycle : ∀ p, (C.filter fun e => Γ.head e = p).card = (C.filter fun e => Γ.tail e = p).card ∧
    (C.filter fun e => Γ.head e = p).card ≤ 1

/-- The colouring after a cycle move: the turned segments carry the complementary colours. -/
def turned {Γ : PlaneWeb} (C : Finset (Fin Γ.numEdges)) (c : Fin Γ.numEdges → Finset (Fin N)) :
    Fin Γ.numEdges → Finset (Fin N) :=
  fun e => if e ∈ C then (c e)ᶜ else c e

/-- A colouring is the same as: at each point each colour comes in as often as it goes out, and
at most once. -/
theorem isColouring_iff_count (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) :
    Γ.IsColouring c ↔ (∀ e, (c e).card = Γ.thickness e) ∧ ∀ p i,
      (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ c e).card =
          (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ c e).card ∧
        (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ c e).card ≤ 1 := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, fun p i => ?_⟩
    have hle : (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ c e).card ≤ 1 ∧
        (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ c e).card ≤ 1 := by
      simp only [Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun a ha b hb => by_contra fun hab =>
          Finset.disjoint_left.1 (h₂ a b hab (ha.1.trans hb.1.symm)) ha.2 hb.2,
        fun a ha b hb => by_contra fun hab =>
          Finset.disjoint_left.1 (h₃ a b hab (ha.1.trans hb.1.symm)) ha.2 hb.2⟩
    refine ⟨?_, hle.1⟩
    have hpos : 0 < (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ c e).card ↔
        0 < (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ c e).card := by
      simpa [Finset.card_pos, Finset.Nonempty] using h₄ p i
    omega
  · rintro ⟨h₁, h⟩
    refine ⟨h₁, fun e e' he hp => Finset.disjoint_left.2 fun i hi hi' => he ?_,
      fun e e' he hp => Finset.disjoint_left.2 fun i hi hi' => he ?_, fun p i => ?_⟩
    · exact Finset.card_le_one.1 (h (Γ.head e) i).2 e (by simp [hi]) e' (by simp [hi', hp])
    · exact Finset.card_le_one.1 ((h (Γ.tail e) i).1 ▸ (h (Γ.tail e) i).2) e (by simp [hi]) e'
        (by simp [hi', hp])
    · have hpos : 0 < (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ c e).card ↔
          0 < (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ c e).card := by rw [(h p i).1]
      simpa [Finset.card_pos, Finset.Nonempty] using hpos

/-- At a point at most three segments come in or go out. -/
theorem card_head_add_card_tail_le (Γ : PlaneWeb) (p : ℝ × ℝ) :
    (Finset.univ.filter fun e => Γ.head e = p).card +
      (Finset.univ.filter fun e => Γ.tail e = p).card ≤ 3 := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun e _ h h' =>
    Γ.tail_ne_head e (h'.trans h.symm)), ← Finset.filter_or]
  by_cases hp : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
  · have h := Γ.degree p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    simp only [or_comm (a := Γ.head _ = p)]
    omega
  · rw [Finset.filter_false_of_mem fun e _ h => hp (h.elim (fun h => Or.inr ⟨e, h⟩)
      fun h => Or.inl ⟨e, h⟩)]
    simp

/-- A cycle move takes colourings to colourings. -/
theorem isColouring_turned {Γ Γ' : PlaneWeb} {C : Finset (Fin Γ.numEdges)}
    {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} (u : IsCycleMove N Γ Γ' C σ)
    (c : Fin Γ.numEdges → Finset (Fin N)) :
    Γ'.IsColouring (fun x => turned C c (σ.symm x)) ↔ Γ.IsColouring c := by
  classical
  rw [isColouring_iff_count, isColouring_iff_count]
  have hN : ∀ e, (c e).card ≤ N := fun e => by simpa using (c e).card_le_univ
  refine and_congr (σ.surjective.forall.trans (forall_congr' fun e => ?_))
    (forall₂_congr fun p i => ?_)
  · by_cases he : e ∈ C
    · have := u.thickness_eq e he
      have := hN e
      simp [turned, he, Finset.card_compl]
      omega
    · simp [turned, he, u.thickness_same e he]
  · have hsplit : ∀ (P : Fin Γ.numEdges → Prop) [DecidablePred P],
        (Finset.univ.filter P).card = (C.filter P).card + (Cᶜ.filter P).card := fun P _ => by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right),
        ← Finset.filter_union, Finset.union_compl]
    have hmap : ∀ (P : Fin Γ'.numEdges → Prop) [DecidablePred P],
        (Finset.univ.filter P).card = (Finset.univ.filter fun e => P (σ e)).card := fun P _ =>
      (Finset.card_equiv σ fun e => by simp).symm
    have hC : ∀ (f : Fin Γ.numEdges → ℝ × ℝ),
        (C.filter fun e => f e = p ∧ i ∈ c e).card + (C.filter fun e => f e = p ∧ i ∉ c e).card =
          (C.filter fun e => f e = p).card := fun f => by
      rw [← Finset.filter_filter, ← Finset.filter_filter,
        Finset.card_filter_add_card_filter_not]
    have hR : ∀ (f : Fin Γ.numEdges → ℝ × ℝ),
        (Cᶜ.filter fun e => f e = p ∧ i ∈ c e).card ≤ (Cᶜ.filter fun e => f e = p).card := fun f =>
      Finset.card_le_card fun e => by simp +contextual
    have e₁ : (Finset.univ.filter fun x => Γ'.head x = p ∧ i ∈ turned C c (σ.symm x)).card =
        (C.filter fun e => Γ.tail e = p ∧ i ∉ c e).card +
          (Cᶜ.filter fun e => Γ.head e = p ∧ i ∈ c e).card := by
      rw [hmap, hsplit]
      congr 2 <;> refine Finset.filter_congr fun e he => ?_ <;>
        simp_all [turned, u.head_eq]
    have e₂ : (Finset.univ.filter fun x => Γ'.tail x = p ∧ i ∈ turned C c (σ.symm x)).card =
        (C.filter fun e => Γ.head e = p ∧ i ∉ c e).card +
          (Cᶜ.filter fun e => Γ.tail e = p ∧ i ∈ c e).card := by
      rw [hmap, hsplit]
      congr 2 <;> refine Finset.filter_congr fun e he => ?_ <;>
        simp_all [turned, u.tail_eq]
    have hdeg := card_head_add_card_tail_le Γ p
    rw [hsplit, hsplit] at hdeg
    rw [e₁, e₂, hsplit, hsplit (fun e => Γ.tail e = p ∧ i ∈ c e)]
    have := hC Γ.head
    have := hC Γ.tail
    have := hR Γ.head
    have := hR Γ.tail
    have := u.cycle p
    omega

/-- A cycle move keeps the curves of every two colours, with their directions. -/
theorem bichromeRotation_turned {Γ Γ' : PlaneWeb} {C : Finset (Fin Γ.numEdges)}
    {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} (u : IsCycleMove N Γ Γ' C σ)
    (c : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Γ'.bichromeRotation (fun x => turned C c (σ.symm x)) i j = Γ.bichromeRotation c i j := by
  classical
  have hb : ∀ e, Γ'.IsBichrome (fun x => turned C c (σ.symm x)) i j (σ e) ↔
      Γ.IsBichrome c i j e := fun e => by
    by_cases he : e ∈ C <;> simp [IsBichrome, turned, he, not_iff_not]
  have hs : ∀ e, Γ'.bichromeSource (fun x => turned C c (σ.symm x)) i (σ e) =
        Γ.bichromeSource c i e ∧
      Γ'.bichromeTarget (fun x => turned C c (σ.symm x)) i (σ e) =
        Γ.bichromeTarget c i e := fun e => by
    by_cases he : e ∈ C <;> by_cases hi : i ∈ c e <;>
      simp [bichromeSource, bichromeTarget, turned, u.tail_eq, u.head_eq, he, hi]
  simp only [bichromeRotation, ← σ.sum_comp, σ.injective.ne_iff, hb, hs]

/-- **The cycle move**: turning cycles round and replacing their thicknesses `a` by `N - a` keeps
the evaluation. -/
theorem moyEvaluation_cycleMove {Γ Γ' : PlaneWeb} {C : Finset (Fin Γ.numEdges)}
    {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} (u : IsCycleMove N Γ Γ' C σ) :
    Γ'.moyEvaluation N = Γ.moyEvaluation N := by
  classical
  have hinv : ∀ c : Fin Γ.numEdges → Finset (Fin N), turned C (turned C c) = c := fun c =>
    funext fun e => by by_cases he : e ∈ C <;> simp [turned, he]
  rw [moyEvaluation, moyEvaluation]
  symm
  refine Finset.sum_nbij' (fun c x => turned C c (σ.symm x))
    (fun d => turned C fun e => d (σ e))
    (fun c hc => by simpa [colourings, isColouring_turned u] using hc)
    (fun d hd => ?_) (fun c _ => by simp [hinv]) (fun d _ => ?_) fun c _ => ?_
  · simp only [colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [← isColouring_turned u, hinv]
    simpa using hd
  · simp [hinv]
  · simp only [colouringDegree, bichromeRotation_turned u]

/-- A cycle move on a circle: a circle directed clockwise of thickness `N - k` has the value of an
anticlockwise one of thickness `k`. -/
theorem circleBack_value {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (circleBack l hl).moyEvaluation (k + l) = (circle k hk).moyEvaluation (k + l) := by
  refine moyEvaluation_cycleMove (C := Finset.univ) (σ := Fin.revPerm) ⟨fun e => ?_, fun e => ?_,
    fun e _ => rfl, fun e he => absurd (Finset.mem_univ e) he, fun p => ?_⟩
  · fin_cases e <;> simp [circle, circleBack]
  · fin_cases e <;> simp [circle, circleBack]
  · simp only [Finset.card_filter, Fin.sum_univ_three]
    by_cases h0 : p = (0, 0)
    · subst h0; simp [Prod.ext_iff]
    by_cases h1 : p = (2, 0)
    · subst h1; simp [Prod.ext_iff]
    by_cases h2 : p = (0, 2)
    · subst h2; simp [Prod.ext_iff]
    simp [Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- `Γ` is made of `Γ₁` and `Γ₂`, which have no point in common. -/
structure IsFarUnion (Γ Γ₁ Γ₂ : PlaneWeb)
    (σ : Fin Γ₁.numEdges ⊕ Fin Γ₂.numEdges ≃ Fin Γ.numEdges) : Prop where
  tail_eq : ∀ x, Γ.tail (σ x) = Sum.elim Γ₁.tail Γ₂.tail x
  head_eq : ∀ x, Γ.head (σ x) = Sum.elim Γ₁.head Γ₂.head x
  thickness_eq : ∀ x, Γ.thickness (σ x) = Sum.elim Γ₁.thickness Γ₂.thickness x
  far : ∀ p ∈ Γ₁.points, p ∉ Γ₂.points

variable {Γ Γ₁ Γ₂ : PlaneWeb} {σ : Fin Γ₁.numEdges ⊕ Fin Γ₂.numEdges ≃ Fin Γ.numEdges}

/-- **Far circles, and far webs, add**: the rotation number of a union of two parts without
common points is the sum of theirs. -/
theorem bichromeRotation_union (u : IsFarUnion Γ Γ₁ Γ₂ σ)
    (c : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Γ.bichromeRotation c i j = Γ₁.bichromeRotation (fun e => c (σ (.inl e))) i j +
      Γ₂.bichromeRotation (fun e => c (σ (.inr e))) i j := by
  classical
  have hl : ∀ e, Γ.bichromeSource c i (σ (.inl e)) =
      Γ₁.bichromeSource (fun e => c (σ (.inl e))) i e ∧ Γ.bichromeTarget c i (σ (.inl e)) =
      Γ₁.bichromeTarget (fun e => c (σ (.inl e))) i e := fun e => by
    simp [bichromeSource, bichromeTarget, u.tail_eq, u.head_eq]
  have hr : ∀ e, Γ.bichromeSource c i (σ (.inr e)) =
      Γ₂.bichromeSource (fun e => c (σ (.inr e))) i e ∧ Γ.bichromeTarget c i (σ (.inr e)) =
      Γ₂.bichromeTarget (fun e => c (σ (.inr e))) i e := fun e => by
    simp [bichromeSource, bichromeTarget, u.tail_eq, u.head_eq]
  have m₁ : ∀ e (d : Fin Γ₁.numEdges → Finset (Fin N)), Γ₁.bichromeSource d i e ∈ Γ₁.points ∧
      Γ₁.bichromeTarget d i e ∈ Γ₁.points := fun e d => by
    by_cases hi : i ∈ d e <;> simp [bichromeSource, bichromeTarget, hi, tail_mem_points,
      head_mem_points]
  have m₂ : ∀ e (d : Fin Γ₂.numEdges → Finset (Fin N)), Γ₂.bichromeSource d i e ∈ Γ₂.points ∧
      Γ₂.bichromeTarget d i e ∈ Γ₂.points := fun e d => by
    by_cases hi : i ∈ d e <;> simp [bichromeSource, bichromeTarget, hi, tail_mem_points,
      head_mem_points]
  have hb₁ : ∀ e, Γ.IsBichrome c i j (σ (.inl e)) ↔
      Γ₁.IsBichrome (fun e => c (σ (.inl e))) i j e := fun _ => Iff.rfl
  have hb₂ : ∀ e, Γ.IsBichrome c i j (σ (.inr e)) ↔
      Γ₂.IsBichrome (fun e => c (σ (.inr e))) i j e := fun _ => Iff.rfl
  simp only [bichromeRotation, ← σ.sum_comp, Fintype.sum_sum_type, σ.injective.ne_iff, ne_eq,
    Sum.inl.injEq, Sum.inr.injEq, hl, hr, hb₁, hb₂, Finset.sum_add_distrib]
  have z₁ : ∀ e e', ¬ Γ₁.bichromeTarget (fun e => c (σ (.inl e))) i e =
      Γ₂.bichromeSource (fun e => c (σ (.inr e))) i e' :=
    fun e e' he => u.far _ (m₁ e _).2 (he ▸ (m₂ e' _).1)
  have z₂ : ∀ e e', ¬ Γ₂.bichromeTarget (fun e => c (σ (.inr e))) i e =
      Γ₁.bichromeSource (fun e => c (σ (.inl e))) i e' :=
    fun e e' he => u.far _ (m₁ e' _).1 (he ▸ (m₂ e _).2)
  simp [z₁, z₂]

/-- A colouring of a union is one of both parts. -/
theorem isColouring_union (u : IsFarUnion Γ Γ₁ Γ₂ σ)
    (c : Fin Γ.numEdges → Finset (Fin N)) : Γ.IsColouring c ↔
      Γ₁.IsColouring (fun e => c (σ (.inl e))) ∧ Γ₂.IsColouring fun e => c (σ (.inr e)) := by
  have f₁ : ∀ e e', Γ₁.head e ≠ Γ₂.head e' ∧ Γ₁.tail e ≠ Γ₂.tail e' ∧
      Γ₁.head e ≠ Γ₂.tail e' ∧ Γ₁.tail e ≠ Γ₂.head e' := fun e e' =>
    ⟨fun h => u.far _ (Γ₁.head_mem_points e) (h ▸ Γ₂.head_mem_points e'),
      fun h => u.far _ (Γ₁.tail_mem_points e) (h ▸ Γ₂.tail_mem_points e'),
      fun h => u.far _ (Γ₁.head_mem_points e) (h ▸ Γ₂.tail_mem_points e'),
      fun h => u.far _ (Γ₁.tail_mem_points e) (h ▸ Γ₂.head_mem_points e')⟩
  simp only [IsColouring, σ.surjective.forall, σ.surjective.exists, Sum.forall, Sum.exists,
    u.tail_eq, u.head_eq, u.thickness_eq, Sum.elim_inl, Sum.elim_inr, σ.injective.ne_iff, ne_eq,
    Sum.inl.injEq, Sum.inr.injEq]
  constructor
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨d, d'⟩, f⟩
    refine ⟨⟨a, fun e e' => (b e).1 e', fun e e' => (d e).1 e', fun p i => ?_⟩,
      a', fun e e' => (b' e).2 e', fun e e' => (d' e).2 e', fun p i => ?_⟩
    · constructor <;> rintro ⟨e, rfl, hi⟩
      · exact ((f _ i).1 (Or.inl ⟨e, rfl, hi⟩)).resolve_right
          fun ⟨e', he, _⟩ => (f₁ e e').2.2.1 he.symm
      · exact ((f _ i).2 (Or.inl ⟨e, rfl, hi⟩)).resolve_right
          fun ⟨e', he, _⟩ => (f₁ e e').2.2.2 he.symm
    · constructor <;> rintro ⟨e, rfl, hi⟩
      · exact ((f _ i).1 (Or.inr ⟨e, rfl, hi⟩)).resolve_left
          fun ⟨e', he, _⟩ => (f₁ e' e).2.2.2 he
      · exact ((f _ i).2 (Or.inr ⟨e, rfl, hi⟩)).resolve_left
          fun ⟨e', he, _⟩ => (f₁ e' e).2.2.1 he
  · rintro ⟨⟨a, b, d, f⟩, a', b', d', f'⟩
    refine ⟨⟨a, a'⟩,
      ⟨fun e => ⟨b e, fun e' _ h => absurd h (f₁ e e').1⟩,
        fun e => ⟨fun e' _ h => absurd h.symm (f₁ e' e).1, b' e⟩⟩,
      ⟨fun e => ⟨d e, fun e' _ h => absurd h (f₁ e e').2.1⟩,
        fun e => ⟨fun e' _ h => absurd h.symm (f₁ e' e).2.1, d' e⟩⟩, fun p i => ?_⟩
    exact or_congr (f p i) (f' p i)

/-- **The evaluation is multiplicative** on parts without common points. -/
theorem moyEvaluation_union (u : IsFarUnion Γ Γ₁ Γ₂ σ) (N : ℕ) :
    Γ.moyEvaluation N = Γ₁.moyEvaluation N * Γ₂.moyEvaluation N := by
  classical
  rw [moyEvaluation, moyEvaluation, moyEvaluation, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv ((Equiv.arrowCongr σ.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) (fun c => ?_) fun c _ => ?_
  · simp [colourings, isColouring_union u]
    rfl
  · rw [← T_add]
    congr 1
    simp only [colouringDegree, bichromeRotation_union u, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl

/-- A web is the union of itself and the empty web. -/
theorem isFarUnion_empty (Γ : PlaneWeb) : IsFarUnion Γ Γ PlaneWeb.empty
    (@Equiv.sumEmpty (Fin Γ.numEdges) (Fin PlaneWeb.empty.numEdges) Fin.isEmpty) where
  tail_eq x := by rcases x with e | e; exacts [rfl, Fin.elim0 e]
  head_eq x := by rcases x with e | e; exacts [rfl, Fin.elim0 e]
  thickness_eq x := by rcases x with e | e; exacts [rfl, Fin.elim0 e]
  far p _ := by simp [points, PlaneWeb.empty]

/-- **Subdividing segments keeps the rotation numbers.** -/
theorem bichromeRotation_subdivision {Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
    (c : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Γ'.bichromeRotation (c ∘ parent) i j = Γ.bichromeRotation c i j :=
  h.bichromeRotation_pullback c i j

/-- What a set of colours adds to the degree of a circle. -/
def circleDegree (S : Finset (Fin N)) : ℤ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then circlePair S i j else 0

/-- An old set of colours gains one for each colour it has when a colour above all is added. -/
theorem circleDegree_map (U : Finset (Fin N)) :
    circleDegree (U.map Fin.castSuccEmb) = circleDegree U + U.card := by
  simp only [circleDegree, Fin.sum_univ_castSucc]
  simp [circlePair, Finset.sum_add_distrib, Fin.castSucc_ne_last,
    fun x : Fin N => (Fin.castSucc_lt_last x).not_gt]

/-- A set with the new colour loses one for each colour it has not. -/
theorem circleDegree_insert (U : Finset (Fin N)) :
    circleDegree (insert (Fin.last N) (U.map Fin.castSuccEmb)) =
      circleDegree U - ((N : ℤ) - U.card) := by
  simp only [circleDegree, Fin.sum_univ_castSucc]
  have h : ∀ x : Fin N, (if x ∈ U then (0 : ℤ) else -1) = (if x ∈ U then 1 else 0) - 1 :=
    fun x => by by_cases hx : x ∈ U <;> simp [hx]
  simp [circlePair, Finset.sum_add_distrib, Fin.castSucc_ne_last,
    fun x : Fin N => (Fin.castSucc_lt_last x).not_gt, h]
  ring

/-- **The circles give the Gaussian binomials**: their values obey the balanced Pascal rule, which
with the circles of thickness `1` and `N` fixes the value `[N choose k]` of every circle. -/
theorem circle_value_pascal (N k : ℕ) (hk : 0 < k) :
    (circle (k + 1) k.succ_pos).moyEvaluation (N + 1) =
      T ((k : ℤ) + 1) * (circle (k + 1) k.succ_pos).moyEvaluation N +
        T ((k : ℤ) - N) * (circle k hk).moyEvaluation N := by
  have hv : ∀ (n l : ℕ) (hl : 0 < l), (circle l hl).moyEvaluation n =
      ∑ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin n)), T (circleDegree S) :=
    fun n l hl => circle_value hl
  have hlast : ∀ V : Finset (Fin N), Fin.last N ∉ V.map Fin.castSuccEmb := fun V => by
    simp [Fin.castSucc_ne_last]
  have hsplit : Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (N + 1))) =
      (Finset.powersetCard (k + 1) Finset.univ).map
          (Finset.mapEmbedding (Fin.castSuccEmb (n := N))).toEmbedding ∪
        ((Finset.powersetCard k Finset.univ).map
          (Finset.mapEmbedding (Fin.castSuccEmb (n := N))).toEmbedding).image
            (insert (Fin.last N)) := by
    rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert, Finset.powersetCard_succ_insert (hlast _),
      Finset.powersetCard_map, Finset.powersetCard_map]
  rw [hv, hv, hv, hsplit, Finset.sum_union, Finset.mul_sum, Finset.mul_sum, Finset.sum_map,
    Finset.sum_image, Finset.sum_map]
  · simp only [← T_add, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      circleDegree_map, circleDegree_insert]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun U hU => congrArg T ?_)
      (Finset.sum_congr rfl fun U hU => congrArg T ?_) <;>
    · rw [(Finset.mem_powersetCard.1 hU).2]
      push_cast
      ring
  · intro S hS S' hS' h
    obtain ⟨U, -, rfl⟩ := Finset.mem_map.1 hS
    obtain ⟨U', -, rfl⟩ := Finset.mem_map.1 hS'
    have := congrArg (fun V => V.erase (Fin.last N)) h
    simpa [Finset.erase_insert (hlast _)] using this
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨U, -, rfl⟩ := Finset.mem_map.1 hS
    obtain ⟨V, -, hV⟩ := Finset.mem_image.1 hS'
    exact hlast U (Eq.subst (motive := fun S => Fin.last N ∈ S) hV (Finset.mem_insert_self _ _))

/-- **The value of a circle is `[N choose k]`**: multiplied by the numerators of `[1]`, …, `[k]`
it gives those of `[N]`, …, `[N - k + 1]`. -/
theorem circle_value_choose (N k : ℕ) (hk : 0 < k) :
    (circle k hk).moyEvaluation N *
        (∏ t ∈ Finset.range k, (T ((t : ℤ) + 1) - T (-((t : ℤ) + 1)))) =
      ∏ t ∈ Finset.range k, (T ((N : ℤ) - t) - T ((t : ℤ) - N)) := by
  induction N generalizing k with
  | zero =>
    rw [thick_value _ 0 0 hk, zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp)).symm
  | succ N ih =>
    obtain _ | _ | k := k
    · exact absurd hk (lt_irrefl 0)
    · rw [circle_value_one, Finset.prod_range_one, Finset.prod_range_one, Finset.sum_mul]
      have h : ∀ i : ℕ, (T ((N : ℤ) + 1 - 1 - 2 * i) : LaurentPolynomial ℤ) * (T 1 - T (-1)) =
          (fun i : ℕ => T ((N : ℤ) + 1 - 2 * i)) i -
            (fun i : ℕ => T ((N : ℤ) + 1 - 2 * i)) (i + 1) := fun i => by
        rw [mul_sub, ← T_add, ← T_add]
        push_cast
        ring_nf
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, sub_zero, h]
      refine (Fin.sum_univ_eq_sum_range
        (fun i : ℕ => (T ((N : ℤ) + 1 - 2 * (i : ℤ)) : LaurentPolynomial ℤ) -
          T ((N : ℤ) + 1 - 2 * ((i : ℤ) + 1))) (N + 1)).trans ?_
      have ht := Finset.sum_range_sub'
        (fun i : ℕ => (T ((N : ℤ) + 1 - 2 * (i : ℤ)) : LaurentPolynomial ℤ)) (N + 1)
      push_cast at ht
      rw [ht]
      ring_nf
    · rw [circle_value_pascal N (k + 1) k.succ_pos, add_mul, mul_assoc, mul_assoc, ih,
        Finset.prod_range_succ (fun t : ℕ => T ((t : ℤ) + 1) - T (-((t : ℤ) + 1))) (k + 1),
        ← mul_assoc ((circle (k + 1) k.succ_pos).moyEvaluation N), ih,
        Finset.prod_range_succ' (fun t : ℕ => T (((N + 1 : ℕ) : ℤ) - t) -
          T ((t : ℤ) - ((N + 1 : ℕ) : ℤ))) (k + 1),
        Finset.prod_range_succ (fun t : ℕ => T ((N : ℤ) - t) - T ((t : ℤ) - N)) (k + 1)]
      push_cast
      simp only [add_sub_add_right_eq_sub, sub_zero, zero_sub]
      set P : LaurentPolynomial ℤ :=
        ∏ t ∈ Finset.range (k + 1), (T ((N : ℤ) - t) - T ((t : ℤ) - N))
      have e : (T ((k : ℤ) + 1 + 1) : LaurentPolynomial ℤ) * (T ((N : ℤ) - (k + 1)) - T ((k : ℤ) + 1 - N)) +
          T ((k : ℤ) + 1 - N) * (T ((k : ℤ) + 1 + 1) - T (-((k : ℤ) + 1 + 1))) =
          T ((N : ℤ) + 1) - T (-((N : ℤ) + 1)) := by
        simp only [mul_sub, ← T_add]
        ring_nf
      linear_combination P * e

open Brick in
/-- **The digon relation for every thickness**: changes of the height by `δ * m` and then by `δ`
between one pair of columns, merged to one edge, cost the quantum integer `[m + 1]`. -/
theorem moyEvaluation_digon {H : ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m) :
    (web H).moyEvaluation N = (web (merged H i j)).moyEvaluation N *
      ∑ t ∈ Finset.range (m + 1), T (δ * (2 * (t : ℤ) - m)) :=
  moyEvaluation_merged hc

open Brick in
/-- **The associativity relation**: two edges that both split off from, or both join, the edge
between two columns may change their order. -/
theorem moyEvaluation_associativity {H : ℤ × ℤ →₀ ℤ} {i j : ℤ} (hc : CanSlide H i j) :
    (web (slid H i j)).moyEvaluation N = (web H).moyEvaluation N :=
  moyEvaluation_slid hc

open Brick in
/-- The associativity relation speaks of different webs: here it moves a split of the column `0`
past one on its left. -/
theorem exists_canSlide_slid_ne : ∃ H : ℤ × ℤ →₀ ℤ, CanSlide H 0 0 ∧ slid H 0 0 ≠ H ∧
    H (-1, 2) ≠ H (-1, 1) := by
  refine ⟨Finsupp.single (0, 1) 1 + Finsupp.single (0, 2) 1 + Finsupp.single (-1, 1) 2 +
    Finsupp.single (-1, 2) 1, ⟨?_, ?_, ?_⟩, fun h => ?_, ?_⟩
  · simp
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)
  · simpa [slid, copyValue_apply] using DFunLike.congr_fun h (0, 1)
  · simp

/-- The numerator of the quantum integer of a switch. -/
theorem T_sub_T_mul_switchWeight (n : ℕ) :
    (T 1 - T (-1)) * Brick.switchWeight n = T (n : ℤ) - T (-(n : ℤ)) := by
  have ht := Finset.sum_range_sub'
    (fun i : ℕ => (T ((n : ℤ) - 2 * (i : ℤ)) : LaurentPolynomial ℤ)) n
  rw [Brick.switchWeight, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans (ht.trans ?_)
  · rw [sub_mul, ← T_add, ← T_add]
    push_cast
    ring_nf
  · push_cast
    ring_nf

open Brick in
/-- **The square relation for strands of any thicknesses**: for every difference `d` of the strands
the two squares differ by `[d] = (q ^ d - q ^ -d) / (q - q⁻¹)` times the web without them. -/
theorem moyEvaluation_square_int {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (hw : IsSwitchWindow N H p)
    (hl : H (lowerRight p) < H p) (hr : H (lowerLeft p) - H p < N) {d : ℤ}
    (hd : d = (H (lowerLeft p) - H p) - (H p - H (lowerRight p))) :
    (T 1 - T (-1)) * ((web (H + Finsupp.single p 1)).moyEvaluation N -
        (web (H + Finsupp.single p (-1))).moyEvaluation N) =
      (T d - T (-d)) * (web H).moyEvaluation N := by
  have h := hw.moyEvaluation_switch hl hr (n := d.toNat) (m := (-d).toNat) (by omega) (by omega)
  have e : (T (d.toNat : ℤ) - T (-(d.toNat : ℤ))) -
      (T ((-d).toNat : ℤ) - T (-((-d).toNat : ℤ))) = (T d - T (-d) : LaurentPolynomial ℤ) := by
    rcases le_total 0 d with hd0 | hd0
    · rw [Int.toNat_of_nonneg hd0, Int.toNat_of_nonpos (by omega)]
      simp
    · rw [Int.toNat_of_nonpos hd0, Int.toNat_of_nonneg (show 0 ≤ -d by omega)]
      simp
  rw [← T_sub_T_mul_switchWeight, ← T_sub_T_mul_switchWeight] at e
  rw [← e]
  linear_combination (T 1 - T (-1) : LaurentPolynomial ℤ) * h

open Brick in
/-- The square relation where the right strand is empty or the left one is full: one square is
absent, the other is `[d]` times the web without it. -/
theorem moyEvaluation_square_edge {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (hw : IsSwitchWindow N H p)
    (hv : ¬ (H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N)) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p))) :
    (T 1 - T (-1)) * (web (H + Finsupp.single p 1)).moyEvaluation N =
      (T (n : ℤ) - T (-(n : ℤ))) * (web H).moyEvaluation N := by
  rw [hw.moyEvaluation_switch_empty hv hn, ← mul_assoc, T_sub_T_mul_switchWeight]

open Brick in
/-- There are squares for strands of thicknesses `2` and `1`, with difference `1`, among `3`
colours. -/
theorem exists_square : ∃ H : ℤ × ℤ →₀ ℤ, IsSwitchWindow 3 H (0, 0) ∧
    H (lowerRight (0, 0)) < H (0, 0) ∧ H (lowerLeft (0, 0)) - H (0, 0) < 3 ∧
    (H (lowerLeft (0, 0)) - H (0, 0)) - (H (0, 0) - H (lowerRight (0, 0))) = 1 := by
  refine ⟨Finsupp.single (-1, 0) 2 + Finsupp.single (-1, 1) 2 + Finsupp.single (1, -1) (-1) +
    Finsupp.single (1, 0) (-1), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [below, above, lowerLeft, upperLeft, lowerRight, upperRight,
      Prod.ext_iff]

/-- A digon with sides of thicknesses `k` and `l` and an edge of thickness `k + l` going back
round. -/
abbrev digonWith (k l : ℕ) (hk : 0 < k) (hl : 0 < l) : PlaneWeb where
  numEdges := 6
  tail := digon.tail
  head := digon.head
  thickness := ![k, k, l, l, k + l, k + l]
  thickness_pos e := by fin_cases e <;> simp [hk, hl]
  tail_ne_head := digon.tail_ne_head
  meet := digon.meet
  degree := digon.degree
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_six]
    by_cases h0 : p = (0, 0)
    · subst h0; simp [Prod.ext_iff]
    by_cases h1 : p = (-1, 1)
    · subst h1; simp [Prod.ext_iff]
    by_cases h2 : p = (1, 1)
    · subst h2; simp [Prod.ext_iff]
    by_cases h3 : p = (0, 2)
    · subst h3; simp [Prod.ext_iff]
    by_cases h4 : p = (3, 1)
    · subst h4; simp [Prod.ext_iff]
    simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

/-- The colouring of a digon by a set for each side. -/
abbrev digonSets (A B : Finset (Fin N)) : Fin 6 → Finset (Fin N) :=
  ![A, A, B, B, A ∪ B, A ∪ B]

/-- A colouring of a digon is two disjoint sets of the thicknesses of its sides. -/
theorem digonWith_isColouring_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (c : Fin 6 → Finset (Fin N)) : (digonWith k l hk hl).IsColouring c ↔
      ∃ A B, A.card = k ∧ B.card = l ∧ Disjoint A B ∧ c = digonSets A B := by
  constructor
  · rintro ⟨hcard, -, htail, hflow⟩
    obtain ⟨h1, h3, h5, h4⟩ := digon_flow_constant hflow
    refine ⟨c 0, c 2, hcard 0, hcard 2, htail (0 : Fin 6) (2 : Fin 6) (fun h => absurd (congrArg Fin.val h) (by simp)) rfl, funext fun e => ?_⟩
    fin_cases e <;> simp [h1, h3, h5, h4]
  · rintro ⟨A, B, hA, hB, hAB, rfl⟩
    refine ⟨fun e => ?_, fun e e' he h => ?_, fun e e' he h => ?_, fun p i => ?_⟩
    · fin_cases e <;> simp [hA, hB, Finset.card_union_of_disjoint hAB]
    · fin_cases e <;> fin_cases e' <;> simp [Prod.ext_iff] at he h ⊢ <;> norm_num at h <;>
        simp [hAB, hAB.symm]
    · fin_cases e <;> fin_cases e' <;> simp [Prod.ext_iff] at he h ⊢ <;> norm_num at h <;>
        simp [hAB, hAB.symm]
    · simp [Fin.exists_fin_succ]
      tauto

/-- Both sides of a digon and its thick edge turn clockwise. -/
theorem digonWith_rotation {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {A B : Finset (Fin N)}
    (h : Disjoint A B) (i j : Fin N) :
    (digonWith k l hk hl).bichromeRotation (digonSets A B) i j =
      -circlePair (A ∪ B) i j -
        if i ∈ A ∪ B ∧ j ∈ A ∪ B then circlePair A i j else 0 := by
  have di : i ∈ A → i ∉ B := fun hi => Finset.disjoint_left.1 h hi
  have dj : j ∈ A → j ∉ B := fun hj => Finset.disjoint_left.1 h hj
  show (∑ e : Fin 6, ∑ e' : Fin 6, _) = _
  simp only [Fin.sum_univ_six]
  by_cases hi : i ∈ A <;> by_cases hi' : i ∈ B <;> by_cases hj : j ∈ A <;>
    by_cases hj' : j ∈ B <;>
    first
      | exact absurd hi' (di hi)
      | exact absurd hj' (dj hj)
      | (simp [circlePair, PlaneWeb.IsBichrome, PlaneWeb.bichromeSource, PlaneWeb.bichromeTarget,
          passage, PointsDown, planeCross, Prod.ext_iff, hi, hi', hj, hj'] <;> norm_num)

/-- What the choice of `A` within `S` adds to the degree. -/
def withinDegree (S A : Finset (Fin N)) : ℤ :=
  ∑ i, ∑ j, if i < j ∧ i ∈ S ∧ j ∈ S then circlePair A i j else 0

/-- The sets within `S` weigh as the sets of a circle among `|S|` colours. -/
theorem sum_withinDegree {k n : ℕ} (hk : 0 < k) (S : Finset (Fin N)) (hS : S.card = n) :
    ∑ A ∈ Finset.powersetCard k S, (T (-withinDegree S A) : LaurentPolynomial ℤ) =
      (circle k hk).moyEvaluation n := by
  rw [← moyEvaluation_invert, circle_value, map_sum]
  set e := S.orderEmbOfFin hS
  have hmap : Finset.univ.map e.toEmbedding = S := Finset.map_orderEmbOfFin_univ S hS
  conv_lhs => rw [← hmap, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [invert_T]
  congr 2
  have hsplit : withinDegree (Finset.univ.map e.toEmbedding) (U.map e.toEmbedding) =
      ∑ i ∈ Finset.univ.map e.toEmbedding, ∑ j ∈ Finset.univ.map e.toEmbedding,
        if i < j then circlePair (U.map e.toEmbedding) i j else 0 := by
    rw [withinDegree, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e.toEmbedding))
      fun x _ hx => Finset.sum_eq_zero fun y _ => if_neg fun h => hx h.2.1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e.toEmbedding))
      fun x _ hx => if_neg fun h => hx h.2.2]
    exact Finset.sum_congr rfl fun j hj => by simp only [hi, hj, and_true]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  rw [hsplit, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [circlePair, e.lt_iff_lt]

/-- **The digon relation for sides of any thicknesses**, on a digon that is closed up: it is
`[k + l choose k]` times a circle of thickness `k + l`. -/
theorem digonWith_value {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (N : ℕ) :
    (digonWith k l hk hl).moyEvaluation N =
      (circle k hk).moyEvaluation (k + l) *
        (circle (k + l) (by omega)).moyEvaluation N := by
  classical
  have hset : (digonWith k l hk hl).colourings N =
      ((Finset.powersetCard (k + l) (Finset.univ : Finset (Fin N))).sigma
        fun S => Finset.powersetCard k S).image fun x => digonSets x.2 (x.1 \ x.2) := by
    ext c
    simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and,
      digonWith_isColouring_iff, Finset.mem_image, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, Sigma.exists]
    constructor
    · rintro ⟨A, B, hA, hB, hAB, rfl⟩
      exact ⟨A ∪ B, A, ⟨by rw [Finset.card_union_of_disjoint hAB, hA, hB],
        Finset.subset_union_left, hA⟩, by rw [Finset.union_sdiff_cancel_left hAB]⟩
    · rintro ⟨S, A, ⟨hS, hsub, hA⟩, rfl⟩
      exact ⟨A, S \ A, hA, by rw [Finset.card_sdiff_of_subset hsub, hS, hA]; omega,
        Finset.disjoint_sdiff, rfl⟩
  rw [moyEvaluation, hset, Finset.sum_image, Finset.sum_sigma]
  · conv_rhs => rw [← moyEvaluation_invert (circle (k + l) (by omega)),
      circle_value (show 0 < k + l by omega), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← sum_withinDegree hk S (Finset.mem_powersetCard.1 hS).2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [invert_T, ← T_add]
    congr 1
    have hu : A ∪ S \ A = S := Finset.union_sdiff_of_subset (Finset.mem_powersetCard.1 hA).1
    simp only [colouringDegree, withinDegree, digonWith_rotation hk hl Finset.disjoint_sdiff, hu,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j <;> simp [hij]
    ring
  · rintro ⟨S, A⟩ hx ⟨S', A'⟩ hx' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powersetCard] at hx hx'
    have h0 := congrFun h 0
    have h4 := congrFun h 4
    simp [Finset.union_sdiff_of_subset hx.2.1, Finset.union_sdiff_of_subset hx'.2.1] at h0 h4
    subst h0 h4
    rfl

/-- The value of a digon with its quantum factorials cleared: those of `k` and `l` give the
product of `[N]`, …, `[N - k - l + 1]`. -/
theorem digonWith_value_choose {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (N : ℕ) :
    (digonWith k l hk hl).moyEvaluation N *
        ((∏ t ∈ Finset.range k, (T ((t : ℤ) + 1) - T (-((t : ℤ) + 1)))) *
          ∏ t ∈ Finset.range l, (T ((t : ℤ) + 1) - T (-((t : ℤ) + 1)))) =
      ∏ t ∈ Finset.range (k + l), (T ((N : ℤ) - t) - T ((t : ℤ) - N)) := by
  have h : (circle k hk).moyEvaluation (k + l) *
      ((∏ t ∈ Finset.range k, (T ((t : ℤ) + 1) - T (-((t : ℤ) + 1)))) *
        ∏ t ∈ Finset.range l, (T ((t : ℤ) + 1) - T (-((t : ℤ) + 1)))) =
      ∏ t ∈ Finset.range (k + l), (T ((t : ℤ) + 1) - T (-((t : ℤ) + 1))) := by
    rw [← mul_assoc, circle_value_choose, add_comm k l, Finset.prod_range_add, mul_comm,
      ← Finset.prod_range_reflect _ k]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    have := Finset.mem_range.1 ht
    congr 2 <;> ·
      push_cast [Nat.cast_sub (show t ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega)]
      ring
  rw [digonWith_value hk hl, mul_comm ((circle k hk).moyEvaluation (k + l)), mul_assoc, h,
    circle_value_choose]

end Laws

end MOYEvaluationSanity

end GlFoam
