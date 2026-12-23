import Canon.BordismPresentation.StringNet.Orientation
import Canon.Lemmas.Knot.DiscShrink
import Canon.Other.Proofs.QuantumInvariant.StringNet.SlicedNet
import Mathlib.Topology.UrysohnsLemma

/-!
# Room below a sliced picture

Near the bottom of the square a sliced picture consists of straight strands that end at evenly
spaced points. So the square can be stretched near its bottom in such a way that the picture is
squeezed into the upper half and continued by vertical strands.

## Main results

* `Links5.StringNet.exists_collar`: the homeomorphism of the square.
-/

open Set
open CategoryTheory MonoidalCategory

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (openUnitSquare)
open Canon (TangleEnd)
open Canon.StringNet (SlicedNet)
open Canon.StringNet.SlicedNet

universe v u

namespace Collar

/-- A continuous function on the line that fixes the numbers outside the unit interval is onto. -/
theorem surjective_of_eq_outside {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ y ∉ Ioo (0 : ℝ) 1, f y = y) : Function.Surjective f := fun v => by
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · have h1 := intermediate_value_Icc zero_le_one hf.continuousOn
    rw [h 0 (by simp), h 1 (by simp)] at h1
    obtain ⟨y, -, hy⟩ := h1 (Ioo_subset_Icc_self hv)
    exact ⟨y, hy⟩
  · exact ⟨v, h v hv⟩

/-- A Lipschitz function that vanishes outside the unit interval and has given values near the
points of a line. -/
theorem exists_slopes {n : ℕ} (c : Fin n → ℝ) : ∃ (s : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧
    (∀ x y, |s x - s y| ≤ K * |x - y|) ∧ (∀ x ∉ Ioo (0 : ℝ) 1, s x = 0) ∧
      ∀ (i : Fin n) (x : ℝ), K * |x - abscissa n i| ≤ |c i| → s x = c i := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let T : Fin n → ℝ → ℝ := fun i x => max 0 (min 1 (2 - 4 * ((n + 1) * |x - abscissa n i|)))
  have hT0 : ∀ (i : Fin n) (x : ℝ), 1 / 2 ≤ (n + 1) * |x - abscissa n i| → T i x = 0 := fun i x h =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hT1 : ∀ (i : Fin n) (x : ℝ), (n + 1) * |x - abscissa n i| ≤ 1 / 4 → T i x = 1 := by
    intro i x h
    rw [show T i x = max 0 (min 1 _) from rfl, min_eq_left (by linarith)]
    exact max_eq_right zero_le_one
  have hab : ∀ i : Fin n, ∀ x, (n + 1) * |x - abscissa n i| = |(n + 1) * x - (i + 1)| := by
    intro i x
    rw [abscissa, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
    congr 1
    field_simp
  have hlip : ∀ i x y, |T i x - T i y| ≤ 4 * (n + 1) * |x - y| := fun i x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [show 2 - 4 * ((n + 1) * |x - abscissa n i|) - (2 - 4 * ((n + 1) * |y - abscissa n i|)) =
      4 * (n + 1) * (|y - abscissa n i| - |x - abscissa n i|) by ring, abs_mul,
      abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans_eq ?_) (by positivity)
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
  refine ⟨fun x => ∑ i, c i * T i x, 4 * (n + 1) * ∑ i, |c i|, by positivity, fun x y => ?_,
    fun x hx => Finset.sum_eq_zero fun i _ => ?_, fun i x hx => ?_⟩
  · rw [← Finset.sum_sub_distrib, mul_right_comm, mul_comm _ (∑ i, |c i|), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hlip i x y) (abs_nonneg _)
  · rw [hT0 i x ?_, mul_zero]
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [hab]
    by_cases h : 0 < x
    · refine le_trans ?_ (le_abs_self _)
      have : 1 ≤ x := not_lt.1 fun h' => hx ⟨h, h'⟩
      nlinarith
    · refine le_trans ?_ (neg_le_abs _)
      nlinarith [not_lt.1 h]
  · have hA : |c i| ≤ ∑ j, |c j| :=
      Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rcases (abs_nonneg (c i) |>.trans hA).eq_or_lt with h0 | h0
    · have hc : ∀ j, c j = 0 := fun j => abs_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).1 h0.symm j (Finset.mem_univ j))
      simp [hc]
    · have hx' : (n + 1) * |x - abscissa n i| ≤ 1 / 4 := by
        by_contra h
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 h) h0]
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h).trans
        (by rw [hT1 i x hx', mul_one])
      rw [hT0 j x ?_, mul_zero]
      rw [hab] at hx' ⊢
      have hij : (1 : ℝ) ≤ |(i : ℝ) - j| := by
        have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 fun h => hj (Fin.ext (by
          exact_mod_cast h.symm)))
        exact_mod_cast this
      have := abs_sub_abs_le_abs_sub ((i : ℝ) - j) ((i + 1) - (n + 1) * x)
      rw [show (i : ℝ) - j - (i + 1 - (n + 1) * x) = (n + 1) * x - (j + 1) by ring,
        abs_sub_comm ((i : ℝ) + 1)] at this
      linarith

/-- **Stretching the bottom of the square.**  The points at the height `1 / 4` or more over `A` are
squeezed into the upper half. Straight strands that end at evenly spaced points of the bottom are
squeezed too, and are continued by vertical strands. -/
theorem exists_stretch {n : ℕ} (c : Fin n → ℝ) {A : Set ℝ} (hA : IsClosed A)
    (hA1 : A ⊆ Ioo (0 : ℝ) 1) : ∃ (κ : ℂ ≃ₜ ℂ) (k : ℝ), 0 < k ∧ k ≤ 1 / 5 ∧
      (∀ z ∉ openUnitSquare, κ z = z) ∧
      (∀ x ∈ A, ∀ y ∈ Icc (1 / 4 : ℝ) 1, κ ⟨x, y⟩ = squeeze ⟨x, y⟩) ∧
      ∀ (i : Fin n), ∀ u ∈ Icc (-1 : ℝ) 1, abscissa n i + c i * max u (k * (1 + u)) ∈ A →
        κ ⟨abscissa n i + c i * max u (k * (1 + u)), max u (k * (1 + u))⟩ =
          ⟨abscissa n i + c i * max u 0, (1 + u) / 2⟩ := by
  obtain ⟨s, K, hK, hs, hs0, hsc⟩ := exists_slopes c
  obtain ⟨lam, hlam, hlam0, hlam1⟩ : ∃ f : C(ℝ, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ Ioo (0 : ℝ) 1, f x = 0) ∧ ∀ x ∈ A, f x = 1 := by
    obtain ⟨f, h0, h1, h⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl hA
      (disjoint_compl_left_iff_subset.2 hA1)
    exact ⟨f, h, fun x hx => h0 hx, fun x hx => h1 hx⟩
  let k : ℝ := 1 / (5 * (1 + K))
  have hk : 0 < k := by positivity
  have hk5 : k ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hkK : k * K ≤ 1 / 5 := by
    rw [show k * K = K / (5 * (1 + K)) by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsc' : Continuous s :=
    (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x y => hs x y).continuous
  obtain ⟨m, hm, hmk⟩ : ∃ m : ℝ, 5 / 2 ≤ m ∧ m * (2 * k) = 1 := by
    refine ⟨1 / (2 * k), ?_, by field_simp⟩
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the heights are stretched over `A`
  let R : ℝ → ℝ := fun y => max y (min ((1 + y) / 2) (m * y))
  let F : ℝ × ℝ → ℝ := fun p => (1 - lam p.1) * p.2 + lam p.1 * R p.2
  have hR : ∀ y ∉ Ioo (0 : ℝ) 1, R y = y := fun y hy => max_eq_left (by
    by_cases h : 0 < y
    · exact (min_le_left _ _).trans (by linarith [not_lt.1 fun h' => hy ⟨h, h'⟩])
    · exact (min_le_right _ _).trans (by nlinarith))
  have hRm : ∀ y y', y < y' → (y' - y) / 2 ≤ R y' - R y := fun y y' hy => by
    have h1 : (5 / 2) * (y' - y) ≤ m * y' - m * y := by nlinarith
    simp only [R]
    rcases max_cases y (min ((1 + y) / 2) (m * y)) with h | h <;>
      rcases max_cases y' (min ((1 + y') / 2) (m * y')) with h' | h' <;>
      rcases min_cases ((1 + y) / 2) (m * y) with g | g <;>
      rcases min_cases ((1 + y') / 2) (m * y') with g' | g' <;> linarith [h.1, h'.1, g.1, g'.1]
  have hF0 : ∀ x y, y ∉ Ioo (0 : ℝ) 1 → F (x, y) = y := fun x y hy => by
    simp only [F, hR y hy]
    ring
  have hFc : Continuous F := by fun_prop
  have hFm : ∀ x, StrictMono fun y => F (x, y) := fun x y y' hy => by
    have h1 := hRm y y' hy
    have h2 := hlam x
    simp only [F]
    nlinarith [h2.1, h2.2]
  let V := Knot.fibreHomeo F hFc hFm fun x =>
    surjective_of_eq_outside (hFc.comp (Continuous.prodMk_right x)) (hF0 x)
  -- the strands are moved sideways
  let e : ℝ → ℝ := fun h => min 0 (max (2 * h - 1) 0 - max (2 * h - 1) (k * (2 * h)))
  have he : ∀ h, |e h| ≤ 2 * k := fun h => by
    have h0 := le_max_left (2 * h - 1) 0
    have h0' := le_max_right (2 * h - 1) 0
    have h1 : max (2 * h - 1) (k * (2 * h)) ≤ max (2 * h - 1) 0 + 2 * k :=
      max_le (by linarith) (by
        rcases le_total h 1 with h' | h'
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_right hk5 (sub_nonneg.2 h')])
    rw [abs_of_nonpos (min_le_left _ _), neg_le]
    exact le_min (by linarith) (by linarith)
  have he0 : ∀ h ∉ Ioo (0 : ℝ) 1, e h = 0 := fun h hh => min_eq_left (sub_nonneg.2 (by
    by_cases h' : 0 < h
    · have h1 : 1 ≤ h := not_lt.1 fun h'' => hh ⟨h', h''⟩
      exact max_le (le_max_left _ _) (le_max_of_le_left (by nlinarith))
    · exact max_le (le_max_left _ _) (le_max_of_le_right (by nlinarith))))
  let G : ℝ × ℝ → ℝ := fun p => p.2 + e p.1 * s p.2
  have hG0 : ∀ h x, x ∉ Ioo (0 : ℝ) 1 → G (h, x) = x := fun h x hx => by
    simp only [G, hs0 x hx, mul_zero, add_zero]
  have hGc : Continuous G := by fun_prop
  have hGm : ∀ h, StrictMono fun x => G (h, x) := fun h x x' hx => by
    have h1 := abs_le.1 ((abs_mul (e h) (s x' - s x)).trans_le
      (mul_le_mul (he h) (hs x' x) (abs_nonneg _) (by positivity)))
    rw [abs_of_pos (sub_pos.2 hx)] at h1
    simp only [G]
    nlinarith [h1.1, mul_le_mul_of_nonneg_right hkK (sub_pos.2 hx).le]
  let W := Knot.fibreHomeo G hGc hGm fun h =>
    surjective_of_eq_outside (hGc.comp (Continuous.prodMk_right h)) (hG0 h)
  let E := Complex.equivRealProdCLM.toHomeomorph
  let κ : ℂ ≃ₜ ℂ := E.trans (V.trans ((Homeomorph.prodComm _ _).trans
    (W.trans ((Homeomorph.prodComm _ _).trans E.symm))))
  have hκ : ∀ x y, κ ⟨x, y⟩ = ⟨x + e (F (x, y)) * s x, F (x, y)⟩ := fun x y => rfl
  refine ⟨κ, k, hk, hk5, fun z hz => ?_, fun x hx y hy => ?_, fun i u hu hA => ?_⟩
  · obtain ⟨x, y⟩ := z
    rw [hκ]
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · have hx : x ∉ Ioo (0 : ℝ) 1 := fun hx => hz ⟨hx, hy⟩
      simp [F, hlam0 x hx, hs0 x hx]
    · rw [hF0 x y hy, he0 y hy, zero_mul, add_zero]
  · have hF : F (x, y) = (1 + y) / 2 := by
      have h1 : R y = (1 + y) / 2 := by
        simp only [R]
        rw [min_eq_left (by nlinarith [hy.1]), max_eq_right (by linarith [hy.2])]
      simp [F, hlam1 x hx, h1]
    have h1 : e ((1 + y) / 2) = 0 := by
      simp only [e]
      rw [show 2 * ((1 + y) / 2) - 1 = y by ring, max_eq_left (by linarith [hy.1]),
        max_eq_left (by nlinarith [hy.1, hy.2]), sub_self, min_self]
    rw [hκ, hF, h1, zero_mul, add_zero]
    rfl
  · set w := max u (k * (1 + u)) with hw
    have h0 : max u 0 ≤ w := max_le_max le_rfl (mul_nonneg hk.le (by linarith [hu.1]))
    have hF : F (abscissa n i + c i * w, w) = (1 + u) / 2 := by
      have h1 : R w = (1 + u) / 2 := by
        simp only [R]
        have h3 : m * (k * (1 + u)) = (1 + u) / 2 := by linear_combination (1 + u) / 2 * hmk
        rcases le_total (k * (1 + u)) u with h | h
        · rw [hw, max_eq_left h, min_eq_left (by nlinarith), max_eq_right (by linarith [hu.2])]
        · rw [hw, max_eq_right h, h3, min_eq_right (by linarith),
            max_eq_right (by nlinarith [hu.1])]
      simp [F, hlam1 _ hA, h1]
    have h1 : e ((1 + u) / 2) = max u 0 - w := by
      simp only [e]
      rw [show 2 * ((1 + u) / 2) - 1 = u by ring, show 2 * ((1 + u) / 2) = 1 + u by ring, ← hw,
        min_eq_right (by linarith)]
    rw [hκ, hF, h1]
    congr 1
    rcases le_total (k * (1 + u)) u with h | h
    · have h2 : 0 ≤ u := (mul_nonneg hk.le (by linarith [hu.1])).trans h
      rw [hw, max_eq_left h, max_eq_left h2]
      ring
    · rw [hsc i _ ?_]
      · ring
      · have h2 : 0 ≤ k * (1 + u) := mul_nonneg hk.le (by linarith [hu.1])
        have h3 : K * (k * (1 + u)) ≤ 1 := by nlinarith [hu.1, hu.2]
        rw [add_sub_cancel_left, abs_mul, hw, max_eq_right h, abs_of_nonneg h2, mul_left_comm]
        exact mul_le_of_le_one_right (abs_nonneg _) h3

/-- The upper part of the square, which the straight strands at the bottom of a picture leave. -/
abbrev upperPart : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ico (1 / 4 : ℝ) 1

/-- The points of a line lie between the sides of the square. -/
theorem abscissa_mem {n i : ℕ} (h : i < n) : abscissa n i ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
  exact ⟨by unfold abscissa; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Squeezed points lie in the upper part. -/
theorem squeeze_mem {z : ℂ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1) : squeeze z ∈ upperPart :=
  ⟨hz.1, by simp only [squeeze]; linarith [hz.2.1], by simp only [squeeze]; linarith [hz.2.2]⟩

/-- The event of a slice lies in the upper part. -/
theorem eventPoint_mem (l r p q : ℕ) : eventPoint l r p q ∈ upperPart := by
  have key : ∀ s : ℕ, (0 : ℝ) ≤ l / (l + s + r + 1) ∧ (l : ℝ) / (l + s + r + 1) < 1 ∧
      (0 : ℝ) < (l + s + 1) / (l + s + r + 1) ∧ ((l : ℝ) + s + 1) / (l + s + r + 1) ≤ 1 := fun s =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [(s.cast_nonneg : (0 : ℝ) ≤ s),
      (r.cast_nonneg : (0 : ℝ) ≤ r)]), by positivity, (div_le_one (by positivity)).2 (by
        linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])⟩
  obtain ⟨h1, h2, h3, h4⟩ := key p
  obtain ⟨h1', h2', h3', h4'⟩ := key q
  exact ⟨⟨by simp only [eventPoint]; linarith, by simp only [eventPoint]; linarith⟩,
    by norm_num [eventPoint], by norm_num [eventPoint]⟩

section Line

variable {C : Type u}

/-- The segments of the ends beside the event of a slice. -/
theorem mem_passing {l r : List (TangleEnd C)} {p q : ℕ} {s : Segment C} :
    s ∈ passing l r p q ↔
      (∃ (i : ℕ) (h : i < l.length), s = endSegment (middlePoint (l.length + p + r.length) i)
        (bottomPoint (l.length + q + r.length) i) l[i]) ∨
      ∃ (i : ℕ) (h : i < r.length), s = endSegment
        (middlePoint (l.length + p + r.length) (l.length + p + i))
        (bottomPoint (l.length + q + r.length) (l.length + q + i)) r[i] := by
  simp [passing, List.mem_mapIdx, eq_comm]

/-- Both ends of an edge piece have a property that its upper and its lower end have. -/
theorem endSegment_forall {P : ℂ → Prop} {p q : ℂ} (hp : P p) (hq : P q) (a : TangleEnd C) :
    P (endSegment p q a).start ∧ P (endSegment p q a).finish := by
  obtain ⟨a, _ | _⟩ := a
  exacts [⟨hq, hp⟩, ⟨hp, hq⟩]

/-- **The strands at the bottom of a slice** end at the points of the line. -/
theorem exists_bottom_slice (l m r : List (TangleEnd C)) (p : ℕ) :
    ∃ top : ℕ → ℂ, (∀ i < (l ++ (m ++ r)).length, top i ∈ upperPart) ∧ ∀ s : Segment C,
      (s ∈ passing l r p m.length ∨ ∃ i, s = outgoing l r m i) ↔
        ∃ i : Fin (l ++ (m ++ r)).length, s = endSegment (top i)
          (bottomPoint (l ++ (m ++ r)).length i) ((l ++ (m ++ r)).get i) := by
  have hn : (l ++ (m ++ r)).length = l.length + m.length + r.length := by simp [add_assoc]
  refine ⟨fun i => if i < l.length then middlePoint (l.length + p + r.length) i else
    if i < l.length + m.length then eventPoint l.length r.length 0 m.length else
      middlePoint (l.length + p + r.length) (l.length + p + (i - l.length - m.length)),
    fun i hi => ?_, fun s => ?_⟩
  · have hm : ∀ j < l.length + p + r.length,
        middlePoint (l.length + p + r.length) j ∈ upperPart := fun j hj =>
      ⟨abscissa_mem hj, by norm_num [middlePoint], by norm_num [middlePoint]⟩
    dsimp only
    split_ifs
    exacts [hm _ (by omega), eventPoint_mem _ _ _ _, hm _ (by omega)]
  rw [mem_passing]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp [hi, hn]
    · refine ⟨⟨l.length + m.length + i, by omega⟩, ?_⟩
      simp [hn, add_assoc, List.getElem_append_right,
        show ¬ l.length + (m.length + i) < l.length by omega]
    · refine ⟨⟨l.length + i, by omega⟩, ?_⟩
      simp [outgoing, hn]
  · rintro ⟨⟨i, hi⟩, rfl⟩
    rcases lt_or_ge i l.length with h | h
    · exact .inl (.inl ⟨i, h, by simp [h, hn]⟩)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases lt_or_ge j m.length with h' | h'
    · exact .inr ⟨⟨j, h'⟩, by simp [outgoing, h', hn]⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
    refine .inl (.inr ⟨j, by omega, ?_⟩)
    simp [hn, add_assoc, List.getElem_append_right,
      show ¬ l.length + (m.length + j) < l.length by omega]

/-- The points of an edge piece that goes down to the bottom of the square. -/
theorem path_endSegment_true (p q : ℂ) (X : C) (t : ℝ) :
    (endSegment p q (X, true)).path t = (1 - t : ℝ) * p + (t : ℝ) * q := rfl

theorem path_endSegment_false (p q : ℂ) (X : C) (t : ℝ) :
    (endSegment p q (X, false)).path t = (endSegment p q (X, true)).path (1 - t) := by
  simp [Segment.path, endSegment]
  ring

/-- An edge piece runs through the segment between its ends. -/
theorem exists_path_eq_iff (p q : ℂ) (a : TangleEnd C) (z : ℂ) :
    (∃ t ∈ Icc (0 : ℝ) 1, (endSegment p q a).path t = z) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t : ℝ) * p + (t : ℝ) * q = z := by
  obtain ⟨X, _ | _⟩ := a
  · constructor <;> rintro ⟨t, ht, rfl⟩ <;>
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    · exact (path_endSegment_false p q X t).symm
    · rw [path_endSegment_false, sub_sub_cancel]
      rfl
  · rfl

/-- New parameters along a piece that is read downwards give new parameters for both directions. -/
theorem exists_reparam {κ : ℂ → ℂ} {p q p' q' : ℂ} (hq : q.im = 0) {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Icc 0 1)) (hc : ContinuousOn φ (Icc 0 1))
    (hm : MapsTo φ (Icc 0 1) (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1,
      κ ((1 - φ t : ℝ) * p + (φ t : ℝ) * q) = (1 - t : ℝ) * p' + (t : ℝ) * q') (a : TangleEnd C) :
    ∃ φ' : ℝ → ℝ, StrictMonoOn φ' (Icc 0 1) ∧ ContinuousOn φ' (Icc 0 1) ∧
      MapsTo φ' (Icc 0 1) (Icc 0 1) ∧ (φ 0 = 0 → (0 < (endSegment p q a).start.im → φ' 0 = 0) ∧
        (0 < (endSegment p q a).finish.im → φ' 1 = 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, κ ((endSegment p q a).path (φ' t)) = (endSegment p' q' a).path t := by
  obtain ⟨X, _ | _⟩ := a
  · have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨fun t => 1 - φ (1 - t), fun t ht t' ht' htt => ?_, ?_, fun t ht => hr (hm (hr ht)),
      fun h0 => ⟨fun hs => absurd hs (by simp [endSegment, hq]), fun _ => by simp [h0]⟩,
      fun t ht => ?_⟩
    · exact sub_lt_sub_left (hφ (hr ht') (hr ht) (by linarith)) 1
    · exact continuousOn_const.sub (hc.comp (by fun_prop) hr)
    · rw [path_endSegment_false, path_endSegment_false, sub_sub_cancel]
      exact h _ (hr ht)
  · exact ⟨φ, hφ, hc, hm,
      fun h0 => ⟨fun _ => h0, fun hs => absurd hs (by simp [endSegment, hq])⟩, h⟩

/-- Squeezing keeps the points that divide a segment in a given ratio. -/
theorem squeeze_line (p q : ℂ) (t : ℝ) : squeeze ((1 - t : ℝ) * p + (t : ℝ) * q) =
    (1 - t : ℝ) * squeeze p + (t : ℝ) * squeeze q := by
  refine Complex.ext ?_ ?_ <;> simp [squeeze]
  ring

/-- A squeezed edge piece runs between the squeezed ends. -/
theorem squeeze_endSegment (p q : ℂ) (a : TangleEnd C) :
    (endSegment p q a).squeeze = endSegment (squeeze p) (squeeze q) a := by
  obtain ⟨X, _ | _⟩ := a <;> rfl

/-- Finitely many numbers between `0` and `1` keep a distance from both. -/
theorem exists_margin (l : List ℝ) (h : ∀ x ∈ l, x ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ x ∈ l, x ∈ Icc δ (1 - δ) := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons y l ih =>
    obtain ⟨δ, hδ, hl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h0, h1⟩ := h y List.mem_cons_self
    refine ⟨min δ (min y (1 - y)), lt_min hδ (lt_min h0 (sub_pos.2 h1)), fun x hx => ?_⟩
    have g1 := min_le_left δ (min y (1 - y))
    have g2 := (min_le_right δ (min y (1 - y))).trans (min_le_left _ _)
    have g3 := (min_le_right δ (min y (1 - y))).trans (min_le_right _ _)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨g2, by linarith⟩
    · exact ⟨g1.trans (hl x hx).1, (hl x hx).2.trans (by linarith)⟩

end Line

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The strands at the bottom of a picture** are straight and end at the points of the line. All
other pieces and the vertices lie in the upper part. -/
theorem exists_bottom {L : List (TangleEnd C)} (N : SlicedNet C L) :
    ∃ top : ℕ → ℂ, (∀ i < L.length, top i ∈ upperPart) ∧
      (∀ i : Fin L.length, endSegment (top i) (bottomPoint L.length i) (L.get i) ∈ N.segments) ∧
      (∀ s ∈ N.segments, (s.start ∈ upperPart ∧ s.finish ∈ upperPart) ∨
        ∃ i : Fin L.length, s = endSegment (top i) (bottomPoint L.length i) (L.get i)) ∧
      ∀ w ∈ N.vertices, w.point ∈ upperPart := by
  have hle : ∀ {z}, z ∈ upperPart → squeeze z ∈ upperPart := fun hz =>
    squeeze_mem ⟨hz.1, (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hz.2.1, hz.2.2⟩
  have old : ∀ {L : List (TangleEnd C)} {N : SlicedNet C L} {top : ℕ → ℂ},
      (∀ i < L.length, top i ∈ upperPart) →
      (∀ s ∈ N.segments, (s.start ∈ upperPart ∧ s.finish ∈ upperPart) ∨
        ∃ i : Fin L.length, s = endSegment (top i) (bottomPoint L.length i) (L.get i)) →
      ∀ s ∈ N.segments.map Segment.squeeze, s.start ∈ upperPart ∧ s.finish ∈ upperPart := by
    intro L N top ht hN s hs
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    rcases hN s hs' with h | ⟨i, rfl⟩
    · exact ⟨hle h.1, hle h.2⟩
    · exact endSegment_forall (P := fun z => squeeze z ∈ upperPart) (hle (ht i i.2))
        (squeeze_mem ⟨abscissa_mem i.2, le_rfl, one_pos⟩) _
  have step : ∀ (l m r : List (TangleEnd C)) (p : ℕ) {S segs : List (Segment C)},
      (∀ s ∈ S, s.start ∈ upperPart ∧ s.finish ∈ upperPart) →
      (∀ s, s ∈ segs ↔ s ∈ S ∨ s ∈ passing l r p m.length ∨ ∃ i, s = outgoing l r m i) →
      ∃ top : ℕ → ℂ, (∀ i < (l ++ (m ++ r)).length, top i ∈ upperPart) ∧
        (∀ i : Fin (l ++ (m ++ r)).length, endSegment (top i) (bottomPoint (l ++ (m ++ r)).length i)
          ((l ++ (m ++ r)).get i) ∈ segs) ∧
        ∀ s ∈ segs, (s.start ∈ upperPart ∧ s.finish ∈ upperPart) ∨
          ∃ i : Fin (l ++ (m ++ r)).length, s = endSegment (top i)
            (bottomPoint (l ++ (m ++ r)).length i) ((l ++ (m ++ r)).get i) := by
    intro l m r p S segs hS hsegs
    obtain ⟨top, ht, h⟩ := exists_bottom_slice l m r p
    exact ⟨top, ht, fun i => (hsegs _).2 (.inr ((h _).2 ⟨i, rfl⟩)), fun s hs =>
      ((hsegs s).1 hs).imp (hS s) (h s).1⟩
  induction N with
  | empty => exact ⟨fun _ => 0, by simp, fun i => i.elim0, by simp [segments], by simp [vertices]⟩
  | vertex l r N ends φ ih =>
    obtain ⟨top, ht, -, hs, hv⟩ := ih
    obtain ⟨top', h1, h2, h3⟩ := step l ends r 0 (segs := (vertex l r N ends φ).segments)
      (old ht hs) fun s => by
        simp only [segments, List.mem_append, List.mem_ofFn, or_assoc, eq_comm (a := s)]
    refine ⟨top', h1, h2, h3, fun w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
      exact hle (hv w hw')
    · rw [List.mem_singleton.1 hw]
      exact eventPoint_mem _ _ _ _
  | birth l r N a ih =>
    obtain ⟨top, ht, -, hs, hv⟩ := ih
    obtain ⟨top', h1, h2, h3⟩ := step l [a, a.flip] r 0 (segs := (birth l r N a).segments)
      (old ht hs) fun s => by
        simp only [segments, List.mem_append, List.mem_ofFn, or_assoc, eq_comm (a := s)]
        rfl
    refine ⟨top', h1, h2, h3, fun w hw => ?_⟩
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    exact hle (hv w hw')
  | death l r a N ih =>
    obtain ⟨top, ht, -, hs, hv⟩ := ih
    have hin : ∀ s ∈ N.segments.map Segment.squeeze ++ List.ofFn (incoming l r [a, a.flip]),
        s.start ∈ upperPart ∧ s.finish ∈ upperPart := fun s h => by
      rcases List.mem_append.1 h with h | h
      · exact old ht hs s h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
        exact endSegment_forall (P := fun z => z ∈ upperPart)
          ⟨abscissa_mem (by simp; omega), by norm_num [middlePoint], by norm_num [middlePoint]⟩
          (eventPoint_mem _ _ _ _) _
    obtain ⟨top', h1, h2, h3⟩ := step l [] r 2 (segs := (death l r a N).segments) hin fun s => by
      simp only [segments, List.mem_append, List.mem_ofFn]
      constructor
      · tauto
      · rintro (h | h | ⟨⟨i, hi⟩, -⟩)
        · tauto
        · exact .inl (.inr h)
        · exact absurd hi (by simp)
    refine ⟨top', h1, h2, h3, fun w hw => ?_⟩
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    exact hle (hv w hw')

end Collar

open Collar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical strand from the middle to the bottom of the square for the end number `i` of a
line. -/
abbrev strand (L : List (C × Bool)) (i : Fin L.length) : Segment C :=
  endSegment (middlePoint L.length i) (bottomPoint L.length i) (L.get i)

/-- A homeomorphism of the square that fixes the sides carries a sliced picture to the same picture
squeezed into the upper half, continued by vertical strands to the bottom. -/
theorem exists_collar {L : List (C × Bool)} (N : SlicedNet C L) :
    ∃ κ : ℂ ≃ₜ ℂ, (∀ z ∉ openUnitSquare, κ z = z) ∧
      (∀ w ∈ N.vertices, κ w.point = squeeze w.point) ∧
      (∀ s ∈ N.segments, ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
        MapsTo φ (Icc 0 1) (Icc 0 1) ∧ (0 < s.start.im → φ 0 = 0) ∧ (0 < s.finish.im → φ 1 = 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, κ (s.path (φ t)) = squeeze (s.path t)) ∧
      (∀ i, ∃ s ∈ N.segments, s.colour = (L.get i).1 ∧ ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧
        ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, κ (s.path (φ t)) = (strand L i).path t) ∧
      ∀ s ∈ N.segments, ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
        κ (s.path t) = squeeze (s.path u) ∨ ∃ i, κ (s.path t) = (strand L i).path u := by
  obtain ⟨top, ht, hbot, hseg, hv⟩ := exists_bottom N
  set n := L.length with hn
  have hP : ∀ i : Fin n, 1 / 4 ≤ (top i).im := fun i => (ht i i.2).2.1
  -- the abscissas of the picture
  obtain ⟨δ, hδ, hAs, hAv⟩ : ∃ δ > 0, (∀ s ∈ N.segments, s.start.re ∈ Icc δ (1 - δ) ∧
      s.finish.re ∈ Icc δ (1 - δ)) ∧ ∀ w ∈ N.vertices, w.point.re ∈ Icc δ (1 - δ) := by
    have hS : ∀ s ∈ N.segments, s.start.re ∈ Ioo (0 : ℝ) 1 ∧ s.finish.re ∈ Ioo (0 : ℝ) 1 :=
      fun s hs => by
        rcases hseg s hs with h | ⟨i, rfl⟩
        · exact ⟨h.1.1, h.2.1⟩
        · exact endSegment_forall (P := fun z => z.re ∈ Ioo (0 : ℝ) 1) (ht i i.2).1
            (abscissa_mem i.2) _
    obtain ⟨δ, hδ, h⟩ := exists_margin ((N.segments.map fun s => s.start.re) ++
      (N.segments.map fun s => s.finish.re) ++ N.vertices.map fun w => w.point.re) fun x hx => by
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨w, hw, rfl⟩
        exacts [(hS s hs).1, (hS s hs).2, (hv w hw).1]
    simp only [List.mem_append, List.mem_map] at h
    exact ⟨δ, hδ, fun s hs => ⟨h _ (.inl (.inl ⟨s, hs, rfl⟩)), h _ (.inl (.inr ⟨s, hs, rfl⟩))⟩,
      fun w hw => h _ (.inr ⟨w, hw, rfl⟩)⟩
  let c : Fin n → ℝ := fun i => ((top i).re - abscissa n i) / (top i).im
  obtain ⟨κ, k, hk, hk5, h0, h1, h2⟩ := exists_stretch c (isClosed_Icc (a := δ) (b := 1 - δ))
    fun x hx => ⟨hδ.trans_le hx.1, by linarith [hx.2]⟩
  -- the points of the strands at the bottom
  have hline : ∀ (i : Fin n) (t : ℝ), ((1 - t : ℝ) * top i + (t : ℝ) * bottomPoint n i : ℂ) =
      ⟨abscissa n i + c i * ((1 - t) * (top i).im), (1 - t) * (top i).im⟩ := fun i t => by
    have h := (one_div_pos.2 (four_pos (α := ℝ))).trans_le (hP i)
    refine Complex.ext ?_ ?_ <;> simp [bottomPoint, c]
    field_simp
    ring
  have hA : ∀ (i : Fin n), ∀ v ∈ Icc 0 (top i).im, abscissa n i + c i * v ∈ Icc δ (1 - δ) := by
    intro i v hv
    obtain ⟨hT, hB⟩ : (top i).re ∈ Icc δ (1 - δ) ∧ abscissa n i ∈ Icc δ (1 - δ) := by
      have h := hAs _ (hbot i)
      rcases hi : L.get i with ⟨X, _ | _⟩ <;> rw [hi] at h
      exacts [⟨h.2, h.1⟩, h]
    have h := (one_div_pos.2 (four_pos (α := ℝ))).trans_le (hP i)
    have hw : v / (top i).im ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 h.le, (div_le_one h).2 hv.2⟩
    have e : abscissa n i + c i * v =
        (1 - v / (top i).im) • abscissa n i + (v / (top i).im) • (top i).re := by
      simp only [c, smul_eq_mul]
      ring
    rw [e]
    exact convex_Icc _ _ hB hT (sub_nonneg.2 hw.2) hw.1 (by ring)
  have hψ : ∀ (i : Fin n), ∀ u ∈ Icc (-1) (top i).im, max u (k * (1 + u)) ∈ Icc 0 (top i).im :=
    fun i u hu => ⟨le_max_of_le_right (mul_nonneg hk.le (by linarith [hu.1])),
      max_le hu.2 (by nlinarith [hP i, hu.1, hu.2])⟩
  have key : ∀ (i : Fin n), ∀ u ∈ Icc (-1) (top i).im, κ ⟨abscissa n i + c i * max u (k * (1 + u)),
      max u (k * (1 + u))⟩ = ⟨abscissa n i + c i * max u 0, (1 + u) / 2⟩ := fun i u hu =>
    h2 i u ⟨hu.1, hu.2.trans (ht i i.2).2.2.le⟩ (hA i _ (hψ i u hu))
  have hupper : ∀ s ∈ N.segments, s.start ∈ upperPart ∧ s.finish ∈ upperPart →
      ∀ t ∈ Icc (0 : ℝ) 1, κ (s.path t) = squeeze (s.path t) := fun s hs h t ht => by
    refine h1 (s.path t).re ?_ (s.path t).im (Ico_subset_Icc_self ?_)
    · simpa [Segment.path] using convex_Icc δ (1 - δ) (hAs s hs).1 (hAs s hs).2
        (sub_nonneg.2 ht.2) ht.1 (by ring)
    · simpa [Segment.path] using convex_Ico (1 / 4 : ℝ) 1 h.1.2 h.2.2
        (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hφ : ∀ (i : Fin n) {ψ : ℝ → ℝ}, Continuous ψ → StrictAnti ψ →
      MapsTo ψ (Icc 0 1) (Icc 0 (top i).im) →
        StrictMonoOn (fun t => 1 - ψ t / (top i).im) (Icc 0 1) ∧
        ContinuousOn (fun t => 1 - ψ t / (top i).im) (Icc 0 1) ∧
        MapsTo (fun t => 1 - ψ t / (top i).im) (Icc 0 1) (Icc 0 1) ∧
        ∀ t, (1 - (1 - ψ t / (top i).im)) * (top i).im = ψ t := fun i ψ hc ha hm => by
    have h := (one_div_pos.2 (four_pos (α := ℝ))).trans_le (hP i)
    refine ⟨fun t _ t' _ htt => sub_lt_sub_left (div_lt_div_of_pos_right (ha htt) h) 1,
      (by fun_prop : Continuous _).continuousOn, fun t ht => ⟨?_, ?_⟩, fun t => by field_simp; ring⟩
    · exact sub_nonneg.2 ((div_le_one h).2 (hm ht).2)
    · exact sub_le_self 1 (div_nonneg (hm ht).1 h.le)
  refine ⟨κ, h0, fun w hw => ?_, fun s hs => ?_, fun i => ?_, fun s hs t ht' => ?_⟩
  · exact h1 _ (hAv w hw) _ ⟨(hv w hw).2.1, (hv w hw).2.2.le⟩
  · rcases hseg s hs with h | ⟨i, rfl⟩
    · refine ⟨id, strictMonoOn_id, continuousOn_id, mapsTo_id _, fun _ => rfl, fun _ => rfl,
        fun t ht => ?_⟩
      exact hupper s hs h t ht
    · have ha : StrictAnti fun t : ℝ =>
          max ((1 - t) * (top i).im) (k * (1 + (1 - t) * (top i).im)) := fun t t' htt => by
        have h : (1 - t') * (top i).im < (1 - t) * (top i).im :=
          mul_lt_mul_of_pos_right (by linarith) (by linarith [hP i])
        exact max_lt_max h (mul_lt_mul_of_pos_left (by linarith) hk)
      have hu : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * (top i).im ∈ Icc (-1) (top i).im := fun t ht =>
        ⟨by nlinarith [hP i, ht.2], by nlinarith [hP i, ht.1]⟩
      obtain ⟨g1, g2, g3, g4⟩ := hφ i (by fun_prop) ha fun t ht => hψ i _ (hu t ht)
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ := exists_reparam (κ := κ) (p' := squeeze (top i))
        (q' := squeeze (bottomPoint n i)) (q := bottomPoint n i) rfl g1 g2 g3 (fun t ht => by
          rw [hline, g4, key i _ (hu t ht), ← squeeze_line, hline,
            max_eq_left (mul_nonneg (sub_nonneg.2 ht.2) (by linarith [hP i]))]
          rfl) (L.get i)
      have h0' : 1 - max ((1 - 0) * (top i).im) (k * (1 + (1 - 0) * (top i).im)) / (top i).im =
          0 := by
        rw [sub_zero, one_mul, max_eq_left (by nlinarith [hP i]), div_self (by linarith [hP i]),
          sub_self]
      refine ⟨φ', h1, h2, h3, (h4 h0').1, (h4 h0').2, fun t ht => ?_⟩
      rw [h5 t ht, ← squeeze_endSegment]
      exact (squeeze_line _ _ _).symm
  · obtain ⟨g1, g2, g3, g4⟩ := hφ i (ψ := fun t => k * (1 - t)) (by fun_prop)
      (fun t t' htt => mul_lt_mul_of_pos_left (by linarith) hk)
      fun t ht => ⟨mul_nonneg hk.le (sub_nonneg.2 ht.2), by nlinarith [hP i, ht.1]⟩
    obtain ⟨φ', h1, h2, h3, -, h5⟩ := exists_reparam (κ := κ) (p' := middlePoint n i)
      (q' := bottomPoint n i) (q := bottomPoint n i) rfl g1 g2 g3 (fun t ht => by
        have h := key i (-t) ⟨by linarith [ht.2], by linarith [ht.1, hP i]⟩
        rw [max_eq_right (by nlinarith [ht.1, ht.2]), max_eq_right (by linarith [ht.1]),
          ← sub_eq_add_neg] at h
        rw [hline, g4, h]
        refine Complex.ext ?_ ?_ <;> simp [middlePoint, bottomPoint]
        · ring
        · ring) (L.get i)
    exact ⟨_, hbot i, by rcases L.get i with ⟨X, _ | _⟩ <;> rfl, φ', h1, h2, h3, h5⟩
  · rcases hseg s hs with h | ⟨i, rfl⟩
    · exact ⟨t, ht', .inl (hupper s hs h t ht')⟩
    obtain ⟨t', ht', e⟩ :=
      (exists_path_eq_iff (top i) (bottomPoint n i) (L.get i) _).1 ⟨t, ht', rfl⟩
    have hp : 0 < (top i).im := by linarith [hP i]
    have hv : (1 - t') * (top i).im ∈ Icc 0 (top i).im :=
      ⟨mul_nonneg (sub_nonneg.2 ht'.2) hp.le, by nlinarith [ht'.1]⟩
    rw [← e, hline]
    set v := (1 - t') * (top i).im
    have hkv : k * (1 + (v / k - 1)) = v := by field_simp; ring
    rcases le_or_gt k v with h | h
    · -- a point of the squeezed picture
      have hu : min v (v / k - 1) ∈ Icc 0 (top i).im :=
        ⟨le_min hv.1 (sub_nonneg.2 ((one_le_div hk).2 h)), (min_le_left _ _).trans hv.2⟩
      have hw : max (min v (v / k - 1)) (k * (1 + min v (v / k - 1))) = v := by
        rcases le_total v (v / k - 1) with h' | h'
        · rw [min_eq_left h', max_eq_left (by nlinarith)]
        · rw [min_eq_right h', hkv, max_eq_right h']
      have h3 := key i _ ⟨by linarith [hu.1], hu.2⟩
      rw [hw, max_eq_left hu.1] at h3
      obtain ⟨x, hx, hxe⟩ := (exists_path_eq_iff (top i) (bottomPoint n i) (L.get i) _).2
        ⟨1 - min v (v / k - 1) / (top i).im, ⟨sub_nonneg.2 ((div_le_one hp).2 hu.2),
          sub_le_self 1 (div_nonneg hu.1 hp.le)⟩, rfl⟩
      refine ⟨x, hx, .inl ?_⟩
      rw [hxe, hline, h3, sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
      rfl
    · -- a point of the vertical strand
      have h3 := key i (v / k - 1) ⟨by linarith [div_nonneg hv.1 hk.le], by
        linarith [(div_lt_one hk).2 h]⟩
      rw [hkv, max_eq_right (by linarith [(div_lt_one hk).2 h, hv.1]),
        max_eq_right (by linarith [(div_lt_one hk).2 h])] at h3
      obtain ⟨x, hx, hxe⟩ := (exists_path_eq_iff (middlePoint n i) (bottomPoint n i) (L.get i) _).2
        ⟨1 - v / k, ⟨by linarith [(div_lt_one hk).2 h], by linarith [div_nonneg hv.1 hk.le]⟩, rfl⟩
      refine ⟨x, hx, .inr ⟨i, ?_⟩⟩
      rw [h3]
      refine Eq.trans ?_ hxe.symm
      refine Complex.ext ?_ ?_ <;> simp [middlePoint, bottomPoint]
      · ring
      · ring

end Links5.StringNet

end
