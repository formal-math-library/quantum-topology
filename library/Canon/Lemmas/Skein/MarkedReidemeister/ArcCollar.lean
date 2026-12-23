/-
Collars of the arcs of a marked diagram in a disc, and functions on the arcs.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collars of arcs and functions on arcs

A move of marked diagrams changes a diagram on finitely many arcs `[lo κ, hi κ]` of the
parameter circles, pairwise disjoint as arcs of the circles.  This file collects the elementary
facts about such arcs which the proof of the invariance of the framed link under the moves
uses.

## Main results

* `Diagram.ArcCollar.exists_pos_forall_add_notMem`: two arcs of a circle which are disjoint stay
  disjoint when both are made slightly longer.
* `Diagram.ArcCollar.exists_collar`: the arcs have collars which lie in the domain of a given
  chart, are pairwise disjoint and contain no parameter of a vertex other than those of the arcs.
* `Diagram.ArcCollar.exists_radius`: if a round disc of a chart meets the diagram in the arcs, a
  slightly larger disc meets it in the collars.
* `Diagram.ArcCollar.exists_periodic_of_eq_zero`: a smooth function which vanishes outside an
  arc is a smooth function on the circle.
* `Diagram.ArcCollar.exists_periodic_sum`: smooth functions on pairwise disjoint arcs of the
  circles are the restrictions of smooth functions on the circles.
* `Diagram.ArcCollar.exists_plateau`: a smooth function which is `1` on an interval and `0`
  outside a larger one.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Diagram.ArcCollar

/-! ### Arcs of a circle -/

/-- Finitely many conditions on a small positive number, each of which holds for all small
enough numbers, hold together for all small enough numbers. -/
theorem exists_pos_forall_Ioc {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ η > 0, ∀ η' ∈ Ioc 0 η, P i η') :
    ∃ η > 0, η ≤ 1 ∧ ∀ i, ∀ η' ∈ Ioc 0 η, P i η' := by
  choose f hf0 hf using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨min (f i₀) 1, lt_min (hf0 i₀) one_pos, min_le_right _ _, fun i η' hη' =>
      hf i η' ⟨hη'.1, (hη'.2.trans (min_le_left _ _)).trans (hi₀ i)⟩⟩

/-- Two arcs `[a, b]` and `[a', b']` of the circle `ℝ / 2π` which are disjoint stay disjoint
when both are extended by a small length at both ends. -/
theorem exists_pos_forall_add_notMem {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : ∀ u ∈ Icc a b, ∀ k : ℤ, u + k * (2 * Real.pi) ∉ Icc a' b') :
    ∃ η > 0, ∀ u ∈ Icc (a - η) (b + η), ∀ k : ℤ,
      u + k * (2 * Real.pi) ∉ Icc (a' - η) (b' + η) := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set T : ℝ := 2 * Real.pi with hTdef
  set k₀ : ℤ := ⌈(a - b') / T⌉ with hk₀
  have h1 : a ≤ b' + k₀ * T := by
    have := Int.le_ceil ((a - b') / T)
    rw [div_le_iff₀ hT] at this
    linarith
  have h2 : b' + (k₀ - 1) * T < a := by
    have := Int.ceil_lt_add_one ((a - b') / T)
    have h' : ((k₀ : ℝ) - 1) < (a - b') / T := by linarith
    rw [lt_div_iff₀ hT] at h'
    linarith
  have h3 : b < a' + k₀ * T := by
    by_contra hle
    rw [not_lt] at hle
    refine h (max a (a' + k₀ * T)) ⟨le_max_left _ _, max_le hab hle⟩ (-k₀) ⟨?_, ?_⟩
    · have := le_max_right a (a' + k₀ * T)
      push_cast
      linarith
    · have : max a (a' + k₀ * T) ≤ b' + k₀ * T := max_le h1 (by linarith)
      push_cast
      linarith
  refine ⟨min (a - b' - (k₀ - 1) * T) (a' + k₀ * T - b) / 3, by
    have := lt_min (sub_pos.2 h2) (sub_pos.2 h3)
    have e : a - (b' + (k₀ - 1) * T) = a - b' - (k₀ - 1) * T := by ring
    rw [e] at this
    linarith, fun u hu k hmem => ?_⟩
  set η : ℝ := min (a - b' - (k₀ - 1) * T) (a' + k₀ * T - b) / 3 with hη
  have hη1 : 3 * η ≤ a - b' - (k₀ - 1) * T := by
    rw [hη]
    linarith [min_le_left (a - b' - (k₀ - 1) * T) (a' + k₀ * T - b)]
  have hη2 : 3 * η ≤ a' + k₀ * T - b := by
    rw [hη]
    linarith [min_le_right (a - b' - (k₀ - 1) * T) (a' + k₀ * T - b)]
  have hη0 : 0 < η := by
    have := lt_min (sub_pos.2 h2) (sub_pos.2 h3)
    have e : a - (b' + (k₀ - 1) * T) = a - b' - (k₀ - 1) * T := by ring
    rw [e] at this
    rw [hη]
    linarith
  rcases le_or_gt (-k) (k₀ - 1) with hk | hk
  · have hk' : ((-k : ℤ) : ℝ) ≤ ((k₀ - 1 : ℤ) : ℝ) := by exact_mod_cast hk
    push_cast at hk'
    have h4 : 0 ≤ (k₀ - 1 + k : ℝ) * T := mul_nonneg (by linarith) hT.le
    linarith [hu.1, hmem.2]
  · have hk' : ((k₀ : ℤ) : ℝ) ≤ ((-k : ℤ) : ℝ) := by exact_mod_cast Int.le_of_sub_one_lt hk
    push_cast at hk'
    have h4 : (k₀ + k : ℝ) * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hT.le
    linarith [hu.2, hmem.1]

/-- Two parameters of an arc shorter than `2π` which differ by a multiple of `2π` are equal. -/
theorem eq_zero_of_mem_Icc {a b u : ℝ} {k : ℤ} (hlen : b - a < 2 * Real.pi) (hu : u ∈ Icc a b)
    (huk : u + k * (2 * Real.pi) ∈ Icc a b) : k = 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h1 : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor
    · by_contra hc
      rw [not_lt] at hc
      have : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hc hT.le
      linarith [hu.2, huk.1]
    · by_contra hc
      rw [not_lt] at hc
      have : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hc hT.le
      linarith [hu.1, huk.2]
  have h2 : |k| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 h2

/-! ### Functions on arcs -/

/-- **Periodisation.**  A smooth function on the line which vanishes outside an interval
`[a, b]` shorter than `2π` is the restriction of a smooth function `μ` of period `2π`:
`μ t = f (t + 2πk)` if `t + 2πk` lies in the interval `(b - 2π, a + 2π)` about `[a, b]`, and
`μ` vanishes at the parameters no translate of which lies in `[a, b]`. -/
theorem exists_periodic_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hle : a ≤ b) (hab : b - a < 2 * Real.pi)
    (h0 : ∀ s, s ∉ Icc a b → f s = 0) :
    ∃ μ : ℝ → V, ContDiff ℝ ∞ μ ∧ Function.Periodic μ (2 * Real.pi) ∧
      (∀ t (k : ℤ), t + k * (2 * Real.pi) ∈ Ioo (b - 2 * Real.pi) (a + 2 * Real.pi) →
        μ t = f (t + k * (2 * Real.pi))) ∧
      ∀ t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc a b) → μ t = 0 := by
  have hT0 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set T : ℝ := 2 * Real.pi with hTdef
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b - T) / 2 := ⟨_, rfl⟩
  have hca : c < a := by rw [hc]; linarith
  have hcb : b < c + T := by rw [hc]; linarith
  have heval : ∀ t (k : ℤ), t + k * T ∈ Ioo (b - T) (a + T) →
      f (toIcoMod hT0 c t) = f (t + k * T) := by
    intro t k hk
    have e1 : toIcoMod hT0 c t = toIcoMod hT0 c (t + k * T) := by
      rw [← zsmul_eq_mul, toIcoMod_add_zsmul]
    rw [e1]
    set s := t + k * T with hs
    rcases lt_or_ge s c with h1 | h1
    · have e2 : toIcoMod hT0 c s = s + T := by
        rw [← toIcoMod_add_right hT0 c s]
        exact (toIcoMod_eq_self hT0).2 ⟨by linarith [hk.1], by linarith⟩
      rw [e2, h0 (s + T) (fun h => by linarith [h.2, hk.1]), h0 s (fun h => by linarith [h.1])]
    · rcases lt_or_ge s (c + T) with h2 | h2
      · rw [(toIcoMod_eq_self hT0).2 ⟨h1, h2⟩]
      · have e2 : toIcoMod hT0 c s = s - T := by
          have := toIcoMod_add_right hT0 c (s - T)
          rw [sub_add_cancel] at this
          rw [this]
          exact (toIcoMod_eq_self hT0).2 ⟨by linarith, by linarith [hk.2]⟩
        rw [e2, h0 (s - T) (fun h => by linarith [h.1, hk.2]), h0 s (fun h => by linarith [h.2])]
  have hrep : ∀ t, t + (-toIcoDiv hT0 c t : ℤ) * T = toIcoMod hT0 c t := by
    intro t
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  have hmemIoo : ∀ t, t + (-toIcoDiv hT0 c t : ℤ) * T ∈ Ioo (b - T) (a + T) := by
    intro t
    have hmem := toIcoMod_mem_Ico hT0 c t
    rw [hrep]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  refine ⟨fun t => f (toIcoMod hT0 c t), ?_, fun t => ?_, heval, fun t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t₀
    have hsmooth : ContDiff ℝ ∞ fun t : ℝ => f (t + (-toIcoDiv hT0 c t₀ : ℤ) * T) :=
      hf.comp (contDiff_id.add contDiff_const)
    refine hsmooth.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {t : ℝ | t + (-toIcoDiv hT0 c t₀ : ℤ) * T ∈ Ioo (b - T) (a + T)} :=
      isOpen_Ioo.preimage (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds (hmemIoo t₀)] with t ht
    exact heval t _ ht
  · show f (toIcoMod hT0 c (t + T)) = f (toIcoMod hT0 c t)
    rw [toIcoMod_add_right]
  · show f (toIcoMod hT0 c t) = 0
    rw [← hrep]
    exact h0 _ (ht _)

/-- **A plateau.**  For `a < a'` and `b' < b` there is a smooth function with values in
`[0, 1]` which is `1` on `[a', b']` and vanishes outside `(a, b)`. -/
theorem exists_plateau {a a' b' b : ℝ} (ha : a < a') (hb : b' < b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s ∈ Icc a' b', θ s = 1) ∧
      ∀ s, s ∉ Ioo a b → θ s = 0 := by
  refine ⟨fun s => Real.smoothTransition ((s - a) / (a' - a)) *
    Real.smoothTransition ((b - s) / (b - b')), ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · have h1 : 1 ≤ (s - a) / (a' - a) := by
      rw [le_div_iff₀ (sub_pos.2 ha)]
      linarith [hs.1]
    have h2 : 1 ≤ (b - s) / (b - b') := by
      rw [le_div_iff₀ (sub_pos.2 hb)]
      linarith [hs.2]
    show Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  · show Real.smoothTransition _ * Real.smoothTransition _ = 0
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with hs | hs
    · have h1 : (s - a) / (a' - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 ha).le
      rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h2 : (b - s) / (b - b') ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hb).le
      rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- **Functions on disjoint arcs.**  Let `[a κ, b κ]` be arcs of the circles `ℝ / 2π`, the `κ`-th
one on the circle `comp κ`, each shorter than `2π` and pairwise disjoint as arcs of the circles,
and let `f κ` be smooth functions which vanish outside smaller intervals `[a' κ, b' κ]`.  Then
there are smooth functions `δ i` of period `2π` on the circles which agree with `f κ` on the
`κ`-th arc and vanish at the parameters no translate of which lies in one of the smaller
intervals; the support of `δ i` lies in the arcs. -/
theorem exists_periodic_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m n : ℕ}
    (comp : Fin m → Fin n) {a b a' b' : Fin m → ℝ} {f : Fin m → ℝ → V}
    (hf : ∀ κ, ContDiff ℝ ∞ (f κ)) (ha : ∀ κ, a κ < a' κ) (hab' : ∀ κ, a' κ ≤ b' κ)
    (hb : ∀ κ, b' κ < b κ) (hlen : ∀ κ, b κ - a κ < 2 * Real.pi)
    (h0 : ∀ κ s, s ∉ Icc (a' κ) (b' κ) → f κ s = 0)
    (hdisj : ∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Icc (a κ) (b κ), ∀ k : ℤ,
      u + k * (2 * Real.pi) ∉ Icc (a μ) (b μ)) :
    ∃ δ : Fin n → ℝ → V, (∀ i, ContDiff ℝ ∞ (δ i)) ∧
      (∀ i, Function.Periodic (δ i) (2 * Real.pi)) ∧
      (∀ κ, ∀ u ∈ Icc (a κ) (b κ), δ (comp κ) u = f κ u) ∧
      (∀ i s, (∀ κ, comp κ = i → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc (a' κ) (b' κ)) →
        δ i s = 0) ∧
      ∀ i, ∀ s ∈ tsupport (δ i), ∃ κ, comp κ = i ∧
        ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc (a κ) (b κ) := by
  choose μ hμ hper hval hzero using fun κ =>
    exists_periodic_of_eq_zero (hf κ) (hab' κ) (by linarith [ha κ, hb κ, hlen κ]) (h0 κ)
  have hterm : ∀ i s, (∀ κ, comp κ = i → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc (a' κ) (b' κ)) →
      ∀ κ, (if comp κ = i then μ κ s else 0) = 0 := by
    intro i s hs κ
    split_ifs with h
    · exact hzero κ s (hs κ h)
    · rfl
  refine ⟨fun i s => ∑ κ, if comp κ = i then μ κ s else 0, fun i => ?_, fun i s => ?_,
    fun κ u hu => ?_, fun i s hs => Finset.sum_eq_zero fun κ _ => hterm i s hs κ,
    fun i s hs => ?_⟩
  · refine ContDiff.sum fun κ _ => ?_
    by_cases h : comp κ = i
    · simp only [h, if_true]
      exact hμ κ
    · simp only [h, if_false]
      exact contDiff_const
  · refine Finset.sum_congr rfl fun κ _ => ?_
    split_ifs
    · exact hper κ s
    · rfl
  · show (∑ κ', if comp κ' = comp κ then μ κ' u else 0) = f κ u
    rw [Finset.sum_eq_single κ]
    · rw [if_pos rfl]
      have h := hval κ u 0 (by
        simp only [Int.cast_zero, zero_mul, add_zero]
        exact ⟨by linarith [hu.1, hb κ, hlen κ], by linarith [hu.2, ha κ, hlen κ]⟩)
      simpa using h
    · intro κ' _ hne
      split_ifs with h
      · refine hzero κ' u fun k hk => hdisj κ κ' (Ne.symm hne) h.symm u hu k ⟨?_, ?_⟩
        · linarith [hk.1, ha κ']
        · linarith [hk.2, hb κ']
      · rfl
    · intro h
      exact absurd (Finset.mem_univ κ) h
  · by_contra hno
    simp only [not_exists, not_and] at hno
    have hev : ∀ κ, ∀ᶠ s' in 𝓝 s, (if comp κ = i then μ κ s' else 0) = 0 := by
      intro κ
      by_cases h : comp κ = i
      · have hd : 0 < min (a' κ - a κ) (b κ - b' κ) :=
          lt_min (sub_pos.2 (ha κ)) (sub_pos.2 (hb κ))
        filter_upwards [Metric.ball_mem_nhds s hd] with s' hs'
        rw [if_pos h]
        refine hzero κ s' fun k hk => hno κ h k ⟨?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
          linarith [hk.1, min_le_left (a' κ - a κ) (b κ - b' κ)]
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
          linarith [hk.2, min_le_right (a' κ - a κ) (b κ - b' κ)]
      · simp [h]
    have hev' : (fun s' => ∑ κ, if comp κ = i then μ κ s' else 0) =ᶠ[𝓝 s] fun _ => (0 : V) := by
      filter_upwards [Filter.eventually_all.2 hev] with s' hs'
      exact Finset.sum_eq_zero fun κ _ => hs' κ
    exact (notMem_tsupport_iff_eventuallyEq.2 hev') hs

/-! ### Collars of the arcs of a diagram -/

section Diagram

open MarkedDiagram

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {n : ℕ}

/-- About every parameter of a curve of a marked diagram there is an interval which contains no
other parameter of a vertex. -/
theorem exists_pos_forall_sameParam [T2Space F] (D : MarkedDiagram J F n) (i : Fin n) (x : ℝ) :
    ∃ η > 0, ∀ u ∈ Ioo (x - η) (x + η), u ≠ x → ∀ j t, D i u = D j t → SameParam i j u t := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hfin := Manifold.finite_crossings (I := J) (T := 2 * Real.pi) (n := ∞) (by simp) D.toFun
    D.contMDiff' D.periodic' D.mfderiv_ne_zero' D.transversal' (x - 1) (x + 2 * Real.pi)
  set S : Set ((Fin n × ℝ) × (Fin n × ℝ)) := {y | y.1.2 ∈ Icc (x - 1) (x + 2 * Real.pi) ∧
    y.2.2 ∈ Icc (x - 1) (x + 2 * Real.pi) ∧ D.toFun y.1.1 y.1.2 = D.toFun y.2.1 y.2.2 ∧
      ¬ (y.1.1 = y.2.1 ∧ ∃ k : ℤ, y.1.2 - y.2.2 = k * (2 * Real.pi))} with hS
  have hTfin : (((fun y : (Fin n × ℝ) × (Fin n × ℝ) => y.1.2) '' S) \ {x}).Finite :=
    (hfin.image _).subset Set.sdiff_subset
  have hx : x ∈ ((((fun y : (Fin n × ℝ) × (Fin n × ℝ) => y.1.2) '' S) \ {x})ᶜ : Set ℝ) :=
    fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hTfin.isClosed.isOpen_compl x hx
  refine ⟨min ε 1, lt_min hε one_pos, fun u hu hux j t hut => ?_⟩
  by_contra hns
  have hu1 : u ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left ε 1]
  refine hball hu1 ⟨⟨((i, u), (j, toIcoMod hT (x - 1) t)), ⟨?_, ?_, ?_, ?_⟩, rfl⟩, hux⟩
  · show u ∈ Icc (x - 1) (x + 2 * Real.pi)
    constructor <;> linarith [hu.1, hu.2, min_le_right ε 1, Real.two_le_pi]
  · have := toIcoMod_mem_Ico hT (x - 1) t
    exact ⟨this.1, by linarith [this.2]⟩
  · have h1 : toIcoMod hT (x - 1) t = t - toIcoDiv hT (x - 1) t • (2 * Real.pi) :=
      (self_sub_toIcoDiv_zsmul hT (x - 1) t).symm
    have h2 : D.toFun j (t - toIcoDiv hT (x - 1) t • (2 * Real.pi)) = D.toFun j t :=
      (D.periodic' j).sub_zsmul_eq (toIcoDiv hT (x - 1) t) (x := t)
    show D.toFun i u = D.toFun j (toIcoMod hT (x - 1) t)
    rw [h1, h2]
    exact hut
  · rintro ⟨hij, k, hk⟩
    refine hns ⟨hij, k - toIcoDiv hT (x - 1) t, ?_⟩
    have h1 : toIcoMod hT (x - 1) t = t - toIcoDiv hT (x - 1) t • (2 * Real.pi) :=
      (self_sub_toIcoDiv_zsmul hT (x - 1) t).symm
    simp only at hk
    rw [h1, zsmul_eq_mul] at hk
    push_cast
    linarith

/-- **Collars.**  Let the arcs `[lo κ, hi κ]` of the circles of a marked diagram, the `κ`-th one
on the circle `comp κ`, be shorter than `2π`, pairwise disjoint as arcs of the circles, and
mapped by the diagram into the domain of the chart `e₁`.  Then for some `0 < η ≤ 1` the longer
arcs `[lo κ - η, hi κ + η]` are still shorter than `2π`, pairwise disjoint and mapped into the
domain of the chart, and no parameter of a collar `[lo κ - η, lo κ)` or `(hi κ, hi κ + η]` is a
parameter of a vertex of the diagram. -/
theorem exists_collar [T2Space F] (D : MarkedDiagram J F n)
    {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {m : ℕ} (comp : Fin m → Fin n)
    (lo hi : Fin m → ℝ) (hlo : ∀ κ, lo κ ≤ hi κ) (hlen : ∀ κ, hi κ - lo κ < 2 * Real.pi)
    (hdisj : ∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ k : ℤ,
      u + k * (2 * Real.pi) ∉ Icc (lo μ) (hi μ))
    (hsrc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), D (comp κ) u ∈ e₁.source) :
    ∃ η > 0, η ≤ 1 ∧ (∀ κ, hi κ - lo κ + 2 * η < 2 * Real.pi) ∧
      (∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Icc (lo κ - η) (hi κ + η), ∀ k : ℤ,
        u + k * (2 * Real.pi) ∉ Icc (lo μ - η) (hi μ + η)) ∧
      (∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), D (comp κ) u ∈ e₁.source) ∧
      ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), u ∉ Icc (lo κ) (hi κ) →
        ∀ j t, D (comp κ) u = D j t → SameParam (comp κ) j u t := by
  -- the four conditions, for one arc or one pair of arcs
  have h1 : ∀ κ, ∃ η > 0, ∀ η' ∈ Ioc (0 : ℝ) η, hi κ - lo κ + 2 * η' < 2 * Real.pi := fun κ =>
    ⟨(2 * Real.pi - (hi κ - lo κ)) / 4, by linarith [hlen κ], fun η' hη' => by
      linarith [hη'.2, hlen κ]⟩
  have h2 : ∀ κ μ, ∃ η > 0, ∀ η' ∈ Ioc (0 : ℝ) η, κ ≠ μ → comp κ = comp μ →
      ∀ u ∈ Icc (lo κ - η') (hi κ + η'), ∀ k : ℤ,
        u + k * (2 * Real.pi) ∉ Icc (lo μ - η') (hi μ + η') := by
    intro κ μ
    by_cases hc : κ ≠ μ ∧ comp κ = comp μ
    · obtain ⟨η, hη, h⟩ := exists_pos_forall_add_notMem (hlo κ) (hlo μ) (hdisj κ μ hc.1 hc.2)
      exact ⟨η, hη, fun η' hη' _ _ u hu k hk =>
        h u ⟨by linarith [hu.1, hη'.2], by linarith [hu.2, hη'.2]⟩ k
          ⟨by linarith [hk.1, hη'.2], by linarith [hk.2, hη'.2]⟩⟩
    · exact ⟨1, one_pos, fun η' _ hne hcomp => absurd ⟨hne, hcomp⟩ hc⟩
  have h3 : ∀ κ, ∃ η > 0, ∀ η' ∈ Ioc (0 : ℝ) η, ∀ u ∈ Icc (lo κ - η') (hi κ + η'),
      D (comp κ) u ∈ e₁.source := by
    intro κ
    have hopen : IsOpen (D (comp κ) ⁻¹' e₁.source) :=
      e₁.open_source.preimage (D.contMDiff (comp κ)).continuous
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hopen (lo κ)
      (hsrc κ _ ⟨le_rfl, hlo κ⟩)
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hopen (hi κ)
      (hsrc κ _ ⟨hlo κ, le_rfl⟩)
    refine ⟨min ε₁ ε₂ / 2, by have := lt_min hε₁ hε₂; linarith, fun η' hη' u hu => ?_⟩
    have hm1 := min_le_left ε₁ ε₂
    have hm2 := min_le_right ε₁ ε₂
    rcases lt_or_ge u (lo κ) with hul | hul
    · refine hb₁ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hη'.2]
    · rcases le_or_gt u (hi κ) with huh | huh
      · exact hsrc κ u ⟨hul, huh⟩
      · refine hb₂ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.2, hη'.2]
  have h4 : ∀ κ, ∃ η > 0, ∀ η' ∈ Ioc (0 : ℝ) η, ∀ u ∈ Icc (lo κ - η') (hi κ + η'),
      u ∉ Icc (lo κ) (hi κ) → ∀ j t, D (comp κ) u = D j t → SameParam (comp κ) j u t := by
    intro κ
    obtain ⟨ε₁, hε₁, hb₁⟩ := exists_pos_forall_sameParam D (comp κ) (lo κ)
    obtain ⟨ε₂, hε₂, hb₂⟩ := exists_pos_forall_sameParam D (comp κ) (hi κ)
    refine ⟨min ε₁ ε₂ / 2, by have := lt_min hε₁ hε₂; linarith, fun η' hη' u hu hnot => ?_⟩
    have hm1 := min_le_left ε₁ ε₂
    have hm2 := min_le_right ε₁ ε₂
    rcases lt_or_ge u (lo κ) with hul | hul
    · exact hb₁ u ⟨by linarith [hu.1, hη'.2], by linarith⟩ hul.ne
    · rcases le_or_gt u (hi κ) with huh | huh
      · exact absurd ⟨hul, huh⟩ hnot
      · exact hb₂ u ⟨by linarith, by linarith [hu.2, hη'.2]⟩ huh.ne'
  obtain ⟨η₁, hη₁, -, H1⟩ := exists_pos_forall_Ioc h1
  obtain ⟨η₂, hη₂, -, H2⟩ := exists_pos_forall_Ioc
    (P := fun x : Fin m × Fin m => fun η' : ℝ => x.1 ≠ x.2 → comp x.1 = comp x.2 →
      ∀ u ∈ Icc (lo x.1 - η') (hi x.1 + η'), ∀ k : ℤ,
        u + k * (2 * Real.pi) ∉ Icc (lo x.2 - η') (hi x.2 + η')) (fun x => h2 x.1 x.2)
  obtain ⟨η₃, hη₃, -, H3⟩ := exists_pos_forall_Ioc h3
  obtain ⟨η₄, hη₄, hη₄1, H4⟩ := exists_pos_forall_Ioc h4
  have hη : 0 < min (min η₁ η₂) (min η₃ η₄) := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  have e1 : min (min η₁ η₂) (min η₃ η₄) ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : min (min η₁ η₂) (min η₃ η₄) ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : min (min η₁ η₂) (min η₃ η₄) ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : min (min η₁ η₂) (min η₃ η₄) ≤ η₄ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨_, hη, e4.trans hη₄1, fun κ => H1 κ _ ⟨hη, e1⟩, fun κ μ => H2 (κ, μ) _ ⟨hη, e2⟩,
    fun κ => H3 κ _ ⟨hη, e3⟩, fun κ => H4 κ _ ⟨hη, e4⟩⟩

/-- **A larger disc.**  Let `e₁` be a chart of the surface onto the plane and let the round
closed disc of radius `ρ` of this chart meet a marked diagram only in the open arcs
`(a κ, b κ)` of the circles.  Then the same holds for a larger radius. -/
theorem exists_radius [T2Space F] (D : MarkedDiagram J F n)
    {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (htar : e₁.target = univ)
    {ρ : ℝ} {m : ℕ} (comp : Fin m → Fin n) (a b : Fin m → ℝ)
    (hD : ∀ l u, D l u ∈ e₁.source → ‖e₁ (D l u)‖ ≤ ρ →
      ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Ioo (a κ) (b κ)) :
    ∃ ρ' > ρ, ∀ l u, D l u ∈ e₁.source → ‖e₁ (D l u)‖ ≤ ρ' →
      ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Ioo (a κ) (b κ) := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the compact set of the surface over the disc of radius `ρ + 1`
  have hC : IsCompact (e₁.symm '' Metric.closedBall 0 (ρ + 1)) :=
    (isCompact_closedBall 0 (ρ + 1)).image_of_continuousOn
      (e₁.continuousOn_symm.mono (by rw [htar]; exact subset_univ _))
  have hCmem : ∀ y ∈ e₁.source, ‖e₁ y‖ ≤ ρ + 1 → y ∈ e₁.symm '' Metric.closedBall 0 (ρ + 1) :=
    fun y hy hn => ⟨e₁ y, mem_closedBall_zero_iff.2 hn, e₁.left_inv hy⟩
  have hCsrc : ∀ y ∈ e₁.symm '' Metric.closedBall 0 (ρ + 1), y ∈ e₁.source := by
    rintro y ⟨v, -, rfl⟩
    exact e₁.map_target (by rw [htar]; exact mem_univ v)
  have key : ∀ l, ∃ ε > 0, ∀ ε' ∈ Ioc (0 : ℝ) ε, ∀ u, D l u ∈ e₁.source →
      ‖e₁ (D l u)‖ ≤ ρ + ε' →
      ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Ioo (a κ) (b κ) := by
    intro l
    set U : Set ℝ := {u | ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Ioo (a κ) (b κ)}
      with hU
    have hUopen : IsOpen U := by
      have : U = ⋃ κ, ⋃ (_ : comp κ = l), ⋃ k : ℤ,
          (fun u : ℝ => u + k * (2 * Real.pi)) ⁻¹' Ioo (a κ) (b κ) := by
        ext u
        constructor
        · rintro ⟨κ, hκ, k, hk⟩
          exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨hκ, mem_iUnion.2 ⟨k, hk⟩⟩⟩
        · intro h
          obtain ⟨κ, h⟩ := mem_iUnion.1 h
          obtain ⟨hκ, h⟩ := mem_iUnion.1 h
          obtain ⟨k, hk⟩ := mem_iUnion.1 h
          exact ⟨κ, hκ, k, hk⟩
      rw [this]
      exact isOpen_iUnion fun κ => isOpen_iUnion fun _ => isOpen_iUnion fun k =>
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
    have hUper : ∀ u (d : ℤ), u - d • (2 * Real.pi) ∈ U → u ∈ U := by
      rintro u d ⟨κ, hκ, k, hk⟩
      refine ⟨κ, hκ, k - d, ?_⟩
      rw [zsmul_eq_mul] at hk
      push_cast
      have e : u + ((k : ℝ) - d) * (2 * Real.pi) = u - d * (2 * Real.pi) + k * (2 * Real.pi) := by
        ring
      rw [e]
      exact hk
    set K : Set ℝ := (Icc 0 (2 * Real.pi) \ U) ∩ D l ⁻¹' (e₁.symm '' Metric.closedBall 0 (ρ + 1))
      with hK
    have hKc : IsCompact K :=
      (isCompact_Icc.diff hUopen).inter_right
        (hC.isClosed.preimage (D.contMDiff l).continuous)
    have hcont : ContinuousOn (fun u => ‖e₁ (D l u)‖) K :=
      (e₁.continuousOn.comp (D.contMDiff l).continuous.continuousOn
        fun u hu => hCsrc _ hu.2).norm
    -- reduction of a parameter to the interval `[0, 2π)`
    have hred : ∀ ε' : ℝ, ε' ≤ 1 → ∀ u, D l u ∈ e₁.source → ‖e₁ (D l u)‖ ≤ ρ + ε' → u ∉ U →
        ∃ u₀ ∈ K, ‖e₁ (D l u₀)‖ = ‖e₁ (D l u)‖ := by
      intro ε' hε' u hus hun hnot
      have h1 : toIcoMod hT 0 u = u - toIcoDiv hT 0 u • (2 * Real.pi) :=
        (self_sub_toIcoDiv_zsmul hT 0 u).symm
      have h2 : D l (toIcoMod hT 0 u) = D l u := by
        rw [h1]
        exact (D.periodic l).sub_zsmul_eq (toIcoDiv hT 0 u) (x := u)
      have h3 := toIcoMod_mem_Ico hT 0 u
      rw [zero_add] at h3
      refine ⟨toIcoMod hT 0 u, ⟨⟨⟨h3.1, h3.2.le⟩, fun hmem => hnot (hUper u _ (h1 ▸ hmem))⟩, ?_⟩,
        by rw [h2]⟩
      rw [mem_preimage, h2]
      exact hCmem _ hus (by linarith)
    by_cases hne : K.Nonempty
    · obtain ⟨u₁, hu₁, hmin⟩ := hKc.exists_isMinOn hne hcont
      have hgt : ρ < ‖e₁ (D l u₁)‖ := by
        by_contra hle
        rw [not_lt] at hle
        exact hu₁.1.2 (hD l u₁ (hCsrc _ hu₁.2) hle)
      refine ⟨min 1 ((‖e₁ (D l u₁)‖ - ρ) / 2), lt_min one_pos (by linarith),
        fun ε' hε' u hus hun => ?_⟩
      by_contra hnot
      obtain ⟨u₀, hu₀, he⟩ := hred ε' (hε'.2.trans (min_le_left _ _)) u hus hun hnot
      have := isMinOn_iff.1 hmin u₀ hu₀
      have h5 := min_le_right 1 ((‖e₁ (D l u₁)‖ - ρ) / 2)
      linarith [hε'.2]
    · refine ⟨1, one_pos, fun ε' hε' u hus hun => ?_⟩
      by_contra hnot
      obtain ⟨u₀, hu₀, -⟩ := hred ε' hε'.2 u hus hun hnot
      exact hne ⟨u₀, hu₀⟩
  obtain ⟨η, hη, -, H⟩ := exists_pos_forall_Ioc key
  exact ⟨ρ + η, by linarith, fun l u hus hun => H l η ⟨hη, le_rfl⟩ u hus hun⟩

end Diagram

end Diagram.ArcCollar
