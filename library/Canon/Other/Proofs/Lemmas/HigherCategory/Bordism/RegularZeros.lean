import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simple zeros of a family of functions on intervals

A function on an interval which is non-zero at the ends and has only simple zeros has finitely
many of them. Along a continuous family of such functions, with continuous derivatives, the ends
and the zeros listed in increasing order, the knots, move continuously and keep their number.

## Main definitions

* `Canon.Bordism.IsRegularOn`: a family of functions with simple zeros, none at an end.
* `Canon.Bordism.knot`: the `i`-th knot of a function on an interval.

## Main results

* `Canon.Bordism.IsRegularOn.ncard_knotSet_eq`: the number of knots is locally constant.
* `Canon.Bordism.IsRegularOn.continuous_knot`: the knots move continuously.
-/

open Set Filter Topology

namespace Canon.Bordism

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The knots of a function on `[a, b]`: the two ends and the zeros between them. -/
def knotSet (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  insert a (insert b {t ∈ Icc a b | f t = 0})

open Classical in
/-- The `i`-th knot, when there are `N + 2` of them. -/
noncomputable def knot (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) (i : Fin (N + 2)) : ℝ :=
  if h : (knotSet f a b).Finite then
    if h' : h.toFinset.card = N + 2 then h.toFinset.orderEmbOfFin h' i else i
  else i

/-- A strictly increasing list of all the knots is the list of knots. -/
theorem knot_eq_of_range {N : ℕ} {w : Fin (N + 2) → ℝ} (hw : StrictMono w)
    (h : range w = knotSet f a b) (i : Fin (N + 2)) : knot f a b N i = w i := by
  have hf : (knotSet f a b).Finite := h ▸ finite_range w
  have hc : hf.toFinset.card = N + 2 := by
    rw [← ncard_eq_toFinset_card _ hf, ← h, ncard_range_of_injective hw.injective,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [knot, dif_pos hf, dif_pos hc]
  exact congrFun (Finset.orderEmbOfFin_unique hc
    (fun i ↦ hf.mem_toFinset.2 (h ▸ mem_range_self i)) hw).symm i

theorem strictMono_knot (N : ℕ) (f : ℝ → ℝ) (a b : ℝ) : StrictMono (knot f a b N) := by
  intro i i' h
  simp only [knot]
  split_ifs with h₁ h₂
  · exact (h₁.toFinset.orderEmbOfFin h₂).strictMono h
  all_goals exact Nat.cast_lt.2 h

theorem range_knot {N : ℕ} (hf : (knotSet f a b).Finite) (hc : (knotSet f a b).ncard = N + 2) :
    range (knot f a b N) = knotSet f a b := by
  rw [ncard_eq_toFinset_card _ hf] at hc
  have : knot f a b N = hf.toFinset.orderEmbOfFin hc :=
    funext fun i ↦ by rw [knot, dif_pos hf, dif_pos hc]
  rw [this, Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]

/-- The first knot is the left end. -/
theorem knot_zero {N : ℕ} (hf : (knotSet f a b).Finite) (hc : (knotSet f a b).ncard = N + 2)
    (hab : a ≤ b) : knot f a b N 0 = a := by
  have h := range_knot hf hc
  obtain ⟨i, hi⟩ : a ∈ range (knot f a b N) := h ▸ mem_insert _ _
  refine le_antisymm (((strictMono_knot N f a b).monotone (Fin.zero_le i)).trans_eq hi) ?_
  rcases (h ▸ mem_range_self 0 : knot f a b N 0 ∈ knotSet f a b) with e | e | e
  · exact e.ge
  · exact hab.trans e.ge
  · exact e.1.1

/-- The last knot is the right end. -/
theorem knot_last {N : ℕ} (hf : (knotSet f a b).Finite) (hc : (knotSet f a b).ncard = N + 2)
    (hab : a ≤ b) : knot f a b N (Fin.last _) = b := by
  have h := range_knot hf hc
  obtain ⟨i, hi⟩ : b ∈ range (knot f a b N) := h ▸ mem_insert_of_mem _ (mem_insert _ _)
  refine le_antisymm ?_ (hi.ge.trans ((strictMono_knot N f a b).monotone (Fin.le_last i)))
  rcases (h ▸ mem_range_self _ : knot f a b N (Fin.last _) ∈ knotSet f a b) with e | e | e
  · exact e.le.trans hab
  · exact e.le
  · exact e.1.2

/-- A function is strictly monotone on an interval on which its derivative has no zero. -/
theorem strictMonoOn_or_strictAntiOn_Icc {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t ∈ Icc a b, deriv f t ≠ 0) : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  refine hf.continuousOn.strictMonoOn_of_injOn_Icc' hab fun x hx y hy e ↦ ?_
  by_contra hne
  wlog hxy : x < y generalizing x y
  · exact this y hy x hx e.symm (Ne.symm hne) ((lt_or_gt_of_ne hne).resolve_left hxy)
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_zero hxy hf.continuousOn e
  exact h t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩ ht'

section Family

variable {P : Type*} [TopologicalSpace P]

/-- A family of functions of a real variable with continuous derivative which on the intervals
`[a s, b s]` has only simple zeros, and none at an end. -/
structure IsRegularOn (F : ℝ × P → ℝ) (a b : P → ℝ) : Prop where
  continuous_left : Continuous a
  continuous_right : Continuous b
  lt : ∀ s, a s < b s
  continuous : Continuous F
  differentiable : ∀ s, Differentiable ℝ fun t ↦ F (t, s)
  continuous_deriv : Continuous fun q : ℝ × P ↦ deriv (fun t ↦ F (t, q.2)) q.1
  left_ne : ∀ s, F (a s, s) ≠ 0
  right_ne : ∀ s, F (b s, s) ≠ 0
  simple : ∀ s, ∀ t ∈ Icc (a s) (b s), F (t, s) = 0 → deriv (fun u ↦ F (u, s)) t ≠ 0

variable {F : ℝ × P → ℝ} {a b : P → ℝ}

namespace IsRegularOn

variable (h : IsRegularOn F a b)

include h in
theorem finite_zeros (s : P) : {t ∈ Icc (a s) (b s) | F (t, s) = 0}.Finite := by
  have hc : Continuous fun t ↦ F (t, s) := (h.differentiable s).continuous
  refine IsCompact.finite (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_eq hc continuous_const)) fun t ht ↦ ht.1) ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun t ht ↦ ?_
  have := (h.differentiable s t).hasDerivAt.eventually_ne (c := 0) (h.simple s t ht.1 ht.2)
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
  refine ⟨U, hUo, eq_singleton_iff_unique_mem.2 ⟨⟨htU, ht⟩, fun x hx ↦ ?_⟩⟩
  by_contra hne
  exact hU x hx.1 hne hx.2.2

include h in
theorem finite_knotSet (s : P) : (knotSet (fun t ↦ F (t, s)) (a s) (b s)).Finite :=
  ((h.finite_zeros s).insert _).insert _

include h in
/-- Near a parameter the zeros are one near each zero there. -/
theorem eventually_zeros {N : ℕ} {s₀ : P} {z : Fin N → ℝ} (hz : StrictMono z)
    (hr : range z = {t ∈ Icc (a s₀) (b s₀) | F (t, s₀) = 0}) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∃ w : Fin N → ℝ, StrictMono w ∧ (∀ i, |w i - z i| < ε) ∧
      range w = {t ∈ Icc (a s) (b s) | F (t, s) = 0} := by
  have hzi : ∀ i, z i ∈ Icc (a s₀) (b s₀) ∧ F (z i, s₀) = 0 := fun i ↦
    hr.subset (mem_range_self i)
  have hzo : ∀ i, z i ∈ Ioo (a s₀) (b s₀) := fun i ↦
    ⟨(hzi i).1.1.lt_of_ne fun e ↦ h.left_ne s₀ (e ▸ (hzi i).2),
      (hzi i).1.2.lt_of_ne fun e ↦ h.right_ne s₀ (e ▸ (hzi i).2)⟩
  obtain ⟨r, hr0, hrε, hrz, hrs⟩ : ∃ r, 0 < r ∧ r < ε ∧
      (∀ i, Icc (z i - r) (z i + r) ⊆ Ioo (a s₀) (b s₀) ∧
        ∀ t ∈ Icc (z i - r) (z i + r), deriv (fun u ↦ F (u, s₀)) t ≠ 0) ∧
      ∀ i i', i < i' → z i + r < z i' - r := by
    have h₁ : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), Icc (z i - r) (z i + r) ⊆ Ioo (a s₀) (b s₀) ∧
        ∀ t ∈ Icc (z i - r) (z i + r), deriv (fun u ↦ F (u, s₀)) t ≠ 0 := fun i ↦ by
      have hd : Continuous fun t ↦ deriv (fun u ↦ F (u, s₀)) t :=
        h.continuous_deriv.comp (Continuous.prodMk_left s₀)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_Ioo.mem_nhds (hzo i))
        ((isOpen_ne.preimage hd).mem_nhds (h.simple s₀ _ (hzi i).1 (hzi i).2)))
      filter_upwards [eventually_lt_nhds hδ] with r hr
      have hball : Icc (z i - r) (z i + r) ⊆ Metric.ball (z i) δ := fun t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨fun t ht ↦ (hsub (hball ht)).1, fun t ht ↦ (hsub (hball ht)).2⟩
    have h₂ : ∀ i i', ∀ᶠ r in 𝓝 (0 : ℝ), i < i' → z i + r < z i' - r := fun i i' ↦ by
      by_cases hii : i < i'
      · filter_upwards [eventually_lt_nhds (half_pos (sub_pos.2 (hz hii)))] with r hr _
        linarith
      · exact .of_forall fun _ h ↦ absurd h hii
    obtain ⟨r, ⟨hr₁, hr₂, hr₃⟩, hr0⟩ := (((eventually_lt_nhds hε).and
      ((eventually_all.2 h₁).and (eventually_all.2 fun i ↦ eventually_all.2 (h₂ i)))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    exact ⟨r, hr0, hr₁, hr₂, hr₃⟩
  let K := Icc (a s₀ - 1) (b s₀ + 1) \ ⋃ i, Ioo (z i - r) (z i + r)
  have hK : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have hA : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ K, ¬(a s ≤ t ∧ t ≤ b s ∧ F (t, s) = 0) := by
    refine hK.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have hcl : IsClosed {q : P × ℝ | a q.1 ≤ q.2 ∧ q.2 ≤ b q.1 ∧ F (q.2, q.1) = 0} :=
      (isClosed_le (h.continuous_left.comp continuous_fst) continuous_snd).inter
        ((isClosed_le continuous_snd (h.continuous_right.comp continuous_fst)).inter
          (isClosed_eq (h.continuous.comp (continuous_snd.prodMk continuous_fst)) continuous_const))
    refine hcl.isOpen_compl.mem_nhds fun hmem ↦ ht.2 ?_
    obtain ⟨i, rfl⟩ : t ∈ range z := hr ▸ ⟨⟨hmem.1, hmem.2.1⟩, hmem.2.2⟩
    exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩
  have hB : ∀ i, ∀ᶠ s in 𝓝 s₀, a s < z i - r ∧ z i + r < b s ∧
      (∀ t ∈ Icc (z i - r) (z i + r), deriv (fun u ↦ F (u, s)) t ≠ 0) ∧
      F (z i - r, s) * F (z i + r, s) < 0 := fun i ↦ by
    refine ((h.continuous_left.tendsto s₀).eventually_lt_const
      ((hrz i).1 (left_mem_Icc.2 (by linarith))).1).and
      (((h.continuous_right.tendsto s₀).eventually_const_lt
        ((hrz i).1 (right_mem_Icc.2 (by linarith))).2).and (.and ?_ ?_))
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
      exact (isOpen_ne.preimage (h.continuous_deriv.comp
        (continuous_snd.prodMk continuous_fst))).mem_nhds (x := (s₀, t)) ((hrz i).2 t ht)
    · have hmd : StrictMonoOn (fun t ↦ F (t, s₀)) (Icc (z i - r) (z i + r)) ∨
          StrictAntiOn (fun t ↦ F (t, s₀)) (Icc (z i - r) (z i + r)) :=
        strictMonoOn_or_strictAntiOn_Icc (by linarith) (h.differentiable s₀).continuous (hrz i).2
      have h0 : F (z i - r, s₀) * F (z i + r, s₀) < 0 := by
        rcases hmd with hm | hm
        · have e₁ := hm (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩
            (show z i - r < z i by linarith)
          have e₂ := hm ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
            (show z i < z i + r by linarith)
          simp only [(hzi i).2] at e₁ e₂
          exact mul_neg_of_neg_of_pos e₁ e₂
        · have e₁ := hm (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩
            (show z i - r < z i by linarith)
          have e₂ := hm ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
            (show z i < z i + r by linarith)
          simp only [(hzi i).2] at e₁ e₂
          exact mul_neg_of_pos_of_neg e₁ e₂
      exact (((h.continuous.comp (Continuous.prodMk_right _)).mul
        (h.continuous.comp (Continuous.prodMk_right _))).tendsto s₀).eventually_lt_const h0
  filter_upwards [hA, eventually_all.2 hB,
    (h.continuous_left.tendsto s₀).eventually_const_lt (sub_one_lt (a s₀)),
    (h.continuous_right.tendsto s₀).eventually_lt_const (lt_add_one (b s₀))] with s hA hB ha hb
  have hex : ∀ i, ∃ w ∈ Ioo (z i - r) (z i + r), F (w, s) = 0 := fun i ↦ by
    have hc : ContinuousOn (fun t ↦ F (t, s)) (Icc (z i - r) (z i + r)) :=
      (h.differentiable s).continuous.continuousOn
    rcases mul_neg_iff.1 (hB i).2.2.2 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact intermediate_value_Ioo' (by linarith) hc ⟨e₂, e₁⟩
    · exact intermediate_value_Ioo (by linarith) hc ⟨e₁, e₂⟩
  choose w hw hw0 using hex
  refine ⟨w, fun i i' hi ↦ ?_, fun i ↦ ?_, eq_of_subset_of_subset ?_ ?_⟩
  · linarith [hrs i i' hi, (hw i).2, (hw i').1]
  · rw [abs_lt]; exact ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨by linarith [(hw i).1, (hB i).1], by linarith [(hw i).2, (hB i).2.1]⟩, hw0 i⟩
  · rintro t ⟨ht, ht0⟩
    by_cases hu : t ∈ ⋃ i, Ioo (z i - r) (z i + r)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      refine ⟨i, ?_⟩
      rcases strictMonoOn_or_strictAntiOn_Icc (by linarith) (h.differentiable s).continuous
        (hB i).2.2.1 with hm | hm
      · exact hm.injOn (Ioo_subset_Icc_self (hw i)) (Ioo_subset_Icc_self hi)
          ((hw0 i).trans ht0.symm)
      · exact hm.injOn (Ioo_subset_Icc_self (hw i)) (Ioo_subset_Icc_self hi)
          ((hw0 i).trans ht0.symm)
    · exact absurd ⟨ht.1, ht.2, ht0⟩ (hA t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hu⟩)

include h in
/-- Near a parameter the knots are one near each knot there. -/
theorem eventually_knots {N : ℕ} {s₀ : P}
    (hc : (knotSet (fun t ↦ F (t, s₀)) (a s₀) (b s₀)).ncard = N + 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, (knotSet (fun t ↦ F (t, s)) (a s) (b s)).ncard = N + 2 ∧
      ∀ i, |knot (fun t ↦ F (t, s)) (a s) (b s) N i -
        knot (fun t ↦ F (t, s₀)) (a s₀) (b s₀) N i| < ε := by
  have key : ∀ {s : P} {M : ℕ} (w : Fin M → ℝ), StrictMono w →
      range w = {t ∈ Icc (a s) (b s) | F (t, s) = 0} →
      StrictMono (Fin.cons (a s) (Fin.snoc w (b s)) : Fin (M + 2) → ℝ) ∧
      range (Fin.cons (a s) (Fin.snoc w (b s)) : Fin (M + 2) → ℝ) =
        knotSet (fun t ↦ F (t, s)) (a s) (b s) := by
    intro s M w hw hr
    have hin : ∀ i, a s < w i ∧ w i < b s := fun i ↦ by
      obtain ⟨hi, h0⟩ := hr.subset (mem_range_self i)
      exact ⟨hi.1.lt_of_ne fun e ↦ h.left_ne s (e ▸ h0),
        hi.2.lt_of_ne fun e ↦ h.right_ne s (e ▸ h0)⟩
    refine ⟨fun i i' hii ↦ ?_, by rw [Fin.range_cons, Fin.range_snoc, hr]; rfl⟩
    induction i' using Fin.cases with
    | zero => exact absurd hii (Fin.not_lt_zero _)
    | succ i' =>
      induction i using Fin.cases with
      | zero =>
        induction i' using Fin.lastCases with
        | last => simpa using h.lt s
        | cast i' => simpa using (hin i').1
      | succ i =>
        induction i using Fin.lastCases with
        | last => exact absurd (Fin.succ_lt_succ_iff.1 hii) (not_lt.2 (Fin.le_last i'))
        | cast i =>
          induction i' using Fin.lastCases with
          | last => simpa using (hin i).2
          | cast i' =>
            simpa using hw (Fin.castSucc_lt_castSucc_iff.1 (Fin.succ_lt_succ_iff.1 hii))
  have hfin := (h.finite_zeros s₀)
  obtain ⟨z, hz, hr⟩ : ∃ z : Fin hfin.toFinset.card → ℝ,
      StrictMono z ∧ range z = {t ∈ Icc (a s₀) (b s₀) | F (t, s₀) = 0} :=
    ⟨_, (hfin.toFinset.orderEmbOfFin rfl).strictMono,
      by rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]⟩
  obtain ⟨hm₀, hr₀⟩ := key z hz hr
  obtain rfl : hfin.toFinset.card = N := by
    rw [← hr₀, ncard_range_of_injective hm₀.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hc
    omega
  filter_upwards [h.eventually_zeros hz hr hε, (h.continuous_left.tendsto s₀).eventually
      (Metric.ball_mem_nhds _ hε), (h.continuous_right.tendsto s₀).eventually
      (Metric.ball_mem_nhds _ hε)] with s hw ha hb
  obtain ⟨w, hwm, hwd, hwr⟩ := hw
  obtain ⟨hm, hr'⟩ := key w hwm hwr
  refine ⟨by rw [← hr', ncard_range_of_injective hm.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin], fun i ↦ ?_⟩
  rw [knot_eq_of_range hm hr', knot_eq_of_range hm₀ hr₀]
  induction i using Fin.cases with
  | zero => simpa [Real.dist_eq] using ha
  | succ i =>
    induction i using Fin.lastCases with
    | last => simpa [Real.dist_eq] using hb
    | cast i => simpa using hwd i

include h in
/-- Over a connected space of parameters the number of knots is constant. -/
theorem ncard_knotSet_eq [PreconnectedSpace P] (s s' : P) :
    (knotSet (fun t ↦ F (t, s)) (a s) (b s)).ncard =
      (knotSet (fun t ↦ F (t, s')) (a s') (b s')).ncard := by
  have : IsLocallyConstant fun s ↦ (knotSet (fun t ↦ F (t, s)) (a s) (b s)).ncard :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ ↦ by
      have h2 : 2 ≤ (knotSet (fun t ↦ F (t, s₀)) (a s₀) (b s₀)).ncard := by
        rw [← ncard_pair (h.lt s₀).ne]
        exact ncard_le_ncard (insert_subset_insert (singleton_subset_iff.2 (mem_insert _ _)))
          (h.finite_knotSet s₀)
      filter_upwards [h.eventually_knots (N := (knotSet (fun t ↦ F (t, s₀))
          (a s₀) (b s₀)).ncard - 2)
        (s₀ := s₀) (by omega) one_pos] with s hs
      omega
  exact this.apply_eq_of_preconnectedSpace s s'

include h in
/-- The knots move continuously. -/
theorem continuous_knot {N : ℕ}
    (hc : ∀ s, (knotSet (fun t ↦ F (t, s)) (a s) (b s)).ncard = N + 2) :
    Continuous fun s ↦ knot (fun t ↦ F (t, s)) (a s) (b s) N :=
  continuous_pi fun i ↦ continuous_iff_continuousAt.2 fun s₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦
    (h.eventually_knots (hc s₀) hε).mono fun s hs ↦ (Real.dist_eq _ _).trans_lt (hs.2 i)

end IsRegularOn

end Family

end Canon.Bordism
