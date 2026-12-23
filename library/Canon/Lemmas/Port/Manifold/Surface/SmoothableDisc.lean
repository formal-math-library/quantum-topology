import Canon.Lemmas.Port.Manifold.Surface.Smoothable
/-!
# Smoothing inside the open disc

A smooth family of charts on the open unit disc is the standard one up to a homeomorphism of the
closed disc that fixes the circle. The disc is covered by squares whose size shrinks towards the
circle, in eight classes of squares with disjoint enlargements; the identity is changed in the
squares of one class after another, each change keeping the image of the enlarged square, so the
changes tend to nothing at the circle.

## Main results

* `Port.IsSmoothFamily.exists_regular_disc`: the homeomorphism.
-/

noncomputable section

open Set Metric Function Filter
open scoped Topology

namespace Port

variable {𝒜 : Set (OpenPartialHomeomorph ℂ ℂ)}

/-- Regularity in every chart depends on the map near the point only. -/
lemma IsRegularFor.congr_of_eventuallyEq {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} {f f' : X → ℂ} {x : X} (h : IsRegularFor 𝒜 f x)
    (he : f' =ᶠ[𝓝 x] f) : IsRegularFor 𝒜 f' x := fun χ hχ hx => by
  refine (h χ hχ hx).congr_of_eventuallyEq ?_
  have ht := χ.continuousAt_symm (χ.map_source hx)
  rw [ContinuousAt, χ.left_inv hx] at ht
  exact ht.eventually he

namespace DiscSquares

/-- A square of side `2⁻ⁿ` in the band at distance about `2⁻ⁿ` from the circle. -/
def square (p : ℕ × ℤ × ℤ) : Set ℂ :=
  {z | 1 - (1 / 2) ^ p.1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - (1 / 2) ^ p.1 / 2 ∧
    |2 ^ p.1 * z.re - p.2.1 - 1 / 2| ≤ 1 / 2 ∧ |2 ^ p.1 * z.im - p.2.2 - 1 / 2| ≤ 1 / 2}

/-- The enlarged square. -/
def window (p : ℕ × ℤ × ℤ) : Set ℂ :=
  {z | 1 - 6 / 5 * (1 / 2) ^ p.1 < ‖z‖ ∧ ‖z‖ < 1 - 9 / 20 * (1 / 2) ^ p.1 ∧
    |2 ^ p.1 * z.re - p.2.1 - 1 / 2| < 4 / 5 ∧ |2 ^ p.1 * z.im - p.2.2 - 1 / 2| < 4 / 5}

/-- The class of a square. -/
def parity (p : ℕ × ℤ × ℤ) : ZMod 2 × ZMod 2 × ZMod 2 := (p.1, p.2.1, p.2.2)

variable {p q : ℕ × ℤ × ℤ} {z : ℂ}

/-- A window is open. -/
lemma isOpen_window (p : ℕ × ℤ × ℤ) : IsOpen (window p) :=
  by
  simp only [window, ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- A window lies in the open disc. -/
lemma window_subset_ball : window p ⊆ ball 0 1 := fun z hz =>
  mem_ball_zero_iff.2 (hz.2.1.trans_le (sub_le_self _ (by positivity)))

/-- A square lies in its window. -/
lemma square_subset_window : square p ⊆ window p := fun z hz => by
  have : (0 : ℝ) < (1 / 2) ^ p.1 := by positivity
  exact ⟨by linarith [hz.1], by linarith [hz.2.1], lt_of_le_of_lt hz.2.2.1 (by norm_num),
    lt_of_le_of_lt hz.2.2.2 (by norm_num)⟩

/-- A square is compact. -/
lemma isCompact_square (p : ℕ × ℤ × ℤ) : IsCompact (square p) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (by
      simp only [square, ofPred_and]
      repeat' apply IsClosed.inter
      all_goals exact isClosed_le (by fun_prop) (by fun_prop))
    fun z hz => ball_subset_closedBall (window_subset_ball (square_subset_window hz))

/-- Every point of the open disc lies in a square. -/
lemma exists_mem_square (hz : z ∈ ball (0 : ℂ) 1) : ∃ p, z ∈ square p := by
  have h : ∃ n : ℕ, ‖z‖ ≤ 1 - (1 / 2) ^ n / 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 (mem_ball_zero_iff.1 hz))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    exact ⟨n, by linarith⟩
  classical
  refine ⟨(Nat.find h, ⌊2 ^ Nat.find h * z.re⌋, ⌊2 ^ Nat.find h * z.im⌋), ?_, Nat.find_spec h,
    ?_, ?_⟩
  · rcases eq_or_ne (Nat.find h) 0 with h0 | h0
    · simp only [h0, pow_zero, sub_self]
      exact norm_nonneg z
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have := not_le.1 (Nat.find_min h (m := m) (by omega))
      simp only [hm, pow_succ]
      linarith
  all_goals
    simp only
    rw [abs_le]
    constructor <;>
      linarith [Int.floor_le (2 ^ Nat.find h * z.re), Int.lt_floor_add_one (2 ^ Nat.find h * z.re),
        Int.floor_le (2 ^ Nat.find h * z.im), Int.lt_floor_add_one (2 ^ Nat.find h * z.im)]

/-- Windows of one parity that meet are equal. -/
lemma eq_of_parity_eq (h : parity p = parity q) (hp : z ∈ window p) (hq : z ∈ window q) :
    p = q := by
  obtain ⟨n, a, b⟩ := p
  obtain ⟨m, c, d⟩ := q
  simp only [parity, Prod.mk.injEq] at h
  have hn : n = m := by
    by_contra hne
    have key : ∀ n m : ℕ, (n : ZMod 2) = m → n < m → 1 - 6 / 5 * (1 / 2 : ℝ) ^ m < ‖z‖ →
        ‖z‖ < 1 - 9 / 20 * (1 / 2 : ℝ) ^ n → False := fun n m h hlt h1 h2 => by
      have h' := (ZMod.natCast_eq_natCast_iff' n m 2).1 h
      have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ (n + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_add] at this
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      linarith
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key n m h.1 hlt hq.1 hp.2.1
    · exact key m n h.1.symm hlt hp.1 hq.2.1
  subst hn
  have key : ∀ (a c : ℤ) (x : ℝ), (a : ZMod 2) = c → |x - a - 1 / 2| < 4 / 5 →
      |x - c - 1 / 2| < 4 / 5 → a = c := fun a c x h h1 h2 => by
    have h' := (ZMod.intCast_eq_intCast_iff' a c 2).1 h
    rw [abs_lt] at h1 h2
    have h3 : (a : ℝ) - c < 2 := by linarith
    have h4 : (-2 : ℝ) < a - c := by linarith
    have h3' : a - c < 2 := by exact_mod_cast h3
    have h4' : -2 < a - c := by exact_mod_cast h4
    omega
  rw [key a c _ h.2.1 hp.2.2.1 hq.2.2.1, key b d _ h.2.2 hp.2.2.2 hq.2.2.2]

/-- Inside a smaller disc only finitely many windows are met. -/
lemma finite_meet {r : ℝ} (hr : r < 1) : {p | (window p ∩ ball 0 r).Nonempty}.Finite := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hr) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ((finite_Iio (N + 1)).prod ((finite_Icc (-(2 ^ N + 2) : ℤ) (2 ^ N + 2)).prod
    (finite_Icc (-(2 ^ N + 2) : ℤ) (2 ^ N + 2)))).subset ?_
  rintro ⟨n, a, b⟩ ⟨z, hz, hzr⟩
  rw [mem_ball_zero_iff] at hzr
  have hn : n < N + 1 := by
    by_contra hn
    have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ (N + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at this
    have : (0 : ℝ) < (1 / 2) ^ N := by positivity
    linarith [hz.1]
  have key : ∀ (x : ℝ) (a : ℤ), |x| < 1 → |2 ^ n * x - a - 1 / 2| < 4 / 5 →
      a ∈ Icc (-(2 ^ N + 2) : ℤ) (2 ^ N + 2) := fun x a hx h => by
    have h1 : |2 ^ n * x| ≤ 2 ^ N := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ n by positivity)]
      calc (2 : ℝ) ^ n * |x| ≤ 2 ^ n * 1 := by gcongr
        _ ≤ 2 ^ N := by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_le] at h1
    rw [abs_lt] at h
    constructor
    · have : (-(2 ^ N + 2) : ℝ) ≤ a := by linarith
      exact_mod_cast this
    · have : (a : ℝ) ≤ 2 ^ N + 2 := by linarith
      exact_mod_cast this
  have h1 : ‖z‖ < 1 := hzr.trans hr
  exact ⟨hn, key z.re a ((Complex.abs_re_le_norm z).trans_lt h1) hz.2.2.1,
    key z.im b ((Complex.abs_im_le_norm z).trans_lt h1) hz.2.2.2⟩

/-- Closed subsets of the windows have a union that is closed in the open disc. -/
lemma isOpen_ball_diff_iUnion (P : Set (ℕ × ℤ × ℤ)) {F : ℕ × ℤ × ℤ → Set ℂ}
    (hF : ∀ p ∈ P, IsClosed (F p) ∧ F p ⊆ window p) :
    IsOpen (ball 0 1 \ ⋃ p ∈ P, F p) := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hzF⟩ => ?_
  obtain ⟨r, hzr, hr⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hfin := (finite_meet hr).inter_of_right P
  refine mem_of_superset (((show IsOpen (ball (0 : ℂ) r) from isOpen_ball).sdiff
    (hfin.isClosed_biUnion fun p hp => (hF p hp.1).1)).mem_nhds ⟨mem_ball_zero_iff.2 hzr, ?_⟩) ?_
  · exact fun h => hzF (biUnion_subset_biUnion_left inter_subset_left h)
  · rintro y ⟨hy, hyF⟩
    refine ⟨ball_subset_ball hr.le hy, fun h => hyF ?_⟩
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨p, ⟨hp, y, (hF p hp).2 hyp, hy⟩, hyp⟩

/-- Near the circle the windows are small. -/
lemma exists_window_small {δ : ℝ} (hδ : 0 < δ) : ∃ r < (1 : ℝ), ∀ p, ∀ y ∈ window p, r ≤ ‖y‖ →
    ∀ y' ∈ window p, dist y' y < δ := by
  refine ⟨1 - δ / 10, by linarith, fun p y hy hr y' hy' => ?_⟩
  have hpos : (0 : ℝ) < 2 ^ p.1 := by positivity
  have he : (2 : ℝ) ^ p.1 * (1 / 2) ^ p.1 = 1 := by rw [← mul_pow]; norm_num
  have hsmall : (1 / 2 : ℝ) ^ p.1 < δ / 4 := by linarith [hy.2.1]
  have key : ∀ (x x' : ℝ) (a : ℤ), |2 ^ p.1 * x - a - 1 / 2| < 4 / 5 →
      |2 ^ p.1 * x' - a - 1 / 2| < 4 / 5 → |x' - x| < δ / 2 := fun x x' a h h' => by
    rw [abs_lt] at h h' ⊢
    have h2 : 2 < 2 ^ p.1 * (δ / 2) := by
      have := mul_lt_mul_of_pos_left hsmall hpos
      linarith
    constructor <;> nlinarith
  calc dist y' y = ‖y' - y‖ := dist_eq_norm _ _
    _ ≤ |(y' - y).re| + |(y' - y).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < δ := by
      rw [Complex.sub_re, Complex.sub_im]
      linarith [key _ _ _ hy.2.2.1 hy'.2.2.1, key _ _ _ hy.2.2.2 hy'.2.2.2]

/-- The state of the construction: a homeomorphism of the closed disc, fixed on the circle, that is
regular near the squares of the classes `s`. -/
def IsState (𝒜 : Set (OpenPartialHomeomorph ℂ ℂ)) (s : Set (ZMod 2 × ZMod 2 × ZMod 2))
    (σ : ℂ → ℂ) : Prop :=
  ContinuousOn σ (closedBall 0 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, σ z = z) ∧
    BijOn σ (ball 0 1) (ball 0 1) ∧ ∃ O, IsOpen O ∧ O ⊆ ball 0 1 ∧
      (∀ z ∈ O, IsRegularFor 𝒜 σ z) ∧ ∀ p, parity p ∈ s → square p ⊆ O

/-- A change in one window, keeping its image, regular also near its square. -/
lemma exists_change (h𝒜 : IsSmoothFamily 𝒜) (hcov : ∀ z ∈ ball (0 : ℂ) 1, ∃ χ ∈ 𝒜, z ∈ χ.source)
    {σ : ℂ → ℂ} {C O : Set ℂ} (hσ : ContinuousOn σ (ball 0 1)) (hi : InjOn σ (ball 0 1))
    (hO : IsOpen O) (hreg : ∀ z ∈ O, IsRegularFor 𝒜 σ z) (hC : IsClosed C)
    (p : ℕ × ℤ × ℤ) (hCO : C ∩ window p ⊆ O) :
    ∃ f, IsAdjustedNear 𝒜 (window p) f ((C ∩ window p) ∪ square p) ∧
      f '' window p = σ '' window p ∧
      ∃ T, IsCompact T ∧ T ⊆ window p ∧ ∀ z, z ∉ T → f z = σ z := by
  set W := window p
  have hW : IsOpen W := isOpen_window p
  have hnb : ∀ x : square p, ∃ χ ∈ 𝒜, ∃ N : Set ℂ, IsCompact N ∧ N ∈ 𝓝 (x : ℂ) ∧
      N ⊆ χ.source ∩ W := fun x => by
    obtain ⟨χ, hχ, hx⟩ := hcov x (window_subset_ball (square_subset_window x.2))
    obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
      ((χ.open_source.inter hW).mem_nhds ⟨hx, square_subset_window x.2⟩)
    exact ⟨χ, hχ, N, hNc, hN, hNs⟩
  choose χ hχ N hNc hN hNs using hnb
  obtain ⟨t, ht⟩ := (isCompact_square p).elim_finite_subcover (fun x => interior (N x))
    (fun x => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hN ⟨x, hx⟩)⟩
  suffices h : ∀ t : Finset (square p),
      ∃ f, IsAdjustedNear 𝒜 W f ((C ∩ W) ∪ ⋃ x ∈ t, N x) ∧ f '' W = σ '' W ∧
        ∃ T, IsCompact T ∧ T ⊆ W ∧ ∀ z, z ∉ T → f z = σ z by
    obtain ⟨f, ⟨hc, hi, O', hO', hO'W, hsub, hr⟩, him⟩ := h t
    exact ⟨f, ⟨hc, hi, O', hO', hO'W,
      (union_subset_union_right _ (ht.trans (iUnion₂_mono fun x _ => interior_subset))).trans hsub,
      hr⟩, him⟩
  intro t
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨σ, ⟨hσ.mono window_subset_ball, hi.mono window_subset_ball, O ∩ W, hO.inter hW,
      inter_subset_right, ?_, fun z hz => hreg z hz.1⟩, rfl, ∅, isCompact_empty, empty_subset _,
      fun _ _ => rfl⟩
    simpa using show C ∩ W ⊆ O ∩ W from fun z hz => ⟨hCO hz, hz.2⟩
  | insert x t _ ih =>
    obtain ⟨f, hf, him, T, hT, hTW, hTe⟩ := ih
    obtain ⟨f', hf', him', T', hT', hT'W, hT'e⟩ := hf.exists_union h𝒜 hW
      (by
        rw [closure_union, (t.isCompact_biUnion fun y _ => hNc y).isClosed.closure_eq,
          union_inter_distrib_right]
        refine union_subset_union (fun z hz => ⟨?_, hz.2⟩) inter_subset_left
        exact hC.closure_subset_iff.2 inter_subset_left hz.1)
      (hχ x) (hNc x) (hNs x)
    refine ⟨f', ?_, him'.trans him, T ∪ T', hT.union hT', union_subset hTW hT'W, fun z hz => ?_⟩
    · rwa [Finset.set_biUnion_insert, union_comm (N x), ← union_assoc]
    · rw [mem_union, not_or] at hz
      rw [hT'e z hz.2, hTe z hz.1]

/-- One more class. -/
lemma exists_state_insert (h𝒜 : IsSmoothFamily 𝒜)
    (hcov : ∀ z ∈ ball (0 : ℂ) 1, ∃ χ ∈ 𝒜, z ∈ χ.source) {s : Set (ZMod 2 × ZMod 2 × ZMod 2)}
    {σ : ℂ → ℂ} (hσ : IsState 𝒜 s σ) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    ∃ σ', IsState 𝒜 (insert c s) σ' := by
  classical
  obtain ⟨hσc, hσS, hσb, O, hO, hOb, hreg, hsO⟩ := hσ
  set C : Set ℂ := closure (⋃ p ∈ {p | parity p ∈ s}, square p)
  have hCb : C ∩ ball 0 1 ⊆ ⋃ p ∈ {p | parity p ∈ s}, square p := fun z hz => by
    by_contra h
    have ho := isOpen_ball_diff_iUnion {p | parity p ∈ s}
      fun p _ => ⟨(isCompact_square p).isClosed, square_subset_window⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hz.1 _ ho ⟨hz.2, h⟩
    exact hy.2 hy'
  choose f hf him T hT hTW hTe using fun p => exists_change h𝒜 hcov
    (hσc.mono ball_subset_closedBall) hσb.injOn hO hreg (isClosed_closure : IsClosed C) p
    fun z hz => iUnion₂_subset (fun q hq => hsO q hq) (hCb ⟨hz.1, window_subset_ball hz.2⟩)
  let σ' : ℂ → ℂ := fun z =>
    if h : ∃ p, parity p = c ∧ z ∈ window p then f h.choose z else σ z
  have hin : ∀ p, parity p = c → ∀ z ∈ window p, σ' z = f p z := fun p hp z hz => by
    have h : ∃ p, parity p = c ∧ z ∈ window p := ⟨p, hp, hz⟩
    show dite _ _ _ = _
    rw [dif_pos h, eq_of_parity_eq (h.choose_spec.1.trans hp.symm) h.choose_spec.2 hz]
  have hout : ∀ z, (∀ p, parity p = c → z ∉ window p) → σ' z = σ z := fun z h =>
    dif_neg fun ⟨p, hp, hz⟩ => h p hp hz
  set R : Set ℂ := ⋃ p ∈ {p | parity p = c}, T p
  have hR : IsOpen (ball 0 1 \ R) :=
    isOpen_ball_diff_iUnion _ fun p _ => ⟨(hT p).isClosed, hTW p⟩
  have hsame : ∀ z, z ∉ R → σ' z = σ z := fun z hz => by
    by_cases h : ∃ p, parity p = c ∧ z ∈ window p
    · obtain ⟨p, hp, hzp⟩ := h
      rw [hin p hp z hzp, hTe p z fun h' => hz (mem_iUnion₂.2 ⟨p, hp, h'⟩)]
    · push Not at h
      exact hout z h
  have hnb : ∀ z ∈ ball (0 : ℂ) 1, z ∈ R ∨ σ' =ᶠ[𝓝 z] σ := fun z hz => or_iff_not_imp_left.2
    fun h => eventually_of_mem (hR.mem_nhds ⟨hz, h⟩) fun y hy => hsame y hy.2
  -- a point goes where a point of the same window went
  have hpos : ∀ z, σ' z = σ z ∨ ∃ p, parity p = c ∧ z ∈ window p ∧ σ' z ∈ σ '' window p :=
    fun z => by
      by_cases h : ∃ p, parity p = c ∧ z ∈ window p
      · obtain ⟨p, hp, hzp⟩ := h
        exact .inr ⟨p, hp, hzp, by
          rw [hin p hp z hzp, ← him p]; exact mem_image_of_mem _ hzp⟩
      · push Not at h
        exact .inl (hout z h)
  have hsphere : ∀ z ∈ sphere (0 : ℂ) 1, σ' z = z := fun z hz => by
    rw [hout z fun p _ h => (mem_ball_zero_iff.1 (window_subset_ball h)).ne
      (mem_sphere_zero_iff_norm.1 hz), hσS z hz]
  have hmaps : MapsTo σ' (ball 0 1) (ball 0 1) := fun z hz => by
    rcases hpos z with h | ⟨p, -, -, y, hy, hyz⟩
    · exact h ▸ hσb.mapsTo hz
    · exact hyz ▸ hσb.mapsTo (window_subset_ball hy)
  refine ⟨σ', fun z hz => ?_, hsphere, ⟨hmaps, fun a ha b hb hab => ?_, fun w hw => ?_⟩,
    (⋃ p ∈ {p | parity p = c}, (hf p).2.2.choose) ∪ O \ R, ?_, ?_, ?_, ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
      refine ContinuousAt.continuousWithinAt ?_
      rcases hnb z hzb with h | h
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h
        exact ((hf p).1.congr (hin p hp)).continuousAt ((isOpen_window p).mem_nhds (hTW p hzp))
      · exact (((hσc.mono ball_subset_closedBall).continuousAt
          (isOpen_ball.mem_nhds hzb)).congr h.symm)
    · have hzS : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 heq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hσc) (ε / 2)
        (half_pos hε)
      obtain ⟨r, hr, hsmall⟩ := exists_window_small hδ
      obtain ⟨δ', hδ', hc'⟩ := Metric.continuousWithinAt_iff.1 (hσc z hz) (ε / 2) (half_pos hε)
      refine ⟨min δ' (1 - r), lt_min hδ' (sub_pos.2 hr), fun y hy hyz => ?_⟩
      have h1 := hc' hy (hyz.trans_le (min_le_left _ _))
      rw [hsphere z hzS, ← hσS z hzS]
      rcases hpos y with h | ⟨p, -, hyp, y', hy', hyy'⟩
      · rw [h]
        exact h1.trans (half_lt_self hε)
      · have hry : r ≤ ‖y‖ := by
          have := norm_sub_norm_le z y
          rw [heq] at this
          linarith [hyz.trans_le (min_le_right δ' (1 - r)), dist_eq_norm' y z]
        rw [← hyy']
        have h2 := hu y' (ball_subset_closedBall (window_subset_ball hy')) y hy
          (hsmall p y hyp hry y' hy')
        exact (dist_triangle _ (σ y) _).trans_lt (by linarith)
  · -- injectivity
    have key : ∀ a ∈ ball (0 : ℂ) 1, ∀ b, ∀ p, parity p = c → b ∈ window p → σ' a = σ' b →
        a ∈ window p := fun a ha b p hp hb h => by
      obtain ⟨b', hb', hbb'⟩ := (him p).subset (mem_image_of_mem (f p) hb)
      rw [hin p hp b hb, ← hbb'] at h
      rcases hpos a with h' | ⟨q, hq, haq, a', ha', haa'⟩
      · rw [h'] at h
        rwa [hσb.injOn ha (window_subset_ball hb') h]
      · rw [← haa'] at h
        rw [hσb.injOn (window_subset_ball ha') (window_subset_ball hb') h] at ha'
        rwa [eq_of_parity_eq (hp.trans hq.symm) hb' ha']
    by_cases h : ∃ p, parity p = c ∧ b ∈ window p
    · obtain ⟨p, hp, hbp⟩ := h
      have hap := key a ha b p hp hbp hab
      rw [hin p hp a hap, hin p hp b hbp] at hab
      exact (hf p).2.1 hap hbp hab
    · by_cases h' : ∃ p, parity p = c ∧ a ∈ window p
      · obtain ⟨p, hp, hap⟩ := h'
        exact absurd ⟨p, hp, key b hb a p hp hap hab.symm⟩ h
      · push Not at h h'
        rw [hout a h', hout b h] at hab
        exact hσb.injOn ha hb hab
  · obtain ⟨z, hz, rfl⟩ := hσb.surjOn hw
    by_cases h : ∃ p, parity p = c ∧ z ∈ window p
    · obtain ⟨p, hp, hzp⟩ := h
      obtain ⟨y, hy, hyz⟩ := (him p).superset (mem_image_of_mem σ hzp)
      exact ⟨y, window_subset_ball hy, (hin p hp y hy).trans hyz⟩
    · push Not at h
      exact ⟨z, hz, hout z h⟩
  · exact (isOpen_biUnion fun p _ => (hf p).2.2.choose_spec.1).union
      (by
        have h : O \ R = O ∩ (ball 0 1 \ R) := by
          rw [← inter_sdiff_assoc, inter_eq_self_of_subset_left hOb]
        rw [h]; exact hO.inter hR)
  · exact union_subset (iUnion₂_subset fun p _ =>
      (hf p).2.2.choose_spec.2.1.trans window_subset_ball) (sdiff_subset.trans hOb)
  · rintro z (hz | ⟨hz, hzR⟩)
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      exact ((hf p).2.2.choose_spec.2.2.2 z hzp).congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_window p).mem_nhds ((hf p).2.2.choose_spec.2.1 hzp)) (hin p hp))
    · exact (hreg z hz).congr_of_eventuallyEq ((hnb z (hOb hz)).resolve_left hzR)
  · intro q hq z hz
    rcases hq with hq | hq
    · exact .inl (mem_iUnion₂.2 ⟨q, hq, (hf q).2.2.choose_spec.2.2.1 (.inr hz)⟩)
    · by_cases h : z ∈ R
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h
        exact .inl (mem_iUnion₂.2 ⟨p, hp, (hf p).2.2.choose_spec.2.2.1
          (.inl ⟨subset_closure (mem_iUnion₂.2 ⟨q, hq, hz⟩), hTW p hzp⟩)⟩)
      · exact .inr ⟨hsO q hq hz, h⟩

end DiscSquares

/-- A smooth family of charts that covers the open disc has a homeomorphism of the closed disc,
fixed on the circle, that is regular for it on the open disc. -/
theorem IsSmoothFamily.exists_regular_disc (h𝒜 : IsSmoothFamily 𝒜)
    (hcov : ∀ z ∈ ball (0 : ℂ) 1, ∃ χ ∈ 𝒜, z ∈ χ.source) :
    ∃ σ : ℂ → ℂ, ContinuousOn σ (closedBall 0 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, σ z = z) ∧
      BijOn σ (ball 0 1) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, IsRegularFor 𝒜 σ z := by
  classical
  have h : ∀ s : Finset (ZMod 2 × ZMod 2 × ZMod 2), ∃ σ, DiscSquares.IsState 𝒜 s σ := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, continuousOn_id, fun _ _ => rfl, bijOn_id _, ∅, isOpen_empty,
        empty_subset _, fun _ h => absurd h (notMem_empty _), by simp⟩
    | insert c s _ ih =>
      obtain ⟨σ, hσ⟩ := ih
      rw [Finset.coe_insert]
      exact DiscSquares.exists_state_insert h𝒜 hcov hσ c
  obtain ⟨σ, hc, hS, hb, O, -, -, hr, hsO⟩ := h Finset.univ
  refine ⟨σ, hc, hS, hb, fun z hz => ?_⟩
  obtain ⟨p, hp⟩ := DiscSquares.exists_mem_square hz
  exact hr z (hsO p (by simp) hp)

end Port

end
