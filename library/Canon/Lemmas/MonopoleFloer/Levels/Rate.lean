/-
Levels of complexes which grow in proportion.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Path
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Levels which grow in proportion

Along a path of complexes the levels may grow at a rate which is proportional to them.  Then their
logarithms are levels which grow at a bounded rate.

## Main definition

* `MonopoleFloer.LevelComplex.withLevel K f`: the levels are replaced by their values under `f`.

## Main results

* `MonopoleFloer.LevelComplex.IsClose.log`: the logarithms of the levels of close complexes.
* `MonopoleFloer.LevelComplex.exists_isClose_of_rate`: **levels along a path of complexes**.
* `MonopoleFloer.LevelComplex.IsClose.trans_of_log`: the complex at the start has bounded levels.
-/

open Filter Finsupp MeasureTheory Set
open scoped Topology

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K₀ K K' : LevelComplex N R} {S : Set ℤ}

/-- The complex `K` with the function `f` of its levels as new levels. -/
def withLevel (K : LevelComplex N R) (f : ℝ → ℝ) : LevelComplex N R :=
  { K with level x k := f (K.level x k) }

/-- The logarithms of numbers with a quotient near one. -/
private theorem abs_log_sub_log_le {l v q : ℝ} (hv : 0 < v) (hq : q ≤ 1 / 2) (h : |l - v| ≤ q * v) :
    |Real.log l - Real.log v| ≤ q * (1 + 2 * q) := by
  rw [abs_le] at h
  have hq0 : 0 ≤ q := by
    by_contra! h1
    linarith [mul_neg_of_neg_of_pos h1 hv]
  have hl : 0 < l := by nlinarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hl hv)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hv hl)
  rw [Real.log_div hl.ne' hv.ne'] at h1
  rw [Real.log_div hv.ne' hl.ne'] at h2
  have h3 : l / v ≤ 1 + q := (div_le_iff₀ hv).2 (by linarith)
  have h4 : v / l ≤ 1 + q * (1 + 2 * q) := (div_le_iff₀ hl).2 (by
    have h5 : 0 ≤ (1 + q * (1 + 2 * q)) * (l - v + q * v) :=
      mul_nonneg (by positivity) (by linarith)
    have h6 : 0 ≤ v * q ^ 2 * (1 - 2 * q) := mul_nonneg (by positivity) (by linarith)
    linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- The logarithm of a level which is near a value. -/
private theorem exists_abs_log_sub_le {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ ρ > 0, ∃ η₀ > 0, ∀ r ∈ Ico 0 ρ, ∀ η ∈ Ioc 0 η₀, ∀ l v : ℝ, 1 ≤ l →
      |l - v| ≤ (m * v + ε / 8) * r + η → |Real.log l - Real.log v| ≤ (m + ε) * r + 4 * η := by
  obtain ⟨q₀, hq₀, h1, h2⟩ : ∃ q₀ > 0, q₀ ≤ 1 / 4 ∧ (m + ε) * q₀ ≤ ε / 8 :=
    ⟨min (1 / 4) (ε / 8 / (m + ε)), by positivity, min_le_left _ _,
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨q₀ / 2 / (m + ε), by positivity, q₀ / 4, by positivity, fun r hr η hη l v hl h => ?_⟩
  have h3 : (m + ε) * r < q₀ / 2 := (lt_div_iff₀' (by positivity)).1 hr.2
  have h4 := mul_nonneg hm hr.1
  have h5 := mul_nonneg hε.le hr.1
  have h6 := abs_le.1 h
  have hv : 1 / 2 ≤ v := by
    by_contra! hv
    nlinarith [hη.2]
  refine (abs_log_sub_log_le (q := (m + ε / 4) * r + 2 * η) (by linarith) (by linarith [hη.2])
    (h.trans (by nlinarith [hη.1]))).trans ?_
  have h7 : 0 ≤ (m + ε / 4) * r + 2 * η := by linarith [hη.1]
  have h8 := mul_le_mul_of_nonneg_right
    (show (m + ε / 4) * r + 2 * η ≤ q₀ by linarith [hη.2]) h7
  have h9 := mul_le_mul_of_nonneg_right h2 hr.1
  have h10 := mul_le_mul_of_nonneg_right h1 hη.1.le
  have h11 := mul_nonneg hq₀.le h5
  linarith [hη.1]

/-- There are no chains of levels at most `-B` if all levels are above `-B`. -/
private theorem eq_zero_of_mem_chainsBelow {B a : ℝ} {k : ℤ}
    (hK : ∀ x, K.degree x = k → -B < K.level x k) (ha : a ≤ -B) {x} (hx : x ∈ K.chainsBelow k a) :
    x = 0 := by
  have h1 : {x | K.degree x = k ∧ K.level x k ≤ a} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => by linarith [hK x hx.1, hx.2]
  rwa [chainsBelow, h1, supported_empty, Submodule.mem_bot] at hx

/-- A map which adds at most `η` to the logarithms of the levels. -/
theorem mem_chainsBelow_of_log {f f' : ℝ → ℝ} {B s s' c η q : ℝ} {k k' : ℤ}
    (hf : ∀ l, f l = Real.log (l + B) - s) (hf' : ∀ l, f' l = Real.log (l + B) - s')
    (hK : ∀ x, K.degree x = k → -B < K.level x k) (hK' : ∀ x, K'.degree x = k' → -B < K'.level x k')
    {T : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)} (hT : ∀ {a}, a + η ≤ c →
      ∀ {x}, x ∈ (K.withLevel f).chainsBelow k a → T x ∈ (K'.withLevel f').chainsBelow k' (a + η))
    (hq : η + s' - s = q) {a : ℝ} (ha : 0 < a + B → Real.log (a + B) - s + η ≤ c) {x}
    (hx : x ∈ K.chainsBelow k a) : T x ∈ K'.chainsBelow k' ((a + B) * Real.exp q - B) := by
  obtain h | h := lt_or_ge 0 (a + B)
  · have h1 : K.chainsBelow k a ≤ (K.withLevel f).chainsBelow k (Real.log (a + B) - s) :=
      supported_mono fun x hx => ⟨hx.1, (hf _).trans_le (sub_le_sub_right
        (Real.log_le_log (by linarith [hK x hx.1]) (by linarith [hx.2])) s)⟩
    have h2 : (K'.withLevel f').chainsBelow k' (Real.log (a + B) - s + η) ≤
        K'.chainsBelow k' ((a + B) * Real.exp q - B) :=
      supported_mono fun x hx => ⟨hx.1, by
        have h3 := (hf' _).symm.trans_le hx.2
        have h4 := (Real.log_le_iff_le_exp (by linarith [hK' x hx.1])).1
          (show Real.log (K'.level x k' + B) ≤ Real.log (a + B) + q by linarith)
        rw [Real.exp_add, Real.exp_log h] at h4
        linarith⟩
    exact h2 (hT (ha h) (h1 hx))
  · rw [eq_zero_of_mem_chainsBelow hK (by linarith) hx, map_zero]
    exact zero_mem _

/-- A chain map for other levels. -/
private theorem IsChainMap.of_withLevel {f f' : ℝ → ℝ} {B c η : ℝ} {F}
    (h : IsChainMap (K.withLevel f) (K'.withLevel f') S c η F)
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → -B < K.level x k) : IsChainMap K K' S (-B) 0 F where
  mem_chains := h.mem_chains
  map_differential := h.map_differential
  map_action := h.map_action
  mem_chainsBelow hk _ ha _ hx := by
    rw [eq_zero_of_mem_chainsBelow (hK _ hk) (by linarith) hx]
    exact (map_zero F).symm ▸ zero_mem _

/-- A homotopy for other levels. -/
private theorem IsHomotopy.of_withLevel {f : ℝ → ℝ} {B c η : ℝ} {T H}
    (h : IsHomotopy (K.withLevel f) S c η T H)
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → -B < K.level x k) :
    IsHomotopy K S (-B) (2 * 0) T H where
  mem_chains := h.mem_chains
  sub_eq := h.sub_eq
  mem_chainsBelow hk _ _ ha _ hx := by
    rw [eq_zero_of_mem_chainsBelow (hK _ hk) (by linarith) hx]
    exact (map_zero H).symm ▸ zero_mem _

/-- A map which adds at most `η` to the levels, in terms of their logarithms. -/
private theorem mem_chainsBelow_withLevel_log {c η : ℝ} {k k' : ℤ} (hη : 0 ≤ η)
    (hK : ∀ x, K.degree x = k → 1 ≤ K.level x k) (hK' : ∀ x, K'.degree x = k' → 1 ≤ K'.level x k')
    {T : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)} (hT : ∀ {a}, a + η ≤ Real.exp c →
      ∀ {x}, x ∈ K.chainsBelow k a → T x ∈ K'.chainsBelow k' (a + η)) {a : ℝ} (ha : a + η ≤ c) {x}
    (hx : x ∈ (K.withLevel Real.log).chainsBelow k a) :
    T x ∈ (K'.withLevel Real.log).chainsBelow k' (a + η) := by
  obtain h | h := lt_or_ge a 0
  · have h1 : x = 0 := eq_zero_of_mem_chainsBelow (K := K.withLevel Real.log) (B := -a)
      (fun x hx => by linarith [Real.log_nonneg (hK x hx), show
        (K.withLevel Real.log).level x k = Real.log (K.level x k) from rfl]) (by simp) hx
    rw [h1]
    exact (map_zero T).symm ▸ zero_mem _
  · have h1 : Real.exp a + η ≤ Real.exp (a + η) := by
      rw [Real.exp_add]
      nlinarith [Real.one_le_exp h, Real.add_one_le_exp η]
    have h2 : (K.withLevel Real.log).chainsBelow k a ≤ K.chainsBelow k (Real.exp a) :=
      supported_mono fun x hx => ⟨hx.1,
        (Real.log_le_iff_le_exp (by linarith [hK x hx.1])).1 hx.2⟩
    have h3 : K'.chainsBelow k' (Real.exp a + η) ≤
        (K'.withLevel Real.log).chainsBelow k' (a + η) :=
      supported_mono fun x hx => ⟨hx.1,
        (Real.log_le_iff_le_exp (by linarith [hK' x hx.1])).2 (hx.2.trans h1)⟩
    exact h3 (hT (h1.trans (Real.exp_le_exp.2 ha)) (h2 hx))

/-- Complexes with levels of at least one which are close are close for the logarithms. -/
theorem IsClose.log {c η : ℝ} (hη : 0 ≤ η) (h : IsClose S (Real.exp c) η K K')
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → 1 ≤ K.level x k)
    (hK' : ∀ k ∈ S, ∀ x, K'.degree x = k → 1 ≤ K'.level x k) :
    IsClose S c η (K.withLevel Real.log) (K'.withLevel Real.log) := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  have h2 : 0 ≤ 2 * η := by positivity
  exact ⟨F, G, H, H', ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx =>
      mem_chainsBelow_withLevel_log hη (hK k hk) (hK' k hk) (hF.mem_chainsBelow hk) ha hx⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx =>
      mem_chainsBelow_withLevel_log hη (hK' k hk) (hK k hk) (hG.mem_chainsBelow hk) ha hx⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx =>
      mem_chainsBelow_withLevel_log h2 (hK k hk) (hK _ hk') (hH.mem_chainsBelow hk hk') ha hx⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx =>
      mem_chainsBelow_withLevel_log h2 (hK' k hk) (hK' _ hk') (hH'.mem_chainsBelow hk hk') ha hx⟩⟩

/-- **Levels that grow in proportion**: if levels change along a path at a rate of at most `M t`,
the complexes at the ends are close, with an error in the logarithms of the levels which is about
the integral of `M`. -/
theorem exists_isClose_of_rate {a b : ℝ} (hab : a ≤ b) {M : ℝ → ℝ} (hM : ContinuousOn M (Icc a b))
    (hM0 : ∀ t ∈ Icc a b, 0 ≤ M t) {D : ℝ → ℝ → Set (LevelComplex N R)}
    (hD : ∀ t ∈ Icc a b, ∀ δ > 0, (D t δ).Nonempty) (hmono : ∀ t ∈ Icc a b, Monotone (D t))
    (hpos : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ K ∈ D t δ, ∀ k ∈ S, ∀ x, K.degree x = k → 1 ≤ K.level x k)
    (hclose : ∀ c, ∀ t ∈ Icc a b, ∀ η > 0, ∃ ρ > 0, ∀ s ∈ Icc a b, |s - t| < ρ →
      ∀ K ∈ D s ρ, ∀ K' ∈ D t ρ, IsClose S c η K K')
    (hvalues : ∀ c, ∀ t ∈ Icc a b, ∃ V : Set ℝ, V.Finite ∧
      ∀ ε > 0, ∃ ρ > 0, ∀ s ∈ Icc a b, |s - t| < ρ → ∀ η > 0, ∃ δ > 0, ∀ K ∈ D s δ,
        ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c →
          ∃ v ∈ V, |K.level x k - v| ≤ (M t * v + ε) * |s - t| + η)
    (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ K ∈ D a δ, ∀ K' ∈ D b δ,
      IsClose S c ((∫ t in a..b, M t) + η) (K.withLevel Real.log) (K'.withLevel Real.log) := by
  choose! δ₀ hδ₀ hpos using hpos
  obtain ⟨δ, hδ, h⟩ := exists_isClose_of_slope (S := S) (c := c) hab hM hM0
    (D := fun t δ => (fun K => K.withLevel Real.log) '' D t (min δ (δ₀ t)))
    (fun t ht δ hδ => (hD t ht _ (lt_min hδ (hδ₀ t ht))).image _)
    (fun t ht δ δ' h => image_mono (hmono t ht (min_le_min_right _ h)))
    (fun t ht η hη => by
      obtain ⟨ρ, hρ, h⟩ := hclose (Real.exp (c + 1)) t ht η hη
      refine ⟨ρ, hρ, fun s hs hst => ?_⟩
      rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩
      exact (h s hs hst K (hmono s hs (min_le_left _ _) hK) K'
        (hmono t ht (min_le_left _ _) hK')).log hη.le
        (hpos s hs K (hmono s hs (min_le_right _ _) hK))
        (hpos t ht K' (hmono t ht (min_le_right _ _) hK')))
    (fun t ht => by
      obtain ⟨V, hV, h⟩ := hvalues (Real.exp (c + 1)) t ht
      refine ⟨Real.log '' V, hV.image _, fun ε hε => ?_⟩
      obtain ⟨ρ, hρ, η₀, hη₀, h1⟩ := exists_abs_log_sub_le (hM0 t ht) hε
      obtain ⟨ρ', hρ', h2⟩ := h (ε / 8) (by positivity)
      refine ⟨min ρ ρ', lt_min hρ hρ', fun s hs hst η hη => ?_⟩
      obtain ⟨δ, hδ, h3⟩ := h2 s hs (hst.trans_le (min_le_right _ _)) (min η₀ (η / 4))
        (by positivity)
      refine ⟨δ, hδ, ?_⟩
      rintro _ ⟨K, hK, rfl⟩ k hk x hx hxc
      have h4 := hpos s hs K (hmono s hs (min_le_right _ _) hK) k hk x hx
      obtain ⟨v, hv, h5⟩ := h3 K (hmono s hs (min_le_left _ _) hK) k hk x hx
        ((Real.log_le_iff_le_exp (by positivity)).1 hxc)
      refine ⟨Real.log v, mem_image_of_mem _ hv, ?_⟩
      have h6 := h1 |s - t| ⟨abs_nonneg _, hst.trans_le (min_le_left _ _)⟩ (min η₀ (η / 4))
        ⟨by positivity, min_le_left _ _⟩ _ v h4 h5
      have h7 : min η₀ (η / 4) ≤ η / 4 := min_le_right _ _
      exact h6.trans (by linarith)) hη
  refine ⟨min δ (min (δ₀ a) (δ₀ b)), by
    have := hδ₀ a (left_mem_Icc.2 hab)
    have := hδ₀ b (right_mem_Icc.2 hab)
    positivity, fun K hK K' hK' => h _ ⟨K, ?_, rfl⟩ _ ⟨K', ?_, rfl⟩⟩
  · exact hmono a (left_mem_Icc.2 hab) (min_le_min_left _ (min_le_left _ _)) hK
  · exact hmono b (right_mem_Icc.2 hab) (min_le_min_left _ (min_le_right _ _)) hK'

/-- Let `K₀` be close to `K` and have levels at most `V`, and let `K'` arise from `K` by a growth of
the levels by a factor of about `exp s`.  Then `K₀` is close to `K'`. -/
theorem IsClose.trans_of_log {B V V' c η₀ η s : ℝ} (hη₀ : 0 ≤ η₀) (hs : |s| ≤ η) (hV : V ≤ V')
    (hV' : (V + B) * Real.exp (η - s) ≤ V' + B) (hc : Real.log (V' + 2 * η₀ + B) + 4 * η ≤ c)
    (h₀ : IsClose S (V' + 2 * η₀) η₀ K₀ K) (h : IsClose S c η
      (K.withLevel fun l => Real.log (l + B)) (K'.withLevel fun l => Real.log (l + B) - s))
    (hK₀ : ∀ k ∈ S, ∀ x, K₀.degree x = k → K₀.level x k ∈ Ioc (-B) V)
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → -B < K.level x k)
    (hK' : ∀ k ∈ S, ∀ x, K'.degree x = k → -B < K'.level x k) :
    let ζ := (V + 2 * η₀ + B) * Real.exp (2 * η) - (V + B)
    IsClose S (V + 2 * ζ) ζ K₀ K' := by
  intro ζ
  have hη : 0 ≤ η := (abs_nonneg s).trans hs
  have hs' := abs_le.1 hs
  have he : 1 ≤ Real.exp (2 * η) := Real.one_le_exp (by positivity)
  have hζ : ζ = (V + B) * (Real.exp (2 * η) - 1) + 2 * η₀ * Real.exp (2 * η) := by
    change (V + 2 * η₀ + B) * Real.exp (2 * η) - (V + B) = _
    ring
  have hlog {a : ℝ} (ha : a ≤ V' + 2 * η₀) (h : 0 < a + B) : Real.log (a + B) + 4 * η ≤ c := by
    linarith [Real.log_le_log h (show a + B ≤ V' + 2 * η₀ + B by linarith)]
  have hV₀ {k : ℤ} (hk : k ∈ S) {a : ℝ} (ha : V + B ≤ 0 ∨ V ≤ a) :
      K₀.chains k ≤ K₀.chainsBelow k a :=
    supported_mono fun x hx => ⟨hx, by
      have := hK₀ k hk x hx
      obtain h | h := ha <;> linarith [this.1, this.2]⟩
  have hB : ∀ k ∈ S, ∀ x, K₀.degree x = k → -B < K₀.level x k := fun k hk x hx => (hK₀ k hk x hx).1
  obtain ⟨F₀, G₀, H₀, H₀', hF₀, hG₀, hH₀, hH₀'⟩ := h₀
  obtain ⟨F₁, G₁, H₁, H₁', hF₁, hG₁, hH₁, hH₁'⟩ := h
  have hF₀0 : IsChainMap K₀ K S (-B) 0 F₀ := IsChainMap.of_withLevel (f := id) (f' := id) hF₀ hB
  have hG₀0 : IsChainMap K K₀ S (-B) 0 G₀ := IsChainMap.of_withLevel (f := id) (f' := id) hG₀ hK
  have hF₁0 : IsChainMap K K' S (-B) 0 F₁ := hF₁.of_withLevel hK
  have hG₁0 : IsChainMap K' K S (-B) 0 G₁ := hG₁.of_withLevel hK'
  have hF := hF₀0.comp le_rfl hF₁0
  have hG := hG₁0.comp le_rfl hG₀0
  have hH := (IsHomotopy.of_withLevel (f := id) hH₀ hB).comp le_rfl le_rfl hF₀0 hG₀0
    (hH₁.of_withLevel hK)
  have hH' := IsHomotopy.comp (K' := K) (hH₁'.of_withLevel hK') le_rfl le_rfl hG₁0 hF₁0
    (IsHomotopy.of_withLevel (K := K) (f := id) hH₀' hK)
  have hF₁B {k : ℤ} (hk : k ∈ S) {a : ℝ} (ha : a ≤ V' + 2 * η₀) {x} (hx : x ∈ K.chainsBelow k a) :
      F₁ x ∈ K'.chainsBelow k ((a + B) * Real.exp (η + s) - B) :=
    mem_chainsBelow_of_log (s := 0) (s' := s) (by simp) (fun _ => rfl) (hK k hk) (hK' k hk)
      (hF₁.mem_chainsBelow hk) (by ring) (fun h => by linarith [hlog ha h]) hx
  have hG₁B {k : ℤ} (hk : k ∈ S) {a : ℝ} (ha : a ≤ V' + 2 * η₀) {x} (hx : x ∈ K'.chainsBelow k a) :
      G₁ x ∈ K.chainsBelow k ((a + B) * Real.exp (η - s) - B) :=
    mem_chainsBelow_of_log (s := s) (s' := 0) (fun _ => rfl) (by simp) (hK' k hk) (hK k hk)
      (hG₁.mem_chainsBelow hk) (by ring) (fun h => by linarith [hlog ha h]) hx
  have he₁ : Real.exp (η + s) ≤ Real.exp (2 * η) := Real.exp_le_exp.2 (by linarith)
  have he₂ : Real.exp (η - s) ≤ Real.exp (2 * η) := Real.exp_le_exp.2 (by linarith)
  have he₁₂ : Real.exp (η - s) * Real.exp (η + s) = Real.exp (2 * η) := by
    rw [← Real.exp_add]
    ring_nf
  have h0 := mul_le_mul_of_nonneg_left he hη₀
  refine ⟨F₁ ∘ₗ F₀, G₀ ∘ₗ G₁, _, _,
    ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · have h1 : K₀.chainsBelow k a ≤ K₀.chainsBelow k (min a V) :=
      supported_mono fun y hy => ⟨hy.1, le_min hy.2 (hK₀ k hk y hy.1).2⟩
    have h2 : min a V ≤ V := min_le_right a V
    have h3 : min a V ≤ a := min_le_left a V
    obtain h | h := le_or_gt (min a V) (-B)
    · rw [eq_zero_of_mem_chainsBelow (hB k hk) h (h1 hx), map_zero]
      exact zero_mem _
    refine K'.chainsBelow_mono k ?_ (hF₁B hk (by linarith)
      (hF₀.mem_chainsBelow hk (by linarith) (h1 hx)))
    have h4 := mul_le_mul_of_nonneg_left he₁ (show 0 ≤ min a V + η₀ + B by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 he)]
  · by_cases h : V + B ≤ 0 ∨ V ≤ a + ζ
    · exact hV₀ hk h (hG.mem_chains hk (chainsBelow_le _ _ _ hx))
    rw [not_or, not_le, not_le] at h
    have h1 := mul_nonneg h.1.le (sub_nonneg.2 he)
    obtain h2 | h2 := le_or_gt a (-B)
    · rw [eq_zero_of_mem_chainsBelow (hK' k hk) h2 hx, map_zero]
      exact zero_mem _
    have h3 : (a + B) * Real.exp (η - s) ≤ (V + B) * Real.exp (η - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    refine K₀.chainsBelow_mono k ?_ (hG₀.mem_chainsBelow hk (by linarith)
      (hG₁B hk (by linarith) hx))
    have h4 := mul_le_mul_of_nonneg_left he₂ (show 0 ≤ a + B by linarith)
    nlinarith
  · by_cases h : V + B ≤ 0 ∨ V ≤ a + 2 * ζ
    · exact hV₀ hk' h (hH.mem_chains hk hk' (chainsBelow_le _ _ _ hx))
    rw [not_or, not_le, not_le] at h
    have h1 := mul_nonneg h.1.le (sub_nonneg.2 he)
    refine add_mem (K₀.chainsBelow_mono _ (by linarith)
      (hH₀.mem_chainsBelow hk hk' (by linarith) hx)) ?_
    have h3 := mem_chainsBelow_of_log (s := 0) (s' := 0) (by simp) (by simp) (hK k hk)
      (hK _ hk') (hH₁.mem_chainsBelow hk hk') (add_sub_cancel_right _ _)
      (fun h => by linarith [hlog (by linarith) h])
      (hF₀.mem_chainsBelow hk (show a + η₀ ≤ V' + 2 * η₀ by linarith) hx)
    refine K₀.chainsBelow_mono _ ?_ (hG₀.mem_chainsBelow hk' ?_ h3)
    · nlinarith
    · nlinarith
  · obtain h | h := le_or_gt a (-B)
    · rw [eq_zero_of_mem_chainsBelow (hK' k hk) h hx, map_zero]
      exact zero_mem _
    have h1 : 0 ≤ (V + B) * (Real.exp (2 * η) - 1) :=
      mul_nonneg (by linarith) (sub_nonneg.2 he)
    have h3 := mem_chainsBelow_of_log (s := s) (s' := s) (fun _ => rfl) (fun _ => rfl) (hK' k hk)
      (hK' _ hk') (hH₁'.mem_chainsBelow hk hk') (add_sub_cancel_right _ _)
      (fun h => by linarith [hlog (by linarith) h]) hx
    have h5 : (a + B) * Real.exp (η - s) ≤ (V + B) * Real.exp (η - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h4 := hF₁B hk' (by linarith) (hH₀'.mem_chainsBelow hk hk' (by linarith)
      (hG₁B hk (by linarith) hx))
    refine add_mem (K'.chainsBelow_mono _ (by nlinarith) h3) (K'.chainsBelow_mono _ ?_ h4)
    have h6 := mul_le_mul_of_nonneg_left he₁ hη₀
    nlinarith

end MonopoleFloer.LevelComplex
