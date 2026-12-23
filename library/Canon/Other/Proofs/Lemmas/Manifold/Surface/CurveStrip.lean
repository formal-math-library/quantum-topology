import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveRectangle
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# A strip about a simple closed curve in a surface

A simple closed curve in a surface, with any parametrisation and no tameness assumed, is the core
of a strip, twisted or not: rectangles in finitely many flat charts are chained along the curve,
and a thin enough band of the chain is embedded up to the deck translation.

## Main results

* `Canon.exists_band_injective`: from injectivity near the core to a thin embedded band;
* `Canon.exists_curveStrip`: the strip.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A map of the plane compatible with a twisted unit translation, injective near the axis and
injective modulo one on it, is injective modulo the translation on a thin band. -/
theorem exists_band_injective {Θ : ℝ × ℝ → X} (hΘ : Continuous Θ) {ε : ℝ} (hε : ε * ε = 1)
    (hΘp : ∀ x y, Θ (x + 1, y) = Θ (x, ε * y))
    (hax : ∀ s t, Θ (s, 0) = Θ (t, 0) → ∃ n : ℤ, t = s + n)
    (hloc : ∀ x, ∃ U ∈ 𝓝 (x, (0 : ℝ)), InjOn Θ U) :
    ∃ μ, 0 < μ ∧ ∀ p q : ℝ × ℝ, |p.2| ≤ μ → |q.2| ≤ μ → Θ p = Θ q →
      ∃ n : ℤ, q = (p.1 + n, ε ^ n * p.2) := by
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul (hε ▸ one_ne_zero)
  have hεabs : |ε| = 1 := (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 hε)
  have hper : ∀ (n : ℤ) x y, Θ (x + n, y) = Θ (x, ε ^ n * y) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x y
      rw [show x + ((n : ℤ) + 1 : ℤ) = x + (n : ℤ) + 1 by push_cast; ring, hΘp, ih,
        zpow_add_one₀ hε0, mul_assoc]
    | pred n ih =>
      intro x y
      have := hΘp (x + ((-(n : ℤ) - 1 : ℤ) : ℝ)) (ε * y)
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring, ih,
        ← mul_assoc ε, hε, one_mul] at this
      rw [← this, ← mul_assoc, zpow_sub_one₀ hε0, ← eq_inv_of_mul_eq_one_left hε]
  have hrel : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Θ (x.1, q.1) = Θ (x.2, q.2) → ∃ n : ℤ, (x.2, q.2) = (x.1 + n, ε ^ n * q.1) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun x _ ↦ ?_
    have h1 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ ↦ Θ (z.2.1, z.1.1) := by fun_prop
    have h2 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ ↦ Θ (z.2.2, z.1.2) := by fun_prop
    by_cases heq : Θ (x.1, 0) = Θ (x.2, 0)
    · obtain ⟨n, hn⟩ := hax _ _ heq
      obtain ⟨U, hU, hUi⟩ := hloc x.1
      have ha : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (z.2.1, z.1.1) := by fun_prop
      have hb : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (z.2.2 - n, ε ^ n * z.1.2) := by fun_prop
      filter_upwards [ha.continuousAt.preimage_mem_nhds (x := ((0, 0), x)) (by simpa using hU),
        hb.continuousAt.preimage_mem_nhds (x := ((0, 0), x)) (by simpa [hn] using hU)]
        with z hz hz' he
      have := hUi hz hz' (he.trans (by rw [← hper, sub_add_cancel]))
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
      have hsq : ε ^ n * ε ^ n = 1 := by rw [← mul_zpow, hε, one_zpow]
      refine ⟨n, Prod.ext (by simp [show z.2.1 = z.2.2 - n from e1]) ?_⟩
      show z.1.2 = ε ^ n * z.1.1
      rw [show z.1.1 = ε ^ n * z.1.2 from e2, ← mul_assoc, hsq, one_mul]
    · filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (x := ((0, 0), x)) (by simpa using heq)]
        with z hz he
      exact absurd he hz
  obtain ⟨μ, hμ, hμsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hrel
  refine ⟨μ, hμ, fun p q hp hq he ↦ ?_⟩
  have hsh : ∀ r : ℝ × ℝ, Θ r = Θ (Int.fract r.1, ε ^ ⌊r.1⌋ * r.2) := fun r ↦ by
    rw [← hper, Int.fract_add_floor]
  obtain ⟨n, hn⟩ := hμsub (show (ε ^ ⌊p.1⌋ * p.2, ε ^ ⌊q.1⌋ * q.2) ∈ closedBall 0 μ by
      simp [Prod.norm_def, hεabs, hp, hq])
    (Int.fract p.1, Int.fract q.1)
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (((hsh p).symm.trans he).trans (hsh q))
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hn
  refine ⟨⌊q.1⌋ - ⌊p.1⌋ + n, Prod.ext ?_ ?_⟩
  · simp only [Int.fract] at e1
    push_cast
    linarith
  · have hsq : ε ^ ⌊q.1⌋ * ε ^ ⌊q.1⌋ = 1 := by rw [← mul_zpow, hε, one_zpow]
    have hinv : ε ^ (-⌊p.1⌋) = ε ^ ⌊p.1⌋ := by
      rw [zpow_neg]
      exact inv_eq_of_mul_eq_one_right (by rw [← mul_zpow, hε, one_zpow])
    rw [zpow_add₀ hε0, sub_eq_add_neg, zpow_add₀ hε0, hinv]
    calc q.2 = ε ^ ⌊q.1⌋ * (ε ^ ⌊q.1⌋ * q.2) := by rw [← mul_assoc, hsq, one_mul]
      _ = _ := by
        rw [show ε ^ ⌊q.1⌋ * q.2 = ε ^ n * (ε ^ ⌊p.1⌋ * p.2) from e2]
        ring

/-- A simple closed curve in a surface is the core of a strip, injective up to a translation by one
that keeps or reverses the transverse coordinate. -/
theorem exists_curveStrip (hX : HasPlaneCharts X) {γ : ℝ → X} (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ Θ : ℝ × ℝ → X, Continuous Θ ∧ (∀ x, Θ (x, 0) = γ x) ∧
      (∀ x y, Θ (x + 1, y) = Θ (x, ε * y)) ∧
      ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → Θ p = Θ q →
        ∃ n : ℤ, q = (p.1 + n, ε ^ n * p.2) := by
  classical
  have : Nonempty X := ⟨γ 0⟩
  choose c δ hδ hcs hct hcγ using exists_flatChart hX hγ hper hinj
  obtain ⟨η, hη, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun t ↦ ball t (δ t / 2)) (fun t ↦ isOpen_ball)
    fun t _ ↦ mem_iUnion.2 ⟨t, mem_ball_self (half_pos (hδ t))⟩
  obtain ⟨N, hN0, hstep⟩ : ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < η :=
    (exists_nat_one_div_lt hη).elim fun n hn ↦ ⟨n + 1, n.succ_pos, by exact_mod_cast hn⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hgrid : ∀ r < N, ∃ t, |(r : ℝ) / N - t| < δ t / 2 ∧ |((r : ℝ) + 1) / N - t| < δ t / 2 := by
    intro r hr
    have hr' : ((r : ℝ) + 1) / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hr)
    obtain ⟨t, ht⟩ := hcov ((r : ℝ) / N) ⟨by positivity,
      (div_le_div_of_nonneg_right (by linarith) hN.le).trans hr'⟩
    refine ⟨t, by simpa [Real.dist_eq] using ht (mem_ball_self hη),
      by simpa [Real.dist_eq] using ht (show ((r : ℝ) + 1) / N ∈ ball ((r : ℝ) / N) η by
        rw [mem_ball, Real.dist_eq, ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
        exact hstep)⟩
  choose! t htl htr using hgrid
  -- the charts along the integers: those of one period, translated
  let sh : ℤ → OpenPartialHomeomorph ℂ X := fun q ↦
    (Homeomorph.addRight (-(q : ℂ))).toOpenPartialHomeomorph.trans (c (t 0))
  let d : ℕ → OpenPartialHomeomorph ℂ X := fun r ↦ if r < N then c (t r) else sh 1
  let centre : ℕ → ℝ := fun r ↦ if r < N then t r else t 0 + 1
  let radius : ℕ → ℝ := fun r ↦ if r < N then δ (t r) else δ (t 0)
  have hd : ∀ r ≤ N, (d r).source = ball (centre r : ℂ) (radius r) ∧
      (∀ s : ℝ, |s - centre r| < radius r → d r s = γ s) ∧
      (∀ z ∈ (d r).source, d r z ∈ range γ → z.im = 0) ∧
      |(r : ℝ) / N - centre r| < radius r / 2 := fun r hr ↦ by
    by_cases h : r < N
    · simp only [d, centre, radius, h, if_true]
      exact ⟨hcs _, hct _, fun z hz ↦ hcγ _ z (hcs _ ▸ hz), htl r h⟩
    · obtain rfl : r = N := le_antisymm hr (not_lt.1 h)
      simp only [d, centre, radius, h, if_false, sh]
      refine ⟨?_, fun s hs ↦ ?_, fun z hz hzr ↦ ?_, ?_⟩
      · ext z
        simp [hcs, dist_eq_norm, sub_eq_add_neg, add_comm]
      · simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
          Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight]
        rw [show (s : ℂ) + -((1 : ℤ) : ℂ) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
          hct _ _ (by rwa [sub_sub, add_comm (1 : ℝ)]), ← hper (s - 1), sub_add_cancel]
      · simpa using hcγ _ _ (hcs _ ▸ hz.2) hzr
      · have := htl 0 hN0
        rw [div_self hN.ne']
        simpa [abs_neg] using this
  -- one rectangle on each step
  have hrect := fun r (hr : r < N) ↦ exists_curveRectangle (hd r hr.le).1 (hd (r + 1) hr).1
    (hd r hr.le).2.1 (hd (r + 1) hr).2.1 (hd r hr.le).2.2.1 (hd (r + 1) hr).2.2.1
    (a := (r : ℝ) / N) (b := ((r : ℝ) + 1) / N) (div_lt_div_of_pos_right (lt_add_one _) hN)
    (hd r hr.le).2.2.2 (by simpa [centre, radius, hr] using htr r hr)
    (by
      have h := (hd (r + 1) hr).2.2.2
      push_cast at h
      linarith [abs_nonneg (((r : ℝ) + 1) / N - centre (r + 1))])
  choose! σ hσ μ hμ F hFc hFi hF0 hFs hFt using hrect
  obtain ⟨μ₀, hμ₀, hμle⟩ : ∃ μ₀, 0 < μ₀ ∧ ∀ r < N, μ₀ ≤ μ r := by
    refine ⟨(Finset.range N).inf' (Finset.nonempty_range_iff.2 hN0.ne') μ,
      (Finset.lt_inf'_iff _).2 fun r hr ↦ hμ r (Finset.mem_range.1 hr),
      fun r hr ↦ Finset.inf'_le _ (Finset.mem_range.2 hr)⟩
  let s : ℕ → ℝ := fun r ↦ ∏ i ∈ Finset.range r, σ i
  have hsσ : ∀ r, r ≤ N → s r = 1 ∨ s r = -1 := fun r hr ↦ by
    induction r with
    | zero => simp [s]
    | succ r ih =>
      simp only [s, Finset.prod_range_succ]
      rcases ih (Nat.le_of_succ_le hr) with h | h <;> rcases hσ r hr with h' | h' <;>
        simp [s] at h <;> simp [h, h']
  set ε := s N
  have hεε : ε * ε = 1 := by rcases hsσ N le_rfl with h | h <;> simp [ε, h]
  have hεz : ∀ q : ℤ, ε ^ q = 1 ∨ ε ^ q = -1 := fun q ↦ by
    refine mul_self_eq_one_iff.1 ?_
    rw [← mul_zpow, hεε, one_zpow]
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul (hεε ▸ one_ne_zero)
  -- the pieces, their left ends and their side of the left verticals
  let tw : ℤ → ℝ := fun k ↦ ε ^ (k / N) * (s (k % N).toNat * σ (k % N).toNat)
  let H : ℤ → ℝ × ℝ → X := fun k p ↦ F (k % N).toNat (p.1 - (k / N : ℤ), tw k * p.2)
  have hrk : ∀ k : ℤ, (k % N).toNat < N ∧
      ((k % N).toNat : ℝ) / N + ((k / N : ℤ) : ℝ) = (k : ℝ) / N := fun k ↦ by
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN0
    refine ⟨by
      zify
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
      exact Int.emod_lt_of_pos _ h0,
      ?_⟩
    rw [eq_div_iff hN.ne', add_mul, div_mul_cancel₀ _ hN.ne']
    have h1 : (((k % N).toNat : ℤ) : ℝ) + ((k / N : ℤ) : ℝ) * N = k := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
      exact_mod_cast (mul_comm (k / N) (N : ℤ) ▸ Int.emod_add_mul_ediv k N)
    exact_mod_cast h1
  have htw : ∀ k, tw k = 1 ∨ tw k = -1 := fun k ↦ by
    rcases hεz (k / N) with h | h <;> rcases hsσ _ (hrk k).1.le with h' | h' <;>
      rcases hσ _ (hrk k).1 with h'' | h'' <;> simp [tw, h, h', h'']
  have habs : ∀ k y, |tw k * y| = |y| := fun k y ↦ by
    rcases htw k with h | h <;> simp [h]
  let P : ℤ → Set (ℝ × ℝ) := fun k ↦ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) ×ˢ Icc (-μ₀) μ₀
  have hPF : ∀ k, MapsTo (fun p ↦ (p.1 - ((k / N : ℤ) : ℝ), tw k * p.2)) (P k)
      (Icc (((k % N).toNat : ℝ) / N) ((((k % N).toNat : ℝ) + 1) / N) ×ˢ
        Icc (-μ (k % N).toNat) (μ (k % N).toNat)) := fun k p hp ↦ by
    obtain ⟨hr, hk⟩ := hrk k
    refine ⟨⟨by linarith [hp.1.1], ?_⟩, abs_le.1 ((habs k _).trans_le
      ((abs_le.2 hp.2).trans (hμle _ hr)))⟩
    have := hp.1.2
    rw [add_div] at this ⊢
    linarith
  have hHc : ∀ k, ContinuousOn (H k) (P k) := fun k ↦
    (hFc _ (hrk k).1).comp (Continuous.continuousOn (by fun_prop)) (hPF k)
  have hHi : ∀ k, InjOn (H k) (P k) := fun k p hp q hq he ↦ by
    have h := Prod.ext_iff.1 (hFi _ (hrk k).1 (hPF k hp) (hPF k hq) he)
    refine Prod.ext (sub_left_inj.1 h.1) (mul_left_cancel₀ ?_ h.2)
    rcases htw k with h' | h' <;> simp [h']
  have hper' : ∀ x (q : ℤ), γ (x - q) = γ x := fun x q ↦ by
    simpa using hper.sub_int_mul_eq q
  have hH0 : ∀ k : ℤ, ∀ x ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N), H k (x, 0) = γ x := by
    intro k x hx
    have h := (hPF k (show (x, (0 : ℝ)) ∈ P k from ⟨hx, by simp [hμ₀.le]⟩)).1
    simp only [H, mul_zero]
    rw [hF0 _ (hrk k).1 _ h, hper']
  let e : ℤ → OpenPartialHomeomorph ℂ X := fun k ↦
    (Homeomorph.addRight (-((k / N : ℤ) : ℂ))).toOpenPartialHomeomorph.trans (d (k % N).toNat)
  let sg : ℤ → ℝ := fun k ↦ ε ^ (k / N) * s (k % N).toNat
  have hsg : ∀ k, sg k * sg k = 1 := fun k ↦ by
    rcases hεz (k / N) with h | h <;> rcases hsσ _ (hrk k).1.le with h' | h' <;> simp [sg, h, h']
  have hek : ∀ k z, e k z = d (k % N).toNat (z - ((k / N : ℤ) : ℂ)) := fun k z ↦ by
    simp [e, sub_eq_add_neg]
  have hL : ∀ k : ℤ, ∀ y ∈ Icc (-μ₀) μ₀, H k ((k : ℝ) / N, y) = e k ⟨(k : ℝ) / N, sg k * y⟩ := by
    intro k y hy
    obtain ⟨hr, hk⟩ := hrk k
    have hy' := abs_le.1 ((habs k y).trans_le ((abs_le.2 hy).trans (hμle _ hr)))
    simp only [H]
    rw [show (k : ℝ) / N - ((k / N : ℤ) : ℝ) = ((k % N).toNat : ℝ) / N by linarith,
      (hFs _ hr _ hy').1, hek]
    congr 1
    apply Complex.ext <;> simp [tw, sg]
    · linarith
    · rcases hσ _ hr with h | h <;> simp [h]
  have hjoin : ∀ k : ℤ, ∀ y ∈ Icc (-μ₀) μ₀, H k (((k : ℝ) + 1) / N, y) =
      H (k + 1) (((k : ℝ) + 1) / N, y) := fun k y hy ↦ by
    obtain ⟨hr, hk⟩ := hrk k
    have hy' := abs_le.1 ((habs k y).trans_le ((abs_le.2 hy).trans (hμle _ hr)))
    rw [show ((k : ℝ) + 1) / N = ((k + 1 : ℤ) : ℝ) / N by push_cast; rfl, hL (k + 1) y hy, hek]
    simp only [H]
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN0
    have hr0 := Int.emod_nonneg k h0.ne'
    have hexp : k + 1 = (((k % N).toNat : ℤ) + 1) + (k / N) * N := by
      rw [Int.toNat_of_nonneg hr0]
      linarith [Int.emod_add_mul_ediv k N, mul_comm (k / N) (N : ℤ)]
    rw [show ((k + 1 : ℤ) : ℝ) / N - ((k / N : ℤ) : ℝ) = (((k % N).toNat : ℝ) + 1) / N by
      push_cast
      rw [add_div, add_div]
      linarith, (hFs _ hr _ hy').2.2]
    rcases (Nat.succ_le_of_lt hr).lt_or_eq with hlt | heq
    · have hdm : (k + 1) % N = ((k % N).toNat : ℤ) + 1 ∧ (k + 1) / N = k / N := by
        rw [hexp, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ h0.ne',
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt),
          Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt), zero_add]
        exact ⟨rfl, rfl⟩
      have hmod : ((k + 1) % N).toNat = (k % N).toNat + 1 := by rw [hdm.1]; rfl
      rw [hmod, hdm.2]
      congr 1
      apply Complex.ext <;> simp [sg, hmod, hdm.2, tw, s, Finset.prod_range_succ]
      rw [add_div, add_div] at *
      linarith
    · have hdm : (k + 1) % N = 0 ∧ (k + 1) / N = k / N + 1 := by
        rw [hexp, show (((k % N).toNat : ℤ) + 1) = (N : ℤ) by exact_mod_cast heq,
          Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ h0.ne', Int.emod_self,
          Int.ediv_self h0.ne']
        exact ⟨rfl, add_comm _ _⟩
      have hmod : ((k + 1) % N).toNat = 0 := by rw [hdm.1]; rfl
      have hNN : (((k % N).toNat : ℝ) + 1) = N := by exact_mod_cast heq
      rw [hmod, show (k % N).toNat + 1 = N from heq, hdm.2]
      simp only [d, lt_irrefl, if_false, hN0, if_true, sh,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight, sg, hmod, hdm.2, tw]
      congr 1
      have hεs : ε = s (k % N).toNat * σ (k % N).toNat := by
        rw [← Finset.prod_range_succ, show (k % N).toNat + 1 = N from heq]
      apply Complex.ext <;> simp [s]
      · rw [add_div, add_div] at *
        have : ((k % N).toNat : ℝ) / N + 1 / N = 1 := by rw [← add_div, hNN, div_self hN.ne']
        linarith
      · rw [zpow_add_one₀ hε0]
        simp only [s] at hεs
        rw [hεs]
        left
        ring
  -- glue
  let cl : ℝ → ℝ := fun y ↦ (projIcc (-μ₀) μ₀ (by linarith) y : ℝ)
  have hcl : ∀ y, cl y ∈ Icc (-μ₀) μ₀ := fun y ↦ (projIcc (-μ₀) μ₀ _ y).2
  have hclid : ∀ y ∈ Icc (-μ₀) μ₀, cl y = y := fun y hy ↦
    congrArg Subtype.val (projIcc_of_mem _ hy)
  let Θ : ℝ × ℝ → X := fun p ↦ H ⌊p.1 * N⌋ (p.1, cl p.2)
  have hfl : ∀ p : ℝ × ℝ, p.1 ∈ Icc ((⌊p.1 * N⌋ : ℝ) / N) (((⌊p.1 * N⌋ : ℝ) + 1) / N) := fun p ↦
    ⟨(div_le_iff₀ hN).2 (Int.floor_le _), (le_div_iff₀ hN).2 (Int.lt_floor_add_one _).le⟩
  have hpiece : ∀ (k : ℤ) (p : ℝ × ℝ), p.1 ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) →
      Θ p = H k (p.1, cl p.2) := fun k p hp ↦ by
    rcases hp.2.eq_or_lt with h | h
    · have : ⌊p.1 * N⌋ = k + 1 := Int.floor_eq_iff.2
        ⟨by push_cast; rw [h, div_mul_cancel₀ _ hN.ne'],
          by push_cast; rw [h, div_mul_cancel₀ _ hN.ne']; linarith⟩
      simp only [Θ]
      rw [this, h]
      exact (hjoin k _ (hcl _)).symm
    · simp only [Θ, Int.floor_eq_iff.2 (⟨(div_le_iff₀ hN).1 hp.1, (lt_div_iff₀ hN).1 h⟩ :
        (k : ℝ) ≤ p.1 * N ∧ p.1 * N < k + 1)]
  have hΘc : Continuous Θ := by
    refine LocallyFinite.continuous (f := fun k : ℤ ↦
      {p : ℝ × ℝ | p.1 ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)}) (fun p ↦ ?_)
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨_, hfl p⟩)
      (fun k ↦ (isClosed_Icc.preimage continuous_fst)) fun k ↦ ?_
    · refine ⟨{q | |q.1 - p.1| < 1 / N}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show |p.1 - p.1| < 1 / N by simp [hN]), ?_⟩
      refine (Set.finite_Icc (⌊p.1 * N⌋ - 3) (⌊p.1 * N⌋ + 3)).subset ?_
      rintro k ⟨q, ⟨hq1, hq2⟩, hq⟩
      rw [div_le_iff₀ hN] at hq1
      rw [le_div_iff₀ hN] at hq2
      have hq' := abs_lt.1 (show |q.1 * N - p.1 * N| < 1 by
        rw [← sub_mul, abs_mul, abs_of_pos hN]
        exact (lt_div_iff₀ hN).1 hq)
      have := Int.floor_le (p.1 * N)
      have := Int.lt_floor_add_one (p.1 * N)
      constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith
    · refine ((hHc k).comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.1, cl p.2))
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_projIcc).comp
          continuous_snd))) fun p hp ↦ ⟨hp, hcl _⟩).congr fun p hp ↦ hpiece k p hp
  have hΘ0 : ∀ x, Θ (x, 0) = γ x := fun x ↦ by
    simp only [Θ, hclid 0 ⟨by linarith, hμ₀.le⟩]
    exact hH0 _ _ (hfl (x, 0))
  have hclodd : ∀ y, cl (ε * y) = ε * cl y := fun y ↦ by
    rcases hsσ N le_rfl with h | h
    · simp [ε, h]
    · simp only [ε, h, neg_mul, one_mul, cl, coe_projIcc]
      rcases le_total y (-μ₀) with h1 | h1 <;> rcases le_total y μ₀ with h2 | h2 <;>
        simp [max_def, min_def] <;> split_ifs <;> linarith
  have hΘp : ∀ x y, Θ (x + 1, y) = Θ (x, ε * y) := fun x y ↦ by
    have h0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
    simp only [Θ, H, tw, show (x + 1) * N = x * N + ((N : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast, Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (N : ℤ)),
      Int.ediv_self h0, hclodd, zpow_add_one₀ hε0]
    congr 1
    ext
    · push_cast
      ring
    · simp only
      ring
  obtain ⟨μ₁, hμ₁, hband⟩ := exists_band_injective hΘc hεε hΘp
    (fun a b he ↦ hinj a b (by rwa [hΘ0, hΘ0] at he)) fun x ↦ by
      obtain ⟨hl, hh⟩ := hfl (x, 0)
      set k := ⌊x * N⌋
      have hyn : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, 0), p.2 ∈ Icc (-μ₀) μ₀ :=
        continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by simpa using hμ₀) hμ₀)
      have hin : ∀ j : ℤ, ∀ {p : ℝ × ℝ}, p.1 ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) →
          p.2 ∈ Icc (-μ₀) μ₀ → Θ p = H j p ∧ p ∈ P j := fun j p h1 h2 ↦
        ⟨by rw [hpiece j p h1, hclid _ h2], h1, h2⟩
      have hx' : x < ((k : ℝ) + 1) / N := (lt_div_iff₀ hN).2 (Int.lt_floor_add_one _)
      rcases hl.lt_or_eq with hlt | heq
      · -- inside a piece
        refine ⟨_, inter_mem hyn (continuous_fst.continuousAt.preimage_mem_nhds
          (Icc_mem_nhds hlt hx')), fun p hp q hq he ↦ ?_⟩
        obtain ⟨ep, hpP⟩ := hin k hp.2 hp.1
        obtain ⟨eq', hqP⟩ := hin k hq.2 hq.1
        exact hHi k hpP hqP (ep ▸ eq' ▸ he)
      · -- at a joint the two pieces lie on the two sides of the left vertical of the right one
        have hk1 : ((k - 1 : ℤ) : ℝ) / N < x ∧ (((k - 1 : ℤ) : ℝ) + 1) / N = x := by
          rw [← show (k : ℝ) / N = x from heq]
          push_cast
          exact ⟨div_lt_div_of_pos_right (by linarith) hN, by rw [sub_add_cancel]⟩
        have hbs : (x : ℂ) ∈ (e k).source ∧ e k x = γ x := by
          obtain ⟨h1, h2, -, h4⟩ := hd _ (hrk k).1.le
          have hz : (x : ℂ) - ((k / N : ℤ) : ℂ) = ((((k % N).toNat : ℝ) / N : ℝ) : ℂ) := by
            rw [← show (k : ℝ) / N = x from heq, ← (hrk k).2]
            push_cast
            ring
          have hρ : 0 < radius (k % N).toNat := by
            linarith [abs_nonneg (((k % N).toNat : ℝ) / N - centre (k % N).toNat)]
          refine ⟨?_, ?_⟩
          · simp only [e, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
              Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and,
              Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight, ← sub_eq_add_neg,
              hz, h1, mem_ball]
            rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq]
            linarith
          · rw [hek, hz, h2 _ (by linarith), show ((k % N).toNat : ℝ) / N = x - ((k / N : ℤ) : ℝ) by
              rw [← show (k : ℝ) / N = x from heq, ← (hrk k).2]; ring, hper']
        obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.isOpen_iff.1 (e k).open_source _ hbs.1
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (hΘc.isOpen_preimage _
          ((e k).isOpen_image_of_subset_source
            ((e k).open_source.inter (isOpen_ball (x := (x : ℂ)) (ε := μ₀))) inter_subset_left))
          (x, 0) ⟨x, ⟨hbs.1, mem_ball_self hμ₀⟩, by rw [hbs.2, hΘ0]⟩
        set w := min (min ρ ρ') (min μ₀ (min (x - ((k - 1 : ℤ) : ℝ) / N) (((k : ℝ) + 1) / N - x)))
        have hw : 0 < w := lt_min (lt_min hρ hρ')
          (lt_min hμ₀ (lt_min (sub_pos.2 hk1.1) (sub_pos.2 hx')))
        have hwρ : w ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
        have hwρ' : w ≤ ρ' := (min_le_left _ _).trans (min_le_right _ _)
        have hwμ : w ≤ μ₀ := (min_le_right _ _).trans (min_le_left _ _)
        have hwl : w ≤ x - ((k - 1 : ℤ) : ℝ) / N :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hwr : w ≤ ((k : ℝ) + 1) / N - x :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have hmem : ∀ p ∈ ball ((x, 0) : ℝ × ℝ) w, |p.1 - x| < w ∧ p.2 ∈ Icc (-μ₀) μ₀ ∧
            Θ p ∈ (e k).target ∧ (e k).symm (Θ p) ∈ ball (x : ℂ) μ₀ := fun p hp ↦ by
          have hp' := mem_ball.1 hp
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp'
          obtain ⟨z, ⟨hz, hzb⟩, hze⟩ := hρsub (ball_subset_ball hwρ hp)
          refine ⟨hp'.1, abs_le.1 (hp'.2.le.trans hwμ), hze ▸ (e k).map_source hz, ?_⟩
          rwa [← hze, (e k).left_inv hz]
        have hright : ∀ p ∈ ball ((x, 0) : ℝ × ℝ) w, x ≤ p.1 →
            Θ p = H k p ∧ p ∈ P k ∧ (x < p.1 → x < ((e k).symm (Θ p)).re) := fun p hp h ↦ by
          obtain ⟨h1, h2, -, -⟩ := hmem p hp
          obtain ⟨e1, hP⟩ := hin k (p := p) ⟨hl.trans h, by linarith [(abs_lt.1 h1).2]⟩ h2
          refine ⟨e1, hP, fun hlt ↦ ?_⟩
          obtain ⟨hr, hk⟩ := hrk k
          obtain ⟨-, hre⟩ := hFt _ hr _ (hPF k hP)
          have := hre (by
            show ((k % N).toNat : ℝ) / N < p.1 - _
            linarith [show (k : ℝ) / N = x from heq])
          rw [e1]
          simp [e, H, Homeomorph.addRight_symm] at this ⊢
          linarith [show (k : ℝ) / N = x from heq]
        let L := ball ((x, 0) : ℝ × ℝ) w ∩ {p | p.1 < x}
        have hleft : ∀ p ∈ ball ((x, 0) : ℝ × ℝ) w, p.1 ≤ x →
            Θ p = H (k - 1) p ∧ p ∈ P (k - 1) := fun p hp h ↦ by
          obtain ⟨h1, h2, -, -⟩ := hmem p hp
          exact hin (k - 1) (p := p) ⟨by linarith [(abs_lt.1 h1).1], hk1.2.ge.trans' h⟩ h2
        have hlside : ∀ p ∈ L, ((e k).symm (Θ p)).re < x := by
          intro p hp
          have hne : ∀ q ∈ L, ((e k).symm (Θ q)).re ≠ x := fun q hq h ↦ by
            obtain ⟨-, -, hqt, hqb⟩ := hmem q hq.1
            obtain ⟨e1, hP⟩ := hleft q hq.1 (le_of_lt hq.2)
            set v := sg k * ((e k).symm (Θ q)).im
            have hv : v ∈ Icc (-μ₀) μ₀ := by
              refine abs_le.1 ?_
              rw [abs_mul, (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 (hsg k)), one_mul]
              refine le_of_lt (lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hqb))
              simpa using Complex.abs_im_le_norm ((e k).symm (Θ q) - x)
            have hpt : Θ q = H (k - 1) (x, v) := by
              have := hjoin (k - 1) v hv
              rw [sub_add_cancel, hk1.2] at this
              rw [this, ← show (k : ℝ) / N = x from heq, hL k v hv,
                show (⟨(k : ℝ) / N, sg k * v⟩ : ℂ) = (e k).symm (Θ q) from Complex.ext
                  (by simp [h, show (k : ℝ) / N = x from heq])
                  (by simp [v, ← mul_assoc, hsg k]), (e k).right_inv hqt]
            have hxv : (x, v) ∈ P (k - 1) := ⟨⟨hk1.1.le, hk1.2.ge⟩, hv⟩
            exact (ne_of_lt hq.2) (congrArg Prod.fst (hHi _ hP hxv (e1.symm.trans hpt)))
          set q₀ : ℝ × ℝ := (x - w / 2, 0)
          have hq₀ : q₀ ∈ L := ⟨by
            simp [q₀, Prod.dist_eq, abs_of_pos hw, half_lt_self hw, hw],
            show x - w / 2 < x by linarith⟩
          have hq₀e : ((e k).symm (Θ q₀)).re = x - w / 2 := by
            obtain ⟨-, -, -, hb⟩ := hmem q₀ hq₀.1
            have hsrc : (e k).symm (Θ q₀) = ((x - w / 2 : ℝ) : ℂ) := by
              obtain ⟨h1, h2, -, -⟩ := hd _ (hrk k).1.le
              have hz : ((x - w / 2 : ℝ) : ℂ) ∈ (e k).source := hρ'sub (by
                rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq]
                simp [abs_of_pos (half_pos hw)]
                linarith)
              have hs : |x - w / 2 - ((k / N : ℤ) : ℝ) - centre (k % N).toNat| <
                  radius (k % N).toNat := by
                have := hz.2
                simp only [mem_preimage, h1, mem_ball] at this
                rw [Complex.dist_of_im_eq (by simp), Real.dist_eq] at this
                simpa [sub_eq_add_neg] using this
              rw [show Θ q₀ = e k ((x - w / 2 : ℝ) : ℂ) by
                rw [hΘ0, hek, show ((x - w / 2 : ℝ) : ℂ) - ((k / N : ℤ) : ℂ) =
                  ((x - w / 2 - ((k / N : ℤ) : ℝ) : ℝ) : ℂ) by push_cast; ring, h2 _ hs, hper'],
                (e k).left_inv hz]
            rw [hsrc, Complex.ofReal_re]
          by_contra! hcon
          obtain ⟨q, hq, hqx⟩ := ((convex_ball _ _).inter (convex_halfSpace_lt
            ⟨fun a b ↦ rfl, fun a b ↦ rfl⟩ x) : Convex ℝ L).isPreconnected.intermediate_value hq₀ hp
            (Complex.continuous_re.comp_continuousOn ((e k).continuousOn_symm.comp
              hΘc.continuousOn fun r hr ↦ (hmem r hr.1).2.2.1)) ⟨by
                show ((e k).symm (Θ q₀)).re ≤ x
                linarith [hq₀e], hcon⟩
          exact hne q hq hqx
        refine ⟨_, ball_mem_nhds _ hw, fun p hp q hq he ↦ ?_⟩
        rcases le_or_gt x p.1 with h | h <;> rcases le_or_gt x q.1 with h' | h'
        · obtain ⟨e1, hP, -⟩ := hright p hp h
          obtain ⟨e2, hQ, -⟩ := hright q hq h'
          exact hHi k hP hQ (e1 ▸ e2 ▸ he)
        · have := hlside q ⟨hq, h'⟩
          rcases h.eq_or_lt with h0 | h0
          · obtain ⟨e1, hP⟩ := hleft p hp h0.ge
            obtain ⟨e2, hQ⟩ := hleft q hq h'.le
            exact hHi _ hP hQ (e1 ▸ e2 ▸ he)
          · linarith [he ▸ (hright p hp h).2.2 h0]
        · have := hlside p ⟨hp, h⟩
          rcases h'.eq_or_lt with h0 | h0
          · obtain ⟨e1, hP⟩ := hleft q hq h0.ge
            obtain ⟨e2, hQ⟩ := hleft p hp h.le
            exact hHi _ hQ hP (e2 ▸ e1 ▸ he)
          · linarith [he ▸ this, (hright q hq h').2.2 h0]
        · obtain ⟨e1, hP⟩ := hleft p hp h.le
          obtain ⟨e2, hQ⟩ := hleft q hq h'.le
          exact hHi _ hP hQ (e1 ▸ e2 ▸ he)
  refine ⟨ε, hsσ N le_rfl, fun p ↦ Θ (p.1, μ₁ * p.2), hΘc.comp (by fun_prop),
    fun x ↦ by simp [hΘ0], fun x y ↦ ?_, fun p q hp hq he ↦ ?_⟩
  · simp only
    rw [hΘp, mul_left_comm]
  · have hle : ∀ y : ℝ, |y| ≤ 1 → |μ₁ * y| ≤ μ₁ := fun y hy ↦ by
      rw [abs_mul, abs_of_pos hμ₁]
      exact mul_le_of_le_one_right hμ₁.le hy
    obtain ⟨m, hm⟩ := hband _ _ (hle _ hp) (hle _ hq) he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hm
    refine ⟨m, Prod.ext h1 (mul_left_cancel₀ hμ₁.ne' ?_)⟩
    rw [mul_left_comm]
    exact h2

end Canon
