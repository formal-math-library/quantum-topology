/-
Solutions near simple holomorphic curves are nearly graphs in coordinates along the curves.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisCount
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisSection
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLimit
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Sheets of zeros of solutions

The zeros of solutions of the Seiberg-Witten equations near a simple holomorphic curve are nearly
the graph of a function in coordinates along the curve. For a subsequence the quotients of these
functions by the distances converge to a solution of the linearised equation.

## Main results

* `SeibergWitten.VortexPosition.exists_subseq_isSheetChart`
-/

open Complex EmbeddedContact Filter MeasureTheory Metric SeibergWitten.LargeField Set
open StableMappingClass.Moduli (wirtinger_const_mul)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsReebFrame leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

omit [CompactSpace Y] [T2Space Y] in
/-- Small coordinates near the centre of coordinates. -/
private theorem exists_small {K c : ℝ} {Z : ℕ → Set (ℝ × Y)} {Z' Ω : Set (ℝ × Y)}
    {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Ψ' : ℂ × ℂ → ℝ × Y}
    {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h' : IsAxisChart he v K Z' Ψ' J')
    (h : ∀ᶠ n in atTop, IsAxisChart he v K (Z n) (Ψ n) (J n)) (hΩ : IsOpen Ω) (h0 : Ψ' 0 ∈ Ω)
    (hc : 0 < c) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ MapsTo (fun p => Ψ' ((0, 0) + t • p)) (ball 0 2) Ω ∧
      ∀ᶠ n in atTop, IsAlongAxis (fun p => J n ((0, 0) + t • p)) 1 ∧
        ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x,
          ‖boxQuaternion he (fun p => Ψ n ((0, 0) + t • p)) p x‖ ≤ c * ‖x‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans
    (h'.isAlongAxis.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos))
  obtain ⟨s, hs, hsΩ⟩ := Metric.mem_nhds_iff.1 ((h'.isBox.contMDiffOn.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self two_pos))).preimage_mem_nhds (hΩ.mem_nhds h0))
  obtain ⟨t, ⟨⟨ht1, hts⟩, htK, htc⟩, ht⟩ : ∃ t : ℝ, ((t ≤ 1 ∧ t * 2 < s) ∧ t * K < 1 ∧ t * K < c) ∧
      0 < t := by
    have h1 (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * C < ε := by
      have h2 := ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (zero_mul C)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      exact h2.eventually_lt_const hε
    exact ((((h1 1 one_pos).mono fun t ht => (by simpa using ht.le)).and (h1 2 hs)).and
      ((h1 K one_pos).and (h1 K hc)) |>.and self_mem_nhdsWithin).exists
  refine ⟨t, ht, ht1, fun p hp => hsΩ ?_, h.mono fun n hn => ⟨?_, fun p hp x => ?_⟩⟩
  · rw [mem_ball_zero_iff] at hp ⊢
    rw [Prod.mk_zero_zero, zero_add, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left hp.le ht.le).trans_lt hts
  · exact (hn.isAlongAxis.comp_smul ht ht1 (by simpa using ht1)).mono htK.le
  · have h1 : ‖(0 : ℂ)‖ + 2 * t ≤ 2 := by simpa using ht1
    rw [boxQuaternion_comp_smul hn ht h1 hp, smul_apply, norm_smul, Real.norm_of_nonneg ht.le]
    have h2 := hn.norm_iteratedFDeriv_le _ (add_smul_mem_ball ht h1 hp) 0 (by simp)
    rw [norm_iteratedFDeriv_zero] at h2
    calc _ ≤ t * (K * ‖x‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ x).trans (by gcongr)
      _ = t * K * ‖x‖ := by ring
      _ ≤ c * ‖x‖ := by gcongr

variable [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- Solutions in small coordinates along surfaces. -/
private theorem exists_isSheetSection (E : ℝ) : ∃ c > 0, ∀ (K : ℝ) {r a : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {Z : ℕ → Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y}
    {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}, Tendsto r atTop atTop →
    (∀ n, IsThickPath he u v b E (r n) (z n)) →
    (∀ᶠ n in atTop, IsAxisChart he v K (Z n) (Ψ n) (J n)) →
    (∀ᶠ n in atTop, ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, ‖boxQuaternion he (Ψ n) p x‖ ≤ c * ‖x‖) →
      ∃ K', 1 ≤ K' ∧ ∀ᶠ n in atTop, ∃ w A L,
        IsSheetSection (fun p => ‖alphaPath he u v (z n) (p.1 + a n) p.2‖) (Ψ n) (J n) K' (r n) w A
          L ∧ ∀ τ, IsWindingForm he u v (z n) τ → ∀ p ∈ ball 0 2,
            boxForm (fun p => raise (a n) (Ψ n p)) τ p = windingForm w A p := by
  obtain ⟨c, hc, h1⟩ := exists_isVortexSection_of_isAxisChart hdir hn hv hv1 hb E
  refine ⟨c, hc, fun K r a z Z Ψ J hr hz h h' => ?_⟩
  obtain ⟨K', h2⟩ := h1 K
  have h3 : ∀ᶠ n in atTop, ∃ w A L,
      IsSheetSection (fun p => ‖alphaPath he u v (z n) (p.1 + a n) p.2‖) (Ψ n) (J n) K' (r n) w A
        L ∧ ∀ τ, IsWindingForm he u v (z n) τ → ∀ p ∈ ball 0 2,
          boxForm (fun p => raise (a n) (Ψ n p)) τ p = windingForm w A p := by
    filter_upwards [hr.eventually_ge_atTop K', h, h'] with n a1 a2 a3
    have a4 : IsAxisChart he v K _ _ (J n) := a2.raise (a n)
    rw [← boxQuaternion_raise (a n)] at a3
    obtain ⟨q, L, b1, b2, b3, b4, b5, b6, b7⟩ := h2 (r n) a1 (z n) _ _ _ (hz n) a4 a3
    exact ⟨lineCoordinate he u v (z n) (fun p => raise (a n) (Ψ n p)) q,
      lineConnection he u (fun t => (z n t).1) (fun p => raise (a n) (Ψ n p)) q, L,
      ⟨fun p hp => norm_lineCoordinate hn hv1 (b2 p hp), fun ζ x hζ => (b3 ζ x hζ).1, b4, b5, b6,
        b7⟩, fun τ hτ p hp =>
        hτ _ q (ball 0 2) isOpen_ball a4.isBox.contMDiffOn b1 b2 p hp⟩
  refine ⟨K', ?_, h3⟩
  obtain ⟨n, w, A, L, h4, -⟩ := h3.exists
  have h5 := (h4.hasVortexTrace 0 (mem_ball_self two_pos)).1 (1, 0)
  have h6 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp
  rw [h6, mul_one] at h5
  have h7 := (norm_nonneg _).trans h5.2
  by_contra! h8
  have h9 := h5.1.trans (mul_le_mul_of_nonneg_left h5.2 h7)
  exact h8.not_ge (h9.trans (mul_le_of_le_one_left h7 h8.le))

/-- **The zeros of solutions near a simple curve are a sheet**, for a subsequence. -/
theorem exists_subseq_isSheetChart {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v) {N : ℕ}
    {ι : Y → EuclideanSpace ℝ (Fin N)}
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι ∧ Function.Injective ι ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y))
    {E : ℝ} {r δ a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {Z : ℕ → Set (ℝ × Y)}
    {Z' Ω : Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {m : ℝ × Y → ℕ} (hr : Tendsto r atTop atTop)
    (hz : ∀ n, IsThickPath he u v b E (r n) (z n))
    (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
      ∃ τ, IsWindingForm he u v (z n) τ ∧ IsCountingForm (smallSet he u v (z n)) (c n) τ)
    (hΩ : IsOpen Ω) (hm : ∀ p ∈ Ω, (p ∈ Z' → m p = 1) ∧ (p ∉ Z' → m p = 0))
    (hlim : TendstoCurve α (leftMul he v) Ω (fun n => smallSet he u v (z n)) c a m)
    (hδ : Tendsto δ atTop (𝓝[>] 0)) (hδr : ∀ n, 1 ≤ E * δ n * √(r n))
    (h1 : ∀ Q, IsCompact Q → Q ⊆ Ω → ∀ᶠ n in atTop, ∀ p ∈ Q,
      alphaPath he u v (z n) (p.1 + a n) p.2 = 0 →
        ∃ q ∈ Z n, dist (p.1, ι p.2) (q.1, ι q.2) ≤ δ n)
    {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y} (hΨ : TendstoAxisChart he v Z Z' Ψ Ψ')
    (h0 : Ψ' 0 ∈ Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ K Ψ₁ J Ψ₁' J' g, Ψ₁' 0 = Ψ' 0 ∧ MapsTo Ψ₁' (ball 0 2) Ω ∧
      IsSheetChart he (fun _ _ => v) (fun _ => v) (Z ∘ φ)
        ((fun n => {p | alphaPath he u v (z n) (p.1 + a n) p.2 = 0}) ∘ φ) Z' (δ ∘ φ) K Ψ₁ J Ψ₁' J'
          g := by
  let f (n : ℕ) (p : ℝ × Y) : ℝ := ‖alphaPath he u v (z n) (p.1 + a n) p.2‖
  have hf (n : ℕ) (p : ℝ × Y) : f n p = 0 ↔ alphaPath he u v (z n) (p.1 + a n) p.2 = 0 :=
    norm_eq_zero
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  obtain ⟨K₀, J₀, J₀', h', h, hΨlim⟩ := hΨ
  obtain ⟨c₀, hc₀, hsec⟩ := exists_isSheetSection hdir hn hv hv1 hb E
  obtain ⟨t, ht, ht1, htΩ, hts⟩ := exists_small h' h hΩ h0 hc₀
  -- small coordinates
  have ht2 : ‖(0 : ℂ)‖ + 2 * t ≤ 2 := by simpa using ht1
  have hA' := h'.comp_smul ht ht1 ht2
  have hA := h.mono fun n hn => hn.comp_smul ht ht1 ht2
  have hAlim (p : ℂ × ℂ) (hp : p ∈ ball 0 2) := hΨlim _ (add_smul_mem_ball ht ht2 hp)
  obtain ⟨K₁, hK₁, hwA⟩ := hsec (a := a) (K₀ / t) hr hz hA (hts.mono fun n hn => hn.2)
  obtain ⟨C, hC, hsnd⟩ := exists_eventually_norm_snd_le_of_lt hA' hA hAlim hι hr hΩ hδ0 hδr
    (f := f) (by simpa only [hf] using h1) htΩ (hwA.mono fun n ⟨w, A, L, hn⟩ => ⟨w, A, L, hn.1⟩)
  -- smaller coordinates
  have hs0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hs1 : (1 : ℝ) / 4 ≤ 1 := by norm_num
  have hs2 : ‖(0 : ℂ)‖ + 2 * (1 / 4) ≤ 2 := by norm_num
  have hB' := hA'.comp_smul hs0 hs1 hs2
  have hB := hA.mono fun n hn => hn.comp_smul hs0 hs1 hs2
  have hBs {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) := add_smul_mem_ball hs0 hs2 hp
  obtain ⟨K₂, hK₂, hwB⟩ := hsec (a := a) (K₀ / t / (1 / 4)) hr hz hB (by
    filter_upwards [hA, hts] with n a1 a2 p hp x
    rw [boxQuaternion_comp_smul a1 hs0 hs2 hp, smul_apply, norm_smul, Real.norm_of_nonneg hs0.le]
    have a3 := a2.2 _ (hBs hp) x
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans a3)
  choose hc τ hτ hτc using hc
  obtain ⟨φ, hφ, g, hg⟩ := exists_subseq_of_near hB' hB (fun p hp => hAlim _ (hBs hp)) (f := f)
    (fun p _ => (hv.continuous.tendsto p.2).comp tendsto_snd.snd_nhds) hr hδ hδr (by
      filter_upwards [hts] with n a1
      exact (a1.1.comp_smul hs0 hs1 hs2).mono (le_trans (by norm_num) hK₂)) hK₂ (C := 4 * C)
          (by positivity) (by
      filter_upwards [hsnd] with n a1 p hp hwp
      have a2 := a1 ((0, 0) + (1 / 4 : ℝ) • p) (by
        rw [mem_ball_zero_iff] at hp ⊢
        rw [Prod.mk_zero_zero, zero_add, norm_smul, Real.norm_of_nonneg hs0.le]
        linarith) hwp
      rw [Prod.mk_zero_zero, zero_add, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs0.le] at a2
      linarith) (by
      filter_upwards [hwB, eventually_integral_eq_one hlim hm ⟨_, _, _, hB', hB,
        fun p hp => hAlim _ (hBs hp)⟩ (fun p hp => htΩ (hBs hp)) hα hc hτc]
        with n ⟨w, A, L, a1, a2⟩ a3
      refine ⟨w, A, L, a1, (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans a3⟩
      have a4 : (0, x) ∈ ball (0 : ℂ × ℂ) 2 := by
        simpa using (mem_ball_zero_iff.1 hx).trans one_lt_two
      rw [← a2 (τ n) (hτ n) _ a4])
  simp only [hf] at hg
  exact ⟨φ, hφ, _, _, _, _, _, g, by simp [Prod.mk_zero_zero], fun p hp => htΩ (hBs hp), hg⟩

end SeibergWitten.VortexPosition
