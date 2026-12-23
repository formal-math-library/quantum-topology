/-
The extended Hessian on the zero modes of vortices along closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CoupledLoops
import Canon.Lemmas.SeibergWitten.SpinorFlow.ModeSum

/-!
# The extended Hessian on zero modes

Near vortices along closed orbits the extended Hessian nearly keeps the multiples of the zero modes
of the vortices. On them it is the operator of linear equations along the orbits, with a coupling by
the second parts of the spinor.

## Main definition

* `SeibergWitten.VortexLine.IsModeSystem`: orthonormal zero modes with their linear equations.

## Main result

* `SeibergWitten.VortexLine.exists_norm_modeField_sub_le`: the estimate.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open EmbeddedContact.Ends (loops loopConj loopConj_apply loopDeriv norm_le_mul_norm
  norm_le_sum_loops norm_loopConj)
open FarTopology.InstantonClosed (FrameFields)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Orthonormal zero modes `m j` of the vortex along a closed orbit, with the linear equations
`s' = a j s`. The second part `B` couples `m j` with `m j.rev`, by the number `k j`. -/
structure IsModeSystem (T : LinearTube e) (κ : ℝ) (q α : ℂ → ℂ)
    (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (B : ℂ → EuclideanSpace ℂ (Fin 2)) {n : ℕ}
    (m : Fin n → ℂ → EuclideanSpace ℂ (Fin 2)) (a : Fin n → ℝ → ℂ →L[ℝ] ℂ) (k : Fin n → ℝ) :
    Prop where
  exists_isLineMode (j : Fin n) : ∃ N, IsLineMode T κ q α η (m j) (a j) N
  integral_norm_sq (j : Fin n) : ∫ z, ‖m j z‖ ^ 2 = 1
  integral_inner {i j : Fin n} (h : i ≠ j) (ρ : ℝ) :
    ∫ z : ℂ, T.cutoff (z / ρ) ^ 2 • inner ℂ (m i z) (m j z) = 0
  integral_bracket (i j : Fin n) (s : ℂ) : ∫ z, inner ℂ (m i z) (bracketFirst κ (s • m j z) (B z)) =
    if j = i.rev then k i * conj s else 0

/-- Cut off fields have nearly the same norm. -/
private theorem LinearTube.exists_integral_cutoff_le (T : LinearTube e)
    {m : ℂ → EuclideanSpace ℂ (Fin 2)} (hm : IsDecaying fun _ => m) (h : ∫ z, ‖m z‖ ^ 2 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ →
      ∫ z : ℂ, T.cutoff (z / ρ) ^ 2 * ‖m z‖ ^ 2 ∈ Set.Icc (1 - C / ρ) 1 := by
  obtain ⟨c, C, hc, hC, h1⟩ := (isDecaying_iff.1 hm).exists_norm_le_exp
  have hm' : Continuous m :=
    (hm.1.comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)).continuous
  have hi := AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc
  have h2 (z : ℂ) : ‖m z‖ ^ 2 ≤ C ^ 2 * Real.exp (-c * ‖z‖) * Real.exp (-c * ‖z‖) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (h1 (0, z)).1 2
    exact this.trans_eq (by ring)
  have h3 (z : ℂ) : Real.exp (-c * ‖z‖) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg z])
  have h4 (z : ℂ) : ‖z‖ * Real.exp (-c * ‖z‖) ≤ 1 / c := by
    have e1 := Real.add_one_le_exp (c * ‖z‖)
    have e2 : Real.exp (c * ‖z‖) * Real.exp (-c * ‖z‖) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [le_div_iff₀ hc]
    nlinarith [Real.exp_pos (-c * ‖z‖)]
  have h5 : Integrable fun z => ‖m z‖ ^ 2 := by
    refine (hi.const_mul (C ^ 2)).mono' (hm'.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (h2 z).trans (mul_le_of_le_one_right (by positivity) (h3 z))
  have h6 : Integrable fun z => ‖z‖ * ‖m z‖ ^ 2 := by
    refine (hi.const_mul (C ^ 2 * (1 / c))).mono' (continuous_norm.mul
      (hm'.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖z‖ * ‖m z‖ ^ 2 ≤ ‖z‖ * (C ^ 2 * Real.exp (-c * ‖z‖) * Real.exp (-c * ‖z‖)) := by
          gcongr
          exact h2 z
      _ = C ^ 2 * (‖z‖ * Real.exp (-c * ‖z‖)) * Real.exp (-c * ‖z‖) := by ring
      _ ≤ _ := by
          gcongr
          exact h4 z
  have hr := T.radius_pos
  refine ⟨3 / T.radius * ∫ z, ‖z‖ * ‖m z‖ ^ 2, mul_nonneg (by positivity)
    (integral_nonneg fun _ => by positivity), fun ρ hρ => ?_⟩
  have hχ : Continuous fun z : ℂ => T.cutoff (z / ρ) :=
    T.contDiff_cutoff.continuous.comp (by fun_prop)
  have h7 (z : ℂ) : T.cutoff (z / ρ) ^ 2 * ‖m z‖ ^ 2 ≤ ‖m z‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (T.cutoff_mem_Icc _).1 (T.cutoff_mem_Icc _).2)
  have h8 : Integrable fun z : ℂ => T.cutoff (z / ρ) ^ 2 * ‖m z‖ ^ 2 := by
    refine h5.mono' ((hχ.pow 2).mul (hm'.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact h7 z
  refine ⟨?_, (integral_mono h8 h5 h7).trans_eq h⟩
  have h9 : ∫ z : ℂ, (‖m z‖ ^ 2 - T.cutoff (z / ρ) ^ 2 * ‖m z‖ ^ 2) ≤
      ∫ z, 3 / T.radius / ρ * (‖z‖ * ‖m z‖ ^ 2) := by
    refine integral_mono (h5.sub h8) (h6.const_mul _) fun z => ?_
    have := (le_abs_self _).trans (T.abs_one_sub_cutoff_pow_le hρ z 2)
    calc ‖m z‖ ^ 2 - T.cutoff (z / ρ) ^ 2 * ‖m z‖ ^ 2 =
          (1 - T.cutoff (z / ρ) ^ 2) * ‖m z‖ ^ 2 := by ring
      _ ≤ 3 / T.radius / ρ * ‖z‖ * ‖m z‖ ^ 2 := by gcongr
      _ = _ := by ring
  rw [integral_sub h5 h8, h, integral_const_mul] at h9
  have h10 : 3 / T.radius * (∫ z, ‖z‖ * ‖m z‖ ^ 2) / ρ =
      3 / T.radius / ρ * ∫ z, ‖z‖ * ‖m z‖ ^ 2 := by ring
  rw [h10]
  linarith

/-- Constants which make the multiples of the modes in the tube orthonormal. -/
private theorem IsModeSystem.exists_constants {T : LinearTube e} {κ : ℝ} {q α : ℂ → ℂ}
    {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {B : ℂ → EuclideanSpace ℂ (Fin 2)} {n : ℕ}
    {m : Fin n → ℂ → EuclideanSpace ℂ (Fin 2)} {a : Fin n → ℝ → ℂ →L[ℝ] ℂ} {k : Fin n → ℝ}
    (h : IsModeSystem T κ q α η B m a k) : ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 1 ≤ ρ₀ ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ c : Fin n → ℝ,
      (∀ i j, c i * c j * (T.period * ∫ z, T.cutoff (z / ρ) ^ 2 • inner ℂ (m i z) (m j z)) =
        if i = j then 1 else 0) ∧ (∀ j, |c j| ≤ K) ∧
      ∀ i j, |c i * c j * T.period - 1| ≤ K / ρ := by
  have hl := T.period_pos
  choose N hN using h.exists_isLineMode
  choose C hC0 hC using fun j =>
    T.exists_integral_cutoff_le (hN j).isDecaying (h.integral_norm_sq j)
  set D := ∑ j, C j with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => hC0 j
  have hCD (j) : C j ≤ D := Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ j)
  refine ⟨√(2 / T.period) + 8 * D, 2 * D + 1, by positivity, by linarith, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  set A := fun j => ∫ z : ℂ, T.cutoff (z / ρ) ^ 2 * ‖m j z‖ ^ 2 with hA
  have h1 (j) : 1 - D / ρ ≤ A j := (sub_le_sub_left (by gcongr; exact hCD j) 1).trans (hC j ρ hρ0).1
  have h2 (j) : A j ≤ 1 := (hC j ρ hρ0).2
  have h3 : D / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ0]
    linarith
  have h4 (j) : 1 / 2 ≤ A j := by linarith [h1 j]
  have h5 (j) : 0 < T.period * A j := mul_pos hl (by linarith [h4 j])
  have h6 (j) : (√(T.period * A j))⁻¹ ^ 2 * (T.period * A j) = 1 := by
    rw [inv_pow, Real.sq_sqrt (h5 j).le, inv_mul_cancel₀ (h5 j).ne']
  refine ⟨fun j => (√(T.period * A j))⁻¹, fun i j => ?_, fun j => ?_, fun i j => ?_⟩
  · split_ifs with hij
    · subst hij
      have e1 : ∫ z : ℂ, T.cutoff (z / ρ) ^ 2 • inner ℂ (m i z) (m i z) = (A i : ℂ) := by
        rw [hA, ← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [inner_self_eq_norm_sq_to_K, real_smul]
        push_cast
        rfl
      rw [e1]
      exact_mod_cast (by rw [← h6 i]; ring :
        (√(T.period * A i))⁻¹ * (√(T.period * A i))⁻¹ * (T.period * A i) = 1)
    · rw [h.integral_inner hij, mul_zero, mul_zero]
  · change |(√(T.period * A j))⁻¹| ≤ _
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_inv]
    refine (Real.sqrt_le_sqrt ?_).trans (le_add_of_nonneg_right (by positivity))
    rw [inv_le_comm₀ (h5 j) (by positivity), inv_div]
    have := mul_le_mul_of_nonneg_left (h4 j) hl.le
    linarith
  · set x := (√(T.period * A i))⁻¹ * (√(T.period * A j))⁻¹ * T.period with hx
    have e1 : x ^ 2 * (A i * A j) = 1 := by
      calc x ^ 2 * (A i * A j) = ((√(T.period * A i))⁻¹ ^ 2 * (T.period * A i)) *
            ((√(T.period * A j))⁻¹ ^ 2 * (T.period * A j)) := by rw [hx]; ring
        _ = 1 := by rw [h6, h6, one_mul]
    have e2 : 0 < x := mul_pos (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (h5 i)))
      (inv_pos.2 (Real.sqrt_pos.2 (h5 j)))) hl
    have e3 : A i * A j ≤ 1 := mul_le_one₀ (h2 i) (by linarith [h4 j]) (h2 j)
    have e4 : 1 / 4 ≤ A i * A j := by nlinarith [h4 i, h4 j]
    have e5 : 1 - A i * A j ≤ 2 * (D / ρ) := by nlinarith [h1 i, h1 j, h2 i, h2 j, h4 i, h4 j]
    have e6 : 1 ≤ x := by
      by_contra hlt
      nlinarith [mul_nonneg e2.le (by linarith : 0 ≤ A i * A j)]
    have e7 : x ^ 2 ≤ 4 := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    have e8 : x - 1 ≤ 8 * (D / ρ) := by nlinarith
    refine e8.trans ?_
    rw [add_div, mul_div_assoc]
    exact le_add_of_nonneg_left (by positivity)

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ C : ℝ}

/-- Constants for finitely many estimates. -/
private theorem exists_forall_of_mono {σ : Type*} [Finite σ] {P : σ → ℝ → Prop}
    (hP : ∀ s K K', K ≤ K' → P s K → P s K') (h : ∀ s, ∃ K, P s K) : ∃ K, 0 ≤ K ∧ ∀ s, P s K := by
  have := Fintype.ofFinite σ
  choose K hK using h
  exact ⟨∑ s, |K s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s => hP s _ _
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun s => |K s|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ s))) (hK s)⟩

/-- The estimates for one zero mode and its part along another one. -/
private theorem IsModeSystem.exists_forall {T : LinearTube e} {q α : ℂ → ℂ}
    {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {B : ℂ → EuclideanSpace ℂ (Fin 2)} {n : ℕ}
    {m : Fin n → ℂ → EuclideanSpace ℂ (Fin 2)} {a : Fin n → ℝ → ℂ →L[ℝ] ℂ} {k : Fin n → ℝ}
    (h : IsModeSystem T κ q α η B m a k) (hT : T.IsAdapted he u v b) (hκ : 0 < κ)
    (hα : IsVortex κ q α) (hq : ∃ C, ∀ z, ‖q z‖ ≤ C) (hB : ContDiff ℝ ∞ B)
    (hB' : ∃ C, ∀ z, ‖B z‖ ≤ C) (hm : ∀ j, ContDiff ℝ ∞ (m j))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hC : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ (i j : Fin n) (ρ : ℝ), 1 ≤ ρ → ∀ (r : ℝ) (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w), IsNearVortex T κ q α η B C ρ r w →
      ∀ s s' : loops, (∀ t, (s' : ℝ → ℂ) t =
        I * (T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t - a j (T.period * t) ((s : ℝ → ℂ) t))) →
      ‖sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he (hm j) s) -
          T.loopField ρ he (hm j) s'‖ ≤ K * (1 + |r|) * ‖s‖ ∧
        ‖T.loopPart ρ he (hm i) (sliceOperator hn isSmoothMap_zero hw
          (T.loopField ρ he (hm j) s) - T.loopField ρ he (hm j) s') -
          if j = i.rev then (T.period * r * k i) • loopConj s else 0‖ ≤
            K * (1 + |r|) / ρ * ‖s‖ := by
  refine (exists_forall_of_mono (σ := Fin n × Fin n) (P := fun p K => ∀ ρ : ℝ, 1 ≤ ρ →
      ∀ (r : ℝ) (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      IsNearVortex T κ q α η B C ρ r w → ∀ s s' : loops, (∀ t, (s' : ℝ → ℂ) t =
        I * (T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t - a p.2 (T.period * t) ((s : ℝ → ℂ) t))) →
      ‖sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he (hm p.2) s) -
          T.loopField ρ he (hm p.2) s'‖ ≤ K * (1 + |r|) * ‖s‖ ∧
        ‖T.loopPart ρ he (hm p.1) (sliceOperator hn isSmoothMap_zero hw
          (T.loopField ρ he (hm p.2) s) - T.loopField ρ he (hm p.2) s') -
          if p.2 = p.1.rev then (T.period * r * k p.1) • loopConj s else 0‖ ≤
            K * (1 + |r|) / ρ * ‖s‖) (fun p K K' hK h ρ hρ r w hw hwv s s' hs => ?_)
    fun p => ?_).imp fun K hK => ⟨hK.1, fun i j => hK.2 (i, j)⟩
  · obtain ⟨h1, h2⟩ := h ρ hρ r w hw hwv s s' hs
    have hρ0 : 0 < ρ := one_pos.trans_le hρ
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
  · obtain ⟨N, hN⟩ := h.exists_isLineMode p.2
    obtain ⟨N', hN'⟩ := h.exists_isLineMode p.1
    obtain ⟨K₁, hK₁, h1⟩ := hN.exists_norm_le hT hα hκ hq hB' hn hC
    obtain ⟨K₂, hK₂, h2⟩ := hN.exists_norm_loopPart_le hT hα hκ hq hB hB' (hm p.1)
      hN'.isDecaying hN'.linearised_eq_zero hn hC
    refine ⟨K₁ + K₂, fun ρ hρ r w hw hwv s s' hs => ⟨?_, ?_⟩⟩
    · refine (h1 ρ hρ r w hw hwv s s' hs).trans ?_
      gcongr
      linarith
    · have hρ0 : 0 < ρ := one_pos.trans_le hρ
      refine norm_le_mul_norm (by positivity) fun t => ?_
      have h3 := h2 ρ hρ r w hw hwv s s' hs t
      rw [h.integral_bracket] at h3
      refine (Eq.le ?_).trans (h3.trans ?_)
      · rw [Submodule.coe_sub, Pi.sub_apply]
        congr 2
        split_ifs
        · rw [Submodule.coe_smul, Pi.smul_apply, loopConj_apply, mul_smul]
          congr 1
        · rw [smul_zero]
          rfl
      · gcongr
        linarith

variable {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {q α : ι → ℂ → ℂ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {B : ι → ℂ → EuclideanSpace ℂ (Fin 2)} {n : ι → ℕ}
  {m : ∀ i, Fin (n i) → ℂ → EuclideanSpace ℂ (Fin 2)} {a : ∀ i, Fin (n i) → ℝ → ℂ →L[ℝ] ℂ}
  {k : ∀ i, Fin (n i) → ℝ}

/-- **The extended Hessian on the zero modes of vortices along closed orbits.** -/
theorem exists_norm_modeField_sub_le (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hα : ∀ i, IsVortex κ (q i) (α i)) (hq : ∀ i, ∃ C, ∀ z, ‖q i z‖ ≤ C)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hB' : ∀ i, ∃ C, ∀ z, ‖B i z‖ ≤ C)
    (h : ∀ i, IsModeSystem (T i) κ (q i) (α i) (η i) (B i) (m i) (a i) (k i))
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hC : 0 ≤ C) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 1 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ c : ∀ i, Fin (n i) → ℝ,
      (∀ i j j', c i j * c i j' * ((T i).period * ∫ z, (T i).cutoff (z / ρ) ^ 2 •
        inner ℂ (m i j z) (m i j' z)) = if j = j' then 1 else 0) ∧
      ∀ (r : ℝ) (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      (∀ i, IsNearVortex (T i) κ (q i) (α i) (η i) (B i) C ρ r w) →
      ∀ f g : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops, (∀ i j t, (g ⟨i, j⟩ : ℝ → ℂ) t =
        I * ((T i).period⁻¹ • (loopDeriv (f ⟨i, j⟩) : ℝ → ℂ) t -
          a i j ((T i).period * t) ((f ⟨i, j⟩ : ℝ → ℂ) t)) +
        (r * k i j : ℝ) * conj ((f ⟨i, j.rev⟩ : ℝ → ℂ) t)) →
      ‖sliceOperator hn isSmoothMap_zero hw (modeField he T ρ c hm f) -
          modeField he T ρ c hm g‖ ≤ K * (1 + |r|) * ‖f‖ ∧
        ‖modePart he T ρ c hm (sliceOperator hn isSmoothMap_zero hw
          (modeField he T ρ c hm f)) - g‖ ≤ K * (1 + |r|) / ρ * ‖f‖ := by
  choose K hK0 hK using fun i =>
    (h i).exists_forall (hT i) hκ (hα i) (hq i) (hB i) (hB' i) (hm i) hn hC
  choose K' ρ₀ hK0' hρ₀ hc using fun i => (h i).exists_constants
  set D := ∑ i, K i with hD
  set D' := ∑ i, K' i with hD'
  set M := ∑ i, ∑ j, |k i j| with hM
  set S : ℝ := (Fintype.card ((i : ι) × Fin (n i)) : ℝ) with hS
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => hK0 i
  have hD0' : 0 ≤ D' := Finset.sum_nonneg fun i _ => hK0' i
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hKD (i) : K i ≤ D := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ i)
  have hKD' (i) : K' i ≤ D' := Finset.single_le_sum (fun i _ => hK0' i) (Finset.mem_univ i)
  have hkM (i j) : |k i j| ≤ M := (Finset.single_le_sum (f := fun j => |k i j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, |k i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
        (Finset.mem_univ i))
  refine ⟨S * (D' * D + M) + S * (S * (D' * D' * D) + D' * M), 1 + ∑ i, ρ₀ i, by positivity,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by linarith [hρ₀ i]), fun ρ hρ => ?_⟩
  have hρ₀ρ (i) : ρ₀ i ≤ ρ := by
    have := Finset.single_le_sum (f := ρ₀) (fun i _ => by linarith [hρ₀ i]) (Finset.mem_univ i)
    linarith
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => by linarith [hρ₀ i])) hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  choose c hc1 hc2 hc3 using fun i => hc i ρ (hρ₀ρ i)
  refine ⟨c, hc1, fun r w hw hwv f g hg => ?_⟩
  set L := sliceOperator hn isSmoothMap_zero hw with hL
  set g₂ : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops :=
    WithLp.toLp 2 fun s => (r * k s.1 s.2) • loopConj (f ⟨s.1, s.2.rev⟩) with hg₂
  have hg₁ (i j t) : ((g - g₂) ⟨i, j⟩ : ℝ → ℂ) t = I * ((T i).period⁻¹ •
      (loopDeriv (f ⟨i, j⟩) : ℝ → ℂ) t - a i j ((T i).period * t) ((f ⟨i, j⟩ : ℝ → ℂ) t)) := by
    rw [PiLp.sub_apply, Submodule.coe_sub, Pi.sub_apply, hg, hg₂, PiLp.toLp_apply,
      Submodule.coe_smul, Pi.smul_apply, loopConj_apply]
    simp only [real_smul]
    ring
  set V := fun i j => L ((T i).loopField ρ he (hm i j) (f ⟨i, j⟩)) -
    (T i).loopField ρ he (hm i j) ((g - g₂) ⟨i, j⟩) with hV
  have hsum : L (modeField he T ρ c hm f) - modeField he T ρ c hm (g - g₂) =
      ∑ i, ∑ j, c i j • V i j := by
    simp only [hV, modeField_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  have hV0 (i j) : ∀ y ∉ (T i).image (T i).radius, V i j y = 0 := fun y hy => by
    rw [FrameFields.coe_sub, Pi.sub_apply, sliceOperator_loopField_eq_zero hn hw _ hy,
      (T i).loopField_eq_zero ρ hy, sub_zero]
  have hV1 (i j j') := hK i j' j ρ hρ1 r w hw (hwv i) (f ⟨i, j⟩) ((g - g₂) ⟨i, j⟩) (hg₁ i j)
  have hf (s) : ‖f s‖ ≤ ‖f‖ := PiLp.norm_apply_le f s
  have hconst (x : ℝ) : ∑ _s : (i : ι) × Fin (n i), x = S * x := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hg₂' (i j) : ‖g₂ ⟨i, j⟩‖ ≤ |r| * M * ‖f‖ := by
    rw [hg₂, PiLp.toLp_apply, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hkM i j) (abs_nonneg r))
      ((norm_loopConj _).trans_le (hf _)) (norm_nonneg _) (by positivity)
  constructor
  · have h1 : ‖∑ i, ∑ j, c i j • V i j‖ ≤ S * (D' * (D * (1 + |r|) * ‖f‖)) := by
      rw [← hconst, Fintype.sum_sigma]
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul ((hc2 i j).trans (hKD' i)) ((hV1 i j j).1.trans ?_) (norm_nonneg _) hD0'
      gcongr
      · exact hKD i
      · exact hf _
    have h2 : ‖g₂‖ ≤ S * (|r| * M * ‖f‖) := by
      rw [← hconst]
      exact (norm_le_sum_loops g₂).trans (Finset.sum_le_sum fun s _ => hg₂' s.1 s.2)
    have h3 : L (modeField he T ρ c hm f) - modeField he T ρ c hm g =
        ∑ i, ∑ j, c i j • V i j - modeField he T ρ c hm g₂ := by
      rw [← hsum, map_sub]
      abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_modeField ρ c hρ0 hd hc1]
    refine (add_le_add h1 h2).trans ?_
    have h4 : |r| * M * ‖f‖ ≤ M * ((1 + |r|) * ‖f‖) := by
      nlinarith [mul_nonneg hM0 (norm_nonneg f)]
    have h5 : 0 ≤ S * (S * (D' * D' * D) + D' * M) * ((1 + |r|) * ‖f‖) := by positivity
    calc _ ≤ S * (D' * (D * (1 + |r|) * ‖f‖)) + S * (M * ((1 + |r|) * ‖f‖)) := by gcongr
      _ = S * (D' * D + M) * ((1 + |r|) * ‖f‖) := by ring
      _ ≤ _ := le_add_of_nonneg_right h5
      _ = _ := by ring
  · have h1 (i j) : ‖(modePart he T ρ c hm (L (modeField he T ρ c hm f)) - g) ⟨i, j⟩‖ ≤
        (S * (D' * D' * D) + D' * M) * (1 + |r|) / ρ * ‖f‖ := by
      have e1 : (modePart he T ρ c hm (L (modeField he T ρ c hm f)) - g) ⟨i, j⟩ =
          ∑ j', (c i j * c i j') • ((T i).loopPart ρ he (hm i j) (V i j') -
            if j' = j.rev then ((T i).period * r * k i j) • loopConj (f ⟨i, j'⟩) else 0) +
          (c i j * c i j.rev * (T i).period - 1) • g₂ ⟨i, j⟩ := by
        have e2 : modePart he T ρ c hm (L (modeField he T ρ c hm f)) - g =
            modePart he T ρ c hm (∑ i, ∑ j, c i j • V i j) - g₂ := by
          rw [← hsum, map_sub, modePart_modeField ρ c hρ0 hd hc1]
          abel
        rw [e2, PiLp.sub_apply, modePart_sum _ _ hd hV0]
        simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, hg₂, smul_smul]
        module
      have e3 : (n i : ℝ) ≤ S := by
        have := Fintype.card_le_of_injective _
          (sigma_mk_injective (β := fun i => Fin (n i)) (i := i))
        rw [Fintype.card_fin] at this
        exact Nat.cast_le.2 this
      have e4 : ‖∑ j', (c i j * c i j') • ((T i).loopPart ρ he (hm i j) (V i j') -
          if j' = j.rev then ((T i).period * r * k i j) • loopConj (f ⟨i, j'⟩) else 0)‖ ≤
          S * (D' * D' * (D * (1 + |r|) / ρ * ‖f‖)) := by
        refine (norm_sum_le_of_le _ fun j' _ => ?_).trans
          ((Finset.sum_const (D' * D' * (D * (1 + |r|) / ρ * ‖f‖))).trans_le ?_)
        · rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul (mul_le_mul ((hc2 i j).trans (hKD' i)) ((hc2 i j').trans (hKD' i))
            (abs_nonneg _) hD0') ((hV1 i j' j).2.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
          · exact hKD i
          · exact hf _
        · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
      have e5 : ‖(c i j * c i j.rev * (T i).period - 1) • g₂ ⟨i, j⟩‖ ≤
          D' / ρ * (|r| * M * ‖f‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul ((hc3 i j j.rev).trans ?_) (hg₂' i j) (norm_nonneg _) (by positivity)
        gcongr
        exact hKD' i
      rw [e1]
      refine (norm_add_le _ _).trans ((add_le_add e4 e5).trans ?_)
      have e6 : |r| * M * ‖f‖ ≤ M * ((1 + |r|) * ‖f‖) := by
        nlinarith [mul_nonneg hM0 (norm_nonneg f)]
      calc _ ≤ S * (D' * D' * (D * (1 + |r|) / ρ * ‖f‖)) + D' / ρ * (M * ((1 + |r|) * ‖f‖)) := by
            gcongr
        _ = _ := by ring
    refine (norm_le_sum_loops _).trans ((Finset.sum_le_sum fun s _ => h1 s.1 s.2).trans ?_)
    rw [hconst]
    have h5 : 0 ≤ S * (D' * D + M) * ((1 + |r|) / ρ * ‖f‖) := by positivity
    calc _ = S * (S * (D' * D' * D) + D' * M) * ((1 + |r|) / ρ * ‖f‖) := by ring
      _ ≤ _ := le_add_of_nonneg_left h5
      _ = _ := by ring

end SeibergWitten.VortexLine
