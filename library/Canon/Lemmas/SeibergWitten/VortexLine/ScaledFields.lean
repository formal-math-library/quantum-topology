/-
Families of fields near a line whose derivatives cost powers of a parameter.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator

/-!
# Fields in lengths `ρ⁻¹`

A function of `(t, ρ z)` with bounded derivatives has derivatives of the order `n` of size `ρ ^ n`.
So the vortex along a closed orbit with its corrections has derivatives of the order `n` of size
`ρ ^ (n + 1)` in a tube.

## Main definition

* `SeibergWitten.VortexLine.IsScaled`: families whose derivatives of the order `n` are of size
  `ρ ^ (d + n)`.

## Main result

* `SeibergWitten.VortexLine.IsFramed.exists_norm_iteratedFDeriv_le`: the vortex with corrections.
-/

open Complex Manifold SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {G G' G'' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup G''] [NormedSpace ℝ G''] {d d' : ℕ}
  {u v : ℝ → ℝ × ℂ → G} {w : ℝ → ℝ × ℂ → G'}

/-- The derivatives of the order `n` of the functions `u ρ` are of size `ρ ^ (d + n)`, for
`ρ ≥ 1`. -/
structure IsScaled (d : ℕ) (u : ℝ → ℝ × ℂ → G) : Prop where
  contDiff (ρ : ℝ) (hρ : 1 ≤ ρ) : ContDiff ℝ ∞ (u ρ)
  exists_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ p,
    ‖iteratedFDeriv ℝ n (u ρ) p‖ ≤ C * ρ ^ (d + n)

namespace IsScaled

/-- **The product rule.** -/
theorem bilin (B : G →L[ℝ] G' →L[ℝ] G'') (hu : IsScaled d u) (hw : IsScaled d' w) :
    IsScaled (d + d') fun ρ p => B (u ρ p) (w ρ p) := by
  refine ⟨fun ρ hρ => B.isBoundedBilinearMap.contDiff.comp ((hu.1 ρ hρ).prodMk (hw.1 ρ hρ)),
    fun n => ?_⟩
  choose C hC0 hC using hu.exists_le
  choose C' hC0' hC' using hw.exists_le
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * C' (n - i),
    mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC0 i)) (hC0' _)), fun ρ hρ p => ?_⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear (hu.1 ρ hρ) (hw.1 ρ hρ) p
    (n := n) (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg B)
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hC i ρ hρ p) (Nat.cast_nonneg _))
    (hC' (n - i) ρ hρ p) (norm_nonneg _) (by have := hC0 i; positivity)).trans_eq ?_
  have h : d + d' + n = (d + i) + (d' + (n - i)) := by
    have := Finset.mem_range_succ_iff.1 hi
    omega
  rw [h, pow_add ρ (d + i)]
  ring

/-- Linear maps. -/
theorem clm (L : G →L[ℝ] G') (h : IsScaled d u) : IsScaled d fun ρ p => L (u ρ p) := by
  refine ⟨fun ρ hρ => L.contDiff.comp (h.1 ρ hρ), fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := h.exists_le n
  refine ⟨‖L‖ * C, by positivity, fun ρ hρ p =>
    (L.norm_iteratedFDeriv_comp_left (h.1 ρ hρ).contDiffAt
      (n := n) (by exact_mod_cast le_top)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC ρ hρ p) (norm_nonneg L)

theorem add (hu : IsScaled d u) (hv : IsScaled d v) : IsScaled d fun ρ p => u ρ p + v ρ p := by
  refine ⟨fun ρ hρ => (hu.1 ρ hρ).add (hv.1 ρ hρ), fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := hu.exists_le n
  obtain ⟨C', h0', hC'⟩ := hv.exists_le n
  refine ⟨C + C', by positivity, fun ρ hρ p => ?_⟩
  have h : iteratedFDeriv ℝ n (fun p => u ρ p + v ρ p) p = _ := iteratedFDeriv_add_apply
    ((hu.1 ρ hρ).contDiffAt.of_le (by exact_mod_cast le_top))
    ((hv.1 ρ hρ).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC ρ hρ p) (hC' ρ hρ p))

theorem mono (h : IsScaled d u) (hd : d ≤ d') : IsScaled d' u :=
  ⟨h.1, fun n => (h.exists_le n).imp fun C hC => ⟨hC.1, fun ρ hρ p => (hC.2 ρ hρ p).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by omega)) hC.1)⟩⟩

theorem const_smul (c : ℝ) (h : IsScaled d u) : IsScaled d fun ρ p => c • u ρ p :=
  h.clm (c • .id ℝ G)

theorem fun_smul {a : ℝ → ℝ × ℂ → ℝ} (ha : IsScaled d a) (h : IsScaled d' u) :
    IsScaled (d + d') fun ρ p => a ρ p • u ρ p := ha.bilin (.lsmul ℝ ℝ) h

theorem mul {a b : ℝ → ℝ × ℂ → ℂ} (ha : IsScaled d a) (hb : IsScaled d' b) :
    IsScaled (d + d') fun ρ p => a ρ p * b ρ p := ha.bilin (.mul ℝ ℂ) hb

/-- Multiples which depend on the parameter. -/
theorem smul {c : ℝ → ℝ} (hc : ∀ ρ, 1 ≤ ρ → |c ρ| ≤ ρ ^ d') (h : IsScaled d u) :
    IsScaled (d' + d) fun ρ p => c ρ • u ρ p := by
  refine ⟨fun ρ hρ => (h.1 ρ hρ).const_smul _, fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := h.exists_le n
  refine ⟨C, h0, fun ρ hρ p => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun p => c ρ • u ρ p) p = _ := iteratedFDeriv_const_smul_apply
    ((h.1 ρ hρ).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h1, norm_smul, Real.norm_eq_abs, add_assoc, pow_add, mul_left_comm]
  exact mul_le_mul (hc ρ hρ) (hC ρ hρ p) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hρ) _)

/-- Functions with bounded derivatives at points which depend linearly on the parameter. -/
theorem comp {u : ℝ × ℂ → G} (h : HasExpBound 0 u) (L : ℝ → ℝ × ℂ →L[ℝ] ℝ × ℂ)
    (hL : ∀ ρ, 1 ≤ ρ → ‖L ρ‖ ≤ ρ) : IsScaled 0 fun ρ p => u (L ρ p) := by
  refine ⟨fun ρ _ => h.contDiff.comp (L ρ).contDiff, fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := h.exists_nonneg n
  refine ⟨C, h0, fun ρ hρ p => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun p => u (L ρ p)) p = _ := (L ρ).iteratedFDeriv_comp_right
    (n := n) (h.contDiff.of_le (by exact_mod_cast le_top)) p le_rfl
  rw [h1, zero_add]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h2 := hC (L ρ p)
  rw [zero_mul, Real.exp_zero, mul_one] at h2
  refine mul_le_mul h2 ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) h0
  rw [Finset.prod_const, Finset.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (hL ρ hρ) n

/-- Functions with bounded derivatives. -/
theorem const {u : ℝ × ℂ → G} (h : HasExpBound 0 u) : IsScaled 0 fun _ p => u p :=
  comp h (fun _ => .id ℝ _) fun _ hρ => ContinuousLinearMap.norm_id_le.trans hρ

/-- Functions with bounded derivatives in lengths `ρ⁻¹`. -/
theorem scaled {u : ℝ × ℂ → G} (h : HasExpBound 0 u) : IsScaled 0 fun ρ p => u (p.1, ρ * p.2) := by
  refine comp h (fun ρ => (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ρ • .snd ℝ ℝ ℂ)) fun ρ hρ => ?_
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  refine ContinuousLinearMap.opNorm_le_bound _ hρ0 fun p => max_le ?_ ?_
  · exact (norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg p) hρ)
  · refine (norm_smul_le ρ p.2).trans ?_
    rw [Real.norm_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left (norm_snd_le p) hρ0

protected theorem sum {u : ℕ → ℝ → ℝ × ℂ → G} (h : ∀ k, IsScaled d (u k)) (n : ℕ) :
    IsScaled d fun ρ p => ∑ k ∈ Finset.range (n + 1), u k ρ p := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n + 1)]
    exact ih.add (h _)

theorem pair {a b : ℝ → ℝ × ℂ → ℂ} (ha : IsScaled d a) (hb : IsScaled d b) :
    IsScaled d fun ρ p => (!₂[a ρ p, b ρ p] : EuclideanSpace ℂ (Fin 2)) := by
  have h (c d : ℂ) : !₂[c, d] = c • !₂[(1 : ℂ), 0] + d • !₂[(0 : ℂ), 1] := by
    ext i
    fin_cases i <;> simp
  rw [funext₂ fun ρ p => h (a ρ p) (b ρ p)]
  exact (ha.clm ((ContinuousLinearMap.toSpanSingleton ℂ _).restrictScalars ℝ)).add
    (hb.clm ((ContinuousLinearMap.toSpanSingleton ℂ _).restrictScalars ℝ))

end IsScaled

/-- Smooth functions which vanish for large `z` have bounded derivatives. -/
private theorem HasExpBound.of_eq_zero {f : ℂ → G} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (h : ∀ z, R ≤ ‖z‖ → f z = 0) : HasExpBound 0 fun p => f p.2 := by
  refine .of_bound hf fun n => ?_
  have h1 : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) R) fun z hz => by
      rw [mem_closedBall_zero_iff]
      exact (not_le.1 fun h2 => hz (h z h2)).le
  exact (hf.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).bounded_above_of_compact_support
    (h1.iteratedFDeriv n)

variable {κ : ℝ} {m : ℕ} {q α : ℂ → ℂ}

/-- **Derivatives of the vortex with corrections** in a tube. -/
theorem IsFramed.exists_norm_iteratedFDeriv_le (h : IsFramed κ m q α) {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)
    {x y : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ∀ n, IsDecaying (x n))
    (hy : ∀ n, IsDecaying (y n)) (n j : ℕ) : ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ∀ i ≤ j, ∀ p : ℝ × ℂ,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × ℂ => T.cutoff p.2 •
        (vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
          (ρ * √(2 * κ)) • pairValue (∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • x k p.1 (ρ * p.2))
            (∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • y k p.1 (ρ * p.2)))) p‖ ≤ C * ρ ^ (j + 1) := by
  suffices hF : IsScaled 1 fun ρ (p : ℝ × ℂ) => T.cutoff p.2 •
      (vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue (∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • x k p.1 (ρ * p.2))
          (∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • y k p.1 (ρ * p.2))) by
    choose C hC0 hC using hF.exists_le
    refine ⟨∑ i ∈ Finset.range (j + 1), C i, fun ρ hρ i hi p => (hC i ρ hρ p).trans ?_⟩
    refine mul_le_mul (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range_succ_iff.2 hi))
      (pow_le_pow_right₀ hρ (by omega)) (pow_nonneg (zero_le_one.trans hρ) _)
      (Finset.sum_nonneg fun i _ => hC0 i)
  have hχ := HasExpBound.of_eq_zero T.contDiff_cutoff fun z => T.cutoff_eq_zero
  have hχz := HasExpBound.of_eq_zero (f := fun z => T.cutoff z • z)
    (T.contDiff_cutoff.smul contDiff_id) fun z hz => by rw [T.cutoff_eq_zero hz, zero_smul]
  have hν := HasExpBound.of_periodic T.contDiff_rotation T.period_pos T.rotation_add
  have hμ := HasExpBound.of_periodic T.contDiff_shear T.period_pos T.shear_add
  obtain ⟨hq, hα⟩ := h.hasExpBound
  set σ := √(2 * κ)
  have hmul {a b : ℝ × ℂ → ℂ} (ha : HasExpBound 0 a) (hb : HasExpBound 0 b) :
      HasExpBound 0 fun p => a p * b p := by simpa using ha.bilin (.mul ℝ ℂ) hb
  have hflow : HasExpBound 0 fun p : ℝ × ℂ =>
      flow (T.rotation p.1) (T.shear p.1) (T.cutoff p.2 • p.2) :=
    (hmul (hmul (.const I) (hν.clm ofRealCLM)) hχz).add
      (hmul hμ (hχz.clm conjCLE.toContinuousLinearMap))
  have hbound {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsDecaying x) :
      IsScaled 0 fun ρ p => T.cutoff p.2 • σ • x p.1 (ρ * p.2) := by
    obtain ⟨c, hc, h⟩ := isDecaying_iff.1 hx
    have h1 := h.mono (c' := 0) (neg_nonpos.2 hc.le)
    exact (IsScaled.const hχ).fun_smul ((IsScaled.scaled h1).const_smul σ)
  have hc (k : ℕ) (ρ : ℝ) (hρ : 1 ≤ ρ) : |ρ * ρ⁻¹ ^ k| ≤ ρ ^ 1 := by
    have hρ0 : 0 < ρ := one_pos.trans_le hρ
    rw [abs_of_pos (by positivity), pow_one]
    exact mul_le_of_le_one_right hρ0.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hρ))
  have hsum {x : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ∀ n, IsDecaying (x n)) :
      IsScaled 1 fun ρ p => ∑ k ∈ Finset.range (n + 1), (ρ * ρ⁻¹ ^ k) •
        T.cutoff p.2 • σ • x k p.1 (ρ * p.2) :=
    .sum (fun k => (hbound (hx k)).smul (hc k)) n
  have h1 : IsScaled 1 fun ρ (p : ℝ × ℂ) => (ρ * ρ⁻¹ ^ 0) • T.cutoff p.2 •
      (!₂[q (ρ * p.2), σ * α (ρ * p.2)] : EuclideanSpace ℂ (Fin 2)) :=
    ((IsScaled.const hχ).fun_smul ((IsScaled.scaled hq).pair
      ((IsScaled.const (.const (σ : ℂ))).mul (IsScaled.scaled hα)))).smul (hc 0)
  have r1 : IsScaled 0 fun ρ (p : ℝ × ℂ) => conj (q (ρ * p.2)) *
      flow (T.rotation p.1) (T.shear p.1) (T.cutoff p.2 • p.2) :=
    ((IsScaled.scaled hq).clm conjCLE.toContinuousLinearMap).mul (.const hflow)
  have h2 := ((r1.clm ((ContinuousLinearMap.mul ℝ ℂ I).comp (ofRealCLM.comp reCLM))).pair
    (.const (.const 0))).smul (hc 0)
  have h3 := (((IsScaled.const hχ).fun_smul (.const hν)).clm ((ContinuousLinearMap.mul ℝ ℂ
    (I / 2)).comp ofRealCLM)).pair (.const (.const 0))
  have h4 := (((h1.add (hsum hx)).clm (.inl ℝ _ (EuclideanSpace ℂ (Fin 2)))).add
    (((h2.add (h3.mono zero_le_one)).add (hsum hy)).clm (.inr ℝ (EuclideanSpace ℂ (Fin 2)) _))).clm
      pairEquiv.toContinuousLinearMap
  refine (congrArg (IsScaled 1) (funext₂ fun ρ p => ?_)).mpr h4
  have h5 (x : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) :
      T.cutoff p.2 • (ρ * σ) • ∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • x k p.1 (ρ * p.2) =
        ∑ k ∈ Finset.range (n + 1), (ρ * ρ⁻¹ ^ k) • T.cutoff p.2 • σ • x k p.1 (ρ * p.2) := by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by ring_nf
  show T.cutoff p.2 • (pairEquiv (_, _) + (ρ * σ) • pairEquiv (_, _)) = pairEquiv _
  rw [← map_smul, ← map_add, ← map_smul]
  refine congrArg pairEquiv (Prod.ext ?_ ?_)
  · refine (smul_add _ _ _).trans (Eq.trans ?_ (add_zero _).symm)
    refine congrArg₂ (· + ·) ?_ (h5 x)
    ext i
    fin_cases i
    · simp
      ring
    · simp [σ]
      ring
  · refine (smul_add _ _ _).trans (Eq.trans ?_ (zero_add _).symm)
    refine congrArg₂ (· + ·) ?_ (h5 y)
    ext i
    fin_cases i
    · simp [flow]
      ring
    · simp

end SeibergWitten.VortexLine
