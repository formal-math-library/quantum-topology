/-
The weighted entropy bound through the horns at a time of surgery.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Property
import Canon.Lemmas.Riemannian.Surgery.Entropy.Horn

/-!
# A weighted bound at a time of surgery

The bound `μ` of the manifold before the surgery holds for the functions supported where the two
weights agree under the isometry. Deep in the horns the gain of the entropy from the curvature,
together with the bound `-μ`, outweighs the error of the weight, which is at most `Q h + Q'`. So
the layers of the horns carry the bound over at the cost `(τ R₀ + 2) / ρ^(2N)`.

* `Riemannian.Surgery.le_entropySq_of_weight_localIsometry`: the outer part.
* `Riemannian.Surgery.weightedEntropyGe_of_horn`: the bound after the surgery.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter

namespace Riemannian.Surgery

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
  [IsManifold (𝓡 n) ∞ N'] [CompactSpace N'] [T2Space N'] [MeasurableSpace N'] [BorelSpace N']
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N' => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph M N'} {h : M → ℝ} {k : N' → ℝ} {τ μ : ℝ}

/-- The product of ratios at most `1 / 3`, the last height at most `(x + 2) ρ^N`. -/
theorem mul_prod_le_of_two_mul_le {A B : ℕ → ℝ} {x ρ : ℝ} {N : ℕ} (hρ : 1 ≤ ρ) (hρ3 : ρ ^ 3 ≤ 2)
    (hx : 0 ≤ x) (hA0 : ∀ j ≤ N, 0 < A j) (hAN : A N ≤ (x + 2) * ρ ^ N)
    (hB : ∀ j < N, 2 * A j ≤ B j) :
    A N * ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ (x + 2) / ρ ^ (2 * N) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hpos : ∀ j ∈ Finset.range N, 0 ≤ A j / (A j + B j) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    exact div_nonneg (hA0 j hj'.le).le (by linarith [hA0 j hj'.le, hB j hj'])
  have hP : ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ (1 / 3) ^ N := by
    refine (Finset.prod_le_prod (g := fun _ => (1 / 3 : ℝ)) hpos fun j hj => ?_).trans (by simp)
    have hj' := Finset.mem_range.1 hj
    rw [div_le_div_iff₀ (by linarith [hA0 j hj'.le, hB j hj']) (by norm_num)]
    linarith [hB j hj']
  refine (mul_le_mul hAN hP (Finset.prod_nonneg hpos) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity), one_div_pow]
  have h3 : ρ ^ N * ρ ^ (2 * N) ≤ 3 ^ N := by
    rw [← pow_add, show N + 2 * N = 3 * N by omega, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hρ3.trans (by norm_num)) N
  calc (x + 2) * ρ ^ N * (1 / 3 ^ N) * ρ ^ (2 * N)
      = (x + 2) * (ρ ^ N * ρ ^ (2 * N) / 3 ^ N) := by ring
    _ ≤ (x + 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h3) (by linarith)
    _ = x + 2 := mul_one _

omit [T2Space M] in
/-- **The outer part.** A weighted bound holds for the functions supported where an isometry
identifies the weights. -/
theorem le_entropySq_of_weight_localIsometry (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, g'.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    (hτ : 0 ≤ τ) (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hh0 : ∀ x, 0 < h x)
    (hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) (hk0 : ∀ y, 0 < k y)
    (hP : Global.WeightedEntropyGe g' τ k μ) {a : M → ℝ} (ha : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a)
    (hsupp : tsupport a ⊆ Φ.source) (hagree : ∀ x ∈ tsupport a, h =ᶠ[𝓝 x] k ∘ Φ) :
    μ * (∫ x, a x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, h x * a x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        ∫ x, Global.weightError g τ h x * a x ^ 2 ∂(Riemannian.volumeMeasure g) ≤
      Global.entropySq g τ (fun x => √(h x) * a x) := by
  set v : M → ℝ := fun x => √(h x) * a x
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v := (Global.contMDiff_sqrt hh hh0).mul ha
  have hvsupp : tsupport v ⊆ Φ.source := tsupport_mul_subset_right.trans hsupp
  obtain ⟨v', hv', hev, hev0⟩ := exists_pushforward hΦ' hv hvsupp
  set a' : N' → ℝ := fun y => v' y / √(k y) with ha'def
  have ha' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a' :=
    hv'.div₀ (Global.contMDiff_sqrt hk hk0) fun y => (Real.sqrt_pos.2 (hk0 y)).ne'
  have hzero : ∀ x ∉ Φ.source, a x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  have h0' : ∀ y ∉ Φ.target, a' y = 0 := fun y hy => by simp [ha'def, (hev0 y hy).self_of_nhds]
  have hval : ∀ y ∈ Φ.target, a' y = a (Φ.symm y) := fun y hy => by
    simp only [ha'def, (hev y hy).self_of_nhds, Function.comp_apply, v]
    by_cases hx : Φ.symm y ∈ tsupport a
    · rw [(hagree _ hx).self_of_nhds, Function.comp_apply, Φ.right_inv hy,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (hk0 y)).ne']
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hkh : ∀ y ∈ Φ.target, k y * a' y ^ 2 = h (Φ.symm y) * a (Φ.symm y) ^ 2 := fun y hy => by
    rw [hval y hy]
    by_cases hx : Φ.symm y ∈ tsupport a
    · rw [(hagree _ hx).self_of_nhds, Function.comp_apply, Φ.right_inv hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hq : ∀ y ∈ Φ.target, Global.weightError g' τ k y * a' y ^ 2 =
      Global.weightError g τ h (Φ.symm y) * a (Φ.symm y) ^ 2 := fun y hy => by
    rw [hval y hy]
    by_cases hx : Φ.symm y ∈ tsupport a
    · have he := hagree _ hx
      have hroot : (fun z => √(h z)) =ᶠ[𝓝 (Φ.symm y)] (fun z => √(k z)) ∘ Φ :=
        he.mono fun z hz => by simp only [Function.comp_apply] at hz ⊢; rw [hz]
      have hg := Global.gradInner_comp_eq hΦ hiso (Φ.map_target hy)
        (((Global.contMDiff_sqrt hk hk0) _).of_le (WithTop.coe_le_coe.2 le_top)) hroot
      rw [Φ.right_inv hy] at hg
      simp only [Global.weightError, hg, he.self_of_nhds, Function.comp_apply, Φ.right_inv hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hqc : Continuous fun x => Global.weightError g τ h x * a x ^ 2 :=
    (Global.continuous_weightError hh hh0).mul (ha.continuous.pow 2)
  have key := hP.le_entropySq hτ hk hk0 ha'
  rw [show (fun y => √(k y) * a' y) = v' from funext fun y =>
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (hk0 y)).ne',
    entropySq_pushforward_eq hΦ hiso hv hvsupp hv' hev hev0 τ,
    integral_pushforward_eq hΦ hiso (F := fun x => a x ^ 2) (ha.continuous.pow 2)
      (fun x hx => by simp [hzero x hx]) (fun y hy => by rw [hval y hy])
      (fun y hy => by simp [h0' y hy]),
    integral_pushforward_eq hΦ hiso (F := fun x => h x * a x ^ 2)
      (hh.continuous.mul (ha.continuous.pow 2))
      (fun x hx => by simp [hzero x hx]) hkh (fun y hy => by simp [h0' y hy]),
    integral_pushforward_eq hΦ hiso (F := fun x => Global.weightError g τ h x * a x ^ 2) hqc
      (fun x hx => by simp [hzero x hx]) hq (fun y hy => by simp [h0' y hy])] at key
  exact key

/-- **A weighted bound after a surgery.** The coordinate `s` is at most `2N + 1` only on the
shared part, where the weights agree; beyond the level `2j` the entropy gains half of
`τ R₀ ρ^j` less `C`, and the error of the new weight is at most `Q h + Q'`. Either a low bound
`μ` or a large `τ R₀` pays for the constants. -/
theorem weightedEntropyGe_of_horn {C Q Q' R₀ ρ : ℝ} {N : ℕ} {s : M → ℝ} (hτ : 0 ≤ τ)
    (hμ : μ + Q' ≤ 0) (hρ : 1 ≤ ρ) (hρ3 : ρ ^ 3 ≤ 2) (hR₀ : 0 ≤ R₀)
    (hgain : C + Q + Q' + 4 ≤ τ * R₀ / 4 - μ) (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, g'.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    (hU : {x | s x ≤ 2 * N + 1} ⊆ Φ.source)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hh0 : ∀ x, 0 < h x) (hh1 : ∀ x, h x ≤ 1)
    (hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) (hk0 : ∀ y, 0 < k y)
    (hagree : ∀ x, s x ≤ 2 * N + 1 → h =ᶠ[𝓝 x] k ∘ Φ)
    (hQh : ∀ x, Global.weightError g τ h x ≤ Q * h x + Q')
    (hP : Global.WeightedEntropyGe g' τ k μ)
    (hgrad : ∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
      32 * angleSpeed * Global.gradInner g s s x ≤ R₀ * ρ ^ j)
    (hin : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
      (τ * R₀ * ρ ^ j / 2 - C) * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v) :
    Global.WeightedEntropyGe g τ h (μ - (τ * R₀ + 2) / ρ ^ (2 * N)) := by
  refine Global.weightedEntropyGe_of_le_entropySq hh hh0 fun a ha hone => ?_
  set m := Riemannian.volumeMeasure g
  have hfin : IsFiniteMeasure m := isFiniteMeasure_volumeMeasure g
  have hint : ∀ {F : M → ℝ}, Continuous F → Integrable F m := fun hF =>
    Global.integrable_of_continuous g hF
  set w : M → ℝ := fun x => √(h x) * a x with hwdef
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := (Global.contMDiff_sqrt hh hh0).mul ha
  have hw2 : ∀ x, w x ^ 2 = h x * a x ^ 2 := fun x => by
    simp only [hwdef, mul_pow, Real.sq_sqrt (hh0 x).le]
  set q := Global.weightError g τ h
  have hqc : Continuous q := Global.continuous_weightError hh hh0
  set G : ℕ → ℝ := fun j => R₀ * ρ ^ j / (32 * angleSpeed)
  set A : ℕ → ℝ := fun j => 4 * τ * angleSpeed * G j + 2
  set B : ℕ → ℝ := fun j => τ * R₀ * ρ ^ j / 2 - (C + Q + Q' + μ)
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hK := angleSpeed_pos
  have hxj : ∀ j, τ * R₀ ≤ τ * R₀ * ρ ^ j := fun j =>
    le_mul_of_one_le_right (mul_nonneg hτ hR₀) (one_le_pow₀ hρ)
  have hA0 : ∀ j ≤ N, 0 < A j := fun j _ => add_pos_of_nonneg_of_pos (mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_four hτ) hK.le)
    (div_nonneg (mul_nonneg hR₀ (pow_nonneg hρ0.le j)) (by positivity))) two_pos
  obtain ⟨φ, ψ, hφs, hψs, h1, hφ0, hψ0, hnest, hcos, hsin, hA⟩ :=
    exists_cutoffs_of_neckCoordinate g hτ (N := N) (G := G) hs fun j hj x h1 h2 => by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hgrad j hj x h1 h2
  set X := ∫ x, a x ^ 2 ∂m
  have hX : 1 ≤ X := by
    rw [← hone]
    exact integral_mono (hint (hh.continuous.mul (ha.continuous.pow 2)))
      (hint (ha.continuous.pow 2))
      fun x => mul_le_of_le_one_left (sq_nonneg _) (hh1 x)
  have hwone : ∫ x, w x ^ 2 ∂m = 1 := by simp only [hw2]; exact hone
  have key := le_of_localisations g (F := Global.entropySq g τ w - ∫ x, q x * a x ^ 2 ∂m)
    (μ := μ * X) (N := N) (φ := φ) (ψ := ψ) (A := A) (B := B)
    (fun j _ => (hψs j).continuous) (fun j _ => h1 j) (fun j _ => hnest j) hA0
    (fun j _ => by simp only [B]; linarith [hxj j, mul_nonneg hτ hR₀]) hw.continuous hwone
    fun j hj => by
    have hloc := Global.entropySq_mul_add_entropySq_mul_le g τ (hφs j) (hψs j) hw (h1 j) (hφ0 j)
      (hψ0 j) (hA j hj)
    have hφa : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => φ j x * a x := (hφs j).mul ha
    have hψa : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ j x * a x := (hψs j).mul ha
    have hsub : tsupport (fun x => φ j x * a x) ⊆ {x | s x ≤ 2 * N + 1} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_le hs.continuous continuous_const)
      show s x ≤ 2 * (N : ℝ) + 1
      refine le_of_not_gt fun h' => hx ?_
      have : (j : ℝ) ≤ N := by exact_mod_cast hj
      simp [hcos j x (by linarith)]
    have hout := le_entropySq_of_weight_localIsometry hΦ hΦ' hiso hτ hh hh0 hk hk0 hP hφa
      (hsub.trans hU) fun x hx => hagree x (hsub hx)
    simp only [← mul_assoc, fun x => mul_comm (√(h x)) (φ j x)] at hout
    simp only [mul_assoc] at hout
    have hinv := hin j hj (fun x => ψ j x * w x) ((hψs j).mul hw) fun x hx => by
      simp [hsin j x hx]
    have hYsum : (∫ x, (φ j x * w x) ^ 2 ∂m) + ∫ x, (ψ j x * w x) ^ 2 ∂m = 1 := by
      rw [← integral_add (hint (F := fun x => (φ j x * w x) ^ 2)
        (((hφs j).mul hw).continuous.pow 2)) (hint (F := fun x => (ψ j x * w x) ^ 2)
        (((hψs j).mul hw).continuous.pow 2)), ← hwone]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        linear_combination w x ^ 2 * h1 j x)
    have hXsum : X = (∫ x, (φ j x * a x) ^ 2 ∂m) + ∫ x, (ψ j x * a x) ^ 2 ∂m := by
      rw [← integral_add (hint (F := fun x => (φ j x * a x) ^ 2) (hφa.continuous.pow 2))
        (hint (F := fun x => (ψ j x * a x) ^ 2) (hψa.continuous.pow 2))]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        linear_combination -(a x ^ 2) * h1 j x)
    have hqsum : ∫ x, q x * a x ^ 2 ∂m =
        (∫ x, q x * (φ j x * a x) ^ 2 ∂m) + ∫ x, q x * (ψ j x * a x) ^ 2 ∂m := by
      rw [← integral_add (hint (F := fun x => q x * (φ j x * a x) ^ 2)
        (hqc.mul (hφa.continuous.pow 2))) (hint (F := fun x => q x * (ψ j x * a x) ^ 2)
        (hqc.mul (hψa.continuous.pow 2)))]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        linear_combination -(q x * a x ^ 2) * h1 j x)
    have hYφ : ∫ x, h x * (φ j x * a x) ^ 2 ∂m = ∫ x, (φ j x * w x) ^ 2 ∂m :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_pow, hw2]; ring)
    have hψw2 := ((hψs j).mul hw).continuous.pow 2
    have hψa2 := hψa.continuous.pow 2
    have hQψ : ∫ x, q x * (ψ j x * a x) ^ 2 ∂m ≤
        Q * (∫ x, (ψ j x * w x) ^ 2 ∂m) + Q' * ∫ x, (ψ j x * a x) ^ 2 ∂m := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (hint (F := fun x => Q * (ψ j x * w x) ^ 2) (continuous_const.mul hψw2))
        (hint (F := fun x => Q' * (ψ j x * a x) ^ 2) (continuous_const.mul hψa2))]
      refine integral_mono (hint (hqc.mul hψa2))
        (hint ((continuous_const.mul hψw2).add (continuous_const.mul hψa2))) fun x => ?_
      have := mul_le_mul_of_nonneg_right (hQh x) (sq_nonneg (ψ j x * a x))
      simp only [mul_pow, hw2] at this ⊢
      linarith
    have hYX : ∫ x, (ψ j x * w x) ^ 2 ∂m ≤ ∫ x, (ψ j x * a x) ^ 2 ∂m :=
      integral_mono (hint hψw2) (hint hψa2) fun x => by
        simp only [mul_pow, hw2]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hh1 x)) (sq_nonneg _)
    rw [hYφ] at hout
    have hYφ0 : 0 ≤ ∫ x, (φ j x * w x) ^ 2 ∂m := integral_nonneg fun x => sq_nonneg _
    have hYψ0 : 0 ≤ ∫ x, (ψ j x * w x) ^ 2 ∂m := integral_nonneg fun x => sq_nonneg _
    have hn1 := Real.negMulLog_nonneg hYφ0 (by linarith)
    have hn2 := Real.negMulLog_nonneg hYψ0 (by linarith)
    have hXψ := mul_le_mul_of_nonpos_left hYX hμ
    have hXm : μ * X = μ * (∫ x, (φ j x * a x) ^ 2 ∂m) + μ * ∫ x, (ψ j x * a x) ^ 2 ∂m := by
      rw [hXsum, mul_add]
    simp only [B]
    linarith
  have hAj : ∀ j, A j = τ * R₀ * ρ ^ j / 8 + 2 := fun j => by simp only [A, G]; field_simp; ring
  have hloss : A N * ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ (τ * R₀ + 2) / ρ ^ (2 * N) := by
    refine mul_prod_le_of_two_mul_le hρ hρ3 (mul_nonneg hτ hR₀) hA0 ?_ fun j _ => ?_
    · rw [hAj]
      linarith [mul_nonneg (mul_nonneg hτ hR₀) (pow_nonneg hρ0.le N), one_le_pow₀ hρ (n := N)]
    · rw [hAj]
      simp only [B]
      linarith [hxj j]
  have hL : (τ * R₀ + 2) / ρ ^ (2 * N) ≤ (τ * R₀ + 2) / ρ ^ (2 * N) * X :=
    le_mul_of_one_le_right (div_nonneg (by linarith [mul_nonneg hτ hR₀]) (pow_nonneg hρ0.le _)) hX
  rw [sub_mul]
  linarith

end Riemannian.Surgery
