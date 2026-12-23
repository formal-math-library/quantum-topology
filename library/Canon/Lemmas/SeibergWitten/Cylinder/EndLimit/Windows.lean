/-
Convergence of the fields in the unitary gauge in windows at fixed depths of longer necks.
-/
import Canon.Lemmas.Analysis.BoxRellich
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.NeckDifference
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.PeriodBox
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.HalfInfinite

/-!
# Windows at fixed depths

Fields on longer and longer slabs which solve the equations near the constant solution in the
unitary gauge and have bounded energy there have one subsequence which, shifted so that a window
at a fixed depth stays in place, is Cauchy in square mean with its differential in every window:
the inclusion of the energy in square means is compact, and the square mean of a difference bounds
its energy further inside.

## Main results

* `SeibergWitten.Cylinder.exists_subseq_windows`: the subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- **The passage to any place**: energies of differences on a window at one height bound the
square means there and on the translates of the window. -/
private theorem squareMeanCauchy_translate (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hA : ∀ y (c : ℝ), A (y + Pi.single 2 c) = A y + Pi.single 2 c)
    {g : ℕ → (Fin 3 → ℝ) → C₇} (hg : ∀ n, ContDiff ℝ 2 (g n)) {c R p : ℝ}
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, neckEnergy A (g n - g k) (c - R) (c + R) ≤ ε) :
    SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
        (fun n y => g n (y + Pi.single 2 (c - p))) ∧
      SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
        fun n => fderiv ℝ fun y => g n (y + Pi.single 2 (c - p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sq_le_energyDensity
  have hc1 : ∀ n, Continuous (fderiv ℝ (g n)) := fun n =>
    (hg n).continuous_fderiv (by norm_num)
  have hint : ∀ (G : ℕ → ℕ → (Fin 3 → ℝ) → ℝ), (∀ n k, Continuous (G n k)) →
      (∀ n k y, G n k y ≤ C * energyDensity (g n - g k) y) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∫ z in neckBox (p - R) (p + R),
        G n k (A z + Pi.single 2 (c - p)) ≤ ε := fun G hG hGle ε hε => by
    obtain ⟨N, hN⟩ := h (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn k hk => ?_⟩
    simp only [← hA]
    rw [setIntegral_neckBox_comp_add (fun z => G n k (A z))]
    have hce : Continuous fun z => energyDensity (g n - g k) (A z) :=
      (continuous_energyDensity (((hg n).sub (hg k)).of_le (by norm_num))).comp A.continuous
    refine (setIntegral_mono_on (integrableOn_neckBox ((hG n k).comp A.continuous) _ _)
      ((integrableOn_neckBox hce _ _).const_mul C) measurableSet_Icc
      fun z _ => hGle n k _).trans ?_
    rw [integral_const_mul, show p - R + (c - p) = c - R by ring,
      show p + R + (c - p) = c + R by ring]
    refine (mul_le_mul_of_nonneg_left (hN n hn k hk) hC0).trans ?_
    rw [mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set q : Fin 3 → ℝ := Pi.single 2 (c - p) with hq
  have hsh : Continuous fun y : Fin 3 → ℝ => y + q := continuous_id.add continuous_const
  have h0 : ∀ n, ContinuousOn (fun y => g n (y + q)) (A '' neckBox (p - R) (p + R)) := fun n =>
    ((hg n).continuous.comp hsh).continuousOn
  have h1 : ∀ n, ContinuousOn (fun y => fderiv ℝ (g n) (y + q))
      (A '' neckBox (p - R) (p + R)) := fun n => ((hc1 n).comp hsh).continuousOn
  have hf : ∀ n, fderiv ℝ (fun y => g n (y + q)) = fun y => fderiv ℝ (g n) (y + q) := fun n =>
    funext fun y => fderiv_comp_add_right q
  simp only [hf]
  refine ⟨squareMeanCauchy_image A h0 ?_, squareMeanCauchy_image A h1 ?_⟩
  · exact hint (fun n k y => ‖g n y - g k y‖ ^ 2)
      (fun n k => ((hg n).continuous.sub (hg k).continuous).norm.pow 2) fun n k y =>
        (hC (g n - g k) y).1
  · exact hint (fun n k y => ‖fderiv ℝ (g n) y - fderiv ℝ (g k) y‖ ^ 2)
      (fun n k => ((hc1 n).sub (hc1 k)).norm.pow 2) fun n k y => by
        have h' := (hC (g n - g k) y).2
        rwa [fderiv_sub (((hg n).differentiable (by norm_num)) y)
          (((hg k).differentiable (by norm_num)) y)] at h'

/-- The bounds which compactness asks of a field, from a bound of its energy. -/
private theorem setIntegral_comp_le (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    {g : (Fin 3 → ℝ) → C₇} (hg : ContDiff ℝ 1 g) {a b B C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, ‖g y‖ ^ 2 ≤ C * energyDensity g y ∧ ‖fderiv ℝ g y‖ ^ 2 ≤ C * energyDensity g y)
    (hB : neckEnergy A g a b ≤ B) :
    ∫ z in neckBox a b, ‖g (A z)‖ ^ 2 ≤
        (1 + ‖(A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖ ^ 2) * (C * B) ∧
      ∫ z in neckBox a b, ‖fderiv ℝ (fun z => g (A z)) z‖ ^ 2 ≤
        (1 + ‖(A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖ ^ 2) * (C * B) := by
  set N := ‖(A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖
  have hce : Continuous fun z => energyDensity g (A z) :=
    (continuous_energyDensity hg).comp A.continuous
  have hCB : 0 ≤ C * B := mul_nonneg hC0
    ((integral_nonneg fun z => energyDensity_nonneg _ _).trans hB)
  have hm : ∀ (G : (Fin 3 → ℝ) → ℝ) (c : ℝ), Continuous G → 0 ≤ c → c ≤ 1 + N ^ 2 →
      (∀ z, G z ≤ c * (C * energyDensity g (A z))) →
      ∫ z in neckBox a b, G z ≤ (1 + N ^ 2) * (C * B) := fun G c hG hc hcN hGc => by
    refine (setIntegral_mono_on (integrableOn_neckBox hG _ _)
      (((integrableOn_neckBox hce _ _).const_mul C).const_mul c) measurableSet_Icc
      fun z _ => hGc z).trans ?_
    rw [integral_const_mul, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hC0) hc).trans
      (mul_le_mul_of_nonneg_right hcN hCB)
  have hcd : ContDiff ℝ 1 fun z => g (A z) := hg.comp A.contDiff
  refine ⟨hm _ 1 (hcd.continuous.norm.pow 2) zero_le_one (by linarith [sq_nonneg N]) fun z => by
      rw [one_mul]; exact (hC _).1,
    hm (fun z => ‖fderiv ℝ (fun z => g (A z)) z‖ ^ 2) (N ^ 2)
      ((hcd.continuous_fderiv one_ne_zero).norm.pow 2) (sq_nonneg N) (by linarith) fun z => ?_⟩
  rw [show fderiv ℝ (fun z => g (A z)) z = (fderiv ℝ g (A z)).comp
    (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) from
      (((hg.differentiable one_ne_zero) (A z)).hasFDerivAt.comp z A.hasFDerivAt).fderiv]
  have hn : 0 ≤ ‖(fderiv ℝ g (A z)).comp (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖ :=
    norm_nonneg ((fderiv ℝ g (A z)).comp (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ))
  refine (pow_le_pow_left₀ hn (ContinuousLinearMap.opNorm_comp_le _ _) 2).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (hC _).2 (sq_nonneg N)

/-- **Convergence in windows.** -/
theorem exists_subseq_windows {ι : Type*} [Finite ι] (A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hA2 : ∀ a y, A a y 2 = y 2)
    (hA : ∀ a y (c : ℝ), A a (y + Pi.single 2 c) = A a y + Pi.single 2 c)
    {r : ℝ} (hr : 0 < r)
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : ∀ x k, η₀ x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B D : ℝ) (ℓ : ℕ → ℝ), Tendsto ℓ atTop atTop →
      ∀ W : ι → ℕ → (Fin 3 → ℝ) → C₇, (∀ a k, ContDiff ℝ 2 (W a k)) →
      (∀ a k (i : Fin 3), i ≠ 2 → ∀ y, W a k (y + A a (Pi.single i 1)) = W a k y) →
      (∀ a k (y : Fin 3 → ℝ), |y 2| < ℓ k - D → (W a k y).1.imI = 0 ∧
        pairing (W a k y) (W a k y) ≤ δ ∧
        (∑ j, (fderiv ℝ (W a k) y (Pi.single j 1)).1.re ^ 2) ≤ δ ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (W a k y).1, (W a k y).2),
            fun i => ((fderiv ℝ (W a k) y (Pi.single i 1)).1,
              (fderiv ℝ (W a k) y (Pi.single i 1)).2)) = 0) →
      (∀ a, ∀ᶠ k in atTop,
        neckEnergy (A a) (W a k) (-(ℓ k - D - 2)) (ℓ k - D - 2) ≤ B) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ a (s : ℝ), s = 1 ∨ s = -1 → ∀ p d R : ℝ, 0 ≤ R →
        D + 4 ≤ d - R →
        SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
            (fun k y => W a (ψ k) (y + Pi.single 2 (s * (ℓ (ψ k) - d) - p))) ∧
          SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
            fun k => fderiv ℝ fun y => W a (ψ k) (y + Pi.single 2 (s * (ℓ (ψ k) - d) - p)) := by
  classical
  choose δ₀ K hδ₀ hK hdiff using fun a => exists_neckEnergy_sub_le_of_unitary (A := A a) (hA2 a) hr
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a, δ ≤ δ₀ a := by
    have := Fintype.ofFinite ι
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ₀,
        (Finset.lt_inf'_iff _).2 fun a _ => hδ₀ a, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_sq_le_energyDensity
  refine ⟨δ, hδ, fun B D ℓ hℓ W hW hper hpt hen => ?_⟩
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  -- the fields with the origin at the end
  set w : ι → ℝ → ℕ → (Fin 3 → ℝ) → C₇ := fun a s k y => W a k (y + Pi.single 2 (s * ℓ k))
  have hw : ∀ a s k, ContDiff ℝ 2 (w a s k) := fun a s k =>
    (hW a k).comp (contDiff_id.add contDiff_const)
  have hdw : ∀ a s k y, fderiv ℝ (w a s k) y = fderiv ℝ (W a k) (y + Pi.single 2 (s * ℓ k)) :=
    fun a s k y => fderiv_comp_add_right _
  -- countably many boxes
  set lo : ι × ℕ × Bool → ℝ := fun q =>
    -(sgn q.2.2 * (D + 2 + (1 + (q.2.1 : ℝ)) / 2)) - (1 + (q.2.1 : ℝ)) / 2
  set hi : ι × ℕ × Bool → ℝ := fun q =>
    -(sgn q.2.2 * (D + 2 + (1 + (q.2.1 : ℝ)) / 2)) + (1 + (q.2.1 : ℝ)) / 2
  have hin : ∀ (q : ι × ℕ × Bool) (t : ℝ), t ∈ Icc (lo q) (hi q) →
      ∀ᶠ k in atTop, |t + sgn q.2.2 * ℓ k| ≤ ℓ k - D - 2 := fun q t ht => by
    filter_upwards [hℓ.eventually_ge_atTop (|D| + 3 + (q.2.1 : ℝ))] with k hk
    obtain ⟨a, j, b⟩ := q
    cases b <;> simp only [lo, hi, sgn, mem_Icc, if_true, if_false, Bool.false_eq_true] at ht hk ⊢
      <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2, le_abs_self D]
  have hbound : ∀ q : ι × ℕ × Bool, ∀ᶠ k in atTop,
      ∫ z in neckBox (lo q) (hi q), energyDensity (w q.1 (sgn q.2.2) k) (A q.1 z) ≤ B := by
    intro q
    have hlh : lo q ≤ hi q := by
      simp only [lo, hi]
      linarith [(Nat.cast_nonneg q.2.1 : (0 : ℝ) ≤ q.2.1)]
    filter_upwards [hen q.1, hin q (lo q) ⟨le_rfl, hlh⟩, hin q (hi q) ⟨hlh, le_rfl⟩]
      with k hk h1 h2
    refine le_trans ?_ hk
    have he : ∀ z, energyDensity (w q.1 (sgn q.2.2) k) (A q.1 z) =
        energyDensity (W q.1 k) (A q.1 (z + Pi.single 2 (sgn q.2.2 * ℓ k))) := fun z => by
      simp only [energyDensity, hdw, hA]
      rfl
    simp only [he, neckEnergy]
    rw [setIntegral_neckBox_comp_add (fun z => energyDensity (W q.1 k) (A q.1 z))]
    exact setIntegral_neckBox_mono ((continuous_energyDensity ((hW q.1 k).of_le
      (by norm_num))).comp (A q.1).continuous) (fun y => energyDensity_nonneg _ _)
      (abs_le.1 h1).1 (abs_le.1 h2).2
  obtain ⟨ψ, hψ, hcauchy⟩ := BoxRellich.exists_subseq_l2_cauchy (d := 3) (F := C₇)
    (a := fun q : ι × ℕ × Bool => ![0, 0, lo q]) (b := fun q => ![1, 1, hi q])
    (fun q i => by
      fin_cases i <;> simp [lo, hi]
      linarith [(Nat.cast_nonneg q.2.1 : (0 : ℝ) ≤ q.2.1)])
    (f := fun q k z => w q.1 (sgn q.2.2) k (A q.1 z))
    (C := fun q => (1 + ‖(A q.1 : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖ ^ 2) * (C * B))
    (fun q => Eventually.of_forall fun k => ⟨univ, isOpen_univ, subset_univ _,
      (((hw q.1 _ k).of_le (by norm_num)).comp (A q.1).contDiff).contDiffOn⟩)
    (fun q => by
      filter_upwards [hbound q] with k hk
      exact setIntegral_comp_le (A q.1) ((hw q.1 (sgn q.2.2) k).of_le (by norm_num)) hC0
        (hC _) hk)
  refine ⟨ψ, hψ, fun a s hs p d R hR hd => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, sgn b = s := by
    rcases hs with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (d + R - D)
  -- the energy of a difference in the window
  have hval : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N,
      neckEnergy (A a) (w a (sgn b) (ψ n) - w a (sgn b) (ψ k)) (-(sgn b * d) - R)
        (-(sgn b * d) + R) ≤ ε := fun ε hε => by
    obtain ⟨N₁, hN₁⟩ := hcauchy (a, j, b) (ε / (7 * K a + 1))
      (div_pos hε (by linarith [hK a]))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hℓ.eventually_ge_atTop (|D| + |d| + R + 4))
    refine ⟨max N₁ N₂, fun n hn k hk => ?_⟩
    have hn1 := (le_max_left _ _).trans hn
    have hk1 := (le_max_left _ _).trans hk
    have hln := hN₂ _ (((le_max_right _ _).trans hn).trans (hψ.id_le n))
    have hlk := hN₂ _ (((le_max_right _ _).trans hk).trans (hψ.id_le k))
    refine (hdiff a η₀ hη₀ _ _ (hw a (sgn b) (ψ n)) (hw a (sgn b) (ψ k))
      (fun i hi y => ?_) (fun i hi y => ?_) (-(sgn b * d)) (R + 3) ?_ R hR (by linarith)).trans ?_
    · simp only [w, add_right_comm y, hper a (ψ n) i hi]
    · simp only [w, add_right_comm y, hper a (ψ k) i hi]
    · intro v hv y hy
      have hmain : ∀ m : ℕ, |D| + |d| + R + 4 ≤ ℓ m →
          |(A a y + Pi.single 2 (sgn b * ℓ m) : Fin 3 → ℝ) 2| < ℓ m - D := fun m hm => by
        simp only [Pi.add_apply, Pi.single_eq_same, hA2]
        obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
        cases b <;> simp only [sgn, if_true, if_false, Bool.false_eq_true] at hy1 hy2 ⊢ <;>
          rw [abs_lt] <;> constructor <;>
            linarith [le_abs_self D, le_abs_self d, abs_nonneg d, abs_nonneg D]
      have key : ∀ m : ℕ, |D| + |d| + R + 4 ≤ ℓ m →
          (w a (sgn b) m (A a y)).1.imI = 0 ∧
          pairing (w a (sgn b) m (A a y)) (w a (sgn b) m (A a y)) ≤ δ₀ a ∧
          (∑ l, (fderiv ℝ (w a (sgn b) m) (A a y) (Pi.single l 1)).1.re ^ 2) ≤ δ₀ a ∧
          seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ (A a y)
            ((((2 * √r : ℝ) : ℍ[ℝ]) + (w a (sgn b) m (A a y)).1, (w a (sgn b) m (A a y)).2),
              fun i => ((fderiv ℝ (w a (sgn b) m) (A a y) (Pi.single i 1)).1,
                (fderiv ℝ (w a (sgn b) m) (A a y) (Pi.single i 1)).2)) = 0 := fun m hm => by
        obtain ⟨h1, h2, h3, h4⟩ := hpt a m _ (hmain m hm)
        simp only [hdw, w]
        refine ⟨h1, h2.trans (hδle a), h3.trans (hδle a), ?_⟩
        exact (seibergWittenAt_flat_eq_zero_iff _ (hη₀ _) _ _ _ _).2
          ((seibergWittenAt_flat_eq_zero_iff _ (hη₀ _) _ _ _ _).1 h4)
      rcases hv with rfl | rfl
      exacts [key _ hln, key _ hlk]
    · set u := w a (sgn b) (ψ n) - w a (sgn b) (ψ k)
      have hu : Continuous fun z => u (A a z) :=
        ((hw a (sgn b) (ψ n)).continuous.sub (hw a (sgn b) (ψ k)).continuous).comp
          (A a).continuous
      have hi7 : ∫ y in neckBox (-(sgn b * d) - (R + 2)) (-(sgn b * d) + (R + 2)),
          pairing (u (A a y)) (u (A a y)) ≤
          7 * ∫ y in neckBox (lo (a, j, b)) (hi (a, j, b)), ‖u (A a y)‖ ^ 2 := by
        refine (setIntegral_mono_on (integrableOn_neckBox (show Continuous fun y =>
            pairing (u (A a y)) (u (A a y)) by
              simp only [pairing]
              have hI := Quaternion.continuous_imI.comp hu.fst
              have hJ := Quaternion.continuous_imJ.comp hu.fst
              have hK := Quaternion.continuous_imK.comp hu.fst
              have hre := Quaternion.continuous_re.comp hu.fst
              fun_prop) _ _) (integrableOn_neckBox ((hu.norm.pow 2).const_mul 7) _ _)
          measurableSet_Icc fun y _ => pairing_self_le _).trans ?_
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (setIntegral_neckBox_mono (hu.norm.pow 2)
          (fun y => sq_nonneg _) ?_ ?_) (by norm_num)
        all_goals
          cases b <;> simp only [lo, hi, sgn, if_true, if_false, Bool.false_eq_true] <;>
            linarith
      have h7 := hN₁ n hn1 k hk1
      refine (mul_le_mul_of_nonneg_left (hi7.trans (mul_le_mul_of_nonneg_left h7 (by norm_num)))
        (hK a)).trans ?_
      rw [show K a * (7 * (ε / (7 * K a + 1))) = 7 * K a * ε / (7 * K a + 1) by ring,
        div_le_iff₀ (by linarith [hK a])]
      nlinarith
  -- translated to the place of the window
  have hsame : ∀ (n : ℕ) (y : Fin 3 → ℝ), W a n (y + Pi.single 2 (sgn b * (ℓ n - d) - p)) =
      w a (sgn b) n (y + (Pi.single 2 (-(sgn b * d) - p) : Fin 3 → ℝ)) := fun n y => by
    simp only [w, add_assoc, ← Pi.single_add]
    congr 3
    ring
  simp only [hsame]
  exact squareMeanCauchy_translate (A a) (hA a) (fun n => hw a (sgn b) (ψ n)) hval

end SeibergWitten.Cylinder

end
