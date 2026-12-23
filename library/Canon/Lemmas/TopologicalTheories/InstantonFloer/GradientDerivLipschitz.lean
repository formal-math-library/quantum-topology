/-
The derivative of the gradient depends Lipschitz continuously on the connection.
-/
import Canon.Lemmas.InstantonFloer.Closed.HessianSpectrum
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Dependence of the derivative of the gradient on the connection

Three Taylor expansions at `A` and `A + a` make the derivative of the gradient at `A + a` less
that at `A` bilinear up to the square of the common supremum, so by scaling it is bounded by the
product of the suprema.  Being symmetric, it is then bounded in square mean by the test of Schur.

## Main results

* `FarTopology.InstantonClosed.exists_norm_gradientDeriv_sub_le`: the bound in the supremum.
* `FarTopology.InstantonClosed.exists_sqMean_le_of_symmetric`: the test of Schur for forms.
* `FarTopology.InstantonClosed.exists_sqMean_gradientDeriv_sub_le`: the bound in square mean.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- **The derivative of the gradient is Lipschitz in the connection**, for the supremum. -/
theorem exists_norm_gradientDeriv_sub_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A a b (R S : ℝ), IsConnection A → IsConnection a → IsConnection b → 0 < R →
      0 < S → (∀ j x, ‖a j x‖ ≤ R) → (∀ j x, ‖b j x‖ ≤ S) → ∀ j x,
        ‖P.gradientDeriv π (A + a) b j x - P.gradientDeriv π A b j x‖ ≤
          K * P.norm π * R * S := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_taylor_le P
  refine ⟨6 * K, by positivity, fun π A a b R S hA ha hb hR hS haR hbS j x => ?_⟩
  set c := R / S with hc
  have hc0 : 0 < c := div_pos hR hS
  set b' : Form M := c • b
  have hb' : IsConnection b' := hb.smul c
  have hb'R : ∀ i y, ‖b' i y‖ ≤ R := fun i y => by
    simp only [b', Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc0.le]
    exact (mul_le_mul_of_nonneg_left (hbS i y) hc0.le).trans_eq (div_mul_cancel₀ R hS.ne')
  have h1 := hK π (A + a) b' R (hA.add ha) hb' hR hb'R j x
  have h2 := hK π A (a + b') (2 * R) hA (ha.add hb') (by linarith)
    (fun i y => (norm_add_le _ _).trans (by linarith [haR i y, hb'R i y])) j x
  have h3 := hK π A a R hA ha hR haR j x
  rw [gradientDeriv_add P π hA ha hb', Pi.add_apply, Pi.add_apply, ← add_assoc] at h2
  have hsmul : ∀ B, IsConnection B →
      P.gradientDeriv π B b' j x = c • P.gradientDeriv π B b j x := fun B hB => by
    rw [gradientDeriv_smul P π hB hb]; rfl
  set p := P.gradient π (A + a + b') j x
  set q := P.gradient π (A + a) j x
  set r := P.gradient π A j x
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have key : ‖P.gradientDeriv π (A + a) b' j x - P.gradientDeriv π A b' j x‖ ≤
      6 * K * P.norm π * R ^ 2 := by
    calc _ = ‖(p - r - (P.gradientDeriv π A a j x + P.gradientDeriv π A b' j x)) -
          (p - q - P.gradientDeriv π (A + a) b' j x) -
          (q - r - P.gradientDeriv π A a j x)‖ := by congr 1; abel
      _ ≤ K * P.norm π * (2 * R) ^ 2 + K * P.norm π * R ^ 2 + K * P.norm π * R ^ 2 :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h2 h1)) h3)
      _ = _ := by ring
  rw [hsmul _ (hA.add ha), hsmul _ hA, ← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hc0
  rw [hc]
  field_simp

variable [T2Space M]

/-- **The test of Schur for forms.**  A symmetric map of imaginary forms that is bounded for the
supremum is bounded in square mean. -/
theorem exists_sqMean_le_of_symmetric (e : OrientedFrame o) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Form M → Form M) (K : ℝ), 0 ≤ K →
      (∀ b, IsConnection b → IsConnection (T b)) →
      (∀ b c, IsConnection b → IsConnection c → T (b + c) = T b + T c) →
      (∀ (r : ℝ) b, IsConnection b → T (r • b) = r • T b) →
      (∀ b c, IsConnection b → IsConnection c → l2Inner e (T b) c = l2Inner e (T c) b) →
      (∀ b (S : ℝ), IsConnection b → 0 < S → (∀ a x, ‖b a x‖ ≤ S) →
        ∀ a x, ‖T b a x‖ ≤ K * S) →
      ∀ b, IsConnection b → l2Inner e (T b) (T b) ≤ (C * K) ^ 2 * l2Inner e b b := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set ν := Manifold.frameVolume e.toFun
  obtain ⟨J, hJre, hJle, hJ⟩ := exists_clm_imaginary
  set V := PiLp 2 (fun _ : Fin 3 => ℍ[ℝ])
  set form : (M → V) → Form M := fun f a x => J (f x a) with hform
  have hfc : ∀ {f : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → IsConnection (form f) := fun hf a =>
    ⟨((J.comp (PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) a)).contMDiff.comp hf), fun x => hJre _⟩
  have hfle : ∀ (f : M → V) a x, ‖form f a x‖ ≤ ‖f x‖ := fun f a x =>
    (hJle _).trans (PiLp.norm_apply_le (f x) a)
  refine ⟨(Module.finrank ℝ V : ℝ) * 3, by positivity,
    fun T K hK0 hT hadd hsmul hsym hsup b hb => ?_⟩
  set n : ℝ := (Module.finrank ℝ V : ℝ) * (3 * K)
  set B : (M → V) → (M → V) → ℝ := fun f g => l2Inner e (T (form f)) (form g) with hB
  have hfadd : ∀ f f', form (f + f') = form f + form f' := fun f f' => by
    funext a x; exact map_add J _ _
  have hfsmul : ∀ (r : ℝ) f, form (r • f) = r • form f := fun r f => by
    funext a x; exact map_smul J r _
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h ν := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsymm : ∀ {f g : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      B f g = B g f := fun hf hg => hsym _ _ (hfc hf) (hfc hg)
  have hadd₁ : ∀ f f' g, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f' →
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g → B (f + f') g = B f g + B f' g := by
    intro f f' g hf hf' hg
    simp only [hB, l2Inner, hfadd, hadd _ _ (hfc hf) (hfc hf'), Pi.add_apply, inner_add_left,
      Finset.sum_add_distrib]
    exact integral_add (integrable_inner_forms e (fun a => (hT _ (hfc hf) a).1.continuous)
        fun a => (hfc hg a).1.continuous)
      (integrable_inner_forms e (fun a => (hT _ (hfc hf') a).1.continuous)
        fun a => (hfc hg a).1.continuous)
  have hsmul₁ : ∀ (r : ℝ) f g, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      B (r • f) g = r * B f g := fun r f g hf hg => by
    simp only [hB, l2Inner, hfsmul, hsmul r _ (hfc hf), Pi.smul_apply, real_inner_smul_left,
      ← Finset.mul_sum, integral_const_mul]
  have hleft : ∀ f g (R : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      (∀ x, ‖f x‖ ≤ R) → |B f g| ≤ 3 * K * R * ∫ x, ‖g x‖ ∂ν := by
    intro f g R hf hg hR
    rcases isEmpty_or_nonempty M with hM | hM
    · simp [hB, l2Inner, Measure.eq_zero_of_isEmpty]
    obtain ⟨x₀⟩ := hM
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀)
    have hTle : ∀ a x, ‖T (form f) a x‖ ≤ K * R := fun a x => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h := hsup _ (R + ε / (K + 1)) (hfc hf) (by positivity)
        (fun a x => ((hfle f a x).trans (hR x)).trans (le_add_of_nonneg_right (by positivity))) a x
      have : K * (ε / (K + 1)) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
      linarith [h.trans_eq (mul_add K R (ε / (K + 1)))]
    simp only [hB, l2Inner]
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hint hg.continuous.norm).const_mul _)
      (ae_of_all _ fun x => ?_)
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => K * R * ‖g x‖)
      fun a _ => ?_)).trans_eq (by simp; ring)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hTle a x) (hfle g a x) (norm_nonneg _)
      (mul_nonneg hK0 hR0))
  have hmain : ∀ {f g : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      |B f g| ≤ n * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂ν) :=
    fun hf hg => Manifold.abs_bilinear_le_sqrt_integral_sq ν hadd₁ hsmul₁
      (fun f g g' hf hg hg' => by
        rw [hsymm hf (hg.add hg'), hadd₁ _ _ _ hg hg' hf, hsymm hf hg, hsymm hf hg'])
      (fun r f g hf hg => by
        have hrg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (r • g) :=
          (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hg
        rw [hsymm hf hrg, hsmul₁ r _ _ hg hf, hsymm hf hg])
      (by positivity) hleft
      (fun f g R hf hg hR => by rw [hsymm hf hg]; exact hleft g f R hg hf hR) hf hg
  -- the forms as vectors
  set vec : Form M → M → V := fun c x => WithLp.toLp 2 fun a => c a x with hvec
  have hvc : ∀ {c : Form M}, IsConnection c → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (vec c) := fun hc =>
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm :
      (Fin 3 → ℍ[ℝ]) →L[ℝ] V).contMDiff.comp (contMDiff_pi_space.2 fun a => (hc a).1)
  have hvf : ∀ {c : Form M}, IsConnection c → form (vec c) = c := fun hc => by
    funext a x; simp [hform, hvec, hJ _ ((hc a).2 x)]
  have hv2 : ∀ (c : Form M), ∫ x, ‖vec c x‖ ^ 2 ∂ν = l2Inner e c c := fun c => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_self_eq_norm_sq]
    exact PiLp.norm_sq_eq_of_L2 _ (vec c x)
  have h := hmain (hvc hb) (hvc (hT b hb))
  simp only [hB, hvf hb, hvf (hT b hb), hv2] at h
  set X := l2Inner e (T b) (T b)
  set Y := l2Inner e b b
  have hX : 0 ≤ X := l2Inner_self_nonneg _
  have hY : 0 ≤ Y := l2Inner_self_nonneg _
  rw [abs_of_nonneg hX] at h
  have h2 : Real.sqrt X ≤ n * Real.sqrt Y := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg X) with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      rwa [Real.mul_self_sqrt hX]
  calc X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX).symm
    _ ≤ (n * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hY]; simp only [n]; ring

/-- **The derivative of the gradient is Lipschitz in the connection**, in square mean. -/
theorem exists_sqMean_gradientDeriv_sub_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A a b (R : ℝ), IsConnection A → IsConnection a → IsConnection b → 0 < R →
      (∀ j x, ‖a j x‖ ≤ R) →
        l2Inner e (P.gradientDeriv π (A + a) b - P.gradientDeriv π A b)
            (P.gradientDeriv π (A + a) b - P.gradientDeriv π A b) ≤
          (K * P.norm π * R) ^ 2 * l2Inner e b b := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDeriv_sub_le P
  obtain ⟨C, hC0, hC⟩ := exists_sqMean_le_of_symmetric e
  refine ⟨C * K, by positivity, fun π A a b R hA ha hb hR haR => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hAa := hA.add ha
  have hsub : ∀ {c : Form M}, IsConnection c →
      IsConnection (P.gradientDeriv π (A + a) c - P.gradientDeriv π A c) := fun hc => by
    simpa [sub_eq_add_neg] using (isConnection_gradientDeriv P π hAa hc).add
      ((isConnection_gradientDeriv P π hA hc).smul (-1))
  refine (hC (fun c => P.gradientDeriv π (A + a) c - P.gradientDeriv π A c) (K * P.norm π * R)
    (by positivity) (fun c hc => hsub hc) (fun b c hb hc => ?_) (fun r b hb => ?_)
    (fun b c hb hc => ?_) (fun b S hb hS hbS j x => hK π A a b R S hA ha hb hR hS haR hbS j x)
    b hb).trans_eq (by ring)
  · rw [gradientDeriv_add P π hAa hb hc, gradientDeriv_add P π hA hb hc]; abel
  · rw [gradientDeriv_smul P π hAa hb, gradientDeriv_smul P π hA hb, smul_sub]
  · have hd : ∀ {f g h : Form M}, IsConnection f → IsConnection g → IsConnection h →
        l2Inner e (f - g) h = l2Inner e f h - l2Inner e g h := fun hf hg hh => by
      simp only [l2Inner, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
      exact integral_sub (integrable_inner_forms e (fun a => (hf a).1.continuous)
          fun a => (hh a).1.continuous)
        (integrable_inner_forms e (fun a => (hg a).1.continuous) fun a => (hh a).1.continuous)
    rw [hd (isConnection_gradientDeriv P π hAa hb) (isConnection_gradientDeriv P π hA hb) hc,
      hd (isConnection_gradientDeriv P π hAa hc) (isConnection_gradientDeriv P π hA hc) hb,
      l2Inner_gradientDeriv_comm P π hAa hb hc, l2Inner_gradientDeriv_comm P π hA hb hc]

end FarTopology.InstantonClosed
