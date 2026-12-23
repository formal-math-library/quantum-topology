/-
Isotopies of the plane with bounded support that fix the centre.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Isotopies that fix the centre

A homeomorphism of a normed space with bounded support that fixes the centre is isotopic to the
identity by an isotopy that does so too (Alexander's trick).  Full turns of a disc of the plane are
undone near its boundary.  They make the loops null-homotopic in which a homotopy that fixes the
centre moves the points close to it.

## Main results

* `Surface.exists_isotopy_fixing_centre`: Alexander's trick.
* `Surface.exists_isotopy_turning_disc`: full turns.
* `Surface.exists_int_exp_of_loops`: loops near the centre have one winding number.
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval Real

noncomputable section

namespace Surface

/-- **Alexander's trick, with a fixed centre.**  A homeomorphism of a normed space with bounded
support that fixes the centre is isotopic to the identity through such homeomorphisms. -/
theorem exists_isotopy_fixing_centre {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : V ≃ₜ V) {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → Φ z = z) (h0 : Φ 0 = 0) :
    ∃ g : I → V ≃ₜ V, (Continuous fun w : I × V => g w.1 w.2) ∧ (∀ z, g 0 z = z) ∧
      (∀ z, g 1 z = Φ z) ∧ (∀ t, g t 0 = 0) ∧ ∀ t z, R ≤ ‖z‖ → g t z = z := by
  let D (Ψ : V ≃ₜ V) (w : ℝ × V) : V := w.2 + w.1 • (Ψ (w.1⁻¹ • w.2) - w.1⁻¹ • w.2)
  have hD0 : ∀ Ψ z, D Ψ (0, z) = z := fun Ψ z => by simp [D]
  have hD : ∀ Ψ t z, t ≠ 0 → D Ψ (t, z) = t • Ψ (t⁻¹ • z) := fun Ψ t z ht => by
    simp only [D]
    rw [smul_sub, smul_inv_smul₀ ht, add_sub_cancel]
  have hDc : ∀ Ψ : V ≃ₜ V, (∀ z, R ≤ ‖z‖ → Ψ z = z) → Continuous (D Ψ) := fun Ψ hΨ => by
    have hb : ∀ y, ‖Ψ y - y‖ ≤ 2 * |R| := fun y => by
      rcases le_or_gt R ‖y‖ with hy | hy
      · rw [hΨ y hy, sub_self, norm_zero]
        positivity
      · have h1 : ‖Ψ y‖ < R := lt_of_not_ge fun h => hy.not_ge (Ψ.injective (hΨ _ h) ▸ h)
        linarith [norm_sub_le (Ψ y) y, le_abs_self R]
    refine continuous_snd.add (continuous_iff_continuousAt.2 ?_)
    rintro ⟨t, z⟩
    rcases eq_or_ne t 0 with rfl | ht
    · show Tendsto _ _ (𝓝 ((0 : ℝ) • (Ψ ((0 : ℝ)⁻¹ • z) - (0 : ℝ)⁻¹ • z)))
      rw [zero_smul]
      exact Filter.Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl)
        (isBoundedUnder_of ⟨2 * |R|, fun p => hb _⟩)
    · have hc : ContinuousAt (fun w : ℝ × V => w.1⁻¹ • w.2) (t, z) :=
        ((continuousAt_inv₀ ht).comp continuousAt_fst).smul continuousAt_snd
      exact continuousAt_fst.smul ((Ψ.continuous.continuousAt.comp hc).sub hc)
  have hR' : ∀ z, R ≤ ‖z‖ → Φ.symm z = z := fun z hz => by rw [Homeomorph.symm_apply_eq, hR z hz]
  have hinv : ∀ (Ψ : V ≃ₜ V) t z, D Ψ.symm (t, D Ψ (t, z)) = z := fun Ψ t z => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hD0, hD0]
    · rw [hD _ _ _ ht, hD _ _ _ ht, inv_smul_smul₀ ht, Ψ.symm_apply_apply, smul_inv_smul₀ ht]
  have hJ : Continuous fun w : I × V => ((w.1 : ℝ), w.2) := by fun_prop
  have hslice : ∀ (Ψ : V ≃ₜ V) (t : I), (∀ z, R ≤ ‖z‖ → Ψ z = z) →
      Continuous fun z => D Ψ ((t : ℝ), z) := fun Ψ t h => (hDc Ψ h).comp (by fun_prop)
  refine ⟨fun t =>
    { toFun := fun z => D Φ (t, z)
      invFun := fun z => D Φ.symm (t, z)
      left_inv := hinv Φ t
      right_inv := hinv Φ.symm t
      continuous_toFun := hslice Φ t hR
      continuous_invFun := hslice Φ.symm t hR' }, (hDc Φ hR).comp hJ, hD0 Φ, fun z => ?_,
    fun t => ?_, fun t z hz => ?_⟩
  · show D Φ (1, z) = _
    rw [hD _ _ _ one_ne_zero, inv_one, one_smul, one_smul]
  · show D Φ (t, 0) = 0
    simp [D, h0]
  · show D Φ (t, z) = z
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · rw [ht, hD0]
    · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 ht.symm
      rw [hD _ _ _ ht, hR, smul_inv_smul₀ ht]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht'.le]
      exact hz.trans (le_mul_of_one_le_left (norm_nonneg z) ((one_le_inv₀ ht').2 t.2.2))

/-- **Full turns of a disc** are undone near its boundary. -/
theorem exists_isotopy_turning_disc (k : ℤ) :
    ∃ g : I → ℂ ≃ₜ ℂ, (Continuous fun w : I × ℂ => g w.1 w.2) ∧ (∀ z, g 0 z = z) ∧
      (∀ t, g t 0 = 0) ∧ (∀ t z, 2 ≤ ‖z‖ → g t z = z) ∧
      (∀ t z, ‖z‖ ≤ 1 → g t z = z * Complex.exp (t * (2 * π * Complex.I * k))) ∧
      ContDiff ℝ ∞ (g 1) ∧ ContDiff ℝ ∞ (g 1).symm := by
  let b (z : ℂ) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2 / 2)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2))
  let T (t : ℝ) (z : ℂ) : ℂ := z * Complex.exp ((t * (2 * π * k) * b z : ℝ) * Complex.I)
  have hT : ContDiff ℝ ∞ fun w : ℝ × ℂ => T w.1 w.2 := by
    refine contDiff_snd.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.mul contDiff_const).mul (hb.comp contDiff_snd))).mul contDiff_const))
  have hnorm : ∀ t z, ‖T t z‖ = ‖z‖ := fun t z => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hadd : ∀ s t z, T s (T t z) = T (t + s) z := fun s t z => by
    have hbT : b (T t z) = b z := by simp only [b, hnorm]
    show T t z * Complex.exp ((s * (2 * π * k) * b (T t z) : ℝ) * Complex.I) = _
    rw [hbT]
    simp only [T]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hzero : ∀ z, T 0 z = z := fun z => by simp [T]
  have hslice : ∀ t, ContDiff ℝ ∞ (T t) := fun t => hT.comp (contDiff_prodMk_right t)
  refine ⟨fun t =>
    { toFun := T t
      invFun := T (-t)
      left_inv := fun z => by rw [hadd, add_neg_cancel, hzero]
      right_inv := fun z => by rw [hadd, neg_add_cancel, hzero]
      continuous_toFun := (hslice t).continuous
      continuous_invFun := (hslice (-t)).continuous },
    hT.continuous.comp (f := fun w : I × ℂ => ((w.1 : ℝ), w.2)) (by fun_prop), hzero,
    fun t => zero_mul _, fun t z hz => ?_, fun t z hz => ?_, hslice 1, hslice (-1)⟩
  · show T t z = z
    have : b z = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
    simp [T, this]
  · show T t z = _
    have : b z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])
    simp only [T, this]
    congr 2
    push_cast
    ring

/-- **Loops near the centre have one winding number.**  If a homotopy in the punctured plane moves
the points of a segment that ends in the centre through loops, then they turn round the centre
equally often. -/
theorem exists_int_exp_of_loops {r : ℝ} {f : I × Ioo 0 r → ℂ} (hf : Continuous f)
    (hne : ∀ w, f w ≠ 0) (h0 : ∀ x, f (0, x) = (x : ℝ)) (h1 : ∀ x, f (1, x) = (x : ℝ)) :
    ∃ (k : ℤ) (θ : I × Ioo 0 r → ℂ), Continuous θ ∧
      (∀ w, f w = (w.2 : ℝ) * Complex.exp (θ w)) ∧ (∀ x, θ (0, x) = 0) ∧
      ∀ x, θ (1, x) = 2 * π * Complex.I * k := by
  have hx : ∀ x : Ioo 0 r, ((x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 x.2.1.ne'
  let H : C(I × Ioo 0 r, {z : ℂ // z ≠ 0}) :=
    ⟨fun w => ⟨f w / (w.2 : ℝ), div_ne_zero (hne w) (hx w.2)⟩,
      (hf.div (by fun_prop) fun w => hx w.2).subtype_mk _⟩
  have hH0 : ∀ x, H (0, x) = ⟨Complex.exp (ContinuousMap.const (Ioo 0 r) (0 : ℂ) x),
      Complex.exp_ne_zero _⟩ := fun x => Subtype.ext (by simp [H, h0, hx])
  let θ := Complex.isCoveringMap_exp.liftHomotopy H (.const _ 0) hH0
  have hθ : ∀ w, Complex.exp (θ w) = f w / (w.2 : ℝ) := fun w =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H _ hH0) w)
  have hint : ∀ x, ∃ k : ℤ, θ (1, x) = k * (2 * π * Complex.I) := fun x => by
    rw [← Complex.exp_eq_one_iff, hθ, h1, div_self (hx x)]
  choose k hk using hint
  have hkc : ∀ x y, k x = k y := fun x y => by
    have hc : Continuous k := by
      refine Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.2 ?_
      rw [show (fun n : ℤ => (n : ℂ)) ∘ k = fun x => θ (1, x) / (2 * π * Complex.I) from
        funext fun x => by rw [hk, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, comp_apply]]
      fun_prop
    have : PreconnectedSpace (Ioo 0 r) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    exact PreconnectedSpace.constant inferInstance hc
  rcases isEmpty_or_nonempty (Ioo 0 r) with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, θ, θ.continuous, fun w => he.elim w.2, fun x => he.elim x, fun x => he.elim x⟩
  · refine ⟨k x₀, θ, θ.continuous, fun w => ?_, fun x =>
      Complex.isCoveringMap_exp.liftHomotopy_zero H _ hH0 x, fun x => ?_⟩
    · rw [hθ, mul_div_cancel₀ _ (hx w.2)]
    · rw [hk, hkc x x₀, mul_comm]

end Surface
