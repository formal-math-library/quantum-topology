/-
Columns of the linearised Seiberg-Witten equations along paths.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIndex
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# Columns along paths

The formal adjoint of the linearised Seiberg-Witten equations along a path may be bounded below
together with finitely many columns. Then the equations have at least as many decaying solutions as
there are columns. So the spectral flow from one end of the path to the other is at least this
number.

## Main results

* `SeibergWitten.VortexSurface.HasColumns.temporal`: gauge transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.le_flow_of_hasColumns`: the flow.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

theorem imPart_imQ (v : Fin 3 → ℝ) : imPart (imQ v) = v :=
  funext fun i => by fin_cases i <;> rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
  {z : ℝ → MonopoleFloer.Field Y}

/-- Columns of equivalent equations. -/
private theorem HasColumns.of_equiv (h : HasColumns he u n A φ)
    {T : (ℝ → Y → SpinorPair) ≃ₗ[ℝ] ℝ → Y → SpinorPair} {s : ℝ} (hs : |s| = 1)
    (h1 : ∀ V, pathMean e' (T V) = pathMean e V)
    (h2 : ∀ V, IsTestField univ V → IsTestField univ (T V) ∧ IsTestField univ (T.symm V))
    (h3 : ∀ V, IsTestField univ V →
      pathHessian he' u' (-1) A' φ' (T V) = s • T (pathHessian he u (-1) A φ V)) :
    HasColumns he' u' n A' φ' := by
  obtain ⟨G, K, hG, hK⟩ := h
  refine ⟨fun i => T (G i), K, fun i => (h2 _ (hG i)).1, fun U hU c => ?_⟩
  obtain ⟨V, rfl⟩ := T.surjective U
  have hV : IsTestField univ V := by simpa using (h2 _ hU).2
  have hs2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have h4 := hK V hV (s • c)
  rw [norm_smul, Real.norm_eq_abs, hs, one_mul] at h4
  rw [h1]
  refine h4.trans_eq (congrArg (K * ·) ?_)
  have h5 : (fun t y => pathHessian he u (-1) A φ V t y + ∑ i, (s • c) i • G i t y) =
      pathHessian he u (-1) A φ V + ∑ i, (s * c i) • G i := by
    funext t y
    simp [Finset.sum_apply]
  have h6 : (fun t y => pathHessian he' u' (-1) A' φ' (T V) t y + ∑ i, c i • T (G i) t y) =
      s • T (pathHessian he u (-1) A φ V + ∑ i, (s * c i) • G i) := by
    rw [h3 V hV]
    funext t y
    simp [Finset.sum_apply, smul_add, Finset.smul_sum, smul_smul, ← mul_assoc, hs2]
  rw [h6, h5, ← h1]
  simp only [pathMean, Pi.smul_apply, norm_smul, Real.norm_eq_abs, hs, one_mul]

section Gauge

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)

include hu hu0 hg

/-- **Columns in temporal gauge.** -/
theorem HasColumns.temporal {θ : ℝ → Y → ℝ} (h : HasColumns he u n A φ)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2)
    (hz : ∀ t, z t = MonopoleFloer.gaugeField he u g (MonopoleFloer.gaugeField he u
      (fun y => Complex.exp (θ t y * Complex.I)) (fun y => imPart (A t y), φ t))) :
    HasColumns he u n (fun t y => imQ ((z t).1 y)) fun t => (z t).2 := by
  obtain ⟨T, h1, h2, h3⟩ := exists_temporalEquiv (he := he) hu hu0 hθ hθA hg hz
  exact h.of_equiv (T := T) (s := 1) abs_one (fun V => by simp only [pathMean, (h1 V _ _).1])
    (h2 univ) fun V hV => by rw [one_smul, h3 _ univ V hV]

/-- Columns in another gauge. -/
theorem HasColumns.gaugeField
    (h : HasColumns he u n (fun t y => imQ ((z t).1 y)) fun t => (z t).2) :
    HasColumns he u n (fun t y => imQ ((MonopoleFloer.gaugeField he u g (z t)).1 y))
      fun t => (MonopoleFloer.gaugeField he u g (z t)).2 :=
  h.temporal hu hu0 hg (θ := fun _ _ => 0) contMDiff_const (fun t y => by simp [imQ_re])
    fun t => by
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, gaugeField_one, imPart_imQ]

end Gauge

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open SeibergWitten SeibergWitten.VortexSurface

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
  (h₀ : TendsToField D.frame atBot z x) (h₁ : TendsToField D.frame atTop z y)
include hz h₀ h₁

/-- Paths with limits are near paths that are constant far out. -/
private theorem exists_near_eq_const (hx : IsSmoothField x) (hy : IsSmoothField y) {ε : ℝ}
    (hε : 0 < ε) : ∃ (R : ℝ) (z' : ℝ → MonopoleFloer.Field D.Slice), IsSmoothFamily z' ∧
      (∀ t ≤ -R, z' t = x) ∧ (∀ t ≥ R, z' t = y) ∧
        ∀ t p, ‖(z' t).1 p - (z t).1 p‖ ≤ ε ∧ ‖(z' t).2 p - (z t).2 p‖ ≤ ε := by
  have h2 {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice} (h : TendsToField D.frame l z x) :
      ∀ᶠ t in l, ∀ p, ‖x.1 p - (z t).1 p‖ ≤ ε ∧ ‖x.2 p - (z t).2 p‖ ≤ ε := by
    filter_upwards [h.1 [] ε hε, h.2 [] ε hε] with t h3 h4 p
    exact ⟨(norm_sub_rev _ _).trans_le (h3 p).le, (norm_sub_rev _ _).trans_le (h4 p).le⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atBot.1 (h2 h₀)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (h2 h₁)
  obtain ⟨R, hR, hR0, hR1⟩ : ∃ R, 0 ≤ R ∧ -R₀ ≤ R ∧ R₁ ≤ R := ⟨max 0 (max (-R₀) R₁), by simp⟩
  have hb {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice =>
        Real.smoothTransition (f p.1) :=
    (Real.smoothTransition.contDiff.comp hf).contMDiff.comp contMDiff_fst
  have hb0 := hb (f := fun t => -t - R) (by fun_prop)
  have hb1 := hb (f := fun t => t - R) (by fun_prop)
  refine ⟨R + 1, fun t => z t + Real.smoothTransition (-t - R) • (x - z t) +
    Real.smoothTransition (t - R) • (y - z t), ⟨?_, ?_⟩, fun t ht => ?_, fun t ht => ?_,
    fun t p => ?_⟩
  · exact (hz.1.add (hb0.smul ((hx.1.comp contMDiff_snd).sub hz.1))).add
      (hb1.smul ((hy.1.comp contMDiff_snd).sub hz.1))
  · exact (hz.2.add (hb0.smul ((hx.2.comp contMDiff_snd).sub hz.2))).add
      (hb1.smul ((hy.2.comp contMDiff_snd).sub hz.2))
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, add_zero,
      add_sub_cancel]
  · beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos (x := -t - R) (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_smul, zero_smul, add_zero,
      add_sub_cancel]
  · have h3 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a b c : W}
        (hb : t ≤ R₀ → ‖b - a‖ ≤ ε) (hc : R₁ ≤ t → ‖c - a‖ ≤ ε) :
        ‖a + Real.smoothTransition (-t - R) • (b - a) + Real.smoothTransition (t - R) • (c - a) -
          a‖ ≤ ε := by
      have h4 (s : ℝ) {v : W} (hv : ‖v‖ ≤ ε) : ‖Real.smoothTransition s • v‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
        exact (mul_le_of_le_one_left (norm_nonneg v) (Real.smoothTransition.le_one s)).trans hv
      rcases le_total t (-R) with ht | ht
      · rw [Real.smoothTransition.zero_of_nonpos (x := t - R) (by linarith), zero_smul, add_zero,
          add_sub_cancel_left]
        exact h4 _ (hb (by linarith))
      rcases le_total R t with ht' | ht'
      · rw [Real.smoothTransition.zero_of_nonpos (x := -t - R) (by linarith), zero_smul, add_zero,
          add_sub_cancel_left]
        exact h4 _ (hc (by linarith))
      · rw [Real.smoothTransition.zero_of_nonpos (x := t - R) (by linarith),
          Real.smoothTransition.zero_of_nonpos (x := -t - R) (by linarith)]
        simpa using hε.le
    exact ⟨h3 (fun h => (hR₀ t h p).1) fun h => (hR₁ t h p).1,
      h3 (fun h => (hR₀ t h p).2) fun h => (hR₁ t h p).2⟩

/-- **The flow along a path with columns** is at least the number of the columns. -/
theorem le_flow_of_hasColumns {a a' c : MonopoleFloer.Field D.Slice}
    (ha : IsTame D.isLocalFrameOn D.field fun _ => a)
    (ha' : IsTame D.isLocalFrameOn D.field fun _ => a')
    (hc : IsTame D.isLocalFrameOn D.field fun _ => c) (hx : (D.perturb ha).IsNondegenerate x)
    (hy : (D.perturb ha').IsNondegenerate y) {n : ℕ}
    (h : HasColumns D.isLocalFrameOn D.field n (fun t p => imQ ((z t).1 p)) fun t => (z t).2) :
    n ≤ (D.perturb hc).flow x y := by
  obtain ⟨k, hk⟩ : ∃ k, (D.perturb ha).HasDegree x k :=
    exists_hasFlow (zeroPart_mem_symmOps hx.1.smooth)
  obtain ⟨k', hk'⟩ : ∃ k', (D.perturb ha').HasDegree y k' :=
    exists_hasFlow (zeroPart_mem_symmOps hy.1.smooth)
  rw [← ((hasDegree_iff_of_const (D := D.perturb ha) rfl hc hx.1.smooth).2 hk).sub_eq_flow
    ((hasDegree_iff_of_const (D := D.perturb ha') rfl hc hy.1.smooth).2 hk') hx.1.smooth
      hy.1.smooth]
  obtain ⟨G, K, hG, hK⟩ := h
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, |K| * ((1 + ‖imQCLM‖) * ε) ≤ 1 / 2 := by
    refine ⟨1 / (2 * (|K| + 1) * (1 + ‖imQCLM‖)), by positivity, ?_⟩
    have h1 : |K| * ((1 + ‖imQCLM‖) * (1 / (2 * (|K| + 1) * (1 + ‖imQCLM‖)))) =
        |K| / (|K| + 1) * (1 / 2) := by
      field_simp
    rw [h1]
    exact mul_le_of_le_one_left (by norm_num) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨R, z', hz', h2, h3, h4⟩ :=
    exists_near_eq_const hz h₀ h₁ hx.1.smooth hy.1.smooth hε
  have h5 (t : ℝ) : gaugeField D.isLocalFrameOn D.field
      (fun p => Complex.exp ((0 : ℝ) * Complex.I)) (fun p => imPart (imQ ((z' t).1 p)), (z' t).2) =
        z' t := by
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, gaugeField_one, imPart_imQ]
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice =>
    imQ ((z' p.1).1 p.2) := imQCLM.contMDiff.comp hz'.1
  refine le_sub_of_pathMean_le ha ha' hx hy hk hk' (A := fun t p => imQ ((z' t).1 p))
    (φ := fun t => (z' t).2) (γ := fun _ _ => 0) (R := R) (K := 2 * |K|) hA' hz'.2 contMDiff_const
    (fun t p => by simp [imQ_re]) (fun t ht => (h5 t).trans (h2 t ht))
    (fun t ht => (h5 t).trans (h3 t ht)) hG fun U hU c => ?_
  have hP : IsCompactPath fun t p => pathHessian D.isLocalFrameOn D.field (-1)
      (fun t p => imQ ((z' t).1 p)) (fun t => (z' t).2) U t p + ∑ i, c i • G i t p :=
    (hU.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero hA' hz'.2
      (-1)).isCompactPath.add (.sum Finset.univ fun i _ => (hG i).isCompactPath.of_eq_zero
        ((hG i).1.continuous.const_smul (c i)) fun t p h => by rw [h, smul_zero])
  have h6 := (hP.norm_le_add D.isLocalFrameOn hU.isCompactPath zero_le_one
    (c := (1 + ‖imQCLM‖) * ε) (h := fun t p => pathHessian D.isLocalFrameOn D.field (-1)
      (fun t p => imQ ((z t).1 p)) (fun t => (z t).2) U t p + ∑ i, c i • G i t p) (by positivity)
    fun t p => ?_).1
  · have h7 := (hK U hU c).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (pathMean_nonneg _))
    have h8 := mul_le_mul_of_nonneg_left h6 (abs_nonneg K)
    have h9 := mul_le_mul_of_nonneg_right hεK (pathMean_nonneg (e := D.frame) U)
    linarith [norm_nonneg c]
  · rw [pathHessian_eq_add (fun t p => imQ ((z' t).1 p)) (fun t => (z' t).2), add_right_comm,
      one_mul]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_fieldTerm_le (.inr rfl) (dotProduct_direction_self D.isLocalFrameOn D.field
      (D.field_ne_zero p)) _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h7 : ‖imQ ((z t).1 p) - imQ ((z' t).1 p)‖ ≤ ‖imQCLM‖ * ε := by
      have h8 := (imQCLM.le_opNorm ((z t).1 p - (z' t).1 p)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le (h4 t p).1) (norm_nonneg _))
      rwa [map_sub] at h8
    have h8 := (norm_sub_rev _ _).trans_le (h4 t p).2
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum
