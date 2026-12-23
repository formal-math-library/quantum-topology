/-
Bounds for growing paths of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Segment
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Bounds along growing paths

The zeros of a growing path of exact fields are mild at all times, with the same constants for a
compact set of times.

## Main results

* `SeibergWitten.HeegaardPlug.IsGrowing.exists_eventually_eq`: the path near the zeros.
* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.isGrowing`: fields at rest.
* `SeibergWitten.HeegaardPlug.IsGrowing.exists_energy`: the one-forms on the fields.
* `SeibergWitten.HeegaardPlug.IsGrowing.exists_volume_le`: the sets on which the fields are small.
* `SeibergWitten.HeegaardPlug.IsGrowing.hasMildZeros_apply`: **the zeros are mild** at all times.
-/

open Filter Manifold Matrix MeasureTheory Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ℝ → ExactField o} {m : ℝ → ℝ}

/-- Near a zero the frames and the fields of a growing path are multiples of the first ones. -/
theorem IsGrowing.exists_eventually_eq (hF : IsGrowing F m) {x : M} (hx : (F 0).field x = 0) :
    ∃ μ : ℝ → ℝ, Continuous μ ∧ (∀ s, 0 < μ s) ∧ ∀ᶠ y in 𝓝 x, ∀ s, (F s).form y = (F 0).form y ∧
      (∀ i, (F s).frame i y = μ s • (F 0).frame i y) ∧ (F s).field y = μ s ^ 2 • (F 0).field y := by
  obtain ⟨μ, hμ⟩ := hF.eventually_eq x hx
  have h1 (s : ℝ) : frameMatrix (F 0).isFrame (F s).frame x 0 0 = μ s := by
    change (F 0).isFrame.coeff 0 x ((F s).frame 0 x) = _
    rw [(hμ.self_of_nhds s).2 0, map_smul, (F 0).isFrame.coeff_self (mem_univ x), if_pos rfl,
      smul_eq_mul, mul_one]
  have h2 : Continuous μ := by
    refine Continuous.congr ?_ h1
    exact (hF.contMDiff_frame 0 0).continuous.comp (f := fun s : ℝ => (s, x)) (by fun_prop)
  have h3 (s : ℝ) : μ s ≠ 0 := fun h => by
    have h4 := ((F s).isFrame.linearIndependent (mem_univ x)).ne_zero 0
    rw [(hμ.self_of_nhds s).2 0, h, zero_smul] at h4
    exact h4 rfl
  have h4 (s : ℝ) : 0 < μ s := by
    by_contra! h
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge h2 ⟨s, h⟩ ⟨0, by
      rw [← h1]
      change 0 ≤ (F 0).isFrame.coeff 0 x ((F 0).frame 0 x)
      rw [(F 0).isFrame.coeff_self (mem_univ x), if_pos rfl]
      exact zero_le_one⟩
    exact h3 r hr
  refine ⟨μ, h2, h4, ?_⟩
  filter_upwards [hμ.eventually_nhds] with y hy s
  have h5 := hy.self_of_nhds s
  refine ⟨h5.1, h5.2, funext fun k => ?_⟩
  rw [(F s).field_apply, extDeriv_congr_of_eventuallyEq (hy.mono fun z hz => (hz s).1), h5.2, h5.2,
    Pi.smul_apply, (F 0).field_apply, (F 0).extDeriv_form_apply, (F 0).extDeriv_form_apply,
    map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, dotProduct_smul, dotProduct_smul,
    smul_smul, sq]

/-- A one-form on a multiple of a vector. -/
theorem form_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 1]→L[ℝ] ℝ) (a : ℝ) (v : E) : (η fun _ => a • v) = a * η fun _ => v :=
  map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm η) a v

/-- A one-form on a combination of vectors. -/
theorem form_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 1]→L[ℝ] ℝ) (a : Fin 3 → ℝ) (v : Fin 3 → E) :
    (η fun _ => ∑ k, a k • v k) = ∑ k, a k * η fun _ => v k :=
  (map_sum ((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm η) _ _).trans
    (Finset.sum_congr rfl fun _ _ => form_smul η _ _)

/-- The value of the one-form on the field, in components. -/
theorem ExactField.density_eq_dotProduct (F : ExactField o) (x : M) :
    F.density x = (fun k => F.form x fun _ => F.frame k x) ⬝ᵥ F.field x :=
  (form_sum (E := EuclideanSpace ℝ (Fin 3)) (F.form x) (F.field x) fun k => F.frame k x).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The sum of the one-form and an exact form on a vector, in components. -/
private theorem ExactField.form_add_mfderiv (F : ExactField o) (f : M → ℝ) (x : M)
    (v : Fin 3 → ℝ) : F.form x (fun _ => F.vector v x) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector v x)) =
        ((fun i => F.form x fun _ => F.frame i x) + fun i => frameDeriv F.frame i f x) ⬝ᵥ v := by
  have h1 := form_sum (E := EuclideanSpace ℝ (Fin 3)) (F.form x) v fun i => F.frame i x
  have h2 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector v x)) =
      ∑ i, v i * frameDeriv F.frame i f x :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  rw [h2, add_dotProduct, dotProduct_comm, dotProduct_comm fun i => frameDeriv F.frame i f x]
  exact congrArg (· + _) h1

/-- The one-form of a field with mild zeros is nowhere negative on the field. -/
theorem ExactField.HasMildZeros.density_nonneg {F : ExactField o} (hF : F.HasMildZeros) (x : M) :
    0 ≤ F.density x := by
  by_cases hx : F.field x = 0
  · rw [F.density_eq_dotProduct, hx, dotProduct_zero]
  · exact (hF.density_pos x hx).le

/-- The bounds of the field `F 0` at the point `q.2` give such bounds for the field `F q.1`. -/
private def IsFactor (F : ℝ → ExactField o) (K k κ : ℝ) (q : ℝ × M) : Prop :=
  let v (s : ℝ) : Fin 3 → ℝ := (F s).field q.2
  let L (s : ℝ) (i : Fin 3) : ℝ := (F s).form q.2 fun _ => (F s).frame i q.2
  κ * √(v 0 ⬝ᵥ v 0) ≤ √(v q.1 ⬝ᵥ v q.1) ∧ ∀ (ξ : Fin 3 → ℝ) (ε : ℝ), 0 ≤ ε → ‖L 0 + ξ‖ ≤ K →
    k * √(v 0 ⬝ᵥ v 0) - ε ≤ (L 0 + ξ) ⬝ᵥ v 0 → κ ^ 2 * √(v q.1 ⬝ᵥ v q.1) - ε ≤
      (L q.1 + κ • (frameMatrix (F 0).isFrame (F q.1).frame q.2 *ᵥ ξ)) ⬝ᵥ v q.1

private theorem eventually_isFactor (hF : IsGrowing F m) (K : ℝ) {k : ℝ} (hk : 0 < k) (t : ℝ)
    (x : M) : ∀ᶠ p : ℝ × ℝ × M in 𝓝 (0, t, x), 0 < p.1 → IsFactor F K k p.1 p.2 := by
  unfold IsFactor
  have hlt {f g : ℝ × ℝ × M → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : f (0, t, x) < g (0, t, x)) : ∀ᶠ p in 𝓝 (0, t, x), f p < g p :=
    hf.continuousAt.eventually_lt hg.continuousAt h
  by_cases hx : (F 0).field x = 0
  · obtain ⟨μ, hμ, hμ0, h⟩ := hF.exists_eventually_eq hx
    have h3 : ∀ᶠ p : ℝ × ℝ × M in 𝓝 (0, t, x), ∀ s, (F s).form p.2.2 = (F 0).form p.2.2 ∧
        (∀ i, (F s).frame i p.2.2 = μ s • (F 0).frame i p.2.2) ∧
          (F s).field p.2.2 = μ s ^ 2 • (F 0).field p.2.2 :=
      (Continuous.tendsto (f := fun p : ℝ × ℝ × M => p.2.2) (by fun_prop) (0, t, x)).eventually h
    filter_upwards [h3, hlt (f := fun p => p.1) (g := fun _ => 1) (by fun_prop) (by fun_prop)
        zero_lt_one,
      hlt (f := fun p => p.1) (g := fun p => μ p.2.1 ^ 2) (by fun_prop) (by fun_prop)
        (pow_pos (hμ0 t) 2),
      hlt (f := fun p => p.1) (g := fun p => μ p.2.1 * k) (by fun_prop) (by fun_prop)
        (mul_pos (hμ0 t) hk),
      hlt (f := fun p => μ p.2.1 ^ 3 * p.1) (g := fun _ => 1) (by fun_prop) (by fun_prop)
        (by simp)]
      with ⟨κ, s, y⟩ h4 h5 h6 h7 h8 h9
    dsimp only at h4 h5 h6 h7 h8 h9 ⊢
    have h10 := hF.hasMildZeros.density_nonneg y
    rw [ExactField.density_eq_dotProduct] at h10
    set v := (F 0).field y
    set L : Fin 3 → ℝ := fun i => (F 0).form y fun _ => (F 0).frame i y
    have h11 : (fun i => (F s).form y fun _ => (F s).frame i y) = μ s • L := funext fun i => by
      rw [(h4 s).1, (h4 s).2.1]
      exact form_smul (E := EuclideanSpace ℝ (Fin 3)) _ _ _
    have h12 : frameMatrix (F 0).isFrame (F s).frame y = μ s • 1 := by
      refine frameMatrix_eq_of_forall_eq_sum_smul _ fun i => ?_
      rw [(h4 s).2.1]
      simp [Matrix.one_apply]
    have h13 : √((μ s ^ 2 • v) ⬝ᵥ (μ s ^ 2 • v)) = μ s ^ 2 * √(v ⬝ᵥ v) := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← sq,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [(h4 s).2.2, h11, h12, h13]
    have h14 := hμ0 s
    have h15 := Real.sqrt_nonneg (v ⬝ᵥ v)
    refine ⟨mul_le_mul_of_nonneg_right h6.le h15, fun ξ ε hε _ h16 => ?_⟩
    rw [smul_mulVec, one_mulVec, smul_comm, ← smul_add, smul_dotProduct, dotProduct_smul,
      add_dotProduct, smul_dotProduct]
    rw [add_dotProduct] at h16
    simp only [smul_eq_mul]
    have h17 : 0 ≤ μ s ^ 3 * ((1 - κ) * (L ⬝ᵥ v)) := by
      have : 0 ≤ 1 - κ := by linarith
      positivity
    have h18 := mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ μ s ^ 3 * κ)
    have h19 := mul_le_mul_of_nonneg_left h7.le
      (by positivity : 0 ≤ κ * μ s ^ 2 * √(v ⬝ᵥ v))
    have h20 := mul_le_mul_of_nonneg_right h8.le hε
    linarith
  · have h1 (i j : Fin 3) : Continuous fun p : ℝ × ℝ × M =>
        frameMatrix (F 0).isFrame (F p.2.1).frame p.2.2 i j :=
      (hF.contMDiff_frame i j).continuous.comp continuous_snd
    have h2 : Continuous fun p : ℝ × ℝ × M => (F p.2.1).field p.2.2 :=
      hF.isSmoothFunctionFamily_field.continuous.comp continuous_snd
    have h3 : Continuous fun p : ℝ × ℝ × M => (F 0).field p.2.2 :=
      (F 0).contMDiff.continuous.comp (by fun_prop)
    have h4 : Continuous fun (p : ℝ × ℝ × M) (i : Fin 3) =>
        (F p.2.1).form p.2.2 fun _ => (F p.2.1).frame i p.2.2 :=
      hF.isSmoothFunctionFamily_form.continuous.comp continuous_snd
    have h5 : Continuous fun (p : ℝ × ℝ × M) (i : Fin 3) =>
        (F 0).form p.2.2 fun _ => (F 0).frame i p.2.2 :=
      hF.isSmoothFunctionFamily_form.continuous.comp (f := fun p : ℝ × ℝ × M => (0, p.2.2))
        (by fun_prop)
    have h6 := hF.density_pos t x hx
    rw [ExactField.density_eq_dotProduct] at h6
    have h7 : 0 < (F t).field x ⬝ᵥ (F t).field x := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => by
        simp [dotProduct_self_eq_zero.1 h.symm] at h6
    filter_upwards [hlt (f := fun p => p.1) (g := fun _ => 1) (by fun_prop) (by fun_prop)
        zero_lt_one,
      hlt (f := fun p => p.1 * √((F 0).field p.2.2 ⬝ᵥ (F 0).field p.2.2))
        (g := fun p => √((F p.2.1).field p.2.2 ⬝ᵥ (F p.2.1).field p.2.2))
        (continuous_fst.mul (h3.dotProduct h3).sqrt) (h2.dotProduct h2).sqrt (by
          simpa using h7),
      hlt (f := fun p => p.1 * (√((F p.2.1).field p.2.2 ⬝ᵥ (F p.2.1).field p.2.2) +
          (∑ i, ∑ j, |frameMatrix (F 0).isFrame (F p.2.1).frame p.2.2 i j|) *
            ((K + ‖fun i => (F 0).form p.2.2 fun _ => (F 0).frame i p.2.2‖) *
              ‖(F p.2.1).field p.2.2‖)))
        (g := fun p => (fun i => (F p.2.1).form p.2.2 fun _ => (F p.2.1).frame i p.2.2) ⬝ᵥ
          (F p.2.1).field p.2.2)
        (continuous_fst.mul ((h2.dotProduct h2).sqrt.add ((continuous_finsetSum _ fun i _ =>
          continuous_finsetSum _ fun j _ => (h1 i j).abs).mul
            ((continuous_const.add h5.norm).mul h2.norm)))) (h4.dotProduct h2) (by simpa using h6)]
      with ⟨κ, s, y⟩ h8 h9 h10 h11
    dsimp only at h8 h9 h10 h11 ⊢
    refine ⟨h9.le, fun ξ ε hε hξ _ => ?_⟩
    set A := frameMatrix (F 0).isFrame (F s).frame y
    set v := (F s).field y
    set L : Fin 3 → ℝ := fun i => (F 0).form y fun _ => (F 0).frame i y
    have h12 : ‖ξ‖ ≤ K + ‖L‖ := by
      have := norm_sub_le (L + ξ) L
      rw [add_sub_cancel_left] at this
      linarith
    have h13 : |(A *ᵥ ξ) ⬝ᵥ v| ≤ (∑ i, ∑ j, |A i j|) * ((K + ‖L‖) * ‖v‖) := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((norm_le_pi_norm ξ j).trans h12)
        (norm_le_pi_norm v i) (abs_nonneg _) ((norm_nonneg ξ).trans h12)) (abs_nonneg _)
    have h14 := mul_le_mul_of_nonneg_left ((neg_abs_le _).trans' (neg_le_neg h13)) h11.le
    have h15 := mul_le_mul_of_nonneg_right h8.le (mul_nonneg h11.le (Real.sqrt_nonneg (v ⬝ᵥ v)))
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith

/-- The components of the one-form are smooth. -/
theorem ExactField.contMDiff_form (F : ExactField o) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => F.form y fun _ => F.frame k y :=
  contMDiff_pi_space.2 (VortexSurface.contMDiff_apply_frame F.isFrame F.isSmoothForm)

/-- A field at rest. -/
theorem ExactField.HasMildZeros.isGrowing {F : ExactField o} (hF : F.HasMildZeros) :
    IsGrowing (fun _ => F) 0 where
  contMDiff_frame i j := (contMDiff_frameMatrix F.isFrame F.isFrame i j).comp contMDiff_snd
  contMDiff_form i := (contMDiff_pi_space.1 F.contMDiff_form i).comp contMDiff_snd
  hasMildZeros := hF
  eventually_eq x hx := ⟨fun _ => 1, .of_forall fun y s => ⟨rfl, fun i => (one_smul _ _).symm⟩⟩
  density_pos s x hx := hF.density_pos x hx
  continuous_rate := continuous_const
  deriv_mem_Icc s x := by simp

variable [CompactSpace M]

/-- A field with mild zeros is small on small sets only. -/
theorem ExactField.HasMildZeros.exists_volume_le_sq [MeasurableSpace M] [BorelSpace M]
    {F : ExactField o} (hF : F.HasMildZeros) : ∃ C, ∀ ε > 0,
      (frameVolume F.frame).real {y | √(F.field y ⬝ᵥ F.field y) ≤ ε} ≤ C * ε ^ 2 := by
  borelize M
  obtain ⟨C, p, hp, hC⟩ := hF.exists_volume_le
  have := isFiniteMeasure_frameVolume F.isFrame
  set V := (frameVolume F.frame).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨|C| + V, fun ε hε => ?_⟩
  rcases le_total ε 1 with h | h
  · rw [← Real.rpow_two]
    exact (hC ε hε).trans (mul_le_mul (by linarith [le_abs_self C])
      (Real.rpow_le_rpow_of_exponent_ge hε h hp.le) (by positivity) (by positivity))
  · exact (measureReal_mono (subset_univ _)).trans ((le_add_of_nonneg_left (abs_nonneg C)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)))

/-- **The zeros of a growing path are mild at all times**, with one constant for a compact set of
times: the fields are bounded below by the first one, and up to exact forms with bounded differences
the one-forms are nearly as large on the fields as a multiple of their length. -/
theorem IsGrowing.exists_energy (hF : IsGrowing F m)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ K c : ℝ, 0 < c ∧ (∀ t ∈ I, ∀ x,
      c * √((F 0).field x ⬝ᵥ (F 0).field x) ≤ √((F t).field x ⬝ᵥ (F t).field x)) ∧
      ∀ ε > 0, ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ t ∈ I, ∀ x,
        let l (i : Fin 3) : ℝ := (F t).form x (fun _ => (F t).frame i x) +
          frameDeriv (F t).frame i g x
        ‖l‖ ≤ K ∧ c * √((F t).field x ⬝ᵥ (F t).field x) - ε ≤ l ⬝ᵥ (F t).field x := by
  obtain ⟨K, k, hk, h⟩ := hF.hasMildZeros.exists_energy
  have h1 := (hI.prod isCompact_univ).eventually_forall_of_forall_eventually
    (P := fun κ q => 0 < κ → IsFactor F K k κ q) fun q _ => eventually_isFactor hF K hk q.1 q.2
  obtain ⟨κ, h2, hκ⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  replace hκ : 0 < κ := hκ
  -- the components of the derivative
  have h3 {g : M → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (t : ℝ) (x : M) (i : Fin 3) :
      frameDeriv (F t).frame i (κ • g) x = (κ • (frameMatrix (F 0).isFrame (F t).frame x *ᵥ
        fun j => frameDeriv (F 0).frame j g x)) i := by
    rw [MonopoleFloer.frameDeriv_const_smul i κ (hg.mdifferentiableAt (by simp)),
      frameDeriv_eq_sum_frameMatrix_smul (F 0).isFrame]
    rfl
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun (x : M) (i : Fin 3) =>
    (F 0).form x fun _ => (F 0).frame i x)
      (hF.isSmoothFunctionFamily_form.contMDiff 0).continuous.continuousOn
  have h4 : Continuous fun p : (ℝ × M) × (Fin 3 → ℝ) =>
      (fun i => (F p.1.1).form p.1.2 fun _ => (F p.1.1).frame i p.1.2) +
        κ • (frameMatrix (F 0).isFrame (F p.1.1).frame p.1.2 *ᵥ p.2) :=
    (hF.isSmoothFunctionFamily_form.continuous.comp continuous_fst).add
      (((continuous_matrix fun i j => (hF.contMDiff_frame i j).continuous.comp
        continuous_fst).matrix_mulVec continuous_snd).const_smul κ)
  obtain ⟨B', hB'⟩ := ((hI.prod isCompact_univ).prod
    (isCompact_closedBall 0 (K + B))).exists_bound_of_continuousOn h4.continuousOn
  refine ⟨B', min κ (κ ^ 2), by positivity, fun t ht x => ?_, fun ε hε => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (h2 (t, x) ⟨ht, trivial⟩ hκ).1
  obtain ⟨f, hf, h5⟩ := h ε hε
  refine ⟨κ • f, (κ • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf, fun t ht x => ?_⟩
  simp only [h3 hf]
  set L : Fin 3 → ℝ := fun i => (F 0).form x fun _ => (F 0).frame i x
  set ξ : Fin 3 → ℝ := fun i => frameDeriv (F 0).frame i f x
  have h6 (v : Fin 3 → ℝ) := (F 0).form_add_mfderiv f x v
  have h7 : ‖L + ξ‖ ≤ K := by
    refine (pi_norm_le_iff_of_nonempty _).2 fun i => ?_
    have h8 := (congrArg abs (h6 (Pi.single i 1))).symm.trans_le (h5 x (Pi.single i 1) (by simp)).1
    rwa [dotProduct_single_one] at h8
  have h8 := (h2 (t, x) ⟨ht, trivial⟩ hκ).2 ξ ε hε.le h7 ((h5 x 0 (by simp)).2.trans_eq (h6 _))
  have h9 : ξ ∈ Metric.closedBall 0 (K + B) := by
    have h10 := norm_sub_le (L + ξ) L
    rw [add_sub_cancel_left] at h10
    rw [mem_closedBall_zero_iff]
    exact h10.trans (add_le_add h7 (hB x trivial))
  exact ⟨hB' ((t, x), ξ) ⟨⟨ht, trivial⟩, h9⟩, h8.trans' (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)) _)⟩

/-- **The sets on which the fields of a growing path are small** are small, with one constant for a
compact set of times. -/
theorem IsGrowing.exists_volume_le [MeasurableSpace M] [BorelSpace M] (hF : IsGrowing F m)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ C p : ℝ, 2 < p ∧ ∀ t ∈ I, ∀ ε > 0, (frameVolume (F t).frame).real
      {x | √((F t).field x ⬝ᵥ (F t).field x) ≤ ε} ≤ C * ε ^ p := by
  borelize M
  obtain ⟨-, c, hc0, h1, -⟩ := hF.exists_energy hI
  obtain ⟨C, p, hp, hC⟩ := hF.hasMildZeros.exists_volume_le
  have h2 : Continuous fun p : ℝ × M => frameRatio (F 0).isFrame (F p.1).frame p.2 :=
    (Continuous.matrix_det (continuous_matrix fun i j =>
      (hF.contMDiff_frame i j).continuous)).abs.inv₀ fun p =>
        abs_ne_zero.2 (isUnit_det_frameMatrix (F 0).isFrame (F p.1).isFrame p.2).ne_zero
  obtain ⟨B, hB⟩ := (hI.prod isCompact_univ).exists_bound_of_continuousOn h2.continuousOn
  have := isFiniteMeasure_frameVolume (F 0).isFrame
  have h3 (t : ℝ) (ht : t ∈ I) (S : Set M) :
      (frameVolume (F t).frame).real S ≤ |B| * (frameVolume (F 0).frame).real S := by
    rw [← ENNReal.toReal_ofReal (abs_nonneg B), Measure.real, Measure.real, ← ENNReal.toReal_mul,
      frameVolume_eq_withDensity_frameRatio (F 0).isFrame (F t).isFrame, withDensity_apply' _ S,
      ← setLIntegral_const]
    refine ENNReal.toReal_mono (by rw [setLIntegral_const]; finiteness)
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self _).trans ((hB (t, x) ⟨ht, trivial⟩).trans (le_abs_self B))
  refine ⟨|B| * (C / c ^ p), p, hp, fun t ht ε hε => (h3 t ht _).trans ?_⟩
  rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc, ← Real.div_rpow (le_of_lt hε) hc0.le]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono fun x hx => ?_).trans (hC _ (div_pos hε hc0)))
    (abs_nonneg B)
  exact (le_div_iff₀' hc0).2 ((h1 t ht x).trans hx)

/-- **The zeros of a growing path are mild** at all times. -/
theorem IsGrowing.hasMildZeros_apply (hF : IsGrowing F m) (t : ℝ) : (F t).HasMildZeros := by
  borelize M
  have h1 {x : M} (hx : (F t).field x = 0) : (F 0).field x = 0 := by
    by_contra h
    have h1 := hF.density_pos t x h
    rw [ExactField.density_eq_dotProduct, hx, dotProduct_zero] at h1
    exact h1.false
  refine ⟨fun x hx => hF.density_pos t x fun h => hx ?_, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨μ, -, -, h2⟩ := hF.exists_eventually_eq h
    rw [(h2.self_of_nhds t).2.2, h, smul_zero]
  · obtain ⟨μ, -, -, h⟩ := hF.exists_eventually_eq (h1 hx)
    rw [(h.self_of_nhds t).1, hF.hasMildZeros.form_eq_zero x (h1 hx)]
  · obtain ⟨C, p, hp, hC⟩ := hF.exists_volume_le (isCompact_singleton (x := t))
    exact ⟨C, p, hp, hC t rfl⟩
  · obtain ⟨K, c, hc, -, h⟩ := hF.exists_energy (isCompact_singleton (x := t))
    refine ⟨3 * K, c, hc, fun ε hε => ?_⟩
    obtain ⟨g, hg, h2⟩ := h ε hε
    refine ⟨g, hg, fun x v hv => ⟨?_, (h2 t rfl x).2.trans_eq ((F t).form_add_mfderiv g x _).symm⟩⟩
    refine (congrArg abs ((F t).form_add_mfderiv g x v)).trans_le
      ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ K fun i _ => ?_).trans_eq (by simp)))
    have h3 : |v i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2
      ((Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)).trans hv)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans
      ((norm_le_pi_norm _ i).trans (h2 t rfl x).1)

end SeibergWitten.HeegaardPlug
