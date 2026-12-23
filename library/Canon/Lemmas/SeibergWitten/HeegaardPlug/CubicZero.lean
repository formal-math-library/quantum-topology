/-
Zeros of exact fields in normal form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current

/-!
# Cubic zeros

Near the zeros of a handle the field is of the third order in one direction. On the way to linear
zeros we meet fields with a linear and a cubic part. They take each small value once, and their
determinant does not change its sign.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.IsCubicZero`: these zeros.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsCubicZero.isSimpleZero`: they are simple.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.isSimpleZero`: linear zeros are simple.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- In the coordinates `f` near the zero `f 0` the metric is flat, up to the factor `ρ` for lengths,
and the field is `σ` times `(k, (1 - k') y, -z)` with `k = a x + c x ^ 3`. -/
structure ExactField.IsCubicZero (G : ExactField o) (σ ρ a c : ℝ)
    (f : OpenPartialHomeomorph (ℂ × ℝ) M) : Prop where
  isSmoothChart : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f
  zero_mem : 0 ∈ f.source
  mfderiv_apply (p : ℂ × ℝ) (hp : p ∈ f.source) (v : ℂ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v = G.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f p)
  field_apply (p : ℂ × ℝ) (hp : p ∈ f.source) : G.field (f p) =
    σ • ![a * p.1.re + c * p.1.re ^ 3, (1 - a - 3 * c * p.1.re ^ 2) * p.1.im, -p.2]

/-- The field near a cubic zero. -/
private def cubicField (σ a c : ℝ) (p : ℂ × ℝ) : Fin 3 → ℝ :=
  σ • ![a * p.1.re + c * p.1.re ^ 3, (1 - a - 3 * c * p.1.re ^ 2) * p.1.im, -p.2]

/-- The derivatives of the field near a cubic zero. -/
private theorem fderiv_cubicField (σ a c : ℝ) (p v : ℂ × ℝ) :
    DifferentiableAt ℝ (cubicField σ a c) p ∧ fderiv ℝ (cubicField σ a c) p v =
      σ • ![(a + 3 * c * p.1.re ^ 2) * v.1.re,
        (1 - a - 3 * c * p.1.re ^ 2) * v.1.im - 6 * c * p.1.re * p.1.im * v.1.re, -v.2] := by
  have h0 : DifferentiableAt ℝ (cubicField σ a c) p := by
    refine (differentiableAt_pi.2 fun k => ?_).const_smul σ
    have h1 := (Complex.reCLM.comp (.fst ℝ ℂ ℝ)).differentiableAt (x := p)
    have h2 := (Complex.imCLM.comp (.fst ℝ ℂ ℝ)).differentiableAt (x := p)
    fin_cases k
    · exact (h1.const_mul a).add ((h1.pow 3).const_mul c)
    · exact (((h1.pow 2).const_mul (3 * c)).const_sub (1 - a)).mul h2
    · exact differentiableAt_snd.neg
  refine ⟨h0, h0.lineDeriv_eq_fderiv.symm.trans (HasDerivAt.deriv ?_)⟩
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have h2 : HasDerivAt (fun t : ℝ => (p + t • v).1.re) v.1.re 0 :=
    (Complex.reCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun t : ℝ => (p + t • v).1.im) v.1.im 0 :=
    (Complex.imCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1
  refine (hasDerivAt_pi.2 fun k => ?_).const_smul σ
  fin_cases k
  · refine ((h2.const_mul a).add ((h2.pow 3).const_mul c)).congr_deriv ?_
    simp
    ring
  · refine ((((h2.pow 2).const_mul (3 * c)).const_sub (1 - a)).mul h3).congr_deriv ?_
    simp
    ring
  · exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 h1).neg

private theorem strictMono_cubic {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : 0 < a + c) :
    StrictMono fun x : ℝ => a * x + c * x ^ 3 := by
  have h1 : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)
  rcases ha.eq_or_lt with rfl | ha
  · simpa using h1.const_mul (by linarith : 0 < c)
  · exact (strictMono_id.const_mul ha).add_monotone (h1.monotone.const_mul hc)

/-- A cubic field takes each small value. -/
private theorem nhds_zero_le_map_cubicField {σ a c : ℝ} (hσ : σ ≠ 0) (ha : 0 ≤ a) (ha1 : a < 1)
    (hc : 0 ≤ c) (hac : 0 < a + c) : 𝓝 0 ≤ map (cubicField σ a c) (𝓝 0) := by
  have h2 : Function.Surjective fun x : ℝ => a * x + c * x ^ 3 := fun w => by
    set y := |w| / (a + c) + 1
    have hy : 1 ≤ y := le_add_of_nonneg_left (by positivity)
    have h3 : |w| ≤ a * y + c * y ^ 3 := by
      calc |w| = (a + c) * (|w| / (a + c)) := by field_simp
        _ ≤ (a + c) * y := by gcongr; exact le_add_of_nonneg_right zero_le_one
        _ = a * y + c * y := add_mul a c y
        _ ≤ _ := by
          gcongr
          exact le_self_pow₀ hy three_ne_zero
    refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨-y, ?_⟩
      ⟨y, (le_abs_self w).trans h3⟩
    rw [Odd.neg_pow (by decide)]
    linarith [neg_abs_le w]
  set e := (strictMono_cubic ha hc hac).orderIsoOfSurjective _ h2
  have he (x : ℝ) : a * e.symm x + c * e.symm x ^ 3 = x := e.apply_symm_apply x
  have he0 : e.symm 0 = 0 := by
    rw [OrderIso.symm_apply_eq]
    exact (by simp : (0 : ℝ) = a * 0 + c * 0 ^ 3)
  have hx : ContinuousAt (fun w : Fin 3 → ℝ => e.symm (w 0 / σ)) 0 :=
    (e.symm.continuous.comp (by fun_prop : Continuous fun w : Fin 3 → ℝ => w 0 / σ)).continuousAt
  have hd : ContinuousAt (fun w : Fin 3 → ℝ => 1 - a - 3 * c * e.symm (w 0 / σ) ^ 2) 0 :=
    ((hx.pow 2).const_mul (3 * c)).const_sub (1 - a)
  have hd0 : 1 - a - 3 * c * e.symm ((0 : Fin 3 → ℝ) 0 / σ) ^ 2 ≠ 0 := by
    simpa [he0] using (sub_pos.2 ha1).ne'
  let h (w : Fin 3 → ℝ) : ℂ × ℝ := (Complex.equivRealProdCLM.symm (e.symm (w 0 / σ),
    w 1 / σ / (1 - a - 3 * c * e.symm (w 0 / σ) ^ 2)), -(w 2 / σ))
  have hh : ContinuousAt h 0 :=
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hx.prodMk (.div
      (Continuous.continuousAt (by fun_prop)) hd hd0))).prodMk
        (Continuous.continuousAt (by fun_prop))
  have h3 : ∀ᶠ w : Fin 3 → ℝ in 𝓝 0, cubicField σ a c (h w) = w := by
    filter_upwards [hd.eventually_ne hd0] with w hw
    ext k
    fin_cases k <;> simp [cubicField, h, he] <;> field_simp
  have h0 : h 0 = 0 := by simp [h, he0]
  calc 𝓝 0 = map (fun w => cubicField σ a c (h w)) (𝓝 0) := by rw [map_congr h3, map_id']
    _ = map (cubicField σ a c) (map h (𝓝 0)) := map_map.symm
    _ ≤ _ := map_mono (h0 ▸ hh : Tendsto h (𝓝 0) (𝓝 0))

/-- **Cubic zeros are simple.** -/
theorem ExactField.IsCubicZero.isSimpleZero {G : ExactField o} {σ ρ a c : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : G.IsCubicZero σ ρ a c f) (hσ : σ ≠ 0) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hc : 0 ≤ c) (hac : 0 < a + c) :
    G.IsSimpleZero (SignType.sign (-σ)) (f 0) := by
  have hU : IsOpen {p : ℂ × ℝ | 0 < 1 - a - 3 * c * p.1.re ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  let f' := f.restrOpen _ hU
  have hf' : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f' :=
    ⟨hf.isSmoothChart.contMDiffOn.mono inter_subset_left,
      hf.isSmoothChart.contMDiffOn_symm.mono inter_subset_left⟩
  have h0 : 0 ∈ f'.source := ⟨hf.zero_mem, by simpa using ha1⟩
  have hN (p) (hp : p ∈ f'.source) : G.field (f' p) = cubicField σ a c p := hf.field_apply p hp.1
  refine ⟨(hN 0 h0).trans (by ext k; fin_cases k <;> simp [cubicField]), ?_, f', ρ, hf', h0, rfl,
    hρ, fun x hx y hy hxy => ?_, fun p hp => ⟨?_, hf.mfderiv_apply p hp.1⟩⟩
  · have h1 : G.field ∘ f' =ᶠ[𝓝 0] cubicField σ a c :=
      mem_of_superset (f'.open_source.mem_nhds h0) fun p hp => hN p hp
    rw [show f 0 = f' 0 from rfl, ← f'.map_nhds_eq h0, map_map, map_congr h1]
    exact nhds_zero_le_map_cubicField hσ ha ha1 hc hac
  · obtain ⟨p, hp, rfl⟩ := f'.image_source_eq_target ▸ hx
    obtain ⟨q, hq, rfl⟩ := f'.image_source_eq_target ▸ hy
    rw [hN p hp, hN q hq, cubicField, cubicField, smul_right_inj hσ] at hxy
    have h1 : p.1.re = q.1.re := (strictMono_cubic ha hc hac).injective (congrFun hxy 0)
    have h2 : (1 - a - 3 * c * p.1.re ^ 2) * p.1.im = (1 - a - 3 * c * q.1.re ^ 2) * q.1.im :=
      congrFun hxy 1
    rw [h1] at h2
    exact congrArg f' (Prod.ext (Complex.ext h1 (mul_left_cancel₀ (ne_of_gt hq.2) h2))
      (neg_injective (congrFun hxy 2)))
  · have h1 : HasFDerivAt (fun p => G.field (f' p)) (fderiv ℝ (cubicField σ a c) p) p :=
      (fderiv_cubicField σ a c p 0).1.hasFDerivAt.congr_of_eventuallyEq
        (mem_of_superset (f'.open_source.mem_nhds hp) fun q hq => hN q hq)
    have h5 : (Matrix.of fun i => frameDeriv G.frame i G.field (f' p)).det =
        -σ * (σ ^ 2 * ρ⁻¹ ^ 3 * (a + 3 * c * p.1.re ^ 2) * (1 - a - 3 * c * p.1.re ^ 2)) := by
      simp only [ExactField.frameDeriv_field_eq hf' hρ.ne' hp (hf.mfderiv_apply p hp.1) h1,
        fderiv_cubicField]
      rw [Matrix.det_fin_three]
      simp
      ring
    have h6 : 0 < 1 - a - 3 * c * p.1.re ^ 2 := hp.2
    rw [h5, ← mul_assoc, sign_mul_self]
    positivity

/-- Flat zeros are simple. -/
theorem ExactField.IsFlatZero.isSimpleZero {G : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : G.IsFlatZero σ ρ f) (hρ : 0 < ρ) (hσ : σ ≠ 0) :
    G.IsSimpleZero (SignType.sign (-σ)) (f 0) := by
  have h1 : G.IsCubicZero σ ρ (1 / 2) 0 f := ⟨hf.isSmoothChart, by simp [hf.source_eq],
    hf.mfderiv_apply, fun p hp => (hf.field_apply p hp).trans (by
      ext k
      fin_cases k <;> simp <;> ring)⟩
  exact h1.isSimpleZero hσ hρ (by norm_num) (by norm_num) le_rfl (by norm_num)

end SeibergWitten.HeegaardPlug
