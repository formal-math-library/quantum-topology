/-
Smooth curl free fields and harmonic functions on the flat torus.
-/
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.SeibergWitten.SpinRotation

/-!
# Smooth curl free fields and harmonic functions on the flat torus

On the flat torus with its coordinate frame a smooth field `b` with symmetric derivatives and
with vanishing integrals is the gradient of a smooth function, and a smooth harmonic function
is constant.

* `Manifold.FlatTorus.exists_frameDeriv_eq`: the primitive.
* `Manifold.FlatTorus.frameDeriv_eq_zero_of_laplace_eq_zero`: harmonic functions have zero
  gradient.
* `Manifold.FlatTorus.eq_const_of_frameDeriv_eq_zero`: zero gradient means constant.
* `Manifold.FlatTorus.eq_zero_of_integral_eq_zero`: a non-negative continuous function with
  integral zero vanishes.
-/

open scoped Manifold ContDiff
open MeasureTheory

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function on the torus pulls back to a smooth function. -/
theorem contDiff_comp_proj_of_contMDiff {f : FlatTorus d → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f) : ContDiff ℝ ∞ (f ∘ proj) :=
  (contMDiff_iff_contDiff_comp_proj f).1 hf

/-- The derivative of a smooth function along a coordinate field is smooth. -/
theorem contMDiff_frameDeriv_torusFrame {f : FlatTorus d → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f) (i : Fin d) :
    ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ (frameDeriv torusFrame i f) := by
  rw [contMDiff_iff_contDiff_comp_proj]
  have h : frameDeriv torusFrame i f ∘ proj =
      fun x => fderiv ℝ (f ∘ proj) x (EuclideanSpace.single i 1) :=
    funext fun x => frameDeriv_torusFrame_proj i f x
  rw [h]
  exact ((contDiff_comp_proj_of_contMDiff hf).fderiv_right (by simp)).clm_apply contDiff_const

/-- A function with vanishing derivatives along the coordinate fields is constant. -/
theorem eq_const_of_frameDeriv_eq_zero {f : FlatTorus d → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f) (h : ∀ i q, frameDeriv torusFrame i f q = 0)
    (q q' : FlatTorus d) : f q = f q' := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨y, rfl⟩ := proj_surjective q'
  refine is_const_of_fderiv_eq_zero (f := f ∘ proj)
    ((contDiff_comp_proj_of_contMDiff hf).differentiable (by simp)) (fun z => ?_) x y
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)
  have := h i (proj z)
  rw [frameDeriv_torusFrame_proj] at this
  simpa using this

/-- A continuous non-negative function on the torus with integral zero vanishes. -/
theorem eq_zero_of_integral_eq_zero {g : FlatTorus d → ℝ} (hg : Continuous g)
    (h0 : ∀ q, 0 ≤ g q) (h : ∫ q, g q ∂haar d = 0) (q : FlatTorus d) : g q = 0 := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  set m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => 1 / 2 with hm
  set g' : FlatTorus d → ℝ := fun q => g (proj (x - m) + q) with hg'
  have hg'c : Continuous g' := hg.comp (continuous_const_add _)
  have h' : ∫ q, g' q ∂haar d = 0 := (integral_add_left_haar g (proj (x - m))).trans h
  have hcont : Continuous (g' ∘ proj) := hg'c.comp continuous_proj
  rw [integral_haar_eq_integral_unitBox hg'c.aestronglyMeasurable] at h'
  have hbox : IsFiniteMeasure (volume.restrict (unitBox d)) :=
    ⟨by
      have := isProbabilityMeasure_haar (d := d)
      rw [← map_proj_restrict_unitBox] at this
      have h1 := this.measure_univ
      rw [Measure.map_apply continuous_proj.measurable MeasurableSet.univ,
        Set.preimage_univ] at h1
      simp [h1]⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous hg'c
  have hint : Integrable (g' ∘ proj) (volume.restrict (unitBox d)) :=
    Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun z => hC _)
  have hae : g' ∘ proj =ᵐ[volume.restrict (unitBox d)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => h0 _) hint).1 h'
  set U : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1} with hU
  have hUo : IsOpen U := by
    rw [hU, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hUb : U ⊆ unitBox d := fun z hz i => ⟨(hz i).1.le, (hz i).2⟩
  have hEq : Set.EqOn (g' ∘ proj) 0 U :=
    Measure.eqOn_open_of_ae_eq (hae.filter_mono (ae_mono (Measure.restrict_mono hUb le_rfl)))
      hUo hcont.continuousOn continuousOn_const
  have hmU : m ∈ U := fun i => by constructor <;> norm_num [hm]
  have h1 := hEq hmU
  simpa [hg', ← proj_add] using h1

/-- The integral over the torus of a derivative along a coordinate field of a smooth function
vanishes. -/
theorem integral_frameDeriv_eq_zero {f : FlatTorus d → V} [CompleteSpace V]
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f) (i : Fin d) :
    ∫ q, frameDeriv torusFrame i f q ∂haar d = 0 :=
  integral_frameDeriv_torusFrame ((contDiff_comp_proj_of_contMDiff hf).of_le (by simp)) i

/-- A smooth harmonic function on the torus has zero gradient. -/
theorem frameDeriv_eq_zero_of_laplace_eq_zero {f : FlatTorus d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f)
    (h : ∀ q, ∑ i, frameDeriv torusFrame i (frameDeriv torusFrame i f) q = 0)
    (i : Fin d) (q : FlatTorus d) : frameDeriv torusFrame i f q = 0 := by
  have h1 : ∀ j q, frameDeriv torusFrame j (fun p => f p * frameDeriv torusFrame j f p) q =
      frameDeriv torusFrame j f q ^ 2 +
        f q * frameDeriv torusFrame j (frameDeriv torusFrame j f) q := fun j q => by
    rw [frameDeriv_torusFrame_mul
      ((contDiff_comp_proj_of_contMDiff hf).of_le (by simp))
      ((contDiff_comp_proj_of_contMDiff (contMDiff_frameDeriv_torusFrame hf j)).of_le (by simp))]
    ring
  have hc : ∀ j, Continuous fun q => frameDeriv torusFrame j f q :=
    fun j => (contMDiff_frameDeriv_torusFrame hf j).continuous
  have hi : ∀ j, Integrable (fun q => frameDeriv torusFrame j
      (fun p => f p * frameDeriv torusFrame j f p) q) (haar d) := fun j =>
    (memLp_haar_of_continuous (contMDiff_frameDeriv_torusFrame
      (hf.mul (contMDiff_frameDeriv_torusFrame hf j)) j).continuous 1).integrable le_rfl
  have h2 : ∫ q, ∑ j, frameDeriv torusFrame j f q ^ 2 ∂haar d = 0 := by
    have e : (fun q => ∑ j, frameDeriv torusFrame j f q ^ 2) = fun q =>
        ∑ j, frameDeriv torusFrame j (fun p => f p * frameDeriv torusFrame j f p) q := by
      funext q
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, h q, mul_zero, add_zero]
    rw [e, integral_finsetSum _ fun j _ => hi j]
    exact Finset.sum_eq_zero fun j _ =>
      integral_frameDeriv_eq_zero (hf.mul (contMDiff_frameDeriv_torusFrame hf j)) j
  have h3 := eq_zero_of_integral_eq_zero
    (g := fun q => ∑ j, frameDeriv torusFrame j f q ^ 2) (by fun_prop)
    (fun q => Finset.sum_nonneg fun j _ => sq_nonneg _) h2 q
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 i (Finset.mem_univ i))

/-- A smooth field on the torus with symmetric derivatives and vanishing integrals is the
gradient of a smooth function. -/
theorem exists_frameDeriv_eq {b : FlatTorus d → Fin d → ℝ}
    (hb : ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun q => b q j)
    (hsymm : ∀ i j q, frameDeriv torusFrame i (fun p => b p j) q =
      frameDeriv torusFrame j (fun p => b p i) q)
    (hmean : ∀ j, ∫ q, b q j ∂haar d = 0) :
    ∃ h : FlatTorus d → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ h ∧
      ∀ i q, frameDeriv torusFrame i h q = b q i := by
  set s : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1 with hs
  set B : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j z => b (proj z) j with hB
  have hBs : ∀ j, ContDiff ℝ ∞ (B j) := fun j => contDiff_comp_proj_of_contMDiff (hb j)
  set σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun z => ∑ j, B j z • EuclideanSpace.proj j with hσdef
  have hσ : ContDiff ℝ ∞ σ := ContDiff.sum fun j _ => (hBs j).smul contDiff_const
  have hder : ∀ z x y, fderiv ℝ σ z x y =
      ∑ i, ∑ j, x i * y j * fderiv ℝ (B j) z (s i) := by
    intro z x y
    have hd : HasFDerivAt σ
        (∑ j, (fderiv ℝ (B j) z).smulRight (EuclideanSpace.proj j : _ →L[ℝ] ℝ)) z :=
      HasFDerivAt.fun_sum fun j _ =>
        (((hBs j).differentiable (by simp)) z).hasFDerivAt.smul_const
          (F := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (EuclideanSpace.proj j)
    rw [hd.fderiv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [clm_apply_eq_sum (fderiv ℝ (B j) z) x]
    simp only [hs, smul_eq_mul, Finset.sum_mul, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨F, hFs, hFd⟩ := hσ.exists_fderiv_eq_of_symmetric fun z x y => by
    rw [hder, hder, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : fderiv ℝ (B i) z (s j) = fderiv ℝ (B j) z (s i) := by
      have := hsymm j i (proj z)
      rw [frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj] at this
      exact this
    rw [h1]
    ring
  have hFdiff : Differentiable ℝ F := hFs.differentiable (by simp)
  set c : Fin d → ℝ := fun i => F (s i) - F 0 with hc
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ i, c i • EuclideanSpace.proj i with hL
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => F x - L x with hg
  have hLs : ∀ i, L (s i) = c i := fun i => by
    simp [hL, hs, Finset.sum_ite_eq', PiLp.single_apply]
  have hper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), g (x + s i) = g x := by
    intro i x
    have h1 := hFdiff.apply_add_sub_eq_of_fderiv_eq (n := s i) (fun z => by
      simp only [hFd, hσdef, hB, hs, proj_add_single_one]) x
    simp only [hg, map_add, hLs, hc]
    linarith
  set f : FlatTorus d → ℝ := fun q => g (lift q) with hfdef
  have hfg : f ∘ proj = g := funext fun z =>
    eq_of_proj_eq_of_forall_add_single hper (proj_lift (proj z))
  have hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f := by
    rw [contMDiff_iff_contDiff_comp_proj, hfg]
    exact hFs.sub L.contDiff
  have hd : ∀ i q, frameDeriv torusFrame i f q = b q i - c i := by
    intro i q
    obtain ⟨z, rfl⟩ := proj_surjective q
    rw [frameDeriv_torusFrame_proj, hfg, hg, fderiv_fun_sub (hFdiff z) L.differentiableAt,
      hFd, L.fderiv, sub_apply, hLs]
    simp [hσdef, hB, PiLp.single_apply, Finset.sum_ite_eq']
  have hc0 : ∀ i, c i = 0 := by
    intro i
    have h1 := integral_frameDeriv_eq_zero hf i
    have hint : Integrable (fun q => b q i) (haar d) :=
      (memLp_haar_of_continuous (hb i).continuous 1).integrable le_rfl
    simp only [hd, integral_sub hint (integrable_const _), hmean i, integral_const,
      probReal_univ, one_smul, zero_sub, neg_eq_zero] at h1
    exact h1
  exact ⟨f, hf, fun i q => by rw [hd, hc0, sub_zero]⟩

end Manifold.FlatTorus
