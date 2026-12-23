/-
Holomorphic open embeddings and the dilatation of composite maps.
-/
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin

/-!
# Holomorphic open embeddings and dilatation

An open holomorphic embedding of Riemann surfaces has a holomorphic inverse on its image, so it
has dilatation zero, and composing with it keeps a bound on the dilatation.  In general the bounds
`ε` and `δ` of two maps give the bound `(ε + δ) / (1 - ε δ)` for the composite.

## Main results

* `exists_biholomorph_of_bijective`: a bijective one is a biholomorphism.
* `HasDilatationLE.comp`, `hasDilatationLE_of_isOpenEmbedding`.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- A real linear map of the plane with the sums `L 1 ∓ i L i` as coefficients. -/
theorem two_mul_apply_eq (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    2 * L v = (L 1 - Complex.I * L Complex.I) * v +
      (L 1 + Complex.I * L Complex.I) * conj v := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  conv_rhs => rw [hv]
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]
  linear_combination (2 * (v.im : ℂ) * L Complex.I) * Complex.I_mul_I

/-- A bound on the dilatation at some point is not negative. -/
theorem HasDilatationLE.nonneg {h : X → Y} {K : Set X} {ε : ℝ} (hh : HasDilatationLE h K ε)
    (hK : K.Nonempty) : 0 ≤ ε := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x := ⟨_, rfl⟩
  obtain ⟨hb, hle⟩ := hh x hx L hL
  by_contra hε
  have h0 : L 1 - Complex.I * L Complex.I = 0 := by
    rw [← norm_le_zero_iff]
    nlinarith [norm_nonneg (L 1 + Complex.I * L Complex.I), not_le.1 hε]
  have h1 : L 1 + Complex.I * L Complex.I = 0 := by
    rw [h0, norm_zero, mul_zero] at hle
    exact norm_le_zero_iff.1 hle
  have h2 := two_mul_apply_eq L 1
  rw [h0, h1, zero_mul, zero_mul, zero_add, mul_eq_zero] at h2
  exact one_ne_zero (hb.1 ((h2.resolve_left two_ne_zero).trans (map_zero L).symm))

/-- **Dilatations compose**: bounds `ε` and `δ` give `(ε + δ) / (1 - ε δ)`. -/
theorem HasDilatationLE.comp {k : Y → Z} {h : X → Y} {K : Set X} {ε δ : ℝ}
    (hk : HasDilatationLE k (h '' K) δ) (hh : HasDilatationLE h K ε)
    (dh : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x)
    (dk : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (h x)) (hεδ : ε * δ < 1) :
    HasDilatationLE (k ∘ h) K ((ε + δ) / (1 - ε * δ)) := by
  intro x hx L hL
  have hε := hh.nonneg ⟨x, hx⟩
  have hδ := hk.nonneg ⟨h x, mem_image_of_mem h hx⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ →L[ℝ] ℂ, P = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ →L[ℝ] ℂ, Q = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (h x) := ⟨_, rfl⟩
  obtain ⟨bP, nP⟩ := hh x hx P hP
  obtain ⟨bQ, nQ⟩ := hk (h x) (mem_image_of_mem h hx) Q hQ
  obtain rfl : L = Q.comp P := by rw [hL, hP, hQ]; exact mfderiv_comp x (dk x hx) (dh x hx)
  refine ⟨bQ.comp bP, ?_⟩
  set p := P 1 - Complex.I * P Complex.I
  set q := P 1 + Complex.I * P Complex.I
  set p' := Q 1 - Complex.I * Q Complex.I
  set q' := Q 1 + Complex.I * Q Complex.I
  have h1 := two_mul_apply_eq Q (P 1)
  have hI := two_mul_apply_eq Q (P Complex.I)
  have e1 : 2 * ((Q.comp P) 1 + Complex.I * (Q.comp P) Complex.I) = p' * q + q' * conj p := by
    simp only [ContinuousLinearMap.comp_apply, p, q, map_sub, map_mul, Complex.conj_I]
    linear_combination h1 + Complex.I * hI
  have e2 : 2 * ((Q.comp P) 1 - Complex.I * (Q.comp P) Complex.I) = p' * p + q' * conj q := by
    simp only [ContinuousLinearMap.comp_apply, p, q, map_add, map_mul, Complex.conj_I]
    linear_combination h1 - Complex.I * hI
  refine le_of_mul_le_mul_left (a := ‖(2 : ℂ)‖) ?_ (norm_pos_iff.2 two_ne_zero)
  rw [mul_left_comm, ← norm_mul, ← norm_mul, e1, e2, div_mul_eq_mul_div,
    le_div_iff₀ (by linarith)]
  have n1 := norm_add_le (p' * q) (q' * conj p)
  have n2 := norm_sub_le_norm_add (p' * p) (q' * conj q)
  simp only [norm_mul, Complex.norm_conj] at n1 n2
  have a1 := mul_le_mul_of_nonneg_left nP (norm_nonneg p')
  have a2 := mul_le_mul_of_nonneg_right nQ (norm_nonneg p)
  have a3 := mul_le_mul nQ nP (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))
  nlinarith [norm_nonneg (p' * p + q' * conj q), mul_nonneg (norm_nonneg p') (norm_nonneg p)]

variable [RiemannSurface X] [RiemannSurface Y]

/-- A holomorphic open embedding has a holomorphic inverse on its image. -/
theorem mdifferentiableOn_invFun [Nonempty X] {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (he : IsOpenEmbedding f) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (invFun f) (range f) := by
  refine RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ he.isOpen_range
    hf.mdifferentiableOn ?_ ⟨fun x _ => leftInverse_invFun he.injective x,
      fun y ⟨x, hx⟩ => invFun_eq ⟨x, hx⟩⟩ ?_
  · rw [← image_univ]
    exact he.injective.injOn.bijOn_image
  · refine fun y hy => ContinuousAt.continuousWithinAt ?_
    obtain ⟨x, rfl⟩ := hy
    rw [ContinuousAt, ← he.map_nhds_eq, tendsto_map'_iff]
    simp only [comp_def, leftInverse_invFun he.injective _]
    exact tendsto_id

/-- **A bijective holomorphic open embedding is a biholomorphism.** -/
theorem exists_biholomorph_of_bijective {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (he : IsOpenEmbedding f) (hb : Bijective f) :
    ∃ e : RiemannSurface.Biholomorph X Y, ⇑e.toEquiv = f := by
  refine ⟨⟨Equiv.ofBijective f hb, hf, ?_⟩, rfl⟩
  intro y
  obtain ⟨x, rfl⟩ := hb.2 y
  have : Nonempty X := ⟨x⟩
  refine ((mdifferentiableOn_invFun hf he (f x) (mem_range_self x)).mdifferentiableAt
    (he.isOpen_range.mem_nhds (mem_range_self x))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => hb.1 ?_)
  exact ((Equiv.ofBijective f hb).apply_symm_apply z).trans (invFun_eq (hb.2 z)).symm

/-- A holomorphic map is smooth as a map of real surfaces. -/
theorem contMDiff_real_of_mdifferentiable {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f :=
  contMDiffOn_univ.1
    ((contMDiffOn_real_of_mdifferentiableOn isOpen_univ hf.mdifferentiableOn).of_le
      (by exact_mod_cast le_top))

omit [RiemannSurface X] [RiemannSurface Y] in
/-- **A holomorphic map with a holomorphic local left inverse has dilatation zero.** -/
theorem hasDilatationLE_of_leftInverse {f : X → Y} {g : Y → X} {K : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x ∈ K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (f x))
    (hgf : ∀ x ∈ K, g ∘ f =ᶠ[𝓝 x] id) : HasDilatationLE f K ε := by
  intro x hx L hL
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℂ] ℂ, M = mfderiv 𝓘(ℂ) 𝓘(ℂ) f x := ⟨_, rfl⟩
  have hd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f x M := hM ▸ (hf x hx).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (M.restrictScalars ℝ) :=
    ⟨hd.1, hd.2.restrictScalars ℝ⟩
  obtain rfl : L = M.restrictScalars ℝ := hL.trans hR.mfderiv
  have hMI : ∀ u : ℂ, M u = u * M 1 := fun u => by simpa using M.map_smul u (1 : ℂ)
  refine ⟨?_, ?_⟩
  · have hne : M 1 ≠ 0 := by
      intro h0
      obtain ⟨N, hN⟩ : ∃ N : ℂ →L[ℂ] ℂ, N = mfderiv 𝓘(ℂ) 𝓘(ℂ) g (f x) := ⟨_, rfl⟩
      have h := ((hN ▸ (hg x hx).hasMFDerivAt : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) g (f x) N).comp x hd
        ).congr_of_eventuallyEq (hgf x hx).symm
      have h1 : N (M 1) = (1 : ℂ) :=
        DFunLike.congr_fun (h.mfderiv.symm.trans mfderiv_id : _ = ContinuousLinearMap.id ℂ ℂ)
          (1 : ℂ)
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hi : Injective M := fun u w h => by
      rw [hMI u, hMI w] at h
      exact mul_right_cancel₀ hne h
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hi⟩
  · simp only [ContinuousLinearMap.coe_restrictScalars', hMI Complex.I]
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, norm_zero]
    exact mul_nonneg hε (norm_nonneg _)

/-- **A holomorphic open embedding has dilatation zero.** -/
theorem hasDilatationLE_of_isOpenEmbedding {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (he : IsOpenEmbedding f) (K : Set X) {ε : ℝ} (hε : 0 ≤ ε) : HasDilatationLE f K ε := by
  intro x hx
  have : Nonempty X := ⟨x⟩
  exact hasDilatationLE_of_leftInverse hε (fun y _ => hf y)
    (fun y _ => (mdifferentiableOn_invFun hf he).mdifferentiableAt
      (he.isOpen_range.mem_nhds (mem_range_self y)))
    (fun y _ => Eventually.of_forall (leftInverse_invFun he.injective)) x hx

end StableMappingClass.Moduli
