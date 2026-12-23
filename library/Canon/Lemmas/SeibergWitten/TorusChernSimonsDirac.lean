/-
The Chern-Simons-Dirac functional of the flat three-torus and its gradient.
-/
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Lemmas.Manifold.TorusSobolevProduct

/-!
# The Chern-Simons-Dirac functional on the flat three-torus

On the flat three-torus `ℝ³ / ℤ³` with its coordinate frame and the spin-c structure of the
third coordinate field, the perturbed Chern-Simons-Dirac functional

`csd_η (ψ, A) = (1/2) ∫ (⟨ψ, D_A ψ⟩ + (A - A₀) ∧ (F_A + F_{A₀} + 2 i η))`

is, in the frame model with `A = A₀ + i a`, the integral of
`(1/2) (⟨ψ, D_A ψ⟩ - ∑ k, a k (da + 2 η) (e (k+1), e (k+2)))`
(`SeibergWitten.torusCsd`, `SeibergWitten.torusCsd_eq`); the base gauge field is flat.  It is
defined on all configurations of Sobolev class `L²_1`, for a perturbation with square integrable
components, because `L²_1 ⊆ L⁴` in dimension three.  The first variation for continuously
differentiable configurations and the spin-c structure of every nowhere vanishing field is in
`Canon/Lemmas/SeibergWitten/ChernSimonsDirac.lean`, whose scalar product
`SeibergWitten.configurationPairing` is used here.

Along a line `c + t δ` of configurations the density is a cubic polynomial in `t`
(`SeibergWitten.csdDensity_add_smul`), whose coefficient of degree one is the scalar product of
the Seiberg-Witten map of `c` with `δ` plus terms `∂ᵢ (f g)`, for components `f` of `c` and `g`
of `δ`, which have integral zero (`SeibergWitten.integralZero_pairTerm`).  The other coefficients
are integrable because `c + δ` and `c - δ` are configurations.  Hence

* `SeibergWitten.hasDerivAt_torusCsd`: the Seiberg-Witten map is the gradient in `L²` of the
  functional, formula (III, 5) of the source;
* `SeibergWitten.isMonopole_torusFrame_iff_forall_hasDerivAt_torusCsd`: the monopoles are the
  critical points of the functional.  A configuration whose Seiberg-Witten map is orthogonal in
  `L²` to the configurations built from the characters of the torus solves the equations almost
  everywhere, by uniqueness of Fourier coefficients.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

/-- The Seiberg-Witten map of the flat three-torus for the spin-c structure of the third
coordinate field, as a function of the jet `J` of a configuration at a point and of the
components `s` of the perturbation at that point. -/
def swTorus (s : Fin 3 → ℝ) (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    ℍ[ℝ] × (Fin 3 → ℝ) :=
  (∑ i, imQ (Pi.single i 1) * ((J.2 i).1 - (J.1.2 i / 2) • (J.1.1 * imQ (Pi.single 2 1))),
    fun k => (1 / 4) * ![2 * (J.1.1.imI * J.1.1.imK + J.1.1.re * J.1.1.imJ),
          2 * (J.1.1.imJ * J.1.1.imK - J.1.1.re * J.1.1.imI),
          J.1.1.re ^ 2 - J.1.1.imI ^ 2 - J.1.1.imJ ^ 2 + J.1.1.imK ^ 2] k
      - ((J.2 (k + 1)).2 (k + 2) - (J.2 (k + 2)).2 (k + 1) + s k))

/-- The density of the perturbed Chern-Simons-Dirac functional of the flat three-torus:
`(1/2) (⟨ψ, D_A ψ⟩ - a ∧ (da + 2 η))`, as a function of the jet of a configuration. -/
def csdDensity (s : Fin 3 → ℝ) (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  (1 / 2) * (inner ℝ J.1.1 (swTorus s J).1
    - ∑ k, J.1.2 k * ((J.2 (k + 1)).2 (k + 2) - (J.2 (k + 2)).2 (k + 1) + 2 * s k))

/-- The scalar product of two values of configurations, through the scalar product of
quaternions and the components of the one-forms. -/
theorem configurationPairing_eq_inner_add_sum (x y : ℍ[ℝ] × (Fin 3 → ℝ)) :
    configurationPairing x y = inner ℝ x.1 y.1 + ∑ k, x.2 k * y.2 k := by
  simp only [configurationPairing, Quaternion.inner_def]
  rfl

/-- The derivative along the `i`-th coordinate field of the product of a component of a
configuration with a component of another one, by the product rule. -/
def pairTerm (L L' : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  L J.1 * L' (K.2 i) + L (J.2 i) * L' K.1

/-- The divergence terms in the first variation of the Chern-Simons-Dirac functional. -/
def csdDiv (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  (1 / 2) * (-pairTerm (spinorCoord 0) (spinorCoord 1) 0 J K
      + pairTerm (spinorCoord 1) (spinorCoord 0) 0 J K
      - pairTerm (spinorCoord 2) (spinorCoord 3) 0 J K
      + pairTerm (spinorCoord 3) (spinorCoord 2) 0 J K
      - pairTerm (spinorCoord 0) (spinorCoord 2) 1 J K
      + pairTerm (spinorCoord 1) (spinorCoord 3) 1 J K
      + pairTerm (spinorCoord 2) (spinorCoord 0) 1 J K
      - pairTerm (spinorCoord 3) (spinorCoord 1) 1 J K
      - pairTerm (spinorCoord 0) (spinorCoord 3) 2 J K
      - pairTerm (spinorCoord 1) (spinorCoord 2) 2 J K
      + pairTerm (spinorCoord 2) (spinorCoord 1) 2 J K
      + pairTerm (spinorCoord 3) (spinorCoord 0) 2 J K)
  + (1 / 2) * ∑ k : Fin 3, (pairTerm (formCoord (k + 2)) (formCoord k) (k + 1) J K
      - pairTerm (formCoord (k + 1)) (formCoord k) (k + 2) J K)

/-- The density along a line is a cubic polynomial, whose first order coefficient is the scalar
product with the Seiberg-Witten map plus divergence terms. -/
theorem csdDensity_add_smul (s : Fin 3 → ℝ)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (t : ℝ) :
    csdDensity s (J + t • K) = csdDensity s J
      + t * (configurationPairing (swTorus s J) K.1 + csdDiv J K)
      + t ^ 2 * ((csdDensity s (J + K) + csdDensity s (J - K)) / 2 - csdDensity s J)
      + t ^ 3 * ((csdDensity s (J + K) - csdDensity s (J - K)) / 2
          - (configurationPairing (swTorus s J) K.1 + csdDiv J K)) := by
  simp only [csdDensity, swTorus, configurationPairing_eq_inner_add_sum, csdDiv, pairTerm,
    Fin.sum_univ_three, Quaternion.inner_def]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

variable (c δ : Configuration (isLocalFrameOn_torusFrame (d := 3)))

/-- Integration by parts for two functions of class `L²_1`. -/
theorem integralZero_pairTerm (L L' : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) :
    IntegralZero fun q => pairTerm L L' i (c.1 q) (δ.1 q) := by
  have hp := configuration_clm_memFrameL2Sobolev c L
  have hr := configuration_clm_memFrameL2Sobolev δ L'
  have hdp := configuration_clm_isWeakFrameDeriv c L i
  have hdr := configuration_clm_isWeakFrameDeriv δ L' i
  have hdp2 := configuration_clm_memLp_deriv c L i
  have hdr2 := configuration_clm_memLp_deriv δ L' i
  have hp2 := configuration_clm_memLp c L
  have hr2 := configuration_clm_memLp δ L'
  have h1 : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1
      (fun _ : FlatTorus 3 => (1 : ℝ)) := memFrameL2Sobolev_torusFrame 1 contDiff_const
  have hd1 : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => (1 : ℝ)) (fun _ => 0) := by
    have h := isWeakFrameDeriv_torusFrame (d := 3) (f := fun _ : FlatTorus 3 => (1 : ℝ))
      contDiff_const i
    have h0 : frameDeriv (torusFrame (d := 3)) i (fun _ : FlatTorus 3 => (1 : ℝ)) = fun _ => 0 :=
      funext fun q => frameDeriv_torusFrame_const i 1 q
    rwa [h0] at h
  have key := integral_mul_deriv_mul_eq_neg h1 hp hr hd1 (MemLp.zero (p := 2)) hdp hdp2 hdr hdr2
  have i1 : Integrable (fun q => L (c.1 q).1 * L' ((δ.1 q).2 i)) (haar 3) :=
    hp2.integrable_mul hdr2
  have i2 : Integrable (fun q => L ((c.1 q).2 i) * L' (δ.1 q).1) (haar 3) :=
    hdp2.integrable_mul hr2
  refine ⟨i1.add i2, ?_⟩
  have e : (fun q => pairTerm L L' i (c.1 q) (δ.1 q)) = fun q =>
      (1 : ℝ) * (L ((c.1 q).2 i) * L' (δ.1 q).1 + L (c.1 q).1 * L' ((δ.1 q).2 i)) := by
    funext q
    simp only [pairTerm]
    ring
  rw [e, key]
  simp

/-- The opposite of a function with integral zero has integral zero. -/
theorem integralZero_neg {f : FlatTorus 3 → ℝ} (hf : IntegralZero f) :
    IntegralZero fun q => -f q :=
  ⟨hf.1.neg, by rw [integral_neg, hf.2, neg_zero]⟩

/-- The divergence terms have integral zero. -/
theorem integralZero_csdDiv : IntegralZero fun q => csdDiv (c.1 q) (δ.1 q) := by
  have T := integralZero_pairTerm c δ
  have h1 := ((((((((((((integralZero_neg (T (spinorCoord 0) (spinorCoord 1) 0)).add
    (T (spinorCoord 1) (spinorCoord 0) 0)).sub (T (spinorCoord 2) (spinorCoord 3) 0)).add
    (T (spinorCoord 3) (spinorCoord 2) 0)).sub (T (spinorCoord 0) (spinorCoord 2) 1)).add
    (T (spinorCoord 1) (spinorCoord 3) 1)).add (T (spinorCoord 2) (spinorCoord 0) 1)).sub
    (T (spinorCoord 3) (spinorCoord 1) 1)).sub (T (spinorCoord 0) (spinorCoord 3) 2)).sub
    (T (spinorCoord 1) (spinorCoord 2) 2)).add (T (spinorCoord 2) (spinorCoord 1) 2)).add
    (T (spinorCoord 3) (spinorCoord 0) 2)).const_mul (1 / 2)
  have U : ∀ k : Fin 3, IntegralZero fun q =>
      pairTerm (formCoord (k + 2)) (formCoord k) (k + 1) (c.1 q) (δ.1 q)
        - pairTerm (formCoord (k + 1)) (formCoord k) (k + 2) (c.1 q) (δ.1 q) := fun k =>
    (T (formCoord (k + 2)) (formCoord k) (k + 1)).sub (T (formCoord (k + 1)) (formCoord k) (k + 2))
  have h2 := (((U 0).add (U 1)).add (U 2)).const_mul (1 / 2)
  refine (h1.add h2).congr (ae_of_all _ fun q => ?_)
  simp only [csdDiv, Fin.sum_univ_three]

/-- The values of the sum of a configuration and a multiple of another one. -/
theorem ae_add_smul (t : ℝ) : ∀ᵐ q ∂haar 3, (c + t • δ).1 q = c.1 q + t • δ.1 q := by
  rw [← ae_frameVolume_torusFrame_eq_ae_haar]
  filter_upwards [Lp.coeFn_add c.1 (t • δ.1), Lp.coeFn_smul t δ.1] with q h1 h2
  have h3 : (c + t • δ).1 q = (c.1 + t • δ.1) q := rfl
  rw [h3, h1, Pi.add_apply, h2, Pi.smul_apply]

/-- The Sobolev embedding for the values of a configuration. -/
theorem configuration_clm_memLp_four {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (L : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] W) :
    MemLp (fun q => L (c.1 q).1) 4 (haar 3) :=
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  memLp_four_of_isWeakFrameDeriv (configuration_clm_memLp c L)
    (fun i => configuration_clm_memLp_deriv c L i)
    (fun i => configuration_clm_isWeakFrameDeriv c L i)

/-- The inner product of two square integrable functions is integrable. -/
theorem integrable_inner_of_memLp {f g : FlatTorus 3 → ℍ[ℝ]} (hf : MemLp f 2 (haar 3))
    (hg : MemLp g 2 (haar 3)) : Integrable (fun q => inner ℝ (f q) (g q)) (haar 3) := by
  rw [← memLp_one_iff_integrable]
  refine MemLp.of_bilin (fun x y : ℍ[ℝ] => inner ℝ x y) 1 hf hg (hf.1.inner hg.1)
    (ae_of_all _ fun q => ?_)
  rw [one_mul]
  exact nnnorm_inner_le_nnnorm (𝕜 := ℝ) (f q) (g q)

variable {s : FlatTorus 3 → Fin 3 → ℝ}

/-- The Dirac operator of a configuration of class `L²_1` is square integrable. -/
theorem memLp_swTorus_fst : MemLp (fun q => (swTorus (s q) (c.1 q)).1) 2 (haar 3) := by
  have := holderTriple_four_four_two
  simp only [swTorus]
  refine memLp_finsetSum _ fun i _ => ?_
  refine (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).comp_memLp' (MemLp.sub ?_ ?_)
  · exact configuration_clm_memLp_deriv c (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) i
  · have h1 : MemLp (fun q => (c.1 q).1.1 * imQ (Pi.single 2 1)) 4 (haar 3) :=
      configuration_clm_memLp_four c
        (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (Pi.single 2 1))).comp
          (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
    have h2 : MemLp (fun q => (c.1 q).1.2 i / 2) 4 (haar 3) := by
      have h3 := (configuration_clm_memLp_four c (formCoord i)).const_mul (1 / 2 : ℝ)
      refine h3.ae_eq (ae_of_all _ fun q => ?_)
      simp only [formCoord_apply]
      ring
    exact h1.smul h2

/-- The components of the form part of the Seiberg-Witten map of a configuration of class
`L²_1` are square integrable. -/
theorem memLp_swTorus_snd (hs : ∀ k, MemLp (fun q => s q k) 2 (haar 3)) (k : Fin 3) :
    MemLp (fun q => (swTorus (s q) (c.1 q)).2 k) 2 (haar 3) := by
  have h4 : ∀ p, MemLp (fun q => spinorCoord p (c.1 q).1) 4 (haar 3) := fun p =>
    configuration_clm_memLp_four c (spinorCoord p)
  have hp : ∀ p p', MemLp (fun q => spinorCoord p (c.1 q).1 * spinorCoord p' (c.1 q).1) 2
      (haar 3) := fun p p' => memLp_two_mul_of_memLp_four_real (h4 p) (h4 p')
  have hd : ∀ i j, MemLp (fun q => ((c.1 q).2 i).2 j) 2 (haar 3) := fun i j =>
    configuration_clm_memLp_deriv c (formCoord j) i
  have hcurl : MemLp (fun q => ((c.1 q).2 (k + 1)).2 (k + 2) - ((c.1 q).2 (k + 2)).2 (k + 1)
      + s q k) 2 (haar 3) := ((hd (k + 1) (k + 2)).sub (hd (k + 2) (k + 1))).add (hs k)
  have hq : MemLp (fun q => (1 / 4 : ℝ) *
      ![2 * ((c.1 q).1.1.imI * (c.1 q).1.1.imK + (c.1 q).1.1.re * (c.1 q).1.1.imJ),
        2 * ((c.1 q).1.1.imJ * (c.1 q).1.1.imK - (c.1 q).1.1.re * (c.1 q).1.1.imI),
        (c.1 q).1.1.re ^ 2 - (c.1 q).1.1.imI ^ 2 - (c.1 q).1.1.imJ ^ 2
          + (c.1 q).1.1.imK ^ 2] k) 2 (haar 3) := by
    fin_cases k
    · refine ((((hp 1 3).add (hp 0 2)).const_mul 2).const_mul (1 / 4)).ae_eq
        (ae_of_all _ fun q => ?_)
      simp
    · refine ((((hp 2 3).sub (hp 0 1)).const_mul 2).const_mul (1 / 4)).ae_eq
        (ae_of_all _ fun q => ?_)
      simp
    · refine (((((hp 0 0).sub (hp 1 1)).sub (hp 2 2)).add (hp 3 3)).const_mul (1 / 4)).ae_eq
        (ae_of_all _ fun q => ?_)
      simp [sq]
  exact hq.sub hcurl

/-- The scalar product of the Seiberg-Witten map of a configuration with another configuration
is integrable. -/
theorem integrable_configurationPairing_swTorus (hs : ∀ k, MemLp (fun q => s q k) 2 (haar 3)) :
    Integrable (fun q => configurationPairing (swTorus (s q) (c.1 q)) (δ.1 q).1) (haar 3) := by
  simp only [configurationPairing_eq_inner_add_sum]
  refine Integrable.add ?_ (integrable_finsetSum _ fun k _ => ?_)
  · exact integrable_inner_of_memLp (memLp_swTorus_fst c)
      (configuration_clm_memLp δ (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  · exact (memLp_swTorus_snd c hs k).integrable_mul (configuration_clm_memLp δ (formCoord k))

/-- The density of the Chern-Simons-Dirac functional of a configuration of class `L²_1` is
integrable. -/
theorem integrable_csdDensity (hs : ∀ k, MemLp (fun q => s q k) 2 (haar 3)) :
    Integrable (fun q => csdDensity (s q) (c.1 q)) (haar 3) := by
  simp only [csdDensity]
  refine (Integrable.sub ?_ (integrable_finsetSum _ fun k _ => ?_)).const_mul _
  · exact integrable_inner_of_memLp
      (configuration_clm_memLp c (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
      (memLp_swTorus_fst c)
  · have hd : ∀ i j, MemLp (fun q => ((c.1 q).2 i).2 j) 2 (haar 3) := fun i j =>
      configuration_clm_memLp_deriv c (formCoord j) i
    exact (configuration_clm_memLp c (formCoord k)).integrable_mul
      (((hd (k + 1) (k + 2)).sub (hd (k + 2) (k + 1))).add ((hs k).const_mul 2))

/-- The derivative at the origin of a cubic polynomial is its coefficient of degree one. -/
theorem hasDerivAt_cubic (a b c d : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c + t ^ 3 * d) b 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)).fun_add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const d)
  simpa using h

/-- **The first variation of the Chern-Simons-Dirac functional** of the flat three-torus: the
derivative at `t = 0` of the functional along `c + t δ` is the scalar product in `L²` of the
Seiberg-Witten map of `c` with `δ`. -/
theorem hasDerivAt_integral_csdDensity (hs : ∀ k, MemLp (fun q => s q k) 2 (haar 3)) :
    HasDerivAt (fun t : ℝ => ∫ q, csdDensity (s q) ((c + t • δ).1 q) ∂haar 3)
      (∫ q, configurationPairing (swTorus (s q) (c.1 q)) (δ.1 q).1 ∂haar 3) 0 := by
  have iP := integrable_configurationPairing_swTorus c δ hs
  have iD := integralZero_csdDiv c δ
  have i0 := integrable_csdDensity c hs
  have ip : Integrable (fun q => csdDensity (s q) (c.1 q + δ.1 q)) (haar 3) := by
    refine (integrable_csdDensity (c + (1 : ℝ) • δ) hs).congr ?_
    filter_upwards [ae_add_smul c δ 1] with q hq
    rw [hq, one_smul]
  have im : Integrable (fun q => csdDensity (s q) (c.1 q - δ.1 q)) (haar 3) := by
    refine (integrable_csdDensity (c + (-1 : ℝ) • δ) hs).congr ?_
    filter_upwards [ae_add_smul c δ (-1)] with q hq
    rw [hq, neg_one_smul, sub_eq_add_neg]
  obtain ⟨A, hA⟩ : ∃ A : FlatTorus 3 → ℝ, A = fun q =>
      configurationPairing (swTorus (s q) (c.1 q)) (δ.1 q).1 + csdDiv (c.1 q) (δ.1 q) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : FlatTorus 3 → ℝ, B = fun q =>
      (csdDensity (s q) (c.1 q + δ.1 q) + csdDensity (s q) (c.1 q - δ.1 q)) / 2
        - csdDensity (s q) (c.1 q) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : FlatTorus 3 → ℝ, C = fun q =>
      (csdDensity (s q) (c.1 q + δ.1 q) - csdDensity (s q) (c.1 q - δ.1 q)) / 2 - A q :=
    ⟨_, rfl⟩
  have iA : Integrable A (haar 3) := by
    rw [hA]
    exact iP.add iD.1
  have iB : Integrable B (haar 3) := by
    rw [hB]
    exact ((ip.add im).div_const 2).sub i0
  have iC : Integrable C (haar 3) := by
    rw [hC]
    exact ((ip.sub im).div_const 2).sub iA
  have hAint : ∫ q, A q ∂haar 3 =
      ∫ q, configurationPairing (swTorus (s q) (c.1 q)) (δ.1 q).1 ∂haar 3 := by
    rw [hA]
    exact (integral_add iP iD.1).trans (by rw [iD.2, add_zero])
  have key : ∀ t : ℝ, ∫ q, csdDensity (s q) ((c + t • δ).1 q) ∂haar 3 =
      ∫ q, csdDensity (s q) (c.1 q) ∂haar 3 + t * ∫ q, A q ∂haar 3
        + t ^ 2 * ∫ q, B q ∂haar 3 + t ^ 3 * ∫ q, C q ∂haar 3 := by
    intro t
    have e : ∀ᵐ q ∂haar 3, csdDensity (s q) ((c + t • δ).1 q) =
        csdDensity (s q) (c.1 q) + t * A q + t ^ 2 * B q + t ^ 3 * C q := by
      filter_upwards [ae_add_smul c δ t] with q hq
      rw [hq, csdDensity_add_smul, hC, hB, hA]
    have j1 : Integrable (fun q => csdDensity (s q) (c.1 q) + t * A q) (haar 3) :=
      i0.add (iA.const_mul t)
    have j2 : Integrable (fun q => csdDensity (s q) (c.1 q) + t * A q + t ^ 2 * B q) (haar 3) :=
      j1.add (iB.const_mul _)
    have e3 : ∫ q, (csdDensity (s q) (c.1 q) + t * A q + t ^ 2 * B q + t ^ 3 * C q) ∂haar 3 =
        ∫ q, (csdDensity (s q) (c.1 q) + t * A q + t ^ 2 * B q) ∂haar 3
          + ∫ q, t ^ 3 * C q ∂haar 3 := integral_add j2 (iC.const_mul _)
    have e2 : ∫ q, (csdDensity (s q) (c.1 q) + t * A q + t ^ 2 * B q) ∂haar 3 =
        ∫ q, (csdDensity (s q) (c.1 q) + t * A q) ∂haar 3 + ∫ q, t ^ 2 * B q ∂haar 3 :=
      integral_add j1 (iB.const_mul _)
    have e1 : ∫ q, (csdDensity (s q) (c.1 q) + t * A q) ∂haar 3 =
        ∫ q, csdDensity (s q) (c.1 q) ∂haar 3 + ∫ q, t * A q ∂haar 3 :=
      integral_add i0 (iA.const_mul t)
    rw [integral_congr_ae e, e3, e2, e1, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [← hAint, funext key]
  exact hasDerivAt_cubic _ _ _ _

/-- A configuration whose Seiberg-Witten map is orthogonal in `L²` to every configuration of
class `L²_1` solves the equations almost everywhere: the characters of the torus are
configurations, and a square integrable function is determined by its Fourier coefficients. -/
theorem ae_swTorus_eq_zero_of_forall_integral_configurationPairing
    (hs : ∀ k, MemLp (fun q => s q k) 2 (haar 3))
    (h : ∀ δ : Configuration (isLocalFrameOn_torusFrame (d := 3)),
      ∫ q, configurationPairing (swTorus (s q) (c.1 q)) (δ.1 q).1 ∂haar 3 = 0) :
    ∀ᵐ q ∂haar 3, swTorus (s q) (c.1 q) = 0 := by
  have test : ∀ (n : Fin 3 → ℤ) (v : ℍ[ℝ] × (Fin 3 → ℝ)) (R : ℂ →L[ℝ] ℝ),
      ∫ q, R (torusPhase n q) * configurationPairing (swTorus (s q) (c.1 q)) v ∂haar 3 = 0 := by
    intro n v R
    rw [← h (torusPhaseJet n (R.smulRight v))]
    refine integral_congr_ae ?_
    have hae := torusPhaseJet_ae (d := 3) n (R.smulRight v)
    rw [ae_frameVolume_torusFrame_eq_ae_haar] at hae
    filter_upwards [hae] with q hq
    rw [hq]
    show _ = configurationPairing _ (R (torusPhase n q) • v)
    rw [configurationPairing_smul]
  have hD : MemLp (fun q => (swTorus (s q) (c.1 q)).1) 2 (haar 3) := memLp_swTorus_fst c
  have hD0 : (fun q => (swTorus (s q) (c.1 q)).1) =ᵐ[haar 3] 0 := by
    refine ae_eq_zero_of_coeff_eq_zero hD fun n => ⟨?_, ?_⟩
    · refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
        (integrable_re_torusPhase_smul hD n) fun x => ?_
      rw [← test n (x, 0) Complex.reCLM]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [configurationPairing_eq_inner_add_sum, inner_smul_right, Complex.reCLM_apply,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, real_inner_comm]
    · refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
        (integrable_im_torusPhase_smul hD n) fun x => ?_
      rw [← test n (x, 0) Complex.imCLM]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [configurationPairing_eq_inner_add_sum, inner_smul_right, Complex.imCLM_apply,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, real_inner_comm]
  have hg0 : ∀ k : Fin 3, (fun q => (swTorus (s q) (c.1 q)).2 k) =ᵐ[haar 3] 0 := by
    intro k
    refine ae_eq_zero_of_coeff_eq_zero (memLp_swTorus_snd c hs k) fun n => ⟨?_, ?_⟩
    · rw [cosCoeff, ← test n (0, Pi.single k 1) Complex.reCLM]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp [configurationPairing_eq_inner_add_sum, Pi.single_apply]
    · rw [sinCoeff, ← test n (0, Pi.single k 1) Complex.imCLM]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp [configurationPairing_eq_inner_add_sum, Pi.single_apply]
  filter_upwards [hD0, ae_all_iff.2 hg0] with q h1 h2
  exact Prod.ext h1 (funext h2)

section Torus

variable (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)

/-- The Seiberg-Witten map of the flat three-torus, through the components of the
perturbation. -/
theorem seibergWittenAt_torusFrame_eq_swTorus (q : FlatTorus 3)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q J =
      swTorus (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) J :=
  seibergWittenAt_torusFrame η q J

/-- The curvature of the gauge field `A₀ + i a` of the flat three-torus, for the spin-c
structure of the third coordinate field: the exterior derivative of `a`. -/
theorem curvature_torusFrame_two (q : FlatTorus 3) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) :
    curvature (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q a da i j =
      da i j - da j i := by
  have hd := direction_torusFrame_two
  have hfd' : ∀ i, frameDeriv (torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => (Pi.single 2 1 : Fin 3 → ℝ)) q = 0 :=
    fun i => frameDeriv_torusFrame_const i _ q
  simp only [curvature, hd, hfd', structureFunction_torusFrame]
  simp

/-- The perturbed Chern-Simons-Dirac functional of the flat three-torus, for the spin-c
structure of the third coordinate field and the perturbation `i η`, on the configurations of
class `L²_1`: the integral of `(1/2) (⟨ψ, D_A ψ⟩ - a ∧ (da + 2 η))`. -/
def torusCsd (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) : ℝ :=
  ∫ q, csdDensity (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) (c.1 q) ∂haar 3

/-- The perturbed Chern-Simons-Dirac functional in the terms of the frame model: with
`A - A₀ = i a`, `F_A = i F` for the curvature `F` of `SeibergWitten.curvature`, and the
perturbation `i η`, the functional `(1/2) ∫ (⟨ψ, D_A ψ⟩ + (A - A₀) ∧ (F_A + F_{A₀} + 2 i η))` is
half the integral of `⟨ψ, D_A ψ⟩ - ∑ k, a k (F + F₀ + 2 η) (e (k+1), e (k+2))`. -/
theorem torusCsd_eq (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    torusCsd η c = (1 / 2) * ∫ q,
      (inner ℝ (c.1 q).1.1 (dirac (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
          (c.1 q).1.2 (c.1 q).1.1 fun i => ((c.1 q).2 i).1)
        - ∑ k, (c.1 q).1.2 k *
          (curvature (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q (c.1 q).1.2
              (fun i => ((c.1 q).2 i).2) (k + 1) (k + 2)
            + curvature (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q 0 0 (k + 1) (k + 2)
            + 2 * η q ![torusFrame (k + 1) q, torusFrame (k + 2) q])) ∂haar 3 := by
  rw [torusCsd, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h1 : dirac (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
      (c.1 q).1.2 (c.1 q).1.1 (fun i => ((c.1 q).2 i).1) =
      (swTorus (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) (c.1 q)).1 :=
    congrArg Prod.fst (seibergWittenAt_torusFrame_eq_swTorus η q (c.1 q))
  simp only [csdDensity, h1, curvature_torusFrame_two, Pi.zero_apply, sub_self, add_zero]

/-- **The gradient of the Chern-Simons-Dirac functional** of the flat three-torus is the
Seiberg-Witten map: for configurations `c`, `δ` of class `L²_1` and a perturbation with square
integrable components, the derivative at `t = 0` of the functional along `c + t δ` is the scalar
product in `L²` of the Seiberg-Witten map of `c` with `δ`. -/
theorem hasDerivAt_torusCsd
    (hη : ∀ k : Fin 3,
      MemLp (fun q => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) 2 (haar 3))
    (c δ : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    HasDerivAt (fun t : ℝ => torusCsd η (c + t • δ))
      (∫ q, (inner ℝ (seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
            (c.1 q)).1 (δ.1 q).1.1
          + ∑ k, (seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
            (c.1 q)).2 k * (δ.1 q).1.2 k) ∂haar 3) 0 := by
  have h := hasDerivAt_integral_csdDensity c δ
    (s := fun q k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) hη
  simp only [seibergWittenAt_torusFrame_eq_swTorus]
  exact h

/-- **Monopoles are the critical points of the Chern-Simons-Dirac functional**: on the flat
three-torus, a configuration of class `L²_1` solves the perturbed Seiberg-Witten equations if
and only if the derivative of the perturbed functional vanishes at it in every direction of
class `L²_1`. -/
theorem isMonopole_torusFrame_iff_forall_hasDerivAt_torusCsd
    (hη : ∀ k : Fin 3,
      MemLp (fun q => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) 2 (haar 3))
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η c ↔
      ∀ δ : Configuration (isLocalFrameOn_torusFrame (d := 3)),
        HasDerivAt (fun t : ℝ => torusCsd η (c + t • δ)) 0 0 := by
  have hgrad := fun δ => hasDerivAt_integral_csdDensity c δ
    (s := fun q k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) hη
  constructor
  · intro hc δ
    have hc' : ∀ᵐ q ∂haar 3, swTorus (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q])
        (c.1 q) = 0 := by
      have h1 : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
          seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q (c.1 q) = 0 := hc
      rw [ae_frameVolume_torusFrame_eq_ae_haar] at h1
      filter_upwards [h1] with q hq
      rw [← seibergWittenAt_torusFrame_eq_swTorus, hq]
    have h0 : ∫ q, configurationPairing
        (swTorus (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) (c.1 q))
        (δ.1 q).1 ∂haar 3 = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
      filter_upwards [hc'] with q hq
      rw [hq]
      simp [configurationPairing_eq_inner_add_sum]
    have h := hgrad δ
    rw [h0] at h
    exact h
  · intro h
    have h0 : ∀ δ : Configuration (isLocalFrameOn_torusFrame (d := 3)),
        ∫ q, configurationPairing
          (swTorus (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) (c.1 q))
          (δ.1 q).1 ∂haar 3 = 0 := fun δ => (hgrad δ).unique (h δ)
    have hz := ae_swTorus_eq_zero_of_forall_integral_configurationPairing c hη h0
    show ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
      seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q (c.1 q) = 0
    rw [ae_frameVolume_torusFrame_eq_ae_haar]
    filter_upwards [hz] with q hq
    rw [seibergWittenAt_torusFrame_eq_swTorus, hq]

end Torus

end SeibergWitten
