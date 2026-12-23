/-
The algebra of the linearised Seiberg-Witten operator at a point, in Euclidean coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.SeibergWitten.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Canon.Lemmas.SeibergWitten.DiracAdjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.SeibergWitten.DirectionDerivative
import Canon.Lemmas.SeibergWitten.SpinorConjugation.Basic
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup.Core

/-!
# The linearised operator at a point, in Euclidean coordinates

The linearised Seiberg-Witten operator with gauge fixing acts on triples `(φ, b, f)`.  For the
analysis in a Hilbert space the triples are given the Euclidean scalar product.  At a point the
operator is a sum `∑ i, D σ_i D` applied to the derivatives, where `D (φ, b, f) = (φ, b, 2 f)`
and `σ_i` are skew with the relations of the Clifford algebra, plus a part of order zero; the
latter is the one of the trivial configuration plus a term linear in the configuration.

## Main definitions

* `SeibergWitten.TripleSpace`, `SeibergWitten.tripleEquiv`: triples with the Euclidean product.
* `SeibergWitten.frameClifford`: the skew Clifford generators `σ_i`.
* `SeibergWitten.doubleFunction`: the scaling `D`.
* `SeibergWitten.potentialAt`: the term linear in the configuration.

## Main results

* `SeibergWitten.linearizationSymbol_principal`: the principal part is `D σ_i D`.
* `SeibergWitten.linearizationSymbol_eq_add`: the decomposition of the operator at a point.
* `SeibergWitten.linearizationSymbol_green`: the operator is symmetric up to a divergence.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Triples of a spinor, a one-form and a function, with the Euclidean scalar product. -/
def TripleSpace : Type := WithLp 2 (ℍ[ℝ] × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))

instance : NormedAddCommGroup TripleSpace :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (ℍ[ℝ] × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))))

instance : InnerProductSpace ℝ TripleSpace :=
  inferInstanceAs
    (InnerProductSpace ℝ (WithLp 2 (ℍ[ℝ] × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))))

instance : FiniteDimensional ℝ TripleSpace :=
  inferInstanceAs
    (FiniteDimensional ℝ (WithLp 2 (ℍ[ℝ] × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))))

/-- The identification of triples with their Euclidean space. -/
def tripleEquiv : V₈ ≃L[ℝ] TripleSpace :=
  ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ]).prodCongr
    (((EuclideanSpace.equiv (Fin 3) ℝ).symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).symm)).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
      (WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))).symm

/-- The Euclidean product of triples is the sum of the products of their components. -/
theorem inner_tripleEquiv_eq_add (v w : V₈) :
    ⟪tripleEquiv v, tripleEquiv w⟫ = ⟪v.1, w.1⟫ + (v.2.1 ⬝ᵥ w.2.1 + v.2.2 * w.2.2) := by
  change ⟪(WithLp.toLp 2 (v.1, WithLp.toLp 2 (WithLp.toLp 2 v.2.1, v.2.2)) :
      WithLp 2 (ℍ[ℝ] × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))),
    WithLp.toLp 2 (w.1, WithLp.toLp 2 (WithLp.toLp 2 w.2.1, w.2.2))⟫ = _
  simp [dotProduct, WithLp.prod_inner_apply, PiLp.inner_apply, mul_comm]

/-- The Euclidean product in components; its spinor part is the real part of the Hermitian
product, whatever the direction. -/
theorem inner_tripleEquiv (n : Fin 3 → ℝ) (v w : V₈) :
    ⟪tripleEquiv v, tripleEquiv w⟫ =
      (spinorInner n v.1 w.1).re + v.2.1 ⬝ᵥ w.2.1 + v.2.2 * w.2.2 := by
  rw [inner_tripleEquiv_eq_add]
  simp [spinorInner, Quaternion.inner_def]
  ring

/-- The scaling `(φ, b, f) ↦ (φ, b, c f)` of the function. -/
def scaleFunction (c : ℝ) : V₈ →L[ℝ] V₈ :=
  (ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap
    ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prodMap (c • ContinuousLinearMap.id ℝ ℝ))

/-- The value of the scaling. -/
@[simp]
theorem scaleFunction_apply (c : ℝ) (v : V₈) :
    scaleFunction c v = (v.1, v.2.1, c * v.2.2) := rfl

/-- The scaling `(φ, b, f) ↦ (φ, b, 2 f)` of Euclidean triples. -/
def doubleFunction : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction 2 ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

/-- The scaling `(φ, b, f) ↦ (φ, b, f / 2)` of Euclidean triples. -/
def halveFunction : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction 2⁻¹ ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

/-- Halving undoes doubling. -/
theorem halveFunction_doubleFunction (w : TripleSpace) :
    halveFunction (doubleFunction w) = w := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective w
  simp [halveFunction, doubleFunction]

/-- Doubling undoes halving. -/
theorem doubleFunction_halveFunction (w : TripleSpace) :
    doubleFunction (halveFunction w) = w := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective w
  simp [halveFunction, doubleFunction]

/-- Doubling is symmetric. -/
theorem inner_doubleFunction (p q : TripleSpace) :
    ⟪doubleFunction p, q⟫ = ⟪p, doubleFunction q⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective q
  simp [doubleFunction, inner_tripleEquiv 0, mul_comm, mul_left_comm]

/-- Halving is symmetric. -/
theorem inner_halveFunction (p q : TripleSpace) :
    ⟪halveFunction p, q⟫ = ⟪p, halveFunction q⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective q
  simp [halveFunction, inner_tripleEquiv 0, mul_comm, mul_left_comm]

/-- The Clifford generator of the `i`-th frame field on triples:
`(φ, b, f) ↦ (c(e_i) φ, -e_i × b + f e_i, -e_i · b)`. -/
def tripleClifford (i : Fin 3) : V₈ →ₗ[ℝ] V₈ where
  toFun v := (clifford (Pi.single i 1) v.1,
    fun k => (if i = k + 2 then v.2.1 (k + 1) else 0) - (if i = k + 1 then v.2.1 (k + 2) else 0) +
      (if i = k then v.2.2 else 0),
    -v.2.1 i)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · simp [clifford, mul_add]
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
      split_ifs <;> ring
    · simp
      ring
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · simp [clifford]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp

/-- The value of the Clifford generator. -/
theorem tripleClifford_apply (i : Fin 3) (v : V₈) :
    tripleClifford i v = (clifford (Pi.single i 1) v.1,
      fun k => (if i = k + 2 then v.2.1 (k + 1) else 0) -
        (if i = k + 1 then v.2.1 (k + 2) else 0) + (if i = k then v.2.2 else 0),
      -v.2.1 i) := rfl

/-- The Clifford generator of the `i`-th frame field on Euclidean triples. -/
def frameClifford (i : Fin 3) : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L (tripleClifford i).toContinuousLinearMap ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

/-- The Clifford generators are skew. -/
theorem inner_frameClifford (i : Fin 3) (p q : TripleSpace) :
    ⟪frameClifford i p, q⟫ = -⟪p, frameClifford i q⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective q
  fin_cases i <;>
    simp [frameClifford, tripleClifford_apply, inner_tripleEquiv 0, spinorInner,
      clifford, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;>
    ring

/-- The form and the function of a triple as one quaternion. -/
private def formQ (v : V₈) : ℍ[ℝ] := ⟨v.2.2, v.2.1 0, v.2.1 1, v.2.1 2⟩

private theorem re_formQ (v : V₈) : (formQ v).re = v.2.2 := rfl
private theorem imI_formQ (v : V₈) : (formQ v).imI = v.2.1 0 := rfl
private theorem imJ_formQ (v : V₈) : (formQ v).imJ = v.2.1 1 := rfl
private theorem imK_formQ (v : V₈) : (formQ v).imK = v.2.1 2 := rfl

private theorem formQ_tripleClifford (i : Fin 3) (v : V₈) :
    formQ (tripleClifford i v) = formQ v * imQ (Pi.single i 1) := by
  fin_cases i <;> ext <;>
    simp [re_formQ, imI_formQ, imJ_formQ, imK_formQ, tripleClifford_apply, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]

private theorem ext_of_formQ {v w : V₈} (h : v.1 = w.1) (h' : formQ v = formQ w) : v = w := by
  refine Prod.ext h (Prod.ext (funext fun k => ?_) (congrArg (·.re) h'))
  fin_cases k
  exacts [congrArg (·.imI) h', congrArg (·.imJ) h', congrArg (·.imK) h']

private theorem imQ_single_anticomm (i j : Fin 3) :
    imQ (Pi.single i 1) * imQ (Pi.single j 1) + imQ (Pi.single j 1) * imQ (Pi.single i 1) =
      (((if i = j then (-2 : ℝ) else 0) : ℝ) : ℍ[ℝ]) := by
  rw [imQ_mul_imQ_eq, imQ_mul_imQ_eq, ← cross_anticomm (Pi.single i 1)]
  have h : ∀ w, imQ (-w) = -imQ w := fun w => by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [h, dotProduct_comm (Pi.single j 1), single_one_dotProduct, Pi.single_apply]
  generalize imQ (crossProduct (Pi.single i 1) (Pi.single j (1 : ℝ))) = q
  split_ifs
  · ext <;> simp
    ring
  · simp

/-- The Clifford relations. -/
theorem frameClifford_anticomm (i j : Fin 3) (p : TripleSpace) :
    frameClifford i (frameClifford j p) + frameClifford j (frameClifford i p) =
      (if i = j then (-2 : ℝ) else 0) • p := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  simp only [frameClifford, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, LinearMap.coe_toContinuousLinearMap', ← map_add,
    ← map_smul]
  congr 1
  refine ext_of_formQ ?_ ?_
  · change imQ _ * (imQ _ * v.1) + imQ _ * (imQ _ * v.1) = _ • v.1
    rw [← mul_assoc, ← mul_assoc, ← add_mul, imQ_single_anticomm, Quaternion.coe_mul_eq_smul]
  · have h : ∀ v w, formQ (v + w) = formQ v + formQ w := fun _ _ => rfl
    have h' : ∀ (c : ℝ) v, formQ (c • v) = c • formQ v := fun _ _ => rfl
    rw [h, h', formQ_tripleClifford, formQ_tripleClifford, formQ_tripleClifford,
      formQ_tripleClifford, mul_assoc, mul_assoc, ← mul_add, imQ_single_anticomm,
      Quaternion.mul_coe_eq_smul]
    simp only [eq_comm]

/-- The term of order zero of the operator which is linear in the configuration
(`SeibergWitten.linearizationCross`), for the direction `n`, with values in Euclidean triples. -/
def potentialAt (n : Fin 3 → ℝ) : C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace :=
  (ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace (tripleEquiv : V₈ →L[ℝ] TripleSpace)) ∘L
    linearizationCross n

/-- The value of the term linear in the configuration. -/
theorem potentialAt_apply (n : Fin 3 → ℝ) (c : C₇) (v : V₈) :
    potentialAt n c v = tripleEquiv (linearizationCross n c v) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The principal part of the operator along the `i`-th frame field is `D σ_i D`. -/
theorem linearizationSymbol_principal (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (i : Fin 3) (v : V₈) :
    tripleEquiv (linearizationSymbol he u x ψ a (0, Pi.single i v)) =
      doubleFunction (frameClifford i (doubleFunction (tripleEquiv v))) := by
  obtain ⟨φ, b, f⟩ := v
  simp only [doubleFunction, frameClifford, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, scaleFunction_apply,
    LinearMap.coe_toContinuousLinearMap', tripleClifford_apply]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, Fin.sum_univ_three]
    fin_cases i <;> ext <;>
      simp [clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · funext k
    fin_cases i <;> fin_cases k <;>
      simp [linearizationSymbol, linearizationForm, quadraticPolar_eq, spinorInner, spinorSMul]
  · fin_cases i <;>
      simp [linearizationSymbol, linearizationFunction, spinorInner, Fin.sum_univ_three]

/-- The operator at a point is the one of the trivial configuration on the value of the jet, plus
the term linear in the configuration, plus the principal part on the derivatives. -/
theorem linearizationSymbol_eq_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (c : C₇) (J : V₈ × (Fin 3 → V₈)) :
    tripleEquiv (linearizationSymbol he u x c.1 c.2 J) =
      tripleEquiv (linearizationSymbol he u x 0 0 (J.1, 0)) +
        potentialAt (direction he u x) c J.1 +
        ∑ i, doubleFunction (frameClifford i (doubleFunction (tripleEquiv (J.2 i)))) := by
  obtain ⟨v, d⟩ := J
  have hsum : ((v, d) : V₈ × (Fin 3 → V₈)) =
      (v, 0) + ((0, Pi.single 0 (d 0)) + (0, Pi.single 1 (d 1)) + (0, Pi.single 2 (d 2))) := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    fin_cases i <;> simp
  rw [linearizationSymbol_eq_add_cross, map_add, ← potentialAt_apply, hsum]
  simp only [linearizationSymbol_add, map_add, linearizationSymbol_principal, Fin.sum_univ_three]
  simp
  abel

private theorem re_mul_swap (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]
  ring

/-- The term linear in the configuration is symmetric. -/
private theorem inner_potentialAt_comm (n : Fin 3 → ℝ) (c : C₇) (v w : V₈) :
    ⟪potentialAt n c v, tripleEquiv w⟫ = ⟪tripleEquiv v, potentialAt n c w⟫ := by
  obtain ⟨ψ, a⟩ := c
  obtain ⟨φ, b, f⟩ := v
  obtain ⟨φ', b', f'⟩ := w
  have hs : ∀ x y : ℍ[ℝ], (x * star y).re = (y * star x).re := fun x y => by
    rw [← Quaternion.re_star, star_mul, star_star]
  have hn : star (imQ n) = -imQ n := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have ha : star (imQ a) = -imQ a := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h1 : (spinorSMul n Complex.I (clifford a φ) * star φ').re =
      (φ * star (spinorSMul n Complex.I (clifford a φ'))).re := by
    simp only [spinorSMul_I, clifford, star_neg, star_mul, hn, ha, neg_mul, mul_neg, neg_neg,
      Quaternion.re_neg, mul_assoc]
    rw [re_mul_swap (imQ a), mul_assoc, mul_assoc]
  have h2 : ∀ (b : Fin 3 → ℝ) φ', (spinorSMul n Complex.I (clifford b ψ) * star φ').re =
      -∑ k, (clifford (Pi.single k 1) ψ * star (spinorSMul n Complex.I φ')).re * b k :=
    fun b φ' => by
      simp only [spinorSMul_I, clifford, star_neg, star_mul, hn, neg_mul, neg_neg,
        mul_assoc, Quaternion.re_neg]
      generalize ψ * (imQ n * star φ') = y
      simp [Quaternion.re_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three]
      ring
  have h3 := h2 b φ'
  have h4 := h2 b' φ
  rw [hs] at h4
  have h5 := hs (spinorSMul n Complex.I ψ) φ'
  simp only [potentialAt_apply, inner_tripleEquiv n, linearizationCross_apply,
    linearizationCrossFun, quadraticPolar_im, dotProduct, spinorInner,
    Fin.sum_univ_three] at h3 h4 ⊢
  simp only [add_mul, sub_mul, smul_mul_assoc, star_add, star_sub, Quaternion.star_smul,
    mul_add, mul_sub, mul_smul_comm, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_smul]
  linear_combination (1 / 2) * h1 + (1 / 2) * h3 - (1 / 2) * h4 - f * h5

/-- The operator of the trivial configuration on the value of the jet is symmetric up to the
divergences of the frame fields. -/
private theorem inner_linearizationSymbol_zero_sub (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (x : M) (v w : V₈) :
    ⟪tripleEquiv (linearizationSymbol he u x 0 0 (v, 0)), tripleEquiv w⟫
        - ⟪tripleEquiv v, tripleEquiv (linearizationSymbol he u x 0 0 (w, 0))⟫ =
      ∑ i, frameDivergence he i x *
        ⟪doubleFunction (frameClifford i (doubleFunction (tripleEquiv v))), tripleEquiv w⟫ := by
  have hunit : ∀ y, direction he u y ⬝ᵥ direction he u y = 1 := fun y => by
    rw [← direction_sq_add_sq_add_sq he u (hu y)]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hk := fun i => direction_dotProduct_frameDeriv_of_unit hdir hunit i x
  have hd : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) :=
    fun i => frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))
  obtain ⟨φ, b, f⟩ := v
  obtain ⟨φ', b', f'⟩ := w
  have h1 := re_mul_star_dirac_sub he u x _ hd hk 0 φ φ' 0 0
  have h2 := sum_mul_curvature_sub he u x b b' 0 0
  have hT : ∀ (q : ℍ[ℝ]) (y : Fin 3 → ℝ) (r : ℝ), linearizationSymbol he u x 0 0 ((q, y, r), 0) =
      (dirac he u x 0 q 0, fun k => ∑ m, structureFunction he (k + 1) (k + 2) m x * y m,
        -2 * ∑ i, frameDivergence he i x * y i) := fun q y r => by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · simp [linearizationSymbol, linearizationSpinor, clifford, spinorSMul]
      rfl
    · simp [linearizationSymbol, linearizationForm, quadraticPolar_im, clifford, spinorInner]
    · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul]
  have hP : ∀ i, ⟪doubleFunction (frameClifford i (doubleFunction (tripleEquiv (φ, b, f)))),
        tripleEquiv (φ', b', f')⟫ =
      -(φ * star (imQ (Pi.single i 1) * φ')).re
        - (b (i + 1) * b' (i + 2) - b (i + 2) * b' (i + 1)) + 2 * (f * b' i - b i * f') :=
    fun i => by
      have h : (clifford (Pi.single i 1) φ * star φ').re =
          -(φ * star (imQ (Pi.single i 1) * φ')).re := by
        have : star (imQ (Pi.single i 1)) = -imQ (Pi.single i 1) := by
          ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        rw [clifford, re_mul_star_left_adjoint, this, neg_mul, star_neg, mul_neg,
          Quaternion.re_neg]
      simp only [doubleFunction, frameClifford, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        scaleFunction_apply, LinearMap.coe_toContinuousLinearMap', tripleClifford_apply,
        inner_tripleEquiv 0, spinorInner, h]
      generalize (φ * star (imQ (Pi.single i 1) * φ')).re = r
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three] <;> ring
  simp only [hT, hP, inner_tripleEquiv 0, dotProduct, Fin.sum_univ_three, curvature] at h1 h2 ⊢
  simp [spinorInner] at h1 h2 ⊢
  linear_combination -h1 - h2

/-- **Green's identity at a point**: for two jets the difference `⟪T v, w⟫ - ⟪v, T w⟫` is the
divergence of the vector field with components `⟪σ_i v, w⟫`. -/
theorem linearizationSymbol_green (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J J' : V₈ × (Fin 3 → V₈)) :
    ⟪tripleEquiv (linearizationSymbol he u x ψ a J), tripleEquiv J'.1⟫
        - ⟪tripleEquiv J.1, tripleEquiv (linearizationSymbol he u x ψ a J')⟫ =
      ∑ i, (⟪tripleEquiv (linearizationSymbol he u x ψ a (0, Pi.single i (J.2 i))),
              tripleEquiv J'.1⟫
          + ⟪tripleEquiv (linearizationSymbol he u x ψ a (0, Pi.single i J.1)),
              tripleEquiv (J'.2 i)⟫
          + frameDivergence he i x *
              ⟪tripleEquiv (linearizationSymbol he u x ψ a (0, Pi.single i J.1)),
                tripleEquiv J'.1⟫) := by
  have hP : ∀ i (p q : V₈),
      ⟪tripleEquiv p, doubleFunction (frameClifford i (doubleFunction (tripleEquiv q)))⟫ =
        -⟪doubleFunction (frameClifford i (doubleFunction (tripleEquiv p))), tripleEquiv q⟫ :=
    fun i p q => by
      rw [inner_doubleFunction, inner_frameClifford, inner_doubleFunction, neg_neg]
  have h0 := inner_linearizationSymbol_zero_sub he hu hdir x J.1 J'.1
  have h1 := inner_potentialAt_comm (direction he u x) (ψ, a) J.1 J'.1
  simp only [linearizationSymbol_principal]
  rw [linearizationSymbol_eq_add he u x (ψ, a) J, linearizationSymbol_eq_add he u x (ψ, a) J']
  simp only [inner_add_left, inner_add_right, Fin.sum_univ_three, hP] at h0 ⊢
  linear_combination h0 + h1

end SeibergWitten
