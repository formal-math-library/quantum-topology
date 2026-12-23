import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Polynomiality
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.DiagonalClass
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.DiagonalPolynomial

/-!
# The ring of a configuration has the number of fixed points as dimension

The radical of a valid configuration is the kernel of the pairing `(f, g) ↦ degree (f g)`, and
the diagonal class bounds and computes the rank of this pairing.

## Main results

* `HodgeRiemann.Configuration.IsValidWith.mem_radical_iff`
* `HodgeRiemann.Configuration.IsValidWith.finrank_cohomologyRing`
* `HodgeRiemann.Configuration.IsValidWith.dimension_nonneg`
-/

open Finset MvPolynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- The degree functional as a linear map. -/
noncomputable def IsValidWith.degreeMap (h : c.IsValidWith arr) : MvPolynomial c.Gen ℝ →ₗ[ℝ] ℝ where
  toFun := c.degree arr
  map_add' := h.degree_add
  map_smul' := h.degree_smul

@[simp]
theorem IsValidWith.degreeMap_apply (h : c.IsValidWith arr) (f : MvPolynomial c.Gen ℝ) :
    h.degreeMap f = c.degree arr f :=
  rfl

/-- The radical consists of the classes orthogonal to all classes. -/
theorem IsValidWith.mem_radical_iff (h : c.IsValidWith arr) {f : MvPolynomial c.Gen ℝ} :
    f ∈ c.radical arr ↔ ∀ g, c.degree arr (f * g) = 0 := by
  refine ⟨fun hf => ?_, fun hf => Ideal.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun g => by rw [zero_mul, ← h.degreeMap_apply, map_zero]
  | add x y _ _ hx hy => exact fun g => by rw [add_mul, h.degree_add, hx, hy, add_zero]
  | smul a x _ hx => exact fun g => by rw [smul_eq_mul, mul_comm a, mul_assoc, hx]

/-- The localisation sum with coefficients in the parameters. -/
theorem IsValidWith.exists_linearMap_localSum (h : c.IsValidWith arr) :
    ∃ Φ : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ) →ₗ[MvPolynomial (c.Param k) ℝ]
        MvPolynomial (c.Param k) ℝ,
      (∀ F, algebraMap _ (FractionRing (MvPolynomial (c.Param k) ℝ)) (Φ F) =
        ∑ p : c.Point arr, algebraMap _ _ (MvPolynomial.aeval (c.genValue arr p) F) /
          algebraMap _ _ (c.diagonalWeight arr p p)) ∧
      ∀ F, constantCoeff (Φ F) = c.degree arr (MvPolynomial.map constantCoeff F) := by
  classical
  set ι := algebraMap (MvPolynomial (c.Param k) ℝ) (FractionRing (MvPolynomial (c.Param k) ℝ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have key : ∀ F : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ), ∃ P,
      ι P = ∑ p : c.Point arr, ι (MvPolynomial.aeval (c.genValue arr p) F) /
          ι (c.diagonalWeight arr p p) ∧
        constantCoeff P = c.degree arr (MvPolynomial.map constantCoeff F) := fun F => by
    induction F using MvPolynomial.induction_on' with
    | monomial s a =>
      obtain ⟨Q, hQ⟩ := h.exists_localSum_eq (monomial s (1 : ℝ))
      refine ⟨a * Q, ?_, ?_⟩
      · rw [map_mul, ← hQ, c.localSum_eq_sum_div_diagonalWeight arr h.valid, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        have hv : MvPolynomial.aeval (c.genValue arr p) (monomial s a) =
            a * c.value arr p (monomial s 1) := by
          rw [aeval_unique (c.value arr p), aeval_monomial, aeval_monomial, map_one, one_mul]
          rfl
        rw [hv, map_mul, mul_div_assoc]
      · rw [map_mul, MvPolynomial.map_monomial, ← degree_eq hQ,
          ← h.degree_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    | add F G hF hG =>
      obtain ⟨P, hP, hP'⟩ := hF
      obtain ⟨Q, hQ, hQ'⟩ := hG
      exact ⟨P + Q, by simp [hP, hQ, add_div, sum_add_distrib],
        by rw [map_add, map_add, h.degree_add, hP', hQ']⟩
  choose Φ hΦ hdeg using key
  refine ⟨{
    toFun := Φ
    map_add' := fun F G => hι (by simp [hΦ, add_div, sum_add_distrib])
    map_smul' := fun a F => hι ?_ }, hΦ, hdeg⟩
  simp only [RingHom.id_apply, smul_eq_mul, map_mul, hΦ, map_smul, mul_sum]
  exact sum_congr rfl fun p _ => mul_div_assoc _ _ _

/-- **The dimension of the ring.** The ring of a valid configuration is finite dimensional, of
dimension the number of fixed points. -/
theorem IsValidWith.finite_and_finrank_cohomologyRing (h : c.IsValidWith arr) :
    Module.Finite ℝ (c.CohomologyRing arr) ∧
      Module.finrank ℝ (c.CohomologyRing arr) = Fintype.card (c.Point arr) := by
  classical
  obtain ⟨Φ, hΦ, hdeg⟩ := h.exists_linearMap_localSum
  obtain ⟨n, a, b, hab⟩ := c.exists_sum_mul_eq_diagonalWeight arr h.valid h.arrow
  let ε : MvPolynomial (c.Param k) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval fun _ => (0 : ℝ)
  have hε : ∀ P, ε P = constantCoeff P := fun P => by simp [ε]
  let B : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ) →ₗ[ℝ]
      Module.Dual ℝ (MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ)) :=
    (LinearMap.mul ℝ _).compr₂ (ε.toLinearMap.comp (Φ.restrictScalars ℝ))
  obtain ⟨hfin, hrank⟩ := QuantumGroup.Positivity.finrank_quotient_ker_specialForm
    (ev := fun p : c.Point arr => MvPolynomial.aeval (c.genValue arr p))
    (IsFractionRing.injective (MvPolynomial (c.Param k) ℝ)
      (FractionRing (MvPolynomial (c.Param k) ℝ)))
    (fun p => (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (c.diagonalWeight_self_ne_zero arr h.valid h.arrow p))
    hΦ hab (ε := ε) B (fun F G => rfl)
  let σ : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ) →ₐ[ℝ] MvPolynomial c.Gen ℝ :=
    MvPolynomial.mapAlgHom ε
  have hσε : ∀ F, σ F = MvPolynomial.map constantCoeff F := fun F => by
    rw [MvPolynomial.mapAlgHom_apply]
    exact congrArg (fun u => MvPolynomial.map u F) (RingHom.ext hε)
  let g := (Ideal.Quotient.mkₐ ℝ (c.radical arr)).toLinearMap.comp σ.toLinearMap
  have hσ : Function.Surjective σ := fun f =>
    ⟨MvPolynomial.map MvPolynomial.C f, by
      rw [hσε, MvPolynomial.map_map]
      rw [MvPolynomial.constantCoeff_comp_C, MvPolynomial.map_id]⟩
  have hg : Function.Surjective g :=
    Ideal.Quotient.mk_surjective.comp hσ
  have hker : LinearMap.ker B = LinearMap.ker g := by
    ext F
    have hB : ∀ G, B F G = c.degree arr (σ F * σ G) := fun G => by
      show ε (Φ (F * G)) = _
      rw [hε, hdeg, hσε, hσε, map_mul]
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    show B F = 0 ↔ Ideal.Quotient.mk (c.radical arr) (σ F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, h.mem_radical_iff]
    refine ⟨fun hF f => ?_, fun hF => LinearMap.ext fun G => (hB G).trans (hF _)⟩
    obtain ⟨G, rfl⟩ := hσ f
    rw [← hB, hF, LinearMap.zero_apply]
  let e := (Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, hrank]⟩

/-- The ring of a valid configuration has dimension the number of fixed points. -/
theorem IsValidWith.finrank_cohomologyRing (h : c.IsValidWith arr) :
    Module.finrank ℝ (c.CohomologyRing arr) = Fintype.card (c.Point arr) :=
  h.finite_and_finrank_cohomologyRing.2

/-- The dimension of a valid configuration with a fixed point is not negative. -/
theorem IsValidWith.dimension_nonneg (h : c.IsValidWith arr) [Nonempty (c.Point arr)] :
    0 ≤ c.dimension arr := by
  by_contra hd
  have hone : (1 : MvPolynomial c.Gen ℝ) ∈ c.radical arr := by
    refine h.mem_radical_iff.2 fun g => ?_
    rw [one_mul, ← sum_homogeneousComponent g, ← h.degreeMap_apply, map_sum]
    exact sum_eq_zero fun i _ =>
      h.degree_eq_zero (homogeneousComponent_isHomogeneous i g) (by omega)
  have : Subsingleton (c.CohomologyRing arr) :=
    Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 hone)
  exact Fintype.card_ne_zero
    (h.finrank_cohomologyRing.symm.trans Module.finrank_zero_of_subsingleton)

end HodgeRiemann.Configuration
