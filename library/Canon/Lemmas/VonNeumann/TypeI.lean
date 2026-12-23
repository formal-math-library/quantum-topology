import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The factors of type I: all bounded operators on a Hilbert space

The algebra `allOperators H` of all bounded operators is a factor. When `H` is finite-dimensional
and nonzero it carries the normalised matrix trace, and it is finite-dimensional; when `H` is
infinite-dimensional it contains a non-unitary isometry and therefore carries no trace. In both
cases it is not a factor of type II₁.
-/

open scoped ComplexConjugate ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebra of all bounded operators on a Hilbert space is a factor. -/
theorem isFactor_allOperators : (allOperators H).IsFactorB := by
  intro z _ hz
  rw [mem_commutant_iff] at hz
  exact exists_eq_smul_one_of_commute_rankOne z fun u v => hz _ (mem_allOperators _)

variable (H) in
/-- The normalised trace `x ↦ tr x / dim H` on the bounded operators of a finite-dimensional
Hilbert space. -/
noncomputable def normalizedTrace (x : H →L[ℂ] H) : ℂ :=
  (Module.finrank ℂ H : ℂ)⁻¹ * LinearMap.trace ℂ H (x : H →ₗ[ℂ] H)

omit [CompleteSpace H] in
/-- The normalised trace as an average of diagonal coefficients in an orthonormal basis. -/
theorem normalizedTrace_eq_sum [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) :
    normalizedTrace H x = (Module.finrank ℂ H : ℂ)⁻¹ * ∑ i, inner ℂ (b i) (x (b i)) := by
  rw [normalizedTrace, LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- On a nonzero finite-dimensional Hilbert space the normalised trace is a trace on the algebra
of all operators. -/
theorem isTrace_allOperators_normalizedTrace [FiniteDimensional ℂ H] [Nontrivial H] :
    (allOperators H).IsTrace (normalizedTrace H) := by
  classical
  set n := Module.finrank ℂ H with hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Module.finrank_pos
    exact_mod_cast this.ne'
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := Module.finrank_pos
    exact_mod_cast this
  let b : OrthonormalBasis (Fin n) ℂ H := stdOrthonormalBasis ℂ H
  let ξ : ℕ → H := fun k => if h : k < n then ((Real.sqrt n : ℝ) : ℂ)⁻¹ • b ⟨k, h⟩ else 0
  have hξ0 : ∀ k, k ∉ Finset.range n → ξ k = 0 := by
    intro k hk
    have : ¬ k < n := by simpa using hk
    simp [ξ, this]
  refine ⟨⟨ξ, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range n) ?_
    intro k hk
    simp [hξ0 k hk]
  · intro x _
    rw [normalizedTrace_eq_sum b, tsum_eq_sum (s := Finset.range n), Finset.sum_range,
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < n := i.2
      simp only [ξ, hi, dif_pos, Fin.eta, map_smul, inner_smul_left, inner_smul_right]
      rw [← mul_assoc]
      congr 1
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hnpos.le]
      rfl
    · intro k hk
      simp [hξ0 k hk]
  · rw [normalizedTrace]
    have : ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 := rfl
    rw [this, LinearMap.trace_one, ← hn]
    exact inv_mul_cancel₀ hn0
  · intro x _ y _
    rw [normalizedTrace, normalizedTrace]
    congr 1
    exact LinearMap.trace_mul_comm ℂ (x : H →ₗ[ℂ] H) (y : H →ₗ[ℂ] H)
  · intro x _ hx
    rw [normalizedTrace_eq_sum b] at hx
    have h : ∀ i, inner ℂ (b i) ((star x * x) (b i)) = ((‖x (b i)‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    simp_rw [h] at hx
    rw [← Complex.ofReal_sum] at hx
    have hsum : ∑ i, ‖x (b i)‖ ^ 2 = 0 := by
      have := (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hn0)
      exact_mod_cast this
    have hzero : ∀ i, x (b i) = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hsum i
        (Finset.mem_univ i)
      simpa using this
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    simpa using hzero i

/-- On an infinite-dimensional Hilbert space there is an isometry that is not unitary. -/
theorem exists_isometry_not_unitary (hH : ¬ FiniteDimensional ℂ H) :
    ∃ v : H →L[ℂ] H, star v * v = 1 ∧ v * star v ≠ 1 := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hw : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite w
    exact hH (b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
  obtain ⟨g, hginj, hgsurj⟩ : ∃ g : w → w, Function.Injective g ∧ ¬ Function.Surjective g := by
    obtain ⟨e⟩ : Nonempty (ℕ ↪ w) := ⟨Infinite.natEmbedding w⟩
    refine ⟨fun i => if h : i ∈ Set.range e then e (Classical.choose h + 1) else i, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
      · simp only [hi, hj, dif_pos] at hij
        have := e.injective hij
        have h2 : Classical.choose hi = Classical.choose hj := by omega
        rw [← Classical.choose_spec hi, ← Classical.choose_spec hj, h2]
      · simp only [hi, hj, dif_pos, dif_neg, not_false_iff] at hij
        exact absurd ⟨_, hij⟩ hj
      · simp only [hi, hj, dif_pos, dif_neg, not_false_iff] at hij
        exact absurd ⟨_, hij.symm⟩ hi
      · simpa only [hi, hj, dif_neg, not_false_iff] using hij
    · intro hs
      obtain ⟨i, hi⟩ := hs (e 0)
      by_cases h : i ∈ Set.range e
      · simp only [h, dif_pos] at hi
        have := e.injective hi
        omega
      · simp only [h, dif_neg, not_false_iff] at hi
        exact h ⟨0, hi.symm⟩
  have hu : Orthonormal ℂ (fun i => b (g i)) := b.orthonormal.comp g hginj
  let V : H →ₗᵢ[ℂ] H := hu.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  refine ⟨V.toContinuousLinearMap, ?_, ?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    ext x
    apply ext_inner_left ℂ
    intro y
    simp [ContinuousLinearMap.adjoint_inner_right]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, g i ≠ i₀ := by
      by_contra h
      push Not at h
      exact hgsurj h
    have hperp : ∀ y : H, inner ℂ (b i₀) (V y) = 0 := by
      intro y
      have hsum := hu.orthogonalFamily.hasSum_linearIsometry (b.repr y)
      have := (hsum.mapL (innerSL ℂ (b i₀))).unique
        (by
          have : (fun i => (innerSL ℂ (b i₀))
              ((LinearIsometry.toSpanSingleton ℂ H (hu.1 i)) ((b.repr y) i))) =
              fun _ => (0 : ℂ) := by
            funext i
            simp [LinearIsometry.toSpanSingleton_apply, b.orthonormal.inner_eq_zero (hi₀ i).symm]
          rw [this]
          exact hasSum_zero)
      simpa [V] using this
    intro h
    have h1 := congrArg (fun T : H →L[ℂ] H => inner ℂ (b i₀) (T (b i₀))) h
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1
    have h2 : inner ℂ (b i₀) (V.toContinuousLinearMap (star V.toContinuousLinearMap (b i₀))) = 0 :=
      hperp _
    rw [h2, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i₀] at h1
    simp at h1

/-- The algebra of all bounded operators on an infinite-dimensional Hilbert space has no
trace. -/
theorem not_isTrace_allOperators (hH : ¬ FiniteDimensional ℂ H) (τ : (H →L[ℂ] H) → ℂ) :
    ¬ (allOperators H).IsTrace τ := by
  intro hτ
  obtain ⟨v, hv, hv'⟩ := exists_isometry_not_unitary hH
  exact hv' (hτ.mul_star_eq_one_of_star_mul_eq_one (mem_allOperators v) hv)

/-- The algebra of all bounded operators on a finite-dimensional Hilbert space is
finite-dimensional. -/
theorem finiteDimensional_allOperators [FiniteDimensional ℂ H] :
    FiniteDimensional ℂ (allOperators H).toStarSubalgebra := by
  have h : FiniteDimensional ℂ (H →L[ℂ] H) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H) (F' := H))
  exact FiniteDimensional.of_injective
    ((allOperators H).toStarSubalgebra.toSubalgebra.toSubmodule.subtype)
    Subtype.val_injective

/-- The algebra of all bounded operators on an infinite-dimensional Hilbert space is
infinite-dimensional. -/
theorem not_finiteDimensional_allOperators (hH : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ (allOperators H).toStarSubalgebra := by
  intro hfin
  apply hH
  have hne : ∃ u : H, u ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Subsingleton H := ⟨fun a b => by rw [hall a, hall b]⟩
    exact hH inferInstance
  obtain ⟨u, hu⟩ := hne
  let f : H →ₗ[ℂ] (allOperators H).toStarSubalgebra :=
    { toFun := fun w => ⟨InnerProductSpace.rankOne ℂ w u, mem_allOperators _⟩
      map_add' := fun a b => by
        apply Subtype.ext
        ext w
        simp [InnerProductSpace.rankOne_apply]
      map_smul' := fun c a => by
        apply Subtype.ext
        ext w
        simp [InnerProductSpace.rankOne_apply, smul_smul] }
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun T : (allOperators H).toStarSubalgebra => (T : H →L[ℂ] H) u) hab
    have huu : inner ℂ u u ≠ 0 := by simpa [inner_self_eq_zero] using hu
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, InnerProductSpace.rankOne_apply] at h1
    exact smul_right_injective H huu h1
  exact FiniteDimensional.of_injective f hf

/-- The space `ℓ²` of square-summable complex sequences is infinite-dimensional. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  have hb : Orthonormal ℂ fun n : ℕ => (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have := hb.linearIndependent.finite
  exact not_finite ℕ

/-- The algebra of all bounded operators on a Hilbert space is never a factor of type II₁. -/
theorem not_isIIOneFactor_allOperators : ¬ (allOperators H).IsIIOneFactor := by
  rintro ⟨-, hdim, τ, hτ⟩
  by_cases hH : FiniteDimensional ℂ H
  · exact hdim finiteDimensional_allOperators
  · exact not_isTrace_allOperators hH τ hτ

end VonNeumannAlgebra
