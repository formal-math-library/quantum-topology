import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Linear forms on the overlap of two charts of a curve

Functions on the overlap of two charts are functions on the first chart modulo each function that is
not zero. So a linear form that kills the functions on the first chart is not zero on any ideal. We
use this for sums of such forms.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.exists_eq_add_mul`
* `ClassicalLanglands.Picard.TwoChartCurve.exists_forall_ne_zero`: submodules on which a sum of
  linear forms vanishes.
-/

noncomputable section

open Module

universe u

section Domain

variable {A K J : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {N : Submodule A (J → A)}

/-- A combination of vectors with coefficients in the field of fractions has a multiple that is a
combination over the ring. -/
theorem Submodule.exists_smul_eq_of_mem_span {y : J → K}
    (hy : y ∈ Submodule.span K ((algebraMap A K ∘ ·) '' (N : Set (J → A)))) :
    ∃ d ≠ 0, ∃ x ∈ N, algebraMap A K ∘ x = algebraMap A K d • y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, one_ne_zero, x, hx, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by ext; simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨d, hd, x, hx, h⟩ := hy
    obtain ⟨d', hd', x', hx', h'⟩ := hy'
    refine ⟨d * d', mul_ne_zero hd hd', d' • x + d • x', add_mem (N.smul_mem _ hx)
      (N.smul_mem _ hx'), funext fun j ↦ ?_⟩
    have h₁ := congrFun h j
    have h₂ := congrFun h' j
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, map_add, map_mul]
      at h₁ h₂ ⊢
    rw [h₁, h₂]
    ring
  | smul c y _ hy =>
    obtain ⟨d, hd, x, hx, h⟩ := hy
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) c
    have hq₀ : algebraMap A K q ≠ 0 := by
      simpa using nonZeroDivisors.ne_zero hq
    refine ⟨q * d, mul_ne_zero (nonZeroDivisors.ne_zero hq) hd, p • x, N.smul_mem _ hx,
      funext fun j ↦ ?_⟩
    have h₁ := congrFun h j
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul] at h₁ ⊢
    rw [h₁]
    field_simp

/-- **Linear forms without zero coefficients** vanish on a submodule of a free module of finite rank
that contains no multiple of a basis vector. -/
theorem Submodule.exists_forall_ne_zero [Infinite K] [Fintype J] [DecidableEq J]
    (h : ∀ j d, Pi.single j d ∈ N → d = 0) :
    ∃ g : J → K, (∀ j, g j ≠ 0) ∧ ∀ x ∈ N, ∑ j, g j * algebraMap A K (x j) = 0 := by
  let W : Submodule K (J → K) :=
    ⨅ x : N, LinearMap.ker (Fintype.linearCombination K (algebraMap A K ∘ x.1))
  have key (j : J) : ∃ g ∈ W, LinearMap.proj (R := K) (φ := fun _ ↦ K) j g ≠ 0 := by
    have hj : Pi.single j 1 ∉ Submodule.span K ((algebraMap A K ∘ ·) '' (N : Set (J → A))) := by
      intro hj
      obtain ⟨d, hd, x, hx, hx'⟩ := Submodule.exists_smul_eq_of_mem_span hj
      refine hd (h j d ?_)
      convert hx
      funext i
      refine IsFractionRing.injective A K (Eq.trans ?_ (congrFun hx' i).symm)
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hj
    refine ⟨fun i ↦ f (Pi.single i 1), (Submodule.mem_iInf _).2 fun x ↦ ?_, by simpa using hf⟩
    have h₁ : f (algebraMap A K ∘ x.1) = 0 := hf' (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
    rw [f.pi_apply_eq_sum_univ] at h₁
    refine Eq.trans ?_ h₁
    refine Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans (congrArg (_ * f ·) ?_)
    funext j
    simp [Pi.single_apply, eq_comm]
  obtain ⟨g, hg, hg'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W _ key
  exact ⟨g, hg', fun x hx ↦ (Submodule.mem_iInf _).1 hg ⟨x, hx⟩⟩

end Domain

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- Functions on the overlap are functions on the first chart modulo each function that is not
zero. -/
theorem exists_eq_add_mul {d : C.A} (hd : d ≠ 0) (a : C.A) : ∃ b x, a = C.i₀ b + d * x := by
  let π := Ideal.Quotient.mkₐ k (Ideal.span {d})
  let t := C.i₀ C.t
  have ht : t * C.i₁ C.s = 1 := C.mul_eq_one
  have hπt : IsUnit (π t) := (IsUnit.of_mul_eq_one _ ht).map π
  obtain ⟨n, d₀, hd₀⟩ := C.exists_pow₀ d
  have hd₀' : d₀ ≠ 0 := by
    rintro rfl
    refine hd (((IsUnit.of_mul_eq_one _ ht).pow n).mul_right_eq_zero.1 (hd₀.symm.trans ?_))
    exact map_zero C.i₀
  -- a polynomial in the coordinate that is a multiple of `d₀`
  let : Algebra (Polynomial k) C.A₀ := (Polynomial.aeval C.t : Polynomial k →ₐ[k] C.A₀).toAlgebra
  have : Module.Finite (Polynomial k) C.A₀ := C.finite₀
  obtain ⟨p, hp, hp'⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Polynomial k) d₀).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hd₀')
  have halg : IsAlgebraic k (π t) := ⟨p, hp, by
    obtain ⟨c, hc⟩ := hp'
    have h₁ : Polynomial.aeval (π t) p = π (C.i₀ (Polynomial.aeval C.t p)) := by
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    have h₂ : C.i₀ (Polynomial.aeval C.t p) = C.i₀ C.t ^ n * d * C.i₀ c :=
      (congrArg C.i₀ hc).trans ((map_mul C.i₀ _ _).trans (congrArg (· * _) hd₀))
    rw [h₁, h₂]
    refine Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton'.2 ⟨C.i₀ C.t ^ n * C.i₀ c, ?_⟩)
    ring⟩
  obtain ⟨u, hu, r, hr, h⟩ := halg.exists_nonzero_eq_adjoin_mul hπt.mem_nonZeroDivisors
  obtain ⟨m, a₀, ha₀⟩ := C.exists_pow₀ a
  have hs : π a ∈ (π.comp C.i₀).range := by
    have h₁ : π a = (r⁻¹ • u) ^ m * π (C.i₀ a₀) := by
      have h₂ : π (C.i₀ a₀) = π t ^ m * π a := by
        rw [← map_pow, ← map_mul]
        exact congrArg π ha₀
      have h₃ : r⁻¹ • u * π t = 1 := by
        rw [smul_mul_assoc, mul_comm, h, Algebra.algebraMap_eq_smul_one, smul_smul,
          inv_mul_cancel₀ hr, one_smul]
      rw [h₂, ← mul_assoc, ← mul_pow, h₃, one_pow, one_mul]
    rw [h₁]
    refine mul_mem (pow_mem (Subalgebra.smul_mem _ (Algebra.adjoin_le ?_ hu) _) _) ⟨a₀, rfl⟩
    rintro _ rfl
    exact ⟨C.t, rfl⟩
  obtain ⟨b, hb⟩ := hs
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hb.symm)
  exact ⟨b, x, by rw [mul_comm d, hx]; exact (add_sub_cancel _ _).symm⟩

variable {C}

/-- **Sums of linear forms on the overlap.** Let linear forms that are not zero kill the functions
on the first chart. If their sum vanishes on a submodule of a free module, then a linear form over
the field of fractions vanishes there that has no zero coefficient. -/
theorem exists_forall_ne_zero {K J : Type*} [Field K] [Infinite K] [Algebra C.A K]
    [IsFractionRing C.A K] [Fintype J] {l : J → Dual k C.A} (h₀ : ∀ j b, l j (C.i₀ b) = 0)
    (hl : ∀ j, l j ≠ 0) {N : Submodule C.A (J → C.A)} (hN : ∀ x ∈ N, ∑ j, l j (x j) = 0) :
    ∃ g : J → K, (∀ j, g j ≠ 0) ∧ ∀ x ∈ N, ∑ j, g j * algebraMap C.A K (x j) = 0 := by
  classical
  refine Submodule.exists_forall_ne_zero fun j d hd ↦ of_not_not fun hd₀ ↦ hl j ?_
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨b, x, rfl⟩ := C.exists_eq_add_mul hd₀ a
  have h := hN _ (N.smul_mem x hd)
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)] at h
  rw [map_add, h₀, zero_add, mul_comm]
  simpa using h

end ClassicalLanglands.Picard.TwoChartCurve
