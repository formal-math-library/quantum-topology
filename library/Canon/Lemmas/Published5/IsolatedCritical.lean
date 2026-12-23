/-
The critical points of generalised Morse functions are isolated.
-/
import Canon.Lemmas.Published5.FramedFunction

/-!
# Isolated critical points

A nondegenerate critical point and a birth-death point of a function on a vector space are isolated
among the critical points.

## Main results

* `Manifold.IsGeneralizedMorseFunction.eventually_fderiv_ne_zero`: near every point of a vector
  space, with the exception of the point itself, a generalised Morse function has no critical
  points.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section NormalForm

/-- The coefficients `-2, …, -2, 2, …, 2` of the Hessian of the normal forms of index `m`. -/
def hessianWeight (m i : ℕ) : ℝ := if i < m then -2 else 2

variable {n m : ℕ} {v : Fin (n + 1) → ℝ}

/-- The differential of the birth-death normal form. -/
theorem fderiv_birthDeathNormalForm_eq (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (birthDeathNormalForm n m) v =
      ∑ i : Fin n, (hessianWeight m i * v i.castSucc) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i.castSucc +
      (3 * v (Fin.last n) ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n) := by
  refine HasFDerivAt.fderiv (f := birthDeathNormalForm n m)
    ((HasFDerivAt.fun_sum fun i _ => ?_).add
      (((hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) v).pow 3).congr_fderiv (by simp)))
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) i.castSucc v).pow 2
  unfold hessianWeight
  split_ifs
  · exact h1.neg.congr_fderiv (by simp [← neg_smul])
  · exact h1.congr_fderiv (by simp)

/-- The origin is the only critical point of the birth-death normal form. -/
theorem eq_zero_of_fderiv_birthDeathNormalForm (h : fderiv ℝ (birthDeathNormalForm n m) v = 0) :
    v = 0 := by
  rw [fderiv_birthDeathNormalForm_eq] at h
  funext j
  have h2 := congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) h
  refine Fin.lastCases (fun h2 => ?_) (fun i h2 => ?_) j h2
  · simpa [(Fin.castSucc_lt_last _).ne] using h2
  · have h3 : hessianWeight m i * v i.castSucc = 0 := by
      simpa [Pi.single_apply, (Fin.castSucc_lt_last i).ne'] using h2
    refine (mul_eq_zero.1 h3).resolve_left ?_
    unfold hessianWeight
    split_ifs <;> norm_num

/-- The Hessian of the birth-death normal form at the origin. -/
theorem fderiv_fderiv_birthDeathNormalForm_apply (u : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ (birthDeathNormalForm n m)) 0 u u =
      ∑ i : Fin n, hessianWeight m i * u i.castSucc ^ 2 := by
  let P (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h1 : ∀ i : Fin n, HasFDerivAt
      (fun v : Fin (n + 1) → ℝ => (hessianWeight m i * v i.castSucc) • P i.castSucc)
      ((hessianWeight m i • P i.castSucc).smulRight (P i.castSucc)) 0 := fun i =>
    ((P i.castSucc).hasFDerivAt.const_mul (hessianWeight m i)).smul_const (P i.castSucc)
  have h2 : HasFDerivAt (fun v : Fin (n + 1) → ℝ => (3 * v (Fin.last n) ^ 2) • P (Fin.last n))
      (0 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) 0 :=
    ((((P (Fin.last n)).hasFDerivAt.pow 2).const_mul 3).smul_const (P (Fin.last n))).congr_fderiv
      (by ext; simp [P])
  have h : HasFDerivAt (fderiv ℝ (birthDeathNormalForm n m))
      (∑ i : Fin n, (hessianWeight m i • P i.castSucc).smulRight (P i.castSucc)) 0 := by
    rw [show fderiv ℝ (birthDeathNormalForm n m) = _ from funext fderiv_birthDeathNormalForm_eq]
    exact ((HasFDerivAt.fun_sum fun i _ => h1 i).add h2).congr_fderiv (add_zero _)
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change hessianWeight m i * u i.castSucc * u i.castSucc = _
    ring

end NormalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A birth-death point is isolated among the critical points. -/
theorem IsBirthDeathPoint.eventually_fderiv_ne_zero {f : E → ℝ} {b : E} {m : ℕ}
    (h : IsBirthDeathPoint 𝓘(ℝ, E) f b m) : ∀ᶠ y in 𝓝[≠] b, fderiv ℝ f y ≠ 0 := by
  obtain ⟨n, e, φ, hs, h0, -, hf⟩ := h
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hs), self_mem_nhdsWithin]
    with y hy hyb hy0
  have hg : ∀ z, HasFDerivAt (fun z => f b + birthDeathNormalForm n m (e.equivFunL z))
      ((fderiv ℝ (birthDeathNormalForm n m) (e.equivFunL z)).comp
        (e.equivFunL : E →L[ℝ] Fin (n + 1) → ℝ)) z := fun z =>
    ((((contDiff_birthDeathNormalForm n m).differentiable (by simp) _).hasFDerivAt.comp z
      e.equivFunL.hasFDerivAt)).const_add _
  have h1 : f =ᶠ[𝓝 y] (fun z => f b + birthDeathNormalForm n m (e.equivFunL z)) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz using hf z hz
  have h2 := (fderiv_eq_zero_iff_of_partialDiffeomorph hy h1 (hg _).differentiableAt).1 hy0
  rw [(hg _).fderiv] at h2
  have h3 : fderiv ℝ (birthDeathNormalForm n m) (e.equivFunL (φ y)) = 0 := by
    ext w
    obtain ⟨u, rfl⟩ := e.equivFunL.surjective w
    exact congrArg (fun L : E →L[ℝ] ℝ => L u) h2
  have h4 : φ y = φ b :=
    h0 ▸ e.equivFunL.map_eq_zero_iff.1 (eq_zero_of_fderiv_birthDeathNormalForm h3)
  exact hyb (φ.injOn hy hs h4)

/-- The critical points of a generalised Morse function on a vector space are isolated. -/
theorem IsGeneralizedMorseFunction.eventually_fderiv_ne_zero [FiniteDimensional ℝ E]
    {f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯} (hf : IsGeneralizedMorseFunction 𝓘(ℝ, E) f) (x : E) :
    ∀ᶠ y in 𝓝[≠] x, fderiv ℝ f y ≠ 0 := by
  have hc : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  rcases hf x with h | ⟨-, h | ⟨m, h⟩⟩
  · rw [isRegularPoint_iff_fderiv_ne_zero (hc.differentiable (by simp) x)] at h
    exact mem_nhdsWithin_of_mem_nhds ((hc.continuous_fderiv (by simp)).continuousAt.eventually_ne h)
  · rw [isNondegenerateCriticalPoint_iff_fderiv_ne] at h
    exact SecondDerivative.eventually_fderiv_ne_zero (hc.of_le (by norm_cast)).contDiffAt h.1 h.2
  · exact h.eventually_fderiv_ne_zero

/-- The index of the Hessian at a birth-death point of index `m` is at most `m`. -/
theorem IsBirthDeathPoint.morseIndex_le {f : E → ℝ} {b : E} {m : ℕ}
    (h : IsBirthDeathPoint 𝓘(ℝ, E) f b m) : morseIndex 𝓘(ℝ, E) f b ≤ m := by
  obtain ⟨n, e, φ, hs, h0, hm, hf⟩ := h
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  let Φ := φ.trans e.equivFunL.toDiffeomorph.toPartialDiffeomorph
  have hs' : b ∈ Φ.source := ⟨hs, mem_univ _⟩
  have hΦ : Φ b = 0 := (congrArg e.equivFunL h0).trans (map_zero _)
  have hN := contDiff_birthDeathNormalForm n m
  have hd : fderiv ℝ (fun v => f b + birthDeathNormalForm n m v) =
      fderiv ℝ (birthDeathNormalForm n m) := funext fun v => fderiv_const_add _
  have h1 : f =ᶠ[𝓝 b] (fun v => f b + birthDeathNormalForm n m v) ∘ Φ := by
    filter_upwards [φ.open_source.mem_nhds hs] with z hz using hf z hz
  rw [morseIndex_of_partialDiffeomorph hs' h1 ((contDiff_const.add hN).of_le
    (by norm_cast)).contDiffAt
    (by rw [hd, hΦ, fderiv_birthDeathNormalForm_eq]; simp), hΦ]
  refine csSup_le' ?_
  rintro _ ⟨V, rfl, hV⟩
  let T : V →ₗ[ℝ] Fin m → ℝ :=
    (LinearMap.funLeft ℝ ℝ fun i : Fin m => (i.castLE hm).castSucc).comp V.subtype
  refine (LinearMap.finrank_le_finrank_of_injective (f := T)
    ((injective_iff_map_eq_zero T).2 fun u hu => ?_)).trans_eq (by simp)
  by_contra hne
  have h2 := hV u u.2 fun h => hne (Subtype.ext h)
  rw [secondDerivInChart_eq_fderiv, hd, fderiv_fderiv_birthDeathNormalForm_apply] at h2
  refine h2.not_ge (Finset.sum_nonneg fun i _ => ?_)
  by_cases hi : (i : ℕ) < m
  · have h3 : (u : Fin (n + 1) → ℝ) i.castSucc = 0 := congrFun hu ⟨i, hi⟩
    rw [h3]
    simp
  · rw [hessianWeight, if_neg hi]
    positivity

end Manifold
