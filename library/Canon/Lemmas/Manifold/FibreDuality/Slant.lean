/-
Integrals over a closed factor of the product of a one-form and a form on a product.
-/
import Canon.Lemmas.Supplements.Dolbeault.WedgeOne
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.ProductForm.FibreStokes
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Integrals of a one-form against the slices of an exact form

## Main results

* `Manifold.extDeriv_wedgeOne_of_closed`: `d (α ∧ a) = -(α ∧ da)` for a closed one-form `α`.
* `Manifold.sliceRight_wedgeOne_snd`: the slices of the product with a one-form of the second
  factor.
* `Manifold.exists_integral_wedgeOne_slice_extDeriv_eq`: the integrals of a closed one-form of a
  closed factor against the slices of an exact form are an exact form.
* `Manifold.exists_integral_differential_wedge_slice_eq`: so are those of an exact one-form against
  the slices of a closed form.
-/

open Module Set Function ContinuousAlternatingMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Leibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- The exterior derivative of a form with renamed degree. -/
theorem extDeriv_apply_finCongr {p q : ℕ} (h : p = q)
    {a : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hab : ∀ x u, a x (u ∘ finCongr h) = b x u)
    (x : M) (v : Fin (q + 1) → TangentSpace I x) :
    extDeriv I a x (v ∘ finCongr (congrArg (· + 1) h)) = extDeriv I b x v := by
  subst h
  rw [show a = b from funext fun x => ContinuousAlternatingMap.ext (hab x)]
  rfl

/-- The integral of a form with renamed degree. -/
theorem integral_eq_of_finCongr [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] [CompactSpace M] (o : Orientation I M) {p q : ℕ} (h : p = q)
    {a : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hab : ∀ x u, a x (u ∘ finCongr h) = b x u) :
    integral I o a = integral I o b := by
  subst h
  rw [show a = b from funext fun x => ContinuousAlternatingMap.ext (hab x)]

/-- `d (α ∧ a) = -(α ∧ da)` for a closed one-form `α`. -/
theorem extDeriv_wedgeOne_of_closed {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm I α) (hd : extDeriv I α = 0)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I a) :
    extDeriv I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α a) =
      -wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α (extDeriv I a) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [← extDeriv_apply_finCongr (Nat.add_comm 1 k)
    (Supplements.WedgeOne.wedgeForms_eq_wedgeOne α a) x v]
  have h := WedgeAlgebra.extDeriv_wedgeForms_apply hα ha x
    (v ∘ finCongr (congrArg (· + 1) (Nat.add_comm 1 k)))
  rw [hd] at h
  have h0 := WedgeAlgebra.wedgeAt_smul_left (E := E) (0 : ℝ) (0 : E [⋀^Fin 2]→L[ℝ] ℝ) (a x)
  rw [zero_smul, zero_smul] at h0
  refine h.trans ?_
  have h1 := Supplements.WedgeOne.wedgeForms_eq_wedgeOne α (extDeriv I a) x v
  refine (congrArg₂ (· + ·) (congrArg (fun f : E [⋀^Fin (2 + k)]→L[ℝ] ℝ => f _) h0)
    (congrArg ((-1 : ℝ) ^ 1 • ·) h1)).trans ?_
  change (0 : ℝ) + (-1) ^ 1 * _ = -_
  rw [zero_add, pow_one, neg_one_mul]
  rfl

end Leibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {j k m : ℕ}

/-- The slices of the product of a one-form of the second factor and a form on a product, with the
vectors of the first factor put first. -/
theorem sliceRight_wedgeOne_snd (α : (y : N) → TangentSpace J y [⋀^Fin 1]→L[ℝ] ℝ)
    (K : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ) (h : j + k = m)
    (h' : j + (k + 1) = m + 1) (x : M) (v : Fin j → TangentSpace I x) :
    sliceRight (wedgeOne (I.prod J) (ContinuousLinearMap.mul ℝ ℝ)
        (pullback (I.prod J) J Prod.snd α) K) h' x v =
      (-1 : ℝ) ^ j • wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) α (sliceRight K h x v) := by
  funext y
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hα : ∀ u : E × F, pullback (I.prod J) J Prod.snd α (x, y) ![u] = α y ![u.2] := fun u => by
    refine (pullback_apply (I := I.prod J) (I' := J) Prod.snd α (x, y) ![u]).trans
      (congrArg (α y) (funext fun i => ?_))
    rw [mfderiv_snd, Subsingleton.elim i 0]
    rfl
  rw [sliceRight_apply, wedgeOne_apply, ← Equiv.sum_comp (appendSlots h'), Fintype.sum_sum_type,
    Finset.sum_eq_zero, zero_add]
  · change _ = (-1 : ℝ) ^ j * wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) α (sliceRight K h x v) y w
    rw [wedgeOne_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e1 : elimVectors h' v w (appendSlots h' (Sum.inr b)) = ((0, w b) : E × F) := by
      rw [elimVectors, Equiv.symm_apply_apply]
      rfl
    have e2 : Fin.removeNth (appendSlots h' (Sum.inr b)) (elimVectors h' v w) =
        elimVectors h v (Fin.removeNth b w) := removeNth_appendSlots_inr h' h _ _ b
    have e3 : ((appendSlots h' (Sum.inr b) : Fin (m + 1)) : ℕ) = j + b := by simp [appendSlots]
    rw [e1, hα, e2, e3, sliceRight_apply, pow_add, mul_smul]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · intro a _
    have e1 : elimVectors h' v w (appendSlots h' (Sum.inl a)) = ((v a, 0) : E × F) := by
      rw [elimVectors, Equiv.symm_apply_apply]
      rfl
    have e0 : α y ![((v a, 0) : E × F).2] = 0 := (α y).map_coord_zero 0 rfl
    rw [e1, hα, e0, _root_.map_zero, _root_.zero_apply, smul_zero]

/-- The slices of the pull-back by a map of the second factor. -/
theorem sliceRight_pullback_prodMap {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace G' N'] {f : N' → N} (hf : MDifferentiable J' J f)
    (K : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ) (h : j + k = m) (x : M)
    (v : Fin j → TangentSpace I x) :
    sliceRight (pullback (I.prod J') (I.prod J) (Prod.map id f) K) h x v =
      pullback J' J f (sliceRight K h x v) := by
  funext y
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [pullback_apply, sliceRight_apply, sliceRight_apply, pullback_apply]
  refine congrArg (K (x, f y)) (funext fun i => ?_)
  rw [mfderiv_prodMap mdifferentiableAt_id (hf y), mfderiv_id]
  simp only [elimVectors]
  rcases (appendSlots h).symm i with b | b
  · exact Prod.ext rfl (mfderiv J' J f y).map_zero
  · exact Prod.ext rfl rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N]

/-- The integrals over a closed factor of the slices of an exact form are an exact form. -/
theorem exists_integral_slice_extDeriv_eq (o : Orientation J N) (hk : k + 1 = finrank ℝ F)
    {Ψ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ} (hΨ : IsSmoothForm (I.prod J) Ψ)
    (h : j + 1 + (k + 1) = m + 1) :
    ∃ β ∈ exactForms I M (j + 1), ∀ x v,
      integral J o (sliceRight (extDeriv (I.prod J) Ψ) h x v) = β x v := by
  have h0 : j + finrank ℝ F = m := by omega
  refine ⟨extDeriv I (fibreIntegral o Ψ h0),
    ⟨⟨fibreIntegral o Ψ h0, isSmoothForm_fibreIntegral hΨ o h0⟩, rfl⟩, fun x v => ?_⟩
  have hcast : ∀ {r : ℕ} (_ : r = finrank ℝ F) (hr : j + 1 + r = m + 1),
      integral J o (sliceRight (extDeriv (I.prod J) Ψ) hr x v) =
        extDeriv I (fibreIntegral o Ψ h0) x v := by
    rintro r rfl hr
    rw [extDeriv_fibreIntegral (by omega) hΨ o h0 hr, fibreIntegral_apply hΨ.extDeriv]
  exact hcast hk h

/-- The integrals of a closed one-form of a closed factor against the slices of an exact form are an
exact form. -/
theorem exists_integral_wedgeOne_slice_extDeriv_eq (o : Orientation J N) (hk : k + 1 = finrank ℝ F)
    {α : (y : N) → TangentSpace J y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm J α)
    (hd : extDeriv J α = 0) {L : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ}
    (hL : IsSmoothForm (I.prod J) L) (h : j + 1 + k = m + 1) :
    ∃ β ∈ exactForms I M (j + 1), ∀ x v, integral J o (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) α
      (sliceRight (extDeriv (I.prod J) L) h x v)) = β x v := by
  have hs : ContMDiff (I.prod J) J ∞ (Prod.snd : M × N → N) := contMDiff_snd
  have hα' := hα.pullback hs
  have hd' : extDeriv (I.prod J) (pullback (I.prod J) J (Prod.snd : M × N → N) α) = 0 := by
    rw [extDeriv_pullback hα hs, hd, pullback_zero]
  have h' : j + 1 + (k + 1) = m + 1 + 1 := by omega
  obtain ⟨β, hβ, hβv⟩ := exists_integral_slice_extDeriv_eq o hk (hα'.wedgeOne
    (ContinuousLinearMap.mul ℝ ℝ) hL) h'
  refine ⟨(-1 : ℝ) ^ j • β, Submodule.smul_mem _ _ hβ, fun x v => ?_⟩
  have h1 := hβv x v
  rw [extDeriv_wedgeOne_of_closed hα' hd' hL] at h1
  set W := wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) α (sliceRight (extDeriv (I.prod J) L) h x v)
  have h2 : sliceRight (-wedgeOne (I.prod J) (ContinuousLinearMap.mul ℝ ℝ)
      (pullback (I.prod J) J Prod.snd α) (extDeriv (I.prod J) L)) h' x v = (-1 : ℝ) ^ j • W := by
    funext y
    refine ContinuousAlternatingMap.ext fun w => ?_
    have h3 := congrArg (fun f => f y w)
      (sliceRight_wedgeOne_snd α (extDeriv (I.prod J) L) h h' x v)
    simp only [sliceRight_apply] at h3
    rw [sliceRight_apply]
    refine (congrArg Neg.neg h3).trans ?_
    change -((-1 : ℝ) ^ (j + 1) * W y w) = (-1) ^ j * W y w
    ring
  rw [h2, integral_smul_top o hk] at h1
  change integral J o W = (-1 : ℝ) ^ j * β x v
  rw [← h1, smul_eq_mul, ← mul_assoc, ← mul_pow]
  simp

/-- The integrals of an exact one-form of a closed factor against the slices of a closed form are an
exact form. -/
theorem exists_integral_differential_wedge_slice_eq (o : Orientation J N)
    (hk : k + 1 = finrank ℝ F) {g : N → ℝ} (hg : ContMDiff J 𝓘(ℝ) ∞ g)
    {K : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hK : IsSmoothForm (I.prod J) K) (hd : extDeriv (I.prod J) K = 0) (h : j + 1 + k = m + 1) :
    ∃ β ∈ exactForms I M (j + 1), ∀ x v, integral J o (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ)
      (differential J g) (sliceRight K h x v)) = β x v := by
  have hs : ContMDiff (I.prod J) J ∞ (Prod.snd : M × N → N) := contMDiff_snd
  have hgs : ContMDiff (I.prod J) 𝓘(ℝ) ∞ fun p : M × N => g p.2 := hg.comp hs
  have h' : j + 1 + (k + 1) = m + 1 + 1 := by omega
  obtain ⟨β, hβ, hβv⟩ := exists_integral_slice_extDeriv_eq o hk (IsSmoothForm.fun_smul hgs hK) h'
  refine ⟨(-1 : ℝ) ^ (j + 1) • β, Submodule.smul_mem _ _ hβ, fun x v => ?_⟩
  have h1 := hβv x v
  have h0 : differential (I.prod J) (fun p : M × N => g p.2) =
      pullback (I.prod J) J Prod.snd (differential J g) :=
    (extDeriv_pullback (isSmoothForm_functionForm hg) hs)
  have h3 : (fun p : M × N => g p.2 • (0 : (p : M × N) →
      TangentSpace (I.prod J) p [⋀^Fin (m + 1 + 1)]→L[ℝ] ℝ) p) = 0 := funext fun p => smul_zero _
  rw [extDeriv_fun_smul hgs hK, hd, h3, add_zero, h0, sliceRight_wedgeOne_snd _ _ h h',
    integral_smul_top o hk] at h1
  change _ = (-1 : ℝ) ^ (j + 1) * β x v
  rw [← h1, smul_eq_mul, ← mul_assoc, ← mul_pow]
  simp

end Manifold
