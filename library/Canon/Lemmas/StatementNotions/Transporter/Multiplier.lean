/-
Eigenvectors of a family of elements of a Lie algebra along a connection.
-/
import Canon.Lemmas.StatementNotions.Transporter.Eigenline

/-!
# Multipliers of eigenvectors

Let `m` be a polynomial family of elements of a Lie algebra, over the time and a vector space, whose
derivative by the time is `⁅a, m⁆`.  If an eigenspace of `m` is a line at general points, it has an
eigenvector `v` with `v' = ⁅a, v⁆ + l v` for a function `l`, its multiplier.  This does not change
if `v` is replaced by a multiple, and it is additive for brackets.

## Main results

* `StatementNotions.exists_eigenvector`: the eigenvector and its multiplier.
* `StatementNotions.derive_lie_eq`: the multiplier of a bracket.
* `StatementNotions.exists_translate`: the multiplier of a translate.
-/

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection LieAlgebra Module TensorProduct

namespace StatementNotions

variable {K V L : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {a v w : FunctionRing K (K × V) ⊗[K] L} {c l l' : FunctionRing K (K × V)}

/-- The eigenvalue of a bracket is the sum of the eigenvalues. -/
theorem lie_lie_eq_smul {A M : Type*} [CommRing A] [LieRing M] [LieAlgebra A M] {m v w : M}
    {c c' : A} (hv : ⁅m, v⁆ = c • v) (hw : ⁅m, w⁆ = c' • w) : ⁅m, ⁅v, w⁆⁆ = (c + c') • ⁅v, w⁆ := by
  rw [leibniz_lie, hv, hw, smul_lie, lie_smul, add_smul]

omit [FiniteDimensional K L] in
/-- The multiplier of a bracket is the sum of the multipliers. -/
theorem derive_lie_eq (hv : derive L (timeDerivation K V) v = ⁅a, v⁆ + l • v)
    (hw : derive L (timeDerivation K V) w = ⁅a, w⁆ + l' • w) :
    derive L (timeDerivation K V) ⁅v, w⁆ = ⁅a, ⁅v, w⁆⁆ + (l + l') • ⁅v, w⁆ := by
  rw [derive_lie, hv, hw, leibniz_lie a v w, add_lie, lie_add, smul_lie, lie_smul, add_smul]
  abel

omit [FiniteDimensional K L] in
/-- The derivatives of the eigenvectors of `m` are eigenvectors up to the brackets with `a`. -/
theorem lie_derive_sub {m : FunctionRing K (K × V) ⊗[K] L}
    (hm : derive L (timeDerivation K V) m = ⁅a, m⁆) (hc : timeDerivation K V c = 0)
    (hv : ⁅m, v⁆ = c • v) :
    ⁅m, derive L (timeDerivation K V) v - ⁅a, v⁆⁆ =
      c • (derive L (timeDerivation K V) v - ⁅a, v⁆) := by
  have h := congrArg (derive L (timeDerivation K V)) hv
  rw [derive_lie, derive_smul, hm, hc, lie_lie, hv, lie_smul] at h
  rw [lie_sub]
  linear_combination (norm := module) h

omit [FiniteDimensional K L] in
/-- The multiplier does not depend on the multiple. -/
theorem multiplier_eq (hcv : c • v ≠ 0)
    (h : derive L (timeDerivation K V) (c • v) = ⁅a, c • v⁆ + l • c • v)
    (hv : derive L (timeDerivation K V) v = ⁅a, v⁆ + l' • v) : l = l' := by
  have h1 : timeDerivation K V c = (l - l') * c := by
    refine smul_left_injective _ (right_ne_zero_of_smul hcv) ?_
    rw [derive_smul, hv, lie_smul] at h
    linear_combination (norm := module) h
  exact sub_eq_zero.1 (eq_zero_of_timeDerivation_eq_mul (left_ne_zero_of_smul hcv) h1)

/-- The translate of an eigenvector by a symmetry of `m` and `a`. -/
theorem exists_translate {m : FunctionRing K (K × V) ⊗[K] L} (σ : V ≃ₗ[K] V)
    (hm : ∀ s x, valueAt (s, σ x) m = valueAt (s, x) m)
    (ha : ∀ s x, valueAt (s, σ x) a = valueAt (s, x) a) (hv0 : v ≠ 0) (hv : ⁅m, v⁆ = c • v)
    (hl : derive L (timeDerivation K V) v = ⁅a, v⁆ + l • v) {c' l' : FunctionRing K (K × V)}
    (hc : ∀ s x, evalAt (s, x) c' = evalAt (s, σ x) c)
    (hl' : ∀ s x, evalAt (s, x) l' = evalAt (s, σ x) l) :
    ∃ w, w ≠ 0 ∧ ⁅m, w⁆ = c' • w ∧ derive L (timeDerivation K V) w = ⁅a, w⁆ + l' • w := by
  let τ : K × V →ₗ[K] K × V := LinearMap.prodMap LinearMap.id σ.toLinearMap
  obtain ⟨w, hw⟩ := exists_valueAt_eq ((isPolynomialMap_valueAt v).comp (isPolynomialMap_linear τ))
  have hw (s x) : valueAt (s, x) w = valueAt (s, σ x) v := hw (s, x)
  refine ⟨w, fun h0 ↦ hv0 (ext_valueAt fun ⟨s, x⟩ ↦ ?_), ext_valueAt fun ⟨s, x⟩ ↦ ?_,
    ext_valueAt fun ⟨s, x⟩ ↦ ?_⟩
  · rw [← σ.apply_symm_apply x, ← hw, h0, map_zero, map_zero]
  · rw [valueAt_lie, valueAt_smul, hw, ← hm, ← valueAt_lie, hv, valueAt_smul, hc]
  · rw [valueAt_derive_congr (fun s ↦ hw s x), hl, map_add, map_add, valueAt_lie, valueAt_lie,
      valueAt_smul, valueAt_smul, hw, ha, hl']

/-- **An eigenvector and its multiplier.** -/
theorem exists_eigenvector {m : FunctionRing K (K × V) ⊗[K] L}
    (hm : derive L (timeDerivation K V) m = ⁅a, m⁆) (hc : timeDerivation K V c = 0)
    {D : FunctionRing K (K × V)} (hD : D ≠ 0) (hker : ∀ p, evalAt p D ≠ 0 →
      ∃ u ≠ 0, LinearMap.ker (ad K L (valueAt p m) - evalAt p c • 1) = K ∙ u) :
    ∃ (v : FunctionRing K (K × V) ⊗[K] L) (l : FunctionRing K (K × V)),
      (∃ x, valueAt (0, x) v ≠ 0) ∧ ⁅m, v⁆ = c • v ∧
        derive L (timeDerivation K V) v = ⁅a, v⁆ + l • v ∧ ∀ w l', w ≠ 0 → ⁅m, w⁆ = c • w →
          derive L (timeDerivation K V) w = ⁅a, w⁆ + l' • w → l' = l := by
  obtain ⟨v, hv, hv1, hv2⟩ := exists_ker_eq_multiples
    (T := ad (FunctionRing K (K × V)) _ m - c • 1)
    (T' := fun p ↦ ad K L (valueAt p m) - evalAt p c • 1) (fun p w ↦ by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, ad_apply, ad_apply, valueAt_lie]
      exact congrArg _ (valueAt_smul p c w)) hD hker
  have hmv : ⁅m, v⁆ = c • v := sub_eq_zero.1 hv
  obtain ⟨l, hl⟩ := hv2 _ (sub_eq_zero.2 (lie_derive_sub hm hc hmv))
  rw [sub_eq_iff_eq_add'] at hl
  refine ⟨v, l, exists_valueAt_zero_ne_zero hv1, hmv, hl, fun w l' hw hmw hlw ↦ ?_⟩
  obtain ⟨q, rfl⟩ := hv2 w (sub_eq_zero.2 hmw)
  exact multiplier_eq hw hlw hl

end StatementNotions
