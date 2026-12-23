/-
The complex structures of a real plane with a given orientation.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Trace

/-!
# Complex structures of a plane

The complex structures of a real plane which induce the orientation of one of them, `I`, are a
vector space: they are `√(1 + ν²) I + ν` for the linear maps `ν` that anticommute with `I`.

## Main definitions and results

* `StatementNotions.OpenModuli.antiPart`, `StatementNotions.OpenModuli.ofAntiPart`.
* `StatementNotions.OpenModuli.ofAntiPart_antiPart`.
-/

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector and its multiple by `i` span the plane. -/
theorem exists_eq_smul_add_smul (hE : Module.finrank ℝ E = 2) {I : E →L[ℝ] E}
    (hI : ∀ v, I (I v) = -v) {v : E} (hv : v ≠ 0) (w : E) : ∃ a b : ℝ, w = a • v + b • I v := by
  have hli : LinearIndependent ℝ ![v, I v] := by
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have h1 : a • I v - b • v = 0 := by
      have := congrArg I h
      rwa [map_add, map_smul, map_smul, hI, map_zero, smul_neg, ← sub_eq_add_neg] at this
    have h2 : (a * a + b * b) • v = 0 := by
      have h3 : a • (a • v + b • I v) - b • (a • I v - b • v) = 0 := by rw [h, h1]; simp
      rw [← h3]
      module
    have h3 := (smul_eq_zero.1 h2).resolve_right hv
    exact ⟨by nlinarith, by nlinarith⟩
  have := Module.finite_of_finrank_eq_succ hE
  have h := hli.span_eq_top_of_card_eq_finrank' (by simp [hE])
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 (h ▸ Submodule.mem_top : w ∈ _)
  exact ⟨a, b, h.symm⟩

/-- The square of a map that anticommutes with `I` is a nonnegative number. -/
theorem exists_comp_self_eq_smul (hE : Module.finrank ℝ E = 2) {I ν : E →L[ℝ] E}
    (hI : ∀ v, I (I v) = -v) (hν : ∀ v, ν (I v) = -I (ν v)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v, ν (ν v) = c • v := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨a, b, h⟩ := exists_eq_smul_add_smul hE hI hv (ν v)
  have h1 : ν (ν v) = (a * a + b * b) • v := by
    rw [h, map_add, map_smul, map_smul, hν, h, map_add, map_smul, map_smul, hI]
    module
  refine ⟨a * a + b * b, add_nonneg (mul_self_nonneg a) (mul_self_nonneg b), fun w => ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_eq_smul_add_smul hE hI hv w
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hν, map_neg, hν, neg_neg, h1,
    map_smul]
  module

/-- The number whose product with `1` is the square of a map that anticommutes with `I`. -/
def halfTrace (ν : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E (ν.toLinearMap ∘ₗ ν.toLinearMap) / 2

theorem halfTrace_eq (hE : Module.finrank ℝ E = 2) {ν : E →L[ℝ] E} {c : ℝ}
    (h : ∀ v, ν (ν v) = c • v) : halfTrace ν = c := by
  have h1 : ν.toLinearMap ∘ₗ ν.toLinearMap = c • LinearMap.id := LinearMap.ext h
  have := Module.finite_of_finrank_eq_succ hE
  rw [halfTrace, h1, map_smul, LinearMap.trace_id, hE]
  simp

/-- The complex structure with a given part that anticommutes with `I`. -/
def ofAntiPart (I ν : E →L[ℝ] E) : E →L[ℝ] E := √(1 + halfTrace ν) • I + ν

/-- The part of a map that anticommutes with `I`. -/
def antiPart (I J : E →L[ℝ] E) : E →L[ℝ] E := (2⁻¹ : ℝ) • (J + I ∘L J ∘L I)

theorem antiPart_apply (I J : E →L[ℝ] E) (v : E) :
    antiPart I J v = (2⁻¹ : ℝ) • (J v + I (J (I v))) := rfl

theorem antiPart_anti {I J : E →L[ℝ] E} (hI : ∀ v, I (I v) = -v) (v : E) :
    antiPart I J (I v) = -I (antiPart I J v) := by
  rw [antiPart_apply, antiPart_apply, hI, map_smul, map_add, hI, map_neg, map_neg]
  module

/-- These are complex structures. -/
theorem ofAntiPart_ofAntiPart (hE : Module.finrank ℝ E = 2) {I ν : E →L[ℝ] E}
    (hI : ∀ v, I (I v) = -v) (hν : ∀ v, ν (I v) = -I (ν v)) (v : E) :
    ofAntiPart I ν (ofAntiPart I ν v) = -v := by
  obtain ⟨c, hc, h⟩ := exists_comp_self_eq_smul hE hI hν
  have h1 : ∀ v, ofAntiPart I ν v = √(1 + c) • I v + ν v := fun v => by
    rw [ofAntiPart, halfTrace_eq hE h]
    rfl
  have h2 : √(1 + c) * √(1 + c) = 1 + c := Real.mul_self_sqrt (by positivity)
  rw [h1, h1, map_add, map_add, map_smul, map_smul, hI, h, hν, smul_add, smul_smul, h2]
  module

/-- They induce the orientation of `I`. -/
theorem ofAntiPart_oriented (hE : Module.finrank ℝ E = 2) {I ν : E →L[ℝ] E}
    (hI : ∀ v, I (I v) = -v) (hν : ∀ v, ν (I v) = -I (ν v)) (v : E) :
    ∃ s t : ℝ, 0 < t ∧ ofAntiPart I ν v = s • v + t • I v := by
  obtain ⟨c, hc, h⟩ := exists_comp_self_eq_smul hE hI hν
  have h1 : ∀ v, ofAntiPart I ν v = √(1 + c) • I v + ν v := fun v => by
    rw [ofAntiPart, halfTrace_eq hE h]
    rfl
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, 1, one_pos, by simp⟩
  obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul hE hI hv (ν v)
  have h2 : c = a * a + b * b := by
    have h3 : (c - (a * a + b * b)) • v = 0 := by
      rw [sub_smul, ← h, hab, map_add, map_smul, map_smul, hν, hab, map_add, map_smul, map_smul, hI]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hv)
  refine ⟨a, √(1 + c) + b, ?_, by rw [h1, hab]; module⟩
  have h3 : |b| < √(1 + c) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs, h2]; nlinarith)
  linarith [neg_abs_le b]

/-- **A complex structure with the orientation of `I` is determined by the part that anticommutes
with `I`.** -/
theorem ofAntiPart_antiPart (hE : Module.finrank ℝ E = 2) {I J : E →L[ℝ] E}
    (hI : ∀ v, I (I v) = -v) (hJ : ∀ v, J (J v) = -v)
    (h : ∀ v, ∃ s t : ℝ, 0 < t ∧ J v = s • v + t • I v) : ofAntiPart I (antiPart I J) = J := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨s, t, ht, hst⟩ := h v
  set u : ℝ := (1 + s * s) / t with hu
  have hu0 : 0 < u := div_pos (by nlinarith [mul_self_nonneg s]) ht
  have htu : t * u = 1 + s * s := mul_div_cancel₀ _ ht.ne'
  -- the matrix of `J` in the basis `v`, `I v`
  have h1 : J (I v) = -u • v - s • I v := by
    have h2 := hJ v
    rw [hst, map_add, map_smul, map_smul, hst, ← eq_sub_iff_add_eq'] at h2
    refine smul_right_injective E ht.ne' ?_
    show t • J (I v) = t • (-u • v - s • I v)
    rw [h2, smul_sub, smul_smul, mul_neg, htu]
    module
  have h2 : antiPart I J v = s • v + ((t - u) / 2) • I v := by
    rw [antiPart_apply, h1, hst, map_sub, map_smul, map_smul, hI]
    module
  have hanti := antiPart_anti (J := J) hI
  have h3 : antiPart I J (I v) = ((t - u) / 2) • v - s • I v := by
    rw [hanti, h2, map_add, map_smul, map_smul, hI]
    module
  obtain ⟨c, -, hc⟩ := exists_comp_self_eq_smul hE hI hanti
  have h4 : c = s * s + (t - u) / 2 * ((t - u) / 2) := by
    have h5 : (c - (s * s + (t - u) / 2 * ((t - u) / 2))) • v = 0 := by
      rw [sub_smul, ← hc, h2, map_add, map_smul, map_smul, h2, h3]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right hv)
  have h5 : √(1 + halfTrace (antiPart I J)) = (t + u) / 2 := by
    rw [halfTrace_eq hE hc, h4, show 1 + (s * s + (t - u) / 2 * ((t - u) / 2)) =
      ((t + u) / 2) ^ 2 by linear_combination -htu, Real.sqrt_sq (by positivity)]
  ext w
  obtain ⟨x, y, rfl⟩ := exists_eq_smul_add_smul hE hI hv w
  have h6 : ∀ w, ofAntiPart I (antiPart I J) w = ((t + u) / 2) • I w + antiPart I J w := fun w => by
    rw [ofAntiPart, h5]
    rfl
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h6, h6, h1, h2, h3, hst, hI]
  module

/-- The complex structure `I` has no such part. -/
theorem antiPart_self {I : E →L[ℝ] E} (hI : ∀ v, I (I v) = -v) : antiPart I I = 0 := by
  ext v
  rw [antiPart_apply, hI, add_neg_cancel, smul_zero]
  rfl

theorem ofAntiPart_zero (I : E →L[ℝ] E) : ofAntiPart I 0 = I := by
  simp [ofAntiPart, halfTrace]

section Conjugate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃L[ℝ] F)

theorem halfTrace_conj (ν : E →L[ℝ] E) :
    halfTrace ((T : E →L[ℝ] F) ∘L ν ∘L (T.symm : F →L[ℝ] E)) = halfTrace ν := by
  rw [halfTrace, halfTrace, ← LinearMap.trace_conj' (ν.toLinearMap ∘ₗ ν.toLinearMap)
    T.toLinearEquiv]
  congr 2
  ext v
  simp [LinearEquiv.conj_apply]

theorem ofAntiPart_conj (I ν : E →L[ℝ] E) :
    ofAntiPart ((T : E →L[ℝ] F) ∘L I ∘L (T.symm : F →L[ℝ] E))
      ((T : E →L[ℝ] F) ∘L ν ∘L (T.symm : F →L[ℝ] E)) =
      (T : E →L[ℝ] F) ∘L ofAntiPart I ν ∘L (T.symm : F →L[ℝ] E) := by
  ext v
  simp [ofAntiPart, halfTrace_conj]

theorem antiPart_conj (I J : E →L[ℝ] E) :
    antiPart ((T : E →L[ℝ] F) ∘L I ∘L (T.symm : F →L[ℝ] E))
      ((T : E →L[ℝ] F) ∘L J ∘L (T.symm : F →L[ℝ] E)) =
      (T : E →L[ℝ] F) ∘L antiPart I J ∘L (T.symm : F →L[ℝ] E) := by
  ext v
  simp [antiPart_apply]

end Conjugate

section Smooth

open scoped ContDiff

theorem contDiff_antiPart : ContDiff ℝ ∞ fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => antiPart p.1 p.2 :=
  (contDiff_snd.add (contDiff_fst.clm_comp (contDiff_snd.clm_comp contDiff_fst))).const_smul _

theorem contDiff_halfTrace [FiniteDimensional ℝ E] :
    ContDiff ℝ ∞ (halfTrace : (E →L[ℝ] E) → ℝ) := by
  have h : ContDiff ℝ ∞ fun ν : E →L[ℝ] E => LinearMap.toContinuousLinearMap
      (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ) (ν ∘L ν) :=
    (LinearMap.toContinuousLinearMap _).contDiff.comp (contDiff_id.clm_comp contDiff_id)
  exact h.div_const 2

theorem contDiffAt_ofAntiPart [FiniteDimensional ℝ E] {I ν : E →L[ℝ] E}
    (h : 0 < 1 + halfTrace ν) : ContDiffAt ℝ ∞
      (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => ofAntiPart p.1 p.2) (I, ν) :=
  (((contDiffAt_const.add (contDiff_halfTrace.contDiffAt.comp (I, ν) contDiffAt_snd)).sqrt
    h.ne').smul contDiffAt_fst).add contDiffAt_snd

end Smooth

end StatementNotions.OpenModuli
