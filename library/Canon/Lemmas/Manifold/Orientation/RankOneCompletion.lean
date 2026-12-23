/-
Completions of a linear map by a map of rank one which carry one orientation to another.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Completions of rank one

Let `L : E → E'` be linear and let `φ` be a functional.  Among the maps `L + φ ⊗ z` the ones that
carry a given orientation to another differ from any one of them by transvections of positive
determinant, so the vectors `z` form a convex set; it is not empty as soon as `L` is injective on
the kernel of `φ` and singular in a direction on which `φ` is not zero.

## Main results

* `Manifold.convex_setOf_carriesOrientation_smulRight`: the completions form a convex set.
* `Manifold.exists_carriesOrientation_smulRight_of_ker`: there is one.
-/

open Function Module

noncomputable section

namespace Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
  {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'} {φ : E →L[ℝ] ℝ}
  {z₀ z : E'}

/-- Maps differing by one of rank one carry the same orientation exactly when the comparison
determinant is positive. -/
theorem carriesOrientation_smulRight_iff {A : E ≃ₗ[ℝ] E'} (hA : ∀ v, A v = (L + φ.smulRight z₀) v)
    (h : _root_.Orientation.reindex ℝ E' (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A w) = w') :
    CarriesOrientation w w' (L + φ.smulRight z) ↔ 0 < 1 + φ (A.symm (z - z₀)) := by
  set T : E →ₗ[ℝ] E := LinearMap.transvection (φ : E →ₗ[ℝ] ℝ) (A.symm (z - z₀))
  have hdet : LinearMap.det T = 1 + φ (A.symm (z - z₀)) := LinearMap.transvection.det _ _
  have hT : ∀ v, A (T v) = (L + φ.smulRight z) v := fun v => by
    show A (v + φ v • A.symm (z - z₀)) = L v + φ v • z
    rw [map_add, map_smul, A.apply_symm_apply, hA v]
    show L v + φ v • z₀ + φ v • (z - z₀) = L v + φ v • z
    module
  rw [← hdet]
  refine ⟨fun ⟨B, hB, hBw⟩ => ?_, fun hpos => ?_⟩
  · let R : E ≃ₗ[ℝ] E := B.trans A.symm
    have hR : (R : E →ₗ[ℝ] E) = T := LinearMap.ext fun v => by
      show A.symm (B v) = T v
      rw [hB, ← hT, A.symm_apply_apply]
    rw [← hR, ← _root_.Orientation.map_eq_iff_det_pos w R (by simp)]
    have hBA : B = R.trans A := LinearEquiv.ext fun v => (A.apply_symm_apply (B v)).symm
    clear_value R
    subst hBA
    rw [Orientation.map_trans_apply] at hBw
    exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective
      ((_root_.Orientation.reindex ℝ E' (finCongr A.finrank_eq)).injective (hBw.trans h.symm))
  · let R : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero T hpos.ne'
    have hRw : _root_.Orientation.map (Fin (finrank ℝ E)) R w = w :=
      (_root_.Orientation.map_eq_iff_det_pos w R (by simp)).2 hpos
    refine ⟨R.trans A, fun v => hT v, ?_⟩
    rw [Orientation.map_trans_apply, hRw]
    exact h

/-- The vectors which complete a map to a positive one form a convex set. -/
theorem convex_setOf_carriesOrientation_smulRight :
    Convex ℝ {z | CarriesOrientation w w' (L + φ.smulRight z)} := by
  intro z₁ h₁ z₂ h₂ a b ha hb hab
  obtain ⟨A, hA, hAw⟩ := h₁
  have hpos := (carriesOrientation_smulRight_iff hA hAw).1 h₂
  refine (carriesOrientation_smulRight_iff hA hAw).2 ?_
  have he : a • z₁ + b • z₂ - z₁ = b • (z₂ - z₁) := by
    obtain rfl : a = 1 - b := by linarith
    module
  rw [he, map_smul, map_smul, smul_eq_mul]
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  · nlinarith

/-- A map of which some completion is bijective has a positive completion. -/
theorem exists_carriesOrientation_smulRight (hφ : φ ≠ 0)
    (h : Bijective (L + φ.smulRight z₀ : E →L[ℝ] E')) :
    ∃ z, CarriesOrientation w w' (L + φ.smulRight z) := by
  rcases carriesOrientation_or_neg w w' h with h | ⟨A, hA, hAw⟩
  · exact ⟨z₀, h⟩
  obtain ⟨e, he⟩ : ∃ e, φ e = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := not_forall.1 fun h => hφ (ContinuousLinearMap.ext h)
    exact ⟨(φ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  refine ⟨z₀ - (2 : ℝ) • A e, ?_⟩
  have hd : 1 + φ (A.symm (z₀ - (2 : ℝ) • A e - z₀)) = -1 := by
    rw [sub_sub_cancel_left, map_neg, map_smul, A.symm_apply_apply, map_neg, map_smul, he]
    norm_num
  have hnot : ¬CarriesOrientation w (-w') (L + φ.smulRight (z₀ - (2 : ℝ) • A e)) :=
    fun hc => by
      have := (carriesOrientation_smulRight_iff hA hAw).1 hc
      linarith
  refine (carriesOrientation_or_neg w w' (L := L + φ.smulRight (z₀ - (2 : ℝ) • A e))
    ?_).resolve_right hnot
  have : (⇑(L + φ.smulRight (z₀ - (2 : ℝ) • A e) : E →L[ℝ] E')) =
      A ∘ LinearMap.transvection (φ : E →ₗ[ℝ] ℝ) (A.symm (z₀ - (2 : ℝ) • A e - z₀)) :=
    funext fun v => by
      show L v + φ v • (z₀ - (2 : ℝ) • A e) = A (v + φ v • A.symm (z₀ - (2 : ℝ) • A e - z₀))
      rw [map_add, map_smul, A.apply_symm_apply, hA v]
      show L v + φ v • (z₀ - (2 : ℝ) • A e) = L v + φ v • z₀ + φ v • (z₀ - (2 : ℝ) • A e - z₀)
      module
  rw [this]
  have hT : LinearMap.det (LinearMap.transvection (φ : E →ₗ[ℝ] ℝ)
      (A.symm (z₀ - (2 : ℝ) • A e - z₀))) ≠ 0 := by
    rw [LinearMap.transvection.det]
    exact ne_of_eq_of_ne hd (by norm_num)
  exact A.bijective.comp (LinearMap.equivOfDetNeZero (LinearMap.transvection (φ : E →ₗ[ℝ] ℝ)
    (A.symm (z₀ - (2 : ℝ) • A e - z₀))) hT).bijective

/-- A singular map between spaces of one dimension which is injective on the kernel of a
functional has a positive completion. -/
theorem exists_carriesOrientation_smulRight_of_ker [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E = finrank ℝ E') {e : E} (he : φ e ≠ 0) (hLe : L e = 0) (hker : ∀ x, φ x = 0 → L x = 0 → x = 0) :
    ∃ z, CarriesOrientation w w' (L + φ.smulRight z) := by
  have hsurj : ∀ {f : E →L[ℝ] E'}, Injective f ↔ Surjective f := fun {f} =>
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f.toLinearMap)
  have hnot : ¬Surjective L := fun hs => he (by
    rw [hsurj.2 hs (hLe.trans (map_zero L).symm), map_zero])
  obtain ⟨z, hz⟩ : ∃ z, z ∉ Set.range L := not_forall.1 hnot
  have hi : Injective (L + φ.smulRight z : E →L[ℝ] E') := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    change L x + φ x • z = 0 at hx
    by_cases h : φ x = 0
    · exact hker x h (by simpa [h] using hx)
    · refine absurd ⟨-(φ x)⁻¹ • x, ?_⟩ hz
      rw [map_smul, eq_neg_of_add_eq_zero_left hx, neg_smul, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ h, one_smul]
  exact exists_carriesOrientation_smulRight (fun h => he (DFunLike.congr_fun h e)) ⟨hi, hsurj.1 hi⟩

end Manifold
