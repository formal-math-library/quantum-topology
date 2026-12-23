/-
The critical data of framed functions and the types of critical points.
-/
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.Lemmas.Manifold.BirthDeathPoint
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Critical data and types of critical points

The proofs read the critical points of the height in frames, as critical data.  Data of the class
`IsMorse i` are those of a nondegenerate critical point of index `i`, and data of the class
`IsBirth i` those of a birth-death point of index `i`.

## Main results

* `Links5.HeightFraming.IsReadIn.of_isMorse`, `Links5.HeightFraming.IsReadIn.of_isBirth`: the types
  of the critical points.
-/

open Set Filter Topology Module CobordismGeneral Manifold
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Links5.HeightFraming

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The data `J` are those of the function `f` at its critical point `p`, in the frame `L`: the
Hessian, and on its kernel the third derivative. -/
structure IsReadIn (J : CriticalData n) (f : E → ℝ) (p : E) (L : (Fin n → ℝ) ≃L[ℝ] E) : Prop where
  /-- The point is critical. -/
  fderiv_eq_zero : fderiv ℝ f p = 0
  /-- The Hessian. -/
  hessian_eq : ∀ u v, J.hessian u v = fderiv ℝ (fderiv ℝ f) p (L u) (L v)
  /-- The third derivative, on the kernel. -/
  cubic_eq : ∀ u, fderiv ℝ (fderiv ℝ f) p (L u) = 0 →
    J.cubic u = iteratedDeriv 3 (fun t : ℝ => f (p + t • L u)) 0

/-- The index is the dimension of a negative space with a complement on which the second derivative
is not negative. -/
theorem morseIndex_eq_finrank [FiniteDimensional ℝ E] {f : E → ℝ} {p : E} {V W : Submodule ℝ E}
    (hV : ∀ v ∈ V, v ≠ 0 → fderiv ℝ (fderiv ℝ f) p v v < 0)
    (hW : ∀ w ∈ W, 0 ≤ fderiv ℝ (fderiv ℝ f) p w w)
    (h : finrank ℝ V + finrank ℝ W = finrank ℝ E) :
    morseIndex 𝓘(ℝ, E) f p = finrank ℝ V := by
  rw [← sigNeg_halfHessian]
  refine le_antisymm ?_ (le_sigNeg_of_negDef _ fun v hv => ?_)
  · obtain ⟨V', hV', hneg⟩ :=
      exists_finrank_eq_sigNeg_and_negDef (halfHessian f p).toQuadraticMap
    have hd : Disjoint V' W := Submodule.disjoint_def.2 fun u hu hw => by
      by_contra hu0
      have h1 := hneg ⟨u, hu⟩ fun h0 => hu0 (congrArg Subtype.val h0)
      change 0 < -(1 / 2 * fderiv ℝ (fderiv ℝ f) p u u) at h1
      linarith [hW u hw]
    have := Submodule.finrank_add_finrank_le_of_disjoint hd
    omega
  · have h1 := hV v v.2 fun h0 => hv (Subtype.ext h0)
    change 0 < -(1 / 2 * fderiv ℝ (fderiv ℝ f) p v v)
    linarith

namespace IsReadIn

variable {J : CriticalData n} {f : E → ℝ} {p : E} {L : (Fin n → ℝ) ≃L[ℝ] E} {i : ℕ}

/-- The index is that of a splitting. -/
theorem morseIndex_eq (h : IsReadIn J f p L) {P : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hP : J.IsSplitting i P) (hpos : ∀ u, P u = 0 → 0 ≤ J.hessian u u) :
    morseIndex 𝓘(ℝ, E) f p = i := by
  have : FiniteDimensional ℝ E := Module.Finite.equiv L.toLinearEquiv
  rw [← hP.finrank_range, ← LinearEquiv.finrank_map_eq L.toLinearEquiv (LinearMap.range P)]
  refine morseIndex_eq_finrank (W := (LinearMap.ker P).map L.toLinearEquiv.toLinearMap) ?_ ?_ ?_
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ hu
    have hu' : P u ≠ 0 := fun h0 => hu (by rw [h0, map_zero])
    exact (h.hessian_eq _ _).symm.trans_lt (hP.neg u hu')
  · rintro _ ⟨u, hu, rfl⟩
    exact (hpos u hu).trans_eq (h.hessian_eq _ _)
  · have h1 := LinearMap.finrank_range_add_finrank_ker P
    have h2 := L.toLinearEquiv.finrank_eq
    exact (congrArg₂ (· + ·) (LinearEquiv.finrank_map_eq _ _)
      (LinearEquiv.finrank_map_eq _ _)).trans (h1.trans h2)

/-- The Hessian is additive in its first argument. -/
theorem hessian_add (h : IsReadIn J f p L) (u u' v : Fin n → ℝ) :
    J.hessian (u + u') v = J.hessian u v + J.hessian u' v := by
  simp only [h.hessian_eq, map_add, add_apply]

/-- A vector with negative part in the kernel has none. -/
theorem eq_zero_of_forall (h : IsReadIn J f p L) {P : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hP : J.IsSplitting i P) {u : Fin n → ℝ} (hu : J.hessian u (P u) = 0) : P u = 0 := by
  by_contra h0
  have h1 := h.hessian_add (P u) (u - P u) (P u)
  rw [add_sub_cancel, (hP.orth u u).2, add_zero] at h1
  exact (hP.neg u h0).ne (h1.symm.trans hu)

/-- **Data of the class `IsMorse i`** are those of a nondegenerate critical point of index `i`. -/
theorem of_isMorse (h : IsReadIn J f p L) (hJ : J.IsMorse i) :
    morseIndex 𝓘(ℝ, E) f p = i ∧ ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) p u v ≠ 0 := by
  obtain ⟨-, P, hP, hpos, -⟩ := hJ
  refine ⟨h.morseIndex_eq hP fun u hu => ?_, fun u hu => ?_⟩
  · by_cases h0 : u = 0
    · rw [h0, h.hessian_eq, map_zero, map_zero]
    · exact (hpos u hu h0).le
  · by_contra! hne
    have hne' : ∀ v, J.hessian (L.symm u) v = 0 := fun v => by
      rw [h.hessian_eq, L.apply_symm_apply, hne]
    have hu0 : L.symm u ≠ 0 := fun h0 => hu (by simpa using congrArg L h0)
    exact (hpos _ (h.eq_zero_of_forall hP (hne' _)) hu0).ne' (hne' _)

/-- **Data of the class `IsBirth i`** are those of a birth-death point of index `i`. -/
theorem of_isBirth (hf : ContDiff ℝ ∞ f) (h : IsReadIn J f p L) (hJ : J.IsBirth i) :
    IsBirthDeathPoint 𝓘(ℝ, E) f p i := by
  have : FiniteDimensional ℝ E := Module.Finite.equiv L.toLinearEquiv
  obtain ⟨-, P, v, z, hP, hPv, hv, hker, hpos, -, -, -, -, hcub⟩ := hJ
  have hker' : fderiv ℝ (fderiv ℝ f) p (L v) = 0 := ContinuousLinearMap.ext fun w => by
    have h1 := hker (L.symm w)
    rwa [h.hessian_eq, L.apply_symm_apply] at h1
  have hvv : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.2 hv
  -- a vector without negative part is the sum of a positive one and of one in the kernel
  have hsplit : ∀ u, P u = 0 → ∃ c : ℝ, ∃ w, u = w + c • v ∧ (w ≠ 0 → 0 < J.hessian w w) ∧
      J.hessian u u = J.hessian w w := fun u hu => by
    refine ⟨u ⬝ᵥ v / v ⬝ᵥ v, u - (u ⬝ᵥ v / v ⬝ᵥ v) • v, by rw [sub_add_cancel], fun hw =>
      hpos _ (by rw [map_sub, map_smul, hu, hPv, smul_zero, sub_zero]) ?_ hw, ?_⟩
    · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hvv, sub_self]
    · have hs : ∀ a b, fderiv ℝ (fderiv ℝ f) p a b = fderiv ℝ (fderiv ℝ f) p b a :=
        ((hf.of_le (m := 2) (by norm_cast)).contDiffAt.isSymmSndFDerivAt (by simp)).eq
      have hker2 : ∀ a, fderiv ℝ (fderiv ℝ f) p a (L v) = 0 := fun a => by
        rw [hs, hker', zero_apply]
      simp only [h.hessian_eq, map_sub, map_smul, hker', hker2, smul_zero, sub_zero]
  have hidx : morseIndex 𝓘(ℝ, E) f p = i := h.morseIndex_eq hP fun u hu => by
    obtain ⟨c, w, -, hw, hww⟩ := hsplit u hu
    rw [hww]
    by_cases h0 : w = 0
    · rw [h0, h.hessian_eq, map_zero, map_zero]
    · exact (hw h0).le
  rw [← hidx]
  refine isBirthDeathPoint_of_cubic hf h.fderiv_eq_zero (v := L v)
    (le_antisymm (fun u hu => ?_) ?_) ?_
  · have hu' : ∀ w, J.hessian (L.symm u) w = 0 := fun w => by
      rw [h.hessian_eq, L.apply_symm_apply]
      exact DFunLike.congr_fun hu _
    obtain ⟨c, w, huw, hw, hww⟩ := hsplit _ (h.eq_zero_of_forall hP (hu' _))
    have hw0 : w = 0 := by
      by_contra h0
      exact (hw h0).ne' (hww.symm.trans (hu' _))
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    rw [← L.apply_symm_apply u, huw, hw0, zero_add, map_smul]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hker'
  · rw [← h.cubic_eq v hker']
    exact fun h0 => hcub.ne' (by rw [h0, mul_zero])

end IsReadIn

end Links5.HeightFraming
