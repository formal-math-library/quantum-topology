import Canon.Lemmas.TangleGeneral.Turn.SphereLoops

/-!
# Loops of orthonormal frames

A loop of orthonormal frames with at least two vectors fewer than the dimension of the space is
contracted, with its ends fixed, by a continuous family of isometries: the first vector is
brought back by contracting its loop, and the others then turn in its orthogonal complement.

## Main definitions

* `TangleGeneral.extendIsometry K R`: a map of a subspace, extended by the identity.

## Main results

* `TangleGeneral.exists_frame_contraction`: such loops are null.
-/

open Module unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

section Extend

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (K : Submodule ℝ V)

/-- A map of a subspace, extended by the identity on the orthogonal complement. -/
def extendIsometry (R : K →L[ℝ] K) : V →L[ℝ] V :=
  K.subtypeL.comp (R.comp K.orthogonalProjectionOnto) + Kᗮ.starProjection

variable {K}

/-- On the subspace the extension is the map. -/
theorem extendIsometry_of_mem (R : K →L[ℝ] K) (x : K) : extendIsometry K R x = R x := by
  simp [extendIsometry, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- On the orthogonal complement the extension is the identity. -/
theorem extendIsometry_of_mem_orthogonal (R : K →L[ℝ] K) {x : V} (hx : x ∈ Kᗮ) :
    extendIsometry K R x = x := by
  simp [extendIsometry, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx,
    Submodule.starProjection_eq_self_iff.2 hx]

/-- The identity extends to the identity. -/
theorem extendIsometry_one : extendIsometry K 1 = 1 :=
  ContinuousLinearMap.ext fun x ↦
    K.starProjection_add_starProjection_orthogonal x

/-- An isometry extends to an isometry. -/
theorem inner_extendIsometry {R : K →L[ℝ] K} (h : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫) (x y : V) :
    ⟪extendIsometry K R x, extendIsometry K R y⟫ = ⟪x, y⟫ := by
  have ho : ∀ (a : K) (b : V), ⟪(a : V), Kᗮ.starProjection b⟫ = 0 := fun a b ↦
    Submodule.inner_right_of_mem_orthogonal a.2 (Kᗮ.starProjection_apply_mem b)
  have ho' : ∀ (a : K) (b : V), ⟪Kᗮ.starProjection b, (a : V)⟫ = 0 := fun a b ↦ by
    rw [real_inner_comm]; exact ho a b
  have key : ∀ R' : K →L[ℝ] K, ⟪extendIsometry K R' x, extendIsometry K R' y⟫ =
      ⟪R' (K.orthogonalProjectionOnto x), R' (K.orthogonalProjectionOnto y)⟫ +
        ⟪Kᗮ.starProjection x, Kᗮ.starProjection y⟫ := fun R' ↦ by
    simp only [extendIsometry, add_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      inner_add_left, inner_add_right, ho, ho', zero_add, add_zero]
    rfl
  have h1 := key 1
  rw [extendIsometry_one] at h1
  rw [key R, h]
  exact h1.symm

/-- Extending is continuous. -/
theorem continuous_extendIsometry : Continuous (extendIsometry K) :=
  ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add continuous_const)

end Extend

/-- **Loops of orthonormal frames are null** when they have at least two vectors fewer than the
dimension, by isometries fixing the ends. -/
theorem exists_frame_contraction (c : ℕ) : ∀ {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V], c + 2 ≤ finrank ℝ V →
    ∀ f : I → Fin c → V, Continuous f → (∀ s, Orthonormal ℝ (f s)) → f 0 = f 1 →
    ∃ R : I → I → V →L[ℝ] V, Continuous ↿R ∧ (∀ s u x y, ⟪R s u x, R s u y⟫ = ⟪x, y⟫) ∧
      (∀ s, R s 0 = 1) ∧ (∀ u, R 0 u = 1 ∧ R 1 u = 1) ∧ ∀ s i, R s 1 (f s i) = f 0 i := by
  induction c with
  | zero =>
    intro V _ _ _ _ f _ _ _
    exact ⟨fun _ _ ↦ 1, continuous_const, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩,
      fun _ i ↦ i.elim0⟩
  | succ c ih =>
    intro V _ _ _ hV f hf ho hl
    have hfc : ∀ i, Continuous fun s ↦ f s i := fun i ↦ (continuous_apply i).comp hf
    obtain ⟨h, hhc, hhn, hh0, hh1, hhe⟩ := exists_unit_contraction (V := V) (by omega)
      (v := fun s ↦ f s 0) (hfc 0) (fun s ↦ (ho s).1 0) (congrFun hl 0)
    obtain ⟨L, hLc, hLi, -, hLz, hLe⟩ := exists_isometries_map_eq hhc hhn hh1
    let A : I → I → V →L[ℝ] V := fun s u ↦ L s u * star (L s 0)
    have hAi : ∀ s u x y, ⟪A s u x, A s u y⟫ = ⟪x, y⟫ := fun s u x y ↦
      (hLi s u _ _).trans (inner_star_of_inner (hLi s 0) x y)
    have hA0 : ∀ s, A s 0 = 1 := fun s ↦ mul_star_self_of_inner (hLi s 0)
    have hAe : ∀ u, A 0 u = 1 ∧ A 1 u = 1 := fun u ↦ by
      simp [A, hLe 0 fun t ↦ (hhe t).1, hLe 1 fun t ↦ (hhe t).2]
    have hAc : Continuous ↿A := hLc.mul (continuous_star.comp
      (hLc.comp (continuous_fst.prodMk continuous_const)))
    let z := f 0 0
    have hz : ∀ s, A s 1 (f s 0) = z := fun s ↦ by
      show L s 1 (star (L s 0) (f s 0)) = z
      rw [← hh0 s, ← hLz s 0]
      refine (congrArg (L s 1) (DFunLike.congr_fun
        ((ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).1 (hLi s 0)) _)).trans ?_
      exact (hLz s 1).trans (hh1 s)
    let K : Submodule ℝ V := (ℝ ∙ z)ᗮ
    have hmem : ∀ s (i : Fin c), A s 1 (f s i.succ) ∈ K := fun s i ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hz s, hAi]
      exact (ho s).2 (Fin.succ_ne_zero i).symm
    let g : I → Fin c → K := fun s i ↦ ⟨A s 1 (f s i.succ), hmem s i⟩
    have hK : c + 2 ≤ finrank ℝ K := by
      have := (ℝ ∙ z).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton ((ho 0).ne_zero 0)] at this
      change c + 2 ≤ finrank ℝ ((ℝ ∙ z)ᗮ : Submodule ℝ V)
      omega
    have hgc : Continuous g := continuous_pi fun i ↦
      ((hAc.comp (continuous_id.prodMk continuous_const)).clm_apply (hfc i.succ)).subtype_mk _
    obtain ⟨R, hRc, hRi, hR0, hRe, hR1⟩ := ih (V := K) hK g hgc
      (fun s ↦ ⟨fun i ↦ by
          show ‖A s 1 (f s i.succ)‖ = 1
          rw [norm_eq_sqrt_real_inner, hAi, ← norm_eq_sqrt_real_inner, (ho s).1],
        fun i j hij ↦ by
          show ⟪A s 1 (f s i.succ), A s 1 (f s j.succ)⟫ = 0
          rw [hAi]
          exact (ho s).2 fun e ↦ hij (Fin.succ_injective _ e)⟩)
      (funext fun i ↦ Subtype.ext (by simp only [g, (hAe 1).1, (hAe 1).2, congrFun hl i.succ]))
    refine ⟨fun s u ↦ extendIsometry K (R s u) * A s u, ?_,
      fun s u x y ↦ (inner_extendIsometry (hRi s u) _ _).trans (hAi s u x y), fun s ↦ ?_,
      fun u ↦ ⟨?_, ?_⟩, fun s ↦ Fin.cases ?_ fun i ↦ ?_⟩
    · exact (continuous_extendIsometry.comp hRc).mul hAc
    · simp [hR0, extendIsometry_one, hA0]
    · simp [(hRe u).1, extendIsometry_one, (hAe u).1]
    · simp [(hRe u).2, extendIsometry_one, (hAe u).2]
    · show extendIsometry K (R s 1) (A s 1 (f s 0)) = _
      rw [hz]
      exact extendIsometry_of_mem_orthogonal _
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self z))
    · show extendIsometry K (R s 1) (g s i : V) = _
      rw [extendIsometry_of_mem, hR1]
      simp [g, (hAe 1).1]

end TangleGeneral
