import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fields
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.Published5.StringNet.Pieces

/-!
# Slides of the plane

A slide moves the points of the plane upwards as a change of the height does, but by at most a given
length, which depends on the abscissa. Where this length is large it is the change of the height,
where it is zero nothing moves.

## Main definitions

* `Published5.StringNet.slide`: a slide of the plane.

## Main results

* `Published5.StringNet.exists_selection_slide`: a slide is piecewise linear.
* `Published5.StringNet.exists_isPlaneAut_conj`: moves of the plane in affine coordinates of a
  square.
-/

open Set
open BordismPresentation.StringNet BordismPresentation.StringNets

namespace Published5.StringNet

/-- The slide of the plane that moves the points upwards as `f` does, but by at most `r`. -/
noncomputable def slide (f : ℝ ≃o ℝ) {r : ℝ → ℝ} (hr : Continuous r) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, minIso f (OrderIso.addRight (r z.re)) z.im⟩
  invFun z := ⟨z.re, (minIso f (OrderIso.addRight (r z.re))).symm z.im⟩
  left_inv z := Complex.ext rfl (OrderIso.symm_apply_apply _ _)
  right_inv z := Complex.ext rfl (OrderIso.apply_symm_apply _ _)
  continuous_toFun := by
    have := f.continuous
    have h : Continuous fun z : ℂ => min (f z.im) (z.im + r z.re) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk h)
  continuous_invFun := by
    have := f.symm.continuous
    have h : Continuous fun z : ℂ => max (f.symm z.im) (z.im + -r z.re) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk h)

/-- A slide is everywhere one of finitely many affine maps of positive determinant. -/
theorem exists_selection_slide {f : ℝ ≃o ℝ} (hf : HasPieces (0 < ·) f) {r : ℝ → ℝ}
    (hr : Continuous r) (hrp : HasPieces (fun _ => True) r) : ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ),
      (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧ ∀ z, ∃ a ∈ A, slide f hr z = a z := by
  classical
  choose a hdet ha using exists_shear
  obtain ⟨A, hA, hfA⟩ := hf
  obtain ⟨B, -, hrB⟩ := hrp
  refine ⟨(A.image fun p => a p.1 0 p.2) ∪ B.image fun p => a 1 p.1 p.2, fun b hb => ?_,
    fun z => ?_⟩
  · rcases Finset.mem_union.1 hb with hb | hb
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      exact (hdet _ _ _).symm ▸ hA p hp
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
      exact (hdet _ _ _).symm ▸ one_pos
  · rcases min_choice (f z.im) (z.im + r z.re) with h | h
    · obtain ⟨p, hp, e⟩ := hfA z.im
      refine ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), ?_⟩
      rw [ha]
      exact Complex.ext rfl (h.trans (e.trans (by simp)))
    · obtain ⟨p, hp, e⟩ := hrB z.re
      refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), ?_⟩
      rw [ha]
      exact Complex.ext rfl (h.trans (by rw [e]; ring))

/-- A homeomorphism of the plane in affine coordinates of a square. -/
theorem exists_isPlaneAut_conj (B : ℂ ≃ᵃ[ℝ] ℂ) {F : ℂ ≃ₜ ℂ}
    (hF : ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧ ∀ z, ∃ a ∈ A, F z = a z)
    (hfix : ∀ z ∉ B '' openUnitSquare, F z = z) :
    ∃ F' : ℂ ≃ₜ ℂ, IsPlaneAut F' ∧ ∀ z, B (F' z) = F (B z) := by
  classical
  obtain ⟨A, hA, hs⟩ := hF
  let B' := (AffineEquiv.toContinuousAffineEquiv B).toHomeomorph
  refine ⟨B'.trans (F.trans B'.symm),
    ⟨fun z hz => ?_, A.image fun a => (B.symm : ℂ →ᵃ[ℝ] ℂ).comp (a.comp B), fun b hb => ?_,
      fun z => ?_⟩, fun z => B.apply_symm_apply _⟩
  · exact (congrArg B.symm (hfix _ fun ⟨w, hw, e⟩ => hz (B.injective e ▸ hw))).trans
      (B.symm_apply_apply z)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa using (LinearMap.det_conj a.linear B.linear.symm).trans_gt (hA a ha)
  · obtain ⟨a, ha, e⟩ := hs (B z)
    exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg B.symm e⟩

end Published5.StringNet
