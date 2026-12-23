/-
Closed one-forms on the Hantzsche–Wendt manifold are exact.
-/
import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Lemmas.Manifold.TorusDeRham

/-!
# Closed one-forms on the Hantzsche–Wendt manifold

Every smooth closed one-form on the Hantzsche–Wendt manifold, with values in a complete real
normed space, is the derivative of a smooth function: the first Betti number of the manifold is
zero.  The pull-back of the form to `ℝ³` has a primitive `F`; for each screw motion `s` of the
deck group the difference `F ∘ s - F` is a constant, and so is `F (x + eᵢ) - F x` for each
vector `eᵢ` of the standard basis.  The translation by `eᵢ` is conjugated to its inverse by a
screw motion about another axis, so the second constant is its own opposite and vanishes; the
square of a screw motion is a translation by a vector with integer coordinates, so twice the
first constant vanishes.  Hence `F` is invariant under the deck group and descends to the
manifold.

## Main results

* `Manifold.HantzscheWendt.instConnectedSpace`: the Hantzsche–Wendt manifold is connected.
* `Manifold.HantzscheWendt.exists_extDeriv_eq`: a smooth closed one-form on the
  Hantzsche–Wendt manifold is the derivative of a smooth function.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-- If the derivative of `F` at `φ x`, composed with the derivative `D` of `φ`, is the derivative
of `F` at `x`, for every `x`, the difference `F (φ x) - F x` does not depend on `x`. -/
theorem Differentiable.apply_comp_sub_eq_of_fderiv_eq {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V}
    (hF : Differentiable ℝ F) {φ : E → E} {D : E →L[ℝ] E} (hφ : ∀ x, HasFDerivAt φ D x)
    (h : ∀ x, (fderiv ℝ F (φ x)).comp D = fderiv ℝ F x) (x : E) :
    F (φ x) - F x = F (φ 0) - F 0 := by
  have hG : ∀ x, HasFDerivAt (fun x => F (φ x) - F x) (0 : E →L[ℝ] V) x := by
    intro x
    have h1 : HasFDerivAt (fun x => F (φ x)) ((fderiv ℝ F (φ x)).comp D) x :=
      (hF (φ x)).hasFDerivAt.comp x (hφ x)
    have h2 := h1.sub (hF x).hasFDerivAt
    rw [h x, sub_self] at h2
    exact h2
  exact is_const_of_fderiv_eq_zero (fun x => (hG x).differentiableAt) (fun x => (hG x).fderiv) x 0

namespace Manifold.HantzscheWendt

attribute [local instance] FlatTorus.kleinAction

/-- The Hantzsche–Wendt manifold is connected: it is a quotient of the three-torus. -/
instance instConnectedSpace : ConnectedSpace HantzscheWendt :=
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  inferInstanceAs
    (ConnectedSpace (Quotient (AddAction.orbitRel (ZMod 2 × ZMod 2) (FlatTorus 3))))

/-- The rotation of `g` fixes the vector `eᵢ` of the standard basis if `g` does not change the
sign of the coordinate `i`, and takes it to its opposite otherwise. -/
theorem rot_single (g : ZMod 2 × ZMod 2) (i : Fin 3) :
    rot g (EuclideanSpace.single i (1 : ℝ)) =
      if FlatTorus.kleinSign g i = 0 then EuclideanSpace.single i (1 : ℝ)
      else -EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [rot_apply]
  by_cases hji : j = i
  · subst hji
    split_ifs <;> simp
  · split_ifs <;> simp [hji]

/-- The screw motion of `g` conjugates the translation by the vector `eᵢ` of the standard basis
to itself if `g` does not change the sign of the coordinate `i`, and to its inverse otherwise. -/
theorem screw_add_single (g : ZMod 2 × ZMod 2) (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    screw g (z + EuclideanSpace.single i (1 : ℝ)) =
      screw g z + if FlatTorus.kleinSign g i = 0 then EuclideanSpace.single i (1 : ℝ)
        else -EuclideanSpace.single i (1 : ℝ) := by
  rw [screw, screw, map_add, rot_single]
  abel

/-- The square of a screw motion is a translation by a vector with integer coordinates: the two
points have the same image in the torus. -/
theorem proj_screw_screw (g : ZMod 2 × ZMod 2) (z : EuclideanSpace ℝ (Fin 3)) :
    FlatTorus.proj (screw g (screw g z)) = FlatTorus.proj z := by
  have hgg : ∀ g : ZMod 2 × ZMod 2, g + g = 0 := by decide
  rw [proj_screw, proj_screw, ← add_vadd, hgg, zero_vadd]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every smooth closed one-form on the Hantzsche–Wendt manifold, with values in a complete
space, is the derivative of a smooth function. -/
theorem exists_extDeriv_eq [CompleteSpace V]
    {η : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] V}
    (hη : IsSmoothForm (𝓡 3) η) (hd : Manifold.extDeriv (𝓡 3) η = 0) :
    ∃ f : HantzscheWendt → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f ∧
      Manifold.extDeriv (𝓡 3) (fun Q : HantzscheWendt =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) Q) (Fin 0) (f Q)) = η := by
  have hsm : ContDiff ℝ ∞ (pullback η) := (isSmoothForm_iff η).mp hη
  have hcl : _root_.extDeriv (pullback η) = 0 := by
    rw [← pullback_extDeriv hη, hd, pullback_zero]
  -- the pull-back as a map into continuous linear maps, and its primitive
  set Λ : (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] V) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) with hΛ
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] V :=
    fun z => Λ.symm (pullback η z) with hσ
  have hσsm : ContDiff ℝ ∞ σ := Λ.symm.contDiff.comp hsm
  have hΛσ : ∀ z, Λ (σ z) = pullback η z := fun z => Λ.apply_symm_apply _
  have hsymm : ∀ z x y, fderiv ℝ σ z x y = fderiv ℝ σ z y x := by
    intro z x y
    have h0 : _root_.extDeriv (pullback η) z ![x, y] = 0 := by
      rw [hcl]
      rfl
    rw [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two] at h0
    have e : ∀ u w, fderiv ℝ σ z u w = fderiv ℝ (pullback η) z u ![w] := by
      intro u w
      have h1 : fderiv ℝ σ z = (Λ.symm : (EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] V) →L[ℝ]
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] V)).comp (fderiv ℝ (pullback η) z) :=
        Λ.symm.comp_fderiv
      rw [h1]
      change fderiv ℝ (pullback η) z u (fun _ => w) = fderiv ℝ (pullback η) z u ![w]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [e, e]
    have r0 : Fin.removeNth (0 : Fin 2) ![x, y] = ![y] := by
      funext i
      fin_cases i
      rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![x, y] = ![x] := by
      funext i
      fin_cases i
      rfl
    rw [r0, r1] at h0
    have h2 : fderiv ℝ (pullback η) z x ![y] + -(fderiv ℝ (pullback η) z y ![x]) = 0 := by
      simpa using h0
    exact add_neg_eq_zero.mp h2
  obtain ⟨F, hFsm, hFd⟩ := hσsm.exists_fderiv_eq_of_symmetric hsymm
  have hFdiff : Differentiable ℝ F := hFsm.differentiable (by simp)
  -- the derivative of the primitive is invariant under the translations and the screw motions
  have hper : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ F (x + EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ F x := by
    intro i x
    rw [hFd, hFd, hσ]
    change Λ.symm (pullback η (x + EuclideanSpace.single i (1 : ℝ))) = Λ.symm (pullback η x)
    rw [pullback_eq_of_proj_eq η (FlatTorus.proj_add_single_one x i)]
  have hscrew : ∀ (g : ZMod 2 × ZMod 2) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ F (screw g x)).comp ((rot g).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ F x := by
    intro g x
    rw [hFd, hFd]
    apply Λ.injective
    rw [hΛσ, ← pullback_screw η g x, ← hΛσ (screw g x)]
    rfl
  -- the constants by which the primitive changes
  set a : Fin 3 → V := fun i => F (EuclideanSpace.single i (1 : ℝ)) - F 0 with ha
  have hFa : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      F (x + EuclideanSpace.single i (1 : ℝ)) = F x + a i := fun i x =>
    eq_add_of_sub_eq' (hFdiff.apply_add_sub_eq_of_fderiv_eq (hper i) x)
  set k : ZMod 2 × ZMod 2 → V := fun g => F (screw g 0) - F 0 with hk
  have hFk : ∀ (g : ZMod 2 × ZMod 2) (x : EuclideanSpace ℝ (Fin 3)),
      F (screw g x) = F x + k g := fun g x =>
    eq_add_of_sub_eq' (hFdiff.apply_comp_sub_eq_of_fderiv_eq (φ := screw g)
      (fun x => ((rot g).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).hasFDerivAt.add_const _) (hscrew g) x)
  -- a translation is conjugated to its inverse by a screw motion: its constant vanishes
  have ha0 : ∀ i, a i = 0 := by
    intro i
    obtain ⟨g, hg⟩ : ∃ g : ZMod 2 × ZMod 2, FlatTorus.kleinSign g i ≠ 0 := by
      fin_cases i
      · exact ⟨(0, 1), by decide⟩
      · exact ⟨(1, 0), by decide⟩
      · exact ⟨(1, 0), by decide⟩
    have h1 : F (screw g (0 + EuclideanSpace.single i (1 : ℝ))) = F 0 + a i + k g := by
      rw [hFk, hFa]
    have h2 : screw g (0 + EuclideanSpace.single i (1 : ℝ)) =
        screw g 0 - EuclideanSpace.single i (1 : ℝ) := by
      rw [screw_add_single, if_neg hg, sub_eq_add_neg]
    have h3 : F (screw g 0 - EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single i (1 : ℝ)) =
        F (screw g 0 - EuclideanSpace.single i (1 : ℝ)) + a i := hFa i _
    rw [sub_add_cancel, hFk, ← h2, h1] at h3
    have h4 : a i + a i = 0 := by
      have h5 := sub_eq_zero.mpr h3.symm
      have h6 : F 0 + a i + k g + a i - (F 0 + k g) = a i + a i := by abel
      rw [h6] at h5
      exact h5
    have h7 : (2 : ℝ) • a i = 0 := by
      rw [two_smul]
      exact h4
    exact (smul_eq_zero.mp h7).resolve_left two_ne_zero
  have hFper : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      F (x + EuclideanSpace.single i (1 : ℝ)) = F x := fun i x => by
    rw [hFa, ha0, add_zero]
  -- the square of a screw motion is a translation: its constant vanishes
  have hk0 : ∀ g, k g = 0 := by
    intro g
    have h1 : F (screw g (screw g 0)) = F 0 + k g + k g := by
      rw [hFk, hFk]
    rw [FlatTorus.eq_of_proj_eq_of_forall_add_single hFper (proj_screw_screw g 0)] at h1
    have h4 : k g + k g = 0 := by
      have h5 := sub_eq_zero.mpr h1.symm
      have h6 : F 0 + k g + k g - F 0 = k g + k g := by abel
      rw [h6] at h5
      exact h5
    have h7 : (2 : ℝ) • k g = 0 := by
      rw [two_smul]
      exact h4
    exact (smul_eq_zero.mp h7).resolve_left two_ne_zero
  -- the primitive descends to the manifold
  set f : HantzscheWendt → V := fun Q => F (lift Q) with hf
  have hfF : ∀ z, f (proj z) = F z := by
    intro z
    obtain ⟨g, hg⟩ := proj_eq_proj_iff.mp (proj_lift (proj z)).symm
    change F (lift (proj z)) = F z
    rw [FlatTorus.eq_of_proj_eq_of_forall_add_single hFper hg, hFk, hk0, add_zero]
  have hpbf : pullback (fun Q : HantzscheWendt => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) Q) (Fin 0) (f Q)) = fun z =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) (F z) := by
    funext z
    ext v
    change f (proj z) = F z
    exact hfF z
  have hζsm : IsSmoothForm (𝓡 3) (fun Q : HantzscheWendt =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) Q) (Fin 0) (f Q)) := by
    rw [isSmoothForm_iff, hpbf]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 3)) V
      (Fin 0)).contDiff.comp hFsm
  refine ⟨f, (Manifold.isSmoothForm_constOfIsEmpty_iff f).mp hζsm, ?_⟩
  apply pullback_injective
  rw [pullback_extDeriv hζsm, hpbf]
  funext z
  rw [_root_.extDeriv_constOfIsEmpty, hFd]
  exact hΛσ z

end Manifold.HantzscheWendt

end
