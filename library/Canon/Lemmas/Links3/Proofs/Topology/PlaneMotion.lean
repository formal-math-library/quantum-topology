import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Basic
import Canon.Published3.Topology.Motion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Motions of the plane in two forms

The motions of the plane are the paths of diffeomorphisms of the plane that move nothing outside a
compact set.  Rest, composition and reversal agree.

## Main definitions

* `Published3.Links.PlaneMotion.toPlane`: the path of diffeomorphisms of a motion.
* `Published3.Links.PlaneMotion.equiv`: motions are the compactly supported paths.

## Main results

* `Published3.Links.PlaneMotion.toPlane_rest`, `Published3.Links.PlaneMotion.toPlane_trans`,
  `Published3.Links.PlaneMotion.toPlane_reverse`: the three operations.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.PlaneMotion

/-- The motion of the plane that a compactly supported path of diffeomorphisms is. -/
def ofPlane (F : Canon.PlaneMotion) (h : ∃ C, IsCompact C ∧ F.SupportedIn C) :
    Motion 𝓘(ℝ, ℂ) ℂ where
  stage t :=
    { toFun := F.toFun t
      invFun := F.invFun t
      left_inv := F.left_inv t
      right_inv := F.right_inv t
      contMDiff_toFun := (F.contDiff_toFun_comp le_rfl contDiff_const contDiff_id).contMDiff
      contMDiff_invFun := (F.contDiff_invFun_comp le_rfl contDiff_const contDiff_id).contMDiff }
  isCompactlySupportedIsotopy := by
    obtain ⟨C, hC, hF⟩ := h
    refine ⟨?_, Diffeomorph.ext F.toFun_zero, C, hC, fun t x hx => hF t x hx⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact F.contDiff_toFun.contMDiff
  stage_of_le_zero t ht := Diffeomorph.ext (F.before t ht)
  stage_of_one_le t ht := Diffeomorph.ext (F.after t ht)

/-- A motion of the plane is a smooth function of the time and the point. -/
private theorem contDiff_stage (φ : Motion 𝓘(ℝ, ℂ) ℂ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => φ.stage p.1 p.2 := by
  have h := φ.isCompactlySupportedIsotopy.1
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- So is its inverse. -/
private theorem contDiff_stage_symm (φ : Motion 𝓘(ℝ, ℂ) ℂ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (φ.stage p.1).symm p.2 := by
  have hf := contDiff_stage φ
  set f : ℝ × ℂ → ℂ := fun p => φ.stage p.1 p.2
  let e : ℝ × ℂ ≃ ℝ × ℂ :=
    { toFun := fun p => (p.1, f p)
      invFun := fun p => (p.1, (φ.stage p.1).symm p.2)
      left_inv := fun p => Prod.ext rfl ((φ.stage p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((φ.stage p.1).apply_symm_apply p.2) }
  have he : ContDiff ℝ ∞ e := contDiff_fst.prodMk hf
  have hd : ∀ p, HasFDerivAt e ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (fderiv ℝ f p)) p :=
    fun p => hasFDerivAt_fst.prodMk (hf.differentiable (by simp) p).hasFDerivAt
  have hinj : ∀ p, Function.Injective
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (fderiv ℝ f p)) := fun p => by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, v⟩ h
    obtain rfl : a = 0 := congrArg Prod.fst h
    have hg := ((φ.stage p.1).symm.contMDiff.contDiff.differentiable (by simp)
      (φ.stage p.1 p.2)).hasFDerivAt
    have hgf := hg.comp p.2 (HasFDerivAt.comp (g := f) (f := fun v => (p.1, v)) p.2
      (hf.differentiable (by simp) p).hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2))
    have hid := hgf.unique ((hasFDerivAt_id p.2).congr_of_eventuallyEq
      (.of_forall fun v => (φ.stage p.1).symm_apply_apply v))
    have hv := DFunLike.congr_fun hid v
    have h0 : fderiv ℝ f p ((0 : ℝ), v) = 0 := congrArg Prod.snd h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h0, map_zero] at hv
    exact Prod.ext rfl hv.symm
  let D : ∀ _ : ℝ × ℂ, (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := fun p =>
    (LinearEquiv.ofBijective _
      ⟨hinj p, LinearMap.surjective_of_injective (hinj p)⟩).toContinuousLinearEquiv
  have hD : ∀ p, HasFDerivAt e (D p : ℝ × ℂ →L[ℝ] ℝ × ℂ) p := hd
  have ho : IsOpenMap e := isOpenMap_of_hasStrictFDerivAt_equiv fun p =>
    he.contDiffAt.hasStrictFDerivAt' (hD p) (by simp)
  exact ((e.toHomeomorphOfContinuousOpen he.continuous ho).contDiff_symm hD he).snd

/-- The path of diffeomorphisms of the plane that a motion is. -/
def toPlane (φ : Motion 𝓘(ℝ, ℂ) ℂ) : Canon.PlaneMotion where
  toFun t := φ.stage t
  invFun t := (φ.stage t).symm
  contDiff_toFun := contDiff_stage φ
  contDiff_invFun := contDiff_stage_symm φ
  left_inv t := (φ.stage t).symm_apply_apply
  right_inv t := (φ.stage t).apply_symm_apply
  before t ht v := by rw [φ.stage_of_le_zero t ht]; rfl
  after t ht v := by rw [φ.stage_of_one_le t ht]

/-- A motion moves nothing outside a compact set. -/
theorem exists_supportedIn (φ : Motion 𝓘(ℝ, ℂ) ℂ) :
    ∃ C, IsCompact C ∧ (toPlane φ).SupportedIn C :=
  φ.isCompactlySupportedIsotopy.2.2

/-- **Motions of the plane** are the paths of diffeomorphisms that move nothing outside a compact
set. -/
def equiv : Motion 𝓘(ℝ, ℂ) ℂ ≃ {F : Canon.PlaneMotion // ∃ C, IsCompact C ∧ F.SupportedIn C} where
  toFun φ := ⟨toPlane φ, exists_supportedIn φ⟩
  invFun F := ofPlane F.1 F.2
  left_inv _ := Motion.ext (funext fun _ => Diffeomorph.ext fun _ => rfl)
  right_inv _ := rfl

/-- **Rest.** The motion that moves nothing is the constant path. -/
theorem toPlane_rest : toPlane (.rest 𝓘(ℝ, ℂ) ℂ) = .refl := rfl

/-- **Composition.** Both forms run the first motion in the first half of the time. -/
theorem toPlane_trans (φ ψ : Motion 𝓘(ℝ, ℂ) ℂ) :
    toPlane (φ.trans ψ) = (toPlane φ).trans (toPlane ψ) := rfl

/-- **Reversal.** Both forms run the motion backwards, from the last stage on. -/
theorem toPlane_reverse (φ : Motion 𝓘(ℝ, ℂ) ℂ) : toPlane φ.reverse = (toPlane φ).symm := rfl

end Published3.Links.PlaneMotion
