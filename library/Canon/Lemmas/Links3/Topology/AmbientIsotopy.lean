/-
Ambient isotopies of a normed space.
-/
import Canon.Published2.AmbientIsotopy.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Ambient isotopies of a normed space

## Main definitions

* `Published2.AmbientIsotopy.ofContDiff`: a smooth family of maps of a normed space with a smooth
  family of inverses which starts at the identity, as an ambient isotopy.
* `Published2.AmbientIsotopy.translation`, `Published2.AmbientIsotopy.dilation`: two examples.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.AmbientIsotopy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth family `f` of maps of a normed space which starts at the identity, together with the
smooth family `g` of the inverse maps, as an ambient isotopy. -/
def ofContDiff {f g : ℝ → F → F} (hf : ContDiff ℝ ∞ fun p : ℝ × F => f p.1 p.2)
    (hg : ContDiff ℝ ∞ fun p : ℝ × F => g p.1 p.2) (hgf : ∀ t x, g t (f t x) = x)
    (hfg : ∀ t x, f t (g t x) = x) (h0 : ∀ x, f 0 x = x) : AmbientIsotopy 𝓘(ℝ, F) F where
  track :=
    { toFun := fun p => (p.1, f p.1 p.2)
      invFun := fun p => (p.1, g p.1 p.2)
      left_inv := fun p => Prod.ext rfl (hgf p.1 p.2)
      right_inv := fun p => Prod.ext rfl (hfg p.1 p.2)
      contMDiff_toFun := contMDiff_fst.prodMk (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hf.contMDiff)
      contMDiff_invFun := contMDiff_fst.prodMk (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hg.contMDiff) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (h0 x)

/-- The translations `x ↦ x + c (t) v` of a normed space, for a smooth function `c` of the time
with `c (0) = 0`. -/
def translation (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (h0 : c 0 = 0) (v : F) :
    AmbientIsotopy 𝓘(ℝ, F) F :=
  ofContDiff (f := fun t x => x + c t • v) (g := fun t x => x - c t • v)
    (contDiff_snd.add ((hc.comp contDiff_fst).smul contDiff_const))
    (contDiff_snd.sub ((hc.comp contDiff_fst).smul contDiff_const))
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _)
    fun x => by rw [h0, zero_smul, add_zero]

/-- The stages of the translations. -/
theorem translation_stage_apply {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (h0 : c 0 = 0) (v : F) (t : ℝ)
    (x : F) : (translation c hc h0 v).stage t x = x + c t • v := rfl

variable (F) in
/-- The dilations `x ↦ exp (t) x` of a normed space. -/
def dilation : AmbientIsotopy 𝓘(ℝ, F) F :=
  ofContDiff (f := fun t x => Real.exp t • x) (g := fun t x => Real.exp (-t) • x)
    ((Real.contDiff_exp.comp contDiff_fst).smul contDiff_snd)
    ((Real.contDiff_exp.comp contDiff_fst.neg).smul contDiff_snd)
    (fun t x => by simp [smul_smul, ← Real.exp_add])
    (fun t x => by simp [smul_smul, ← Real.exp_add]) fun x => by rw [Real.exp_zero, one_smul]

/-- The stages of the dilations. -/
theorem dilation_stage_apply (t : ℝ) (x : F) : (dilation F).stage t x = Real.exp t • x := rfl

end Published2.AmbientIsotopy
