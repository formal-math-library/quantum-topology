/-
The term of order zero in the linearised equation of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphEquation

/-!
# The term of order zero

We write the linearised equation of a holomorphic graph in a frame of its normal planes, and define
its term of order zero.

## Main definition

* `SeibergWitten.HeegaardPlug.surfaceTerm`: the term of order zero.
-/

open Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The graph of `g` is a holomorphic curve for `J`, and `E` is a frame of its normal planes. This
is the term of order zero in the linearised equation of the curve. -/
def surfaceTerm (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (g : ℂ → ℂ) (E : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  let T : ℂ × ℂ := (1, fderiv ℝ g z 1)
  (ContinuousLinearMap.snd ℝ ℂ ℂ - fderiv ℝ g z ∘L ContinuousLinearMap.fst ℝ ℂ ℂ) ∘L
    ((fderiv ℝ J (z, g z)).flip T ∘L ContinuousLinearMap.inr ℝ ℂ ℂ ∘L E z +
      J (z, g z) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ ∘L fderiv ℝ E z 1) -
    fderiv ℝ E z (J (z, g z) T).1

variable {J J₁ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {g g₁ : ℂ → ℂ} {E E₁ : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ}

theorem surfaceTerm_apply (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (g : ℂ → ℂ) (E : ℂ → ℂ →L[ℝ] ℂ)
    (z b : ℂ) : let T : ℂ × ℂ := (1, fderiv ℝ g z 1)
    let P := fderiv ℝ J (z, g z) (0, E z b) T + J (z, g z) (0, fderiv ℝ E z 1 b)
    surfaceTerm J g E z b = P.2 - fderiv ℝ g z P.1 - fderiv ℝ E z (J (z, g z) T).1 b :=
  rfl

theorem contDiffOn_surfaceTerm {N : Set (ℂ × ℂ)} {O : Set ℂ} (hN : IsOpen N) (hO : IsOpen O)
    (hJ : ContDiffOn ℝ ∞ J N) (hg : ContDiffOn ℝ ∞ g O) (hE : ContDiffOn ℝ ∞ E O)
    (h : ∀ z ∈ O, (z, g z) ∈ N) : ContDiffOn ℝ ∞ (surfaceTerm J g E) O := by
  have h1 : ContDiffOn ℝ ∞ (fun z => (z, g z)) O := contDiffOn_id.prodMk hg
  have h2 := hg.fderiv_of_isOpen hO (m := ∞) (by simp)
  have h3 := hE.fderiv_of_isOpen hO (m := ∞) (by simp)
  have h4 : ContDiffOn ℝ ∞ (fun z => J (z, g z)) O := hJ.comp h1 h
  have h5 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (z, g z)) O :=
    (hJ.fderiv_of_isOpen hN (m := ∞) (by simp)).comp h1 h
  have h6 : ContDiffOn ℝ ∞ (fun z => ((1 : ℂ), fderiv ℝ g z 1)) O :=
    contDiffOn_const.prodMk (h2.clm_apply contDiffOn_const)
  refine contDiffOn_clm_apply.2 fun b => ?_
  simp only [surfaceTerm_apply]
  have h7 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (z, g z) (0, E z b) (1, fderiv ℝ g z 1) +
      J (z, g z) (0, fderiv ℝ E z 1 b)) O :=
    ((h5.clm_apply (contDiffOn_const.prodMk (hE.clm_apply contDiffOn_const))).clm_apply h6).add
      (h4.clm_apply (contDiffOn_const.prodMk ((h3.clm_apply contDiffOn_const).clm_apply
        contDiffOn_const)))
  exact (h7.snd.sub (h2.clm_apply h7.fst)).sub
    ((h3.clm_apply (h4.clm_apply h6).fst).clm_apply contDiffOn_const)

theorem surfaceTerm_congr (hJ : J =ᶠ[𝓝 (z, g z)] J₁) (hg : g =ᶠ[𝓝 z] g₁) (hE : E =ᶠ[𝓝 z] E₁) :
    surfaceTerm J g E z = surfaceTerm J₁ g₁ E₁ z := by
  simp only [surfaceTerm, hg.fderiv_eq, hE.fderiv_eq, hE.eq_of_nhds, ← hg.eq_of_nhds, hJ.fderiv_eq,
    hJ.eq_of_nhds]

/-- If the almost complex structure depends on the second coordinate only, then the curves can be
shifted. -/
theorem surfaceTerm_add (J : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (g : ℂ → ℂ) (E : ℂ → ℂ →L[ℝ] ℂ) (z a : ℂ) :
    surfaceTerm (fun x => J x.2) (fun z => g (z + a)) (fun z => E (z + a)) z =
      surfaceTerm (fun x => J x.2) g E (z + a) := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fun x : ℂ × ℂ => J x.2) (x := (z, g (z + a)))
    (a, (0 : ℂ))
  simp only [Prod.snd_add, add_zero, Prod.mk_add_mk] at h
  simp only [surfaceTerm, fderiv_comp_add_right, h]

end SeibergWitten.HeegaardPlug
