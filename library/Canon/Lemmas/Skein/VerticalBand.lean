/-
Lemmas on vertical bands over curves in a thickened surface.
-/
import Canon.Skein.VerticalBand
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Lemmas on vertical bands

Facts about the maps `Skein.verticalBand γ h r : (t, s) ↦ (γ t, h t + r * s)` into a thickened
surface `F × ℝ` which do not depend on a notion of framed link: when two points of such bands
coincide, periodicity, the image of a strip, smoothness (also in families) and injectivity of
the differential.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section

variable {F : Type*}

/-- The value of a vertical band at a point of the plane. -/
@[simp] theorem verticalBand_apply (γ : ℝ → F) (h : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    verticalBand γ h r p = (γ p.1, h p.1 + r * p.2) := rfl

/-- Two points of vertical bands of the same length agree exactly when the points of the curves
agree and the heights agree. -/
theorem verticalBand_eq_iff {γ γ' : ℝ → F} {h h' : ℝ → ℝ} {r : ℝ} {p q : ℝ × ℝ} :
    verticalBand γ h r p = verticalBand γ' h' r q ↔
      γ p.1 = γ' q.1 ∧ h p.1 + r * p.2 = h' q.1 + r * q.2 := by
  simp [verticalBand, Prod.ext_iff]

/-- Two points of vertical bands of the same nonzero length and the same constant height agree
exactly when the points of the curves agree and the second parameters agree. -/
theorem verticalBand_const_eq_iff {γ γ' : ℝ → F} {m r : ℝ} (hr : r ≠ 0) {p q : ℝ × ℝ} :
    verticalBand γ (fun _ => m) r p = verticalBand γ' (fun _ => m) r q ↔
      γ p.1 = γ' q.1 ∧ p.2 = q.2 := by
  simp [verticalBand, Prod.ext_iff, hr]

/-- The vertical band over a periodic curve with a periodic height is periodic in the first
variable. -/
theorem verticalBand_add_period {γ : ℝ → F} {h : ℝ → ℝ} {c : ℝ} (hγ : Function.Periodic γ c)
    (hh : Function.Periodic h c) (r : ℝ) (t s : ℝ) :
    verticalBand γ h r (t + c, s) = verticalBand γ h r (t, s) := by
  simp [verticalBand, hγ t, hh t]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The vertical band over a smooth curve with a smooth height is a smooth map. -/
theorem contMDiff_verticalBand {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (verticalBand γ h r) := by
  unfold verticalBand
  refine ContMDiff.prodMk ?_ ?_
  · exact hγ.comp (contMDiff_iff_contDiff.2 contDiff_fst)
  · exact contMDiff_iff_contDiff.2 (by fun_prop)

/-- A family of vertical bands whose curve, height and length depend smoothly on a parameter `u`
is jointly smooth in `u` and the point of the plane. -/
theorem contMDiff_verticalBand_family {γ : ℝ × ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ γ) {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ =>
        verticalBand (fun t => γ (q.1, t)) (fun t => h (q.1, t)) (r q.1) q.2) := by
  unfold verticalBand
  refine ContMDiff.prodMk ?_ ?_
  · exact hγ.comp (contMDiff_iff_contDiff.2
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  · exact contMDiff_iff_contDiff.2 (by fun_prop)

/-- A linear map `ℝ × ℝ → E' × ℝ` of the form `(v, w) ↦ (A v, c * v + r * w)` with `A ≠ 0` and
`r ≠ 0` is injective. -/
theorem injective_prod_comp_fst_add_smul_snd {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {A : ℝ →L[ℝ] E'} (hA : A ≠ 0) (c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective
      ((A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  intro v w hvw
  have h1 : A v.1 = A w.1 := by simpa using congrArg Prod.fst hvw
  have h2 : c * v.1 + r * v.2 = c * w.1 + r * w.2 := by simpa using congrArg Prod.snd hvw
  have h3 : v.1 = w.1 := by
    by_contra hne
    apply hA
    have hd : v.1 - w.1 ≠ 0 := sub_ne_zero.2 hne
    have h4 : A ((v.1 - w.1) • (1 : ℝ)) = 0 := by
      simp only [smul_eq_mul, mul_one, map_sub, h1, sub_self]
    rw [map_smul, smul_eq_zero] at h4
    ext
    simpa using h4.resolve_left hd
  rw [h3] at h2
  exact Prod.ext h3 (mul_left_cancel₀ hr (add_left_cancel h2))

/-- The differential of a vertical band at a point of the plane, for a curve and a height that
are differentiable there: a tangent vector `(v, w)` goes to `(γ'(t) v, h'(t) v + r w)`. -/
theorem mfderiv_verticalBand {γ : ℝ → F} {h : ℝ → ℝ} (r : ℝ) {p : ℝ × ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ p.1) (hh : DifferentiableAt ℝ h p.1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand γ h r) p =
      ((mfderiv 𝓘(ℝ, ℝ) I γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (deriv h p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p :=
    (contMDiff_iff_contDiff.2 contDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => γ p.1) p := hγ.comp p hfst
  have hd : HasFDerivAt (fun p : ℝ × ℝ => h p.1 + r * p.2)
      (deriv h p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ => h p.1)
        (deriv h p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hh.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact e1.add ((hasFDerivAt_snd).const_mul r)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => h p.1 + r * p.2) p :=
    hd.differentiableAt.mdifferentiableAt
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand γ h r) p = _ :=
    mfderiv_prodMk h1 h2
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => γ p.1) p =
      (mfderiv 𝓘(ℝ, ℝ) I γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have := mfderiv_comp p hγ hfst
    rw [mfderiv_eq_fderiv, fderiv_fst] at this
    exact this
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => h p.1 + r * p.2) p =
      deriv h p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hd.fderiv
  rw [key, e1, e2]
  rfl

/-- The differential of a vertical band of nonzero length over an immersed curve is injective,
whatever the height function. -/
theorem mfderiv_verticalBand_injective {γ : ℝ → F} {h : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) {p : ℝ × ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ p.1) (hh : DifferentiableAt ℝ h p.1)
    (hp : mfderiv 𝓘(ℝ, ℝ) I γ p.1 ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand γ h r) p) := by
  rw [mfderiv_verticalBand r hγ hh]
  exact injective_prod_comp_fst_add_smul_snd (E' := E) hp _ hr

end Skein
