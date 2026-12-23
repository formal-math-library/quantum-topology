import Canon.Lemmas.Manifold.SquareTorus
import Canon.Manifold.Dolbeault
import Canon.Lemmas.Manifold.Dolbeault.Naturality
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Covering.AddCircle

/-!
# The complex torus `ℂ / (ℤ + iℤ)`

The square torus, with the complex structure in which the projection from `ℂ` is a local
biholomorphism.

* `Manifold.SquareTorus.dzbar`: the form `dz̄` of the torus, smooth, of type `(0, 1)`.
* `Manifold.SquareTorus.dolbeault_ne_dzbar`: it is not `∂̄` of a smooth function, by Liouville's
  theorem.
-/

open Set Filter Topology Bornology
open scoped Manifold ContDiff ComplexConjugate
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

namespace SquareTorus

theorem extChartAt_symm_apply (q : SquareTorus) (z : ℂ) :
    (extChartAt 𝓘(ℝ, ℂ) q).symm z = proj z := by
  simp only [extChartAt, chartAt_eq, mfld_simps]
  rw [isLocalHomeomorph_proj.localInverseAt_symm]

/-- The changes of coordinates have the identity as derivative. -/
theorem tangentCoordChange_eq_id {x y z : SquareTorus}
    (hx : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).source) (hy : z ∈ (extChartAt 𝓘(ℝ, ℂ) y).source) :
    tangentCoordChange 𝓘(ℝ, ℂ) x y z = ContinuousLinearMap.id ℝ ℂ := by
  have hc : ∀ q p : SquareTorus, extChartAt 𝓘(ℝ, ℂ) q p =
      isLocalHomeomorph_proj.localInverseAt (lift q) p := fun q p => by
    simp only [extChartAt, chartAt_eq, mfld_simps]
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  set w₀ := extChartAt 𝓘(ℝ, ℂ) x z
  have hp : proj w₀ = z := by
    rw [← extChartAt_symm_apply x]
    exact (extChartAt 𝓘(ℝ, ℂ) x).left_inv hx
  have hs : proj w₀ ∈ (isLocalHomeomorph_proj.localInverseAt (lift y)).source := by
    rw [hp]
    simpa only [extChartAt, chartAt_eq, mfld_simps] using hy
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := w₀)
    (φ := fun w => w + (isLocalHomeomorph_proj.localInverseAt (lift y) (proj w₀) - w₀))
    (continuous_id.add continuous_const).continuousAt (by simp)
    (Eventually.of_forall (exists_translation
      (isLocalHomeomorph_proj.apply_localInverseAt_of_mem hs).symm))
    ((isLocalHomeomorph_proj.localInverseAt (lift y)).map_source hs)
  have hev : (extChartAt 𝓘(ℝ, ℂ) y ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) =ᶠ[𝓝 w₀]
      fun w => w + (isLocalHomeomorph_proj.localInverseAt (lift y) (proj w₀) - w₀) := by
    filter_upwards [key] with w hw
    rw [Function.comp_apply, extChartAt_symm_apply, hc, hw]
  rw [hev.fderiv_eq]
  simp

/-- A form on the torus reads in every chart as its value at the image. -/
theorem formInChartB_eq {q : ℕ}
    (η : (x : SquareTorus) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin q]→L[ℝ] ℂ) (a : SquareTorus) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) a).target) :
    formInChartB 𝓘(ℝ, ℂ) a η z = (show ℂ [⋀^Fin q]→L[ℝ] ℂ from η (proj z)) := by
  have key : ∀ p : SquareTorus, p = proj z → p ∈ (extChartAt 𝓘(ℝ, ℂ) a).source →
      (show ℂ [⋀^Fin q]→L[ℝ] ℂ from η p).compContinuousLinearMap
        (tangentCoordChange 𝓘(ℝ, ℂ) a p p) = (show ℂ [⋀^Fin q]→L[ℝ] ℂ from η (proj z)) := by
    rintro p rfl hp
    rw [tangentCoordChange_eq_id hp (mem_extChartAt_source _)]
    exact ContinuousAlternatingMap.ext fun v => rfl
  exact key _ (extChartAt_symm_apply a z) ((extChartAt 𝓘(ℝ, ℂ) a).map_target hz)

/-- The form `dz̄` of the torus. -/
def dzbar : (x : SquareTorus) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ := fun _ =>
  show ℂ [⋀^Fin 1]→L[ℝ] ℂ from ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    Complex.conjCLE.toContinuousLinearMap

theorem dzbar_apply (x : SquareTorus) (v : Fin 1 → ℂ) : dzbar x v = conj (v 0) := rfl

theorem isSmoothForm_dzbar : IsSmoothForm 𝓘(ℝ, ℂ) dzbar := fun a =>
  (contDiffOn_const (c := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    Complex.conjCLE.toContinuousLinearMap)).congr fun _z hz => formInChartB_eq dzbar a hz

theorem isAntilinearForm_dzbar (x : SquareTorus) : IsAntilinearForm (E := ℂ) (dzbar x) :=
  fun v j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    change conj (Function.update v 0 (I • v 0) 0) = -(I * conj (v 0))
    simp

/-- The form `dz̄` is `∂̄` of no smooth function on the torus. -/
theorem dolbeault_ne_dzbar {ζ : (x : SquareTorus) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 0]→L[ℝ] ℂ}
    (hζ : IsSmoothForm 𝓘(ℝ, ℂ) ζ) : dolbeault ζ ≠ dzbar := by
  intro heq
  have ha : ∀ x, IsAntilinearForm (E := ℂ) (ζ x) := fun x v j => j.elim0
  let f : ℂ → ℂ := fun z => (show ℂ [⋀^Fin 0]→L[ℝ] ℂ from ζ (proj z)) fun i => i.elim0
  have hper : ∀ {d : ℂ}, proj d = 0 → ∀ z, f (z + d) = f z := fun {d} hd z => by
    change (show ℂ [⋀^Fin 0]→L[ℝ] ℂ from ζ (proj (z + d))) (fun i => i.elim0) = _
    rw [proj_add, hd, add_zero]
  -- at the centre of a chart, `f` is differentiable and its `(0, 1)` derivative is `dz̄`
  have hcenter : ∀ z : ℂ, ∃ d, proj d = 0 ∧ DifferentiableAt ℝ f (z + d) ∧
      ∀ v, fderiv ℝ f (z + d) v + I * fderiv ℝ f (z + d) (I * v) = 2 * conj v := by
    intro z
    set x := proj z
    set c := extChartAt 𝓘(ℝ, ℂ) x x
    have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℝ, ℂ)) x)
    have hc : proj c = x := by
      rw [← extChartAt_symm_apply x]
      exact (extChartAt 𝓘(ℝ, ℂ) x).left_inv (mem_extChartAt_source x)
    refine ⟨c - z, ?_, ?_⟩
    · have e := proj_add z (c - z)
      rw [add_sub_cancel, hc] at e
      exact add_eq_left.1 e.symm
    rw [add_sub_cancel]
    let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0))
    have hF : formInChartB 𝓘(ℝ, ℂ) x ζ =ᶠ[𝓝 c] fun w => L (f w) :=
      Filter.eventually_of_mem hnhds fun w hw => by
        rw [formInChartB_eq ζ x hw]
        exact ContinuousAlternatingMap.ext fun v => by
          rw [show v = fun i => i.elim0 from funext fun i => i.elim0]
          rfl
    have hd : DifferentiableAt ℝ f c := by
      have h1 := ((hζ x).contDiffAt hnhds).differentiableAt (by simp)
      have h2 := L.symm.toContinuousLinearEquiv.differentiableAt.comp c (h1.congr_of_eventuallyEq hF.symm)
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
        (L.symm_apply_apply (f w)).symm)
    refine ⟨hd, fun v => ?_⟩
    have h : antilinearPart (E := ℂ) (_root_.extDeriv (fun w => L (f w)) c) (fun _ => v) =
        conj v := by
      rw [← Filter.EventuallyEq.extDeriv_eq hF]
      have h1 := dolbeault_eq_antilinearPart hζ ha x
      rw [heq] at h1
      have h2 : (show ℂ [⋀^Fin 1]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, ℂ) ζ x) =
          _root_.extDeriv (formInChartB 𝓘(ℝ, ℂ) x ζ) c := by
        change extDerivWithin (formInChartB 𝓘(ℝ, ℂ) x ζ) (range 𝓘(ℝ, ℂ)) c = _
        rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
      rw [h2] at h1
      exact (DFunLike.congr_fun h1 fun _ => v).symm
    change antilinearPart (E := ℂ) (_root_.extDeriv
      (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f w)) c) (fun _ => v) = _ at h
    rw [_root_.extDeriv_constOfIsEmpty, antilinearPart_apply] at h
    have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [hu, Finset.sum_pair (by decide)] at h
    simp [smul_eq_mul] at h
    linear_combination 2 * h
  have hdiff : ∀ z, DifferentiableAt ℝ f z ∧
      ∀ v, fderiv ℝ f z v + I * fderiv ℝ f z (I * v) = 2 * conj v := by
    intro z
    obtain ⟨d, hd0, hd, hv⟩ := hcenter z
    have e : f = fun w => f (w + d) := funext fun w => (hper hd0 w).symm
    have hD : DifferentiableAt ℝ f z := by
      rw [e]
      exact (differentiableAt_comp_add_right d).2 hd
    refine ⟨hD, fun v => ?_⟩
    have e' : fderiv ℝ f z = fderiv ℝ f (z + d) := by
      conv_lhs => rw [e]
      exact fderiv_comp_add_right d
    rw [e']
    exact hv v
  -- `g = f - z̄` is entire, and its derivative is periodic, hence constant
  let g : ℂ → ℂ := fun z => f z - conj z
  have hg : Differentiable ℂ g := fun z => by
    obtain ⟨hD, hv⟩ := hdiff z
    have hgR : HasFDerivAt g (fderiv ℝ f z - Complex.conjCLE.toContinuousLinearMap) z :=
      hD.hasFDerivAt.sub Complex.conjCLE.hasFDerivAt
    rw [differentiableAt_complex_iff_differentiableAt_real]
    refine ⟨hgR.differentiableAt, ?_⟩
    rw [hgR.fderiv]
    have h1 := hv 1
    simp at h1
    simp [smul_eq_mul]
    linear_combination (-I) * h1 + fderiv ℝ f z I * Complex.I_sq
  have hgp : ∀ {d : ℂ}, proj d = 0 → ∀ z, g (z + d) = g z - conj d := fun {d} hd z => by
    simp only [g, hper hd z, map_add]
    ring
  have hd' : ∀ {d : ℂ}, proj d = 0 → ∀ z, deriv g (z + d) = deriv g z := fun {d} hd z => by
    rw [← deriv_comp_add_const]
    rw [show (fun w => g (w + d)) = fun w => g w - conj d from funext (hgp hd), deriv_sub_const]
  have hcd : Differentiable ℂ (deriv g) :=
    (hg.contDiff (n := 2)).differentiable_deriv_two
  have hbdd : IsBounded (range (deriv g)) := by
    have hK : IsCompact (deriv g '' Metric.closedBall (0 : ℂ) 2) :=
      (isCompact_closedBall _ _).image hcd.continuous
    refine hK.isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    have hint : ∀ (n k : ℤ), proj ((n : ℂ) + k * I) = 0 := fun n k =>
      Prod.ext (by simp [proj]; exact (AddCircle.coe_eq_zero_iff _).2 ⟨n, by simp⟩)
        (by simp [proj]; exact (AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩)
    refine ⟨z + ((-⌊z.re⌋ : ℤ) + (-⌊z.im⌋ : ℤ) * I), ?_, hd' (hint _ _) z⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r := Int.fract_nonneg z.re
    have r' := (Int.fract_lt_one z.re).le
    have i := Int.fract_nonneg z.im
    have i' := (Int.fract_lt_one z.im).le
    rw [Int.fract] at r r' i i'
    simp [add_comm]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨a, ha'⟩ : ∃ a, ∀ z, deriv g z = a :=
    ⟨deriv g 0, fun z => hcd.apply_eq_apply_of_bounded hbdd z 0⟩
  have haff : ∀ z, g z = g 0 + a * z := fun z => by
    have hh : Differentiable ℂ fun w => g w - a * w := hg.sub (differentiable_id.const_mul a)
    have hz : ∀ w, deriv (fun w => g w - a * w) w = 0 := fun w => by
      have := ((hg w).hasDerivAt.sub ((hasDerivAt_id w).const_mul a)).deriv
      simpa [Pi.sub_def, ha'] using this
    have := is_const_of_deriv_eq_zero hh hz z 0
    simp at this
    linear_combination this
  have h1 := hgp proj_one 0
  have hI := hgp proj_I 0
  simp [haff 1] at h1
  simp [haff I] at hI
  subst hI
  have : (2 : ℂ) = 0 := by linear_combination h1
  exact two_ne_zero this

end SquareTorus

end Manifold

end
