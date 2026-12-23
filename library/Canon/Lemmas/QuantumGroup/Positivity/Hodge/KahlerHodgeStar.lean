/-
The star operator of a Kähler atlas.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StarField
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerStarAt

/-!
# The star operator of a Kähler atlas

The star of a smooth field of invertible forms of degree two is a smooth field of operators, and
that of a Kähler form is respected by the transitions: it is a star field of the atlas.

## Main definitions and results

* `HodgeRiemann.Form.contDiff_star`: smoothness.
* `HodgeRiemann.ChartAtlas.IsKahler.starField`: the star field of the atlas.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → Form d}
  {g : E → Form d}

/-- The exponential of a smooth field of nilpotent operators on forms is smooth. -/
theorem contDiff_exp {X : E → Module.End ℝ (Finset (Coord d) → ℝ)} {n : ℕ}
    (hX : ∀ z, X z ^ n = 0)
    (hsm : ∀ g : E → Form d, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z => (X z (g z) : Form d))
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z => (IsNilpotent.exp (X z) (g z) : Form d) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun z => ((X z ^ i) (g z) : Form d) := fun i => by
    induction i with
    | zero => exact hg
    | succ i ih =>
      have e : (fun z => ((X z ^ (i + 1)) (g z) : Form d)) = fun z => X z ((X z ^ i) (g z)) :=
        funext fun z => LinearMap.congr_fun (pow_succ' (X z) i) (g z)
      rw [e]
      exact hsm _ ih
  have key : ∀ z, (IsNilpotent.exp (X z) (g z) : Form d) =
      ∑ i ∈ range n, (i.factorial : ℝ)⁻¹ • ((X z ^ i) (g z) : Form d) := fun z => by
    exact (LinearMap.congr_fun (Coord.exp_eq_sum_real (hX z)) (g z)).trans
      (LinearMap.sum_apply _ _ _)
  simp only [key]
  exact ContDiff.sum fun i _ => (hp i).const_smul _

theorem contDiff_reflection (hw : ContDiff ℝ ∞ w) (hgr : ∀ z, w z ∈ gr d 2)
    (hu : ∀ z, IsUnit (twoMatrix (w z))) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z => reflection (w z) (g z) := by
  have hL : ∀ g : E → Form d, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z =>
      (IsNilpotent.exp (Coord.quadWedge (twoCoeff (w z))) (g z) : Form d) := fun g hg =>
    contDiff_exp (fun z => Coord.quadWedge_pow_eq_zero _) (fun g hg => by
      have h : ContDiff ℝ ∞ fun z => w z * g z :=
        ((mulCLM d).contDiff.comp hw).clm_apply hg
      have e : (fun z => (Coord.quadWedge (twoCoeff (w z)) (g z) : Form d)) =
          fun z => w z * g z := funext fun z => quadWedge_twoCoeff (hgr z) (g z)
      rw [e]
      exact h) hg
  have hΛ : ∀ g : E → Form d, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z =>
      (IsNilpotent.exp (-Coord.quadContract (inverseCoeff (w z))) (g z) : Form d) := fun g hg =>
    contDiff_exp (fun z => Coord.neg_pow_eq_zero (Coord.quadContract_pow_eq_zero _)) (fun g hg => by
      have h : ContDiff ℝ ∞ fun z => -lambda (w z) (g z) := by
        simp only [lambda_apply]
        exact (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
          (contDiff_inverseCoeff hw hu a b).smul
          (contDiff_linearMap_apply (contract a ∘ₗ contract b) hg)).neg
      exact h) hg
  exact hL _ (hΛ _ (hL g hg))

/-- The star of a smooth field of invertible forms of degree two is smooth. -/
theorem contDiff_star (hw : ContDiff ℝ ∞ w) (hgr : ∀ z, w z ∈ gr d 2)
    (hu : ∀ z, IsUnit (twoMatrix (w z))) :
    ContDiff ℝ ∞ fun z => LinearMap.toContinuousLinearMap (star (w z)) :=
  contDiff_clm_apply_iff.2 fun _ => contDiff_reflection hw hgr hu contDiff_const

end Form

namespace ChartAtlas.IsKahler

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {w : ι → (Fin d → ℂ) → Form d}
  (hw : X.IsKahler w)

include hw in
theorem isUnit_twoMatrix (σ : ι) (z : Fin d → ℂ) : IsUnit (Form.twoMatrix (w σ z)) :=
  Form.isUnit_twoMatrix (hw.positive σ z)

include hw in
theorem isStarAt (σ : ι) (z : Fin d → ℂ) : Form.IsStarAt (w σ z) (Form.star (w σ z)) :=
  Form.isStarAt_star (hw.mem_gr σ z) (hw.invariant σ z) (hw.positive σ z)

include hw in
/-- The star field of an atlas with a Kähler form. -/
def starField : StarField X where
  star σ z := LinearMap.toContinuousLinearMap (Form.star (w σ z))
  contDiff σ := Form.contDiff_star (hw.isGlobal.1 σ) (hw.mem_gr σ) (hw.isUnit_twoMatrix σ)
  natural σ τ z hz u := by
    have hz' := X.mapsTo σ τ hz
    have hcd : ∀ σ τ, ∀ z ∈ X.dom σ τ, DifferentiableAt ℂ (X.trans σ τ) z := fun σ τ z hz =>
      ((X.holomorphic σ τ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz)).differentiableAt (by simp)
    have hgh : (fderiv ℂ (X.trans σ τ) z).toLinearMap ∘ₗ
        (fderiv ℂ (X.trans τ σ) (X.trans σ τ z)).toLinearMap = LinearMap.id := by
      have hev : (X.trans σ τ ∘ X.trans τ σ) =ᶠ[nhds (X.trans σ τ z)] id :=
        Filter.eventually_of_mem ((X.isOpen_dom τ σ).mem_nhds hz') fun y hy => X.inverse τ σ y hy
      have h := fderiv_comp (𝕜 := ℂ) (X.trans σ τ z)
        ((X.inverse σ τ z hz).symm ▸ hcd σ τ z hz) (hcd τ σ _ hz')
      rw [hev.fderiv_eq, fderiv_id, X.inverse σ τ z hz] at h
      exact congrArg ContinuousLinearMap.toLinearMap h.symm
    have hres : (fderiv ℝ (X.trans σ τ) z).toLinearMap =
        (fderiv ℂ (X.trans σ τ) z).toLinearMap.restrictScalars ℝ := by
      rw [X.fderiv_trans hz]
      rfl
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [hres, ← Form.star_pullback hgh (hw.mem_gr τ _), ← hres, hw.isGlobal.2 σ τ z hz]
  mem_gr σ z _ _ hu := (hw.isStarAt σ z).mem_gr hu
  star_star σ z u := (hw.isStarAt σ z).apply_apply u
  pairing_comm σ z _ _ ha _ hb := (hw.isStarAt σ z).top_mul_comm ha hb
  pairing_pos σ z _ _ ha h0 := (hw.isStarAt σ z).top_mul_pos ha h0

end ChartAtlas.IsKahler

end HodgeRiemann
