/-
The sign of middle integrals on a space with a Kähler form.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerField
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerMiddle

/-!
# The Hodge–Riemann sign for middle forms

On a chart atlas of dimension `2 m` with a Kähler form `z`, a closed invariant form `a` of degree
`2 m` with `z a` exact has `0 ≤ (-1) ^ m ∫ a a`.

* `HodgeRiemann.ChartAtlas.IsKahler.isKahlerField`: the field of a Kähler form in a chart.
* `HodgeRiemann.ChartAtlas.IsKahler.integral_mul_self_nonneg`: the sign.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann.ChartAtlas.IsKahler

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {w : ι → (Fin d → ℂ) → Form d}

theorem isKahlerField (hw : X.IsKahler w) (σ : ι) : Form.IsKahlerField (w σ) where
  contDiff := hw.isGlobal.1 σ
  mem_gr := hw.mem_gr σ
  closed z := congrFun (congrFun hw.closed σ) z
  invariant := hw.invariant σ
  positive := hw.positive σ

/-- In even dimension the codifferential of the star field is that of the field in every chart. -/
theorem codiff_apply (hw : X.IsKahler w) (hd : Even d) (f : ι → (Fin d → ℂ) → Form d) (σ : ι) :
    hw.starField.codiff f σ = Form.codiff (w σ) (f σ) := by
  funext z
  set u := Form.extD (fun y => Form.star (w σ y) (f σ y)) z
  change Form.star (w σ z) u = Form.starInv (w σ z) u
  conv_rhs => rw [show u = Form.star (w σ z) (Form.star (w σ z) u) by
    rw [(hw.isStarAt σ z).apply_apply, hd.neg_one_pow, one_smul]]
  rw [Form.starInv_star]

/-- The sign of the integral of the square of a closed invariant middle form whose product with
the Kähler form is exact. -/
theorem integral_mul_self_nonneg (hw : X.IsKahler w) {m : ℕ} (hd : d = 2 * m)
    {a : ι → (Fin d → ℂ) → Form d} (ha : X.IsGlobal a) (hgr : a ∈ gr (2 * m))
    (hcl : extD a = 0) (hJ : ∀ σ z, Form.J d (a σ z) = a σ z)
    (hex : ∃ β, X.IsGlobal β ∧ extD β = w * a) : 0 ≤ (-1) ^ m * X.integral (a * a) := by
  rcases eq_or_ne m 0 with rfl | hm
  · subst hd
    simpa using X.integral_mul_self_nonneg_of_point a
  have hev : Even d := ⟨m, by omega⟩
  refine hw.integral_mul_self_nonneg_of_identities (fun f hf => ?_) (fun f hf => ?_) hd hm ha hgr
    hcl hJ hex
  · funext σ z
    simp only [Pi.sub_apply, Pi.mul_apply, hw.codiff_apply hev]
    exact (hw.isKahlerField σ).codiff_mul (hf.1 σ) z
  · funext σ z
    simp only [Pi.add_apply, mapField_apply, extD, hw.codiff_apply hev]
    exact (hw.isKahlerField σ).laplacian_J (hf.1 σ) z

end HodgeRiemann.ChartAtlas.IsKahler
