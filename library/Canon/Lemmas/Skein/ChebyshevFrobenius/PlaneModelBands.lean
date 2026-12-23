/-
The plane model of a crossing: its formulas, its local form, and the bands that it carries.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossRibbons
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneData

/-!
# The plane model of a crossing carries bands

The plane model of a crossing of two bands `b i₁`, `b i₂` of a family of bands in a ball `φ`
(`Skein.KCF.planeModel`) sends the windows of the plane into the plane `Z = 0` of the ball and
the strips along the lines `y ∈ ℤ + 1/2`, `x ∈ ℤ + 1/2` onto the two bands, reparametrised by
`S₁`, `S₂`.  Under the hypotheses `Skein.KCF.IsPlaneData` the reparametrisations are the
lengthwise parameters of the two strips of the crossing on the window, and the three formulas
agree where the bands are flat in the ball; then the model map is invariant under the lattice, an
immersion on the open region `Skein.KCF.planeRegion`, injective modulo the lattice on the closed
region `Skein.KCF.planeDomain`, and it misses the other bands of the family.  So planar bands
modulo the lattice which stay in the open region are carried to bands of the manifold, disjoint
from the other bands.

## Main results

* `Skein.KCF.IsPlaneData.planeModel_eq_of_sub_mem`: invariance under the lattice.
* `Skein.KCF.planeModel_of_window`, `Skein.KCF.IsPlaneData.planeModel_of_first`,
  `Skein.KCF.IsPlaneData.planeModel_of_second`: the plane model is the ball on the windows, and
  the two bands along the two lines away from the centres of the windows.
* `Skein.KCF.IsPlaneData.contMDiffAt_injective_mfderiv_planeModel`: the plane model is an
  immersion on the open region.
* `Skein.KCF.IsPlaneData.planeModel_eq_iff`: injectivity modulo the lattice on the closed region.
* `Skein.KCF.IsPlaneData.isInteriorPoint_planeModel`, `Skein.KCF.IsPlaneData.planeModel_ne_band`:
  the values on the closed region are interior points, off the other bands.
* `Skein.KCF.IsPlaneData.isBandFamily_planeModel_comp`,
  `Skein.KCF.IsPlaneData.isBandFamily_cons_planeModel_comp`: a planar band modulo the lattice
  in the open region is carried to a band, which forms a family with the other bands.
* `Skein.KCF.IsCrossModel.isPlaneData`: a model of the crossing gives the data of the plane
  model.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-! ### Reparametrisations which commute with the unit shift -/

/-- A smooth function of the line with nowhere zero derivative which shifts by `±1` when its
variable grows by `1` takes values differing by an integer only at points differing by an
integer. -/
theorem exists_int_of_shift_eq {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hd : ∀ x, deriv S x ≠ 0)
    (hshift : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m) {x x' : ℝ} {k : ℤ}
    (h : S x' = S x + k) : ∃ l : ℤ, x' = x + l := by
  obtain ⟨m, hm, hs⟩ := hshift
  obtain ⟨R, -, -, hRS, hR, -⟩ := exists_inverse_of_shift hS hd hm hs
  refine ⟨k * m, ?_⟩
  rw [← hRS x', h, apply_add_intCast_of_shift hR, hRS]
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The three formulas of the plane model -/

section Formulas

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {b₁ b₂ : ℝ × ℝ → M} {S₁ S₂ : ℝ → ℝ} {e₁ e₂ : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- On the closed window the plane model is the plane `Z = 0` of the ball. -/
theorem planeModel_of_window (φ : EuclideanSpace ℝ (Fin 3) → M) (b₁ b₂ : ℝ × ℝ → M)
    (S₁ S₂ : ℝ → ℝ) (e₁ e₂ : ℝ) {q : ℝ × ℝ} (h1 : |offHalf q.1| ≤ 5 / 16)
    (h2 : |offHalf q.2| ≤ 5 / 16) :
    planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ q = φ !₂[8 * offHalf q.1, 8 * offHalf q.2, 0] :=
  if_pos ⟨h1, h2⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Off the window, along the first line, the plane model is the first band. -/
theorem planeModel_off_window_first {q : ℝ × ℝ} (hx : 5 / 16 < |offHalf q.1|)
    (hy : |offHalf q.2| < |offHalf q.1|) :
    planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ q = b₁ (S₁ q.1, 32 * e₁ * offHalf q.2) := by
  rw [planeModel, if_neg (fun h => absurd h.1 (not_le.2 hx)), if_pos hy]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Off the window, along the second line, the plane model is the second band. -/
theorem planeModel_off_window_second {q : ℝ × ℝ} (hy : 5 / 16 < |offHalf q.2|)
    (hx : |offHalf q.1| ≤ |offHalf q.2|) :
    planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ q = b₂ (S₂ q.2, 32 * e₂ * offHalf q.1) := by
  rw [planeModel, if_neg (fun h => absurd h.2 (not_le.2 hy)), if_neg (not_lt.2 hx)]

end Formulas

/-! ### The local forms of the plane model -/

/-- The signed distance from the nearest half-integer changes, in absolute value, by at most the
distance of the points. -/
theorem abs_offHalf_le_add (a b : ℝ) : |offHalf a| ≤ |a - b| + |offHalf b| := by
  refine (round_le (a - 1 / 2) (round (b - 1 / 2))).trans ?_
  have e : a - 1 / 2 - round (b - 1 / 2) = (a - b) + offHalf b := by
    rw [offHalf]
    ring
  rw [e]
  exact abs_add_le _ _

/-- Near a point at distance less than `1/2` from its nearest half-integer, the signed distance
from the nearest half-integer is the difference from that half-integer. -/
theorem offHalf_eq_of_abs_sub_lt {a b : ℝ} (h : |b - a| < 1 / 2 - |offHalf a|) :
    offHalf b = b - 1 / 2 - round (a - 1 / 2) := by
  refine offHalf_eq (round (a - 1 / 2)) (by ring) ?_
  have e : b - 1 / 2 - round (a - 1 / 2) = (b - a) + offHalf a := by
    rw [offHalf]
    ring
  rw [e]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The points near a point of the plane have both coordinates near those of the point. -/
theorem eventually_abs_sub_lt_prod (q : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.1 - q.1| < ε ∧ |q'.2 - q.2| < ε := by
  have h1 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.1 - q.1| < ε := by
    have := (continuous_fst.continuousAt (x := q)).eventually (Metric.ball_mem_nhds q.1 hε)
    simpa [Real.dist_eq] using this
  have h2 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.2 - q.2| < ε := by
    have := (continuous_snd.continuousAt (x := q)).eventually (Metric.ball_mem_nhds q.2 hε)
    simpa [Real.dist_eq] using this
  exact h1.and h2

omit [IsManifold I ∞ M] in
/-- A map which near `q` is a smooth map `G` of the plane to a normed space, with injective
derivative at `q`, followed by a map `ψ` to `M` which is smooth with injective differential at
`G q`, is smooth at `q` with injective differential. -/
theorem contMDiffAt_injective_mfderiv_of_eventuallyEq_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : F → M} {G : ℝ × ℝ → F} {q : ℝ × ℝ}
    (hψ : ContMDiffAt 𝓘(ℝ, F) I ∞ ψ (G q))
    (hψi : Function.Injective (mfderiv 𝓘(ℝ, F) I ψ (G q))) (hG : ContDiff ℝ ∞ G)
    (hGi : Function.Injective (fderiv ℝ G q)) {J : ℝ × ℝ → M} (hJ : J =ᶠ[𝓝 q] ψ ∘ G) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ J q ∧ Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I J q) := by
  have hGm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) ∞ G q := hG.contMDiff.contMDiffAt
  refine ⟨(hψ.comp q hGm).congr_of_eventuallyEq hJ, ?_⟩
  rw [hJ.mfderiv_eq, mfderiv_comp q (hψ.mdifferentiableAt (by simp))
    (hGm.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hψi.comp hGi

/-- The affine map of the plane onto the plane `Z = 0` of `ℝ³` which the plane model follows on a
window is smooth. -/
theorem contDiff_windowPlane (a c : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
    (!₂[8 * (q.1 - a), 8 * (q.2 - c), 0] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_fst.sub contDiff_const)
  · exact contDiff_const.mul (contDiff_snd.sub contDiff_const)
  · exact contDiff_const

/-- The affine map of the plane onto the plane `Z = 0` of `ℝ³` which the plane model follows on a
window has injective derivative. -/
theorem injective_fderiv_windowPlane (a c : ℝ) (q : ℝ × ℝ) : Function.Injective (fderiv ℝ
    (fun q : ℝ × ℝ => (!₂[8 * (q.1 - a), 8 * (q.2 - c), 0] : EuclideanSpace ℝ (Fin 3))) q) := by
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[8 * (q.1 - a), 8 * (q.2 - c), 0]
    with hG
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (EuclideanSpace.proj 1)
    with hP
  have hPG : (fun q => P (G q)) = fun q : ℝ × ℝ => (8 : ℝ) • q - (8 * a, 8 * c) := by
    funext q
    refine Prod.ext ?_ ?_ <;> simp [hP, hG, mul_sub]
  have hd : HasFDerivAt (fun q => P (G q)) (P.comp (fderiv ℝ G q)) q :=
    P.hasFDerivAt.comp q ((contDiff_windowPlane a c).differentiable (by simp) q).hasFDerivAt
  have hd' : HasFDerivAt (fun q : ℝ × ℝ => (8 : ℝ) • q - (8 * a, 8 * c))
      ((8 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    ((hasFDerivAt_id q).const_smul (8 : ℝ)).sub_const _
  rw [hPG] at hd
  have he := hd.unique hd'
  intro v w hvw
  have h8 : (8 : ℝ) • v = (8 : ℝ) • w := by
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) he
    have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L w) he
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hvw]
  exact smul_right_injective (ℝ × ℝ) (by norm_num : (8 : ℝ) ≠ 0) h8

/-- The reparametrisation of the plane which the plane model follows along a band is smooth. -/
theorem contDiff_bandPlane {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (e c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1, e * (q.2 - c)) :=
  (hS.comp contDiff_fst).prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const))

/-- The reparametrisation of the plane which the plane model follows along a band has injective
derivative. -/
theorem injective_fderiv_bandPlane {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {e : ℝ} (he : e ≠ 0)
    (c : ℝ) {q : ℝ × ℝ} (hd : deriv S q.1 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (S q.1, e * (q.2 - c))) q) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => S q.1)
      (deriv S q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hS.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => e * (q.2 - c))
      (e • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.sub_const c).const_mul e
  rw [(h1.prodMk h2).fderiv]
  intro v w hvw
  have e1 := congrArg Prod.fst hvw
  have e2 := congrArg Prod.snd hvw
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at e1 e2
  exact Prod.ext (mul_left_cancel₀ hd e1) (mul_left_cancel₀ he e2)

/-- The reparametrisation of the plane which the plane model follows along the second band is
smooth. -/
theorem contDiff_bandPlane' {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (e a : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.2, e * (q.1 - a)) :=
  (hS.comp contDiff_snd).prodMk (contDiff_const.mul (contDiff_fst.sub contDiff_const))

/-- The reparametrisation of the plane which the plane model follows along the second band has
injective derivative. -/
theorem injective_fderiv_bandPlane' {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {e : ℝ} (he : e ≠ 0)
    (a : ℝ) {q : ℝ × ℝ} (hd : deriv S q.2 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (S q.2, e * (q.1 - a))) q) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => S q.2)
      (deriv S q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hS.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => e * (q.1 - a))
      (e • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.sub_const a).const_mul e
  rw [(h1.prodMk h2).fderiv]
  intro v w hvw
  have e1 := congrArg Prod.fst hvw
  have e2 := congrArg Prod.snd hvw
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at e1 e2
  exact Prod.ext (mul_left_cancel₀ he e2) (mul_left_cancel₀ hd e1)

section Formulas

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {b₁ b₂ : ℝ × ℝ → M} {S₁ S₂ : ℝ → ℝ} {e₁ e₂ : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Near a point of an open window the plane model is the plane `Z = 0` of the ball, in the
coordinates centred at the crossing point of the window. -/
theorem eventually_planeModel_eq_window {q : ℝ × ℝ} (hx : |offHalf q.1| < 5 / 16)
    (hy : |offHalf q.2| < 5 / 16) :
    ∀ᶠ q' : ℝ × ℝ in 𝓝 q, planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ q' =
      φ !₂[8 * (q'.1 - (1 / 2 + round (q.1 - 1 / 2))), 8 * (q'.2 - (1 / 2 + round (q.2 - 1 / 2))),
        0] := by
  have hε : 0 < min (5 / 16 - |offHalf q.1|) (5 / 16 - |offHalf q.2|) :=
    lt_min (by linarith) (by linarith)
  filter_upwards [eventually_abs_sub_lt_prod q hε] with q' hq'
  have h1 := min_le_left (5 / 16 - |offHalf q.1|) (5 / 16 - |offHalf q.2|)
  have h2 := min_le_right (5 / 16 - |offHalf q.1|) (5 / 16 - |offHalf q.2|)
  have ex : offHalf q'.1 = q'.1 - (1 / 2 + round (q.1 - 1 / 2)) :=
    (offHalf_eq_of_abs_sub_lt (a := q.1) (by linarith [hq'.1])).trans (by ring)
  have ey : offHalf q'.2 = q'.2 - (1 / 2 + round (q.2 - 1 / 2)) :=
    (offHalf_eq_of_abs_sub_lt (a := q.2) (by linarith [hq'.2])).trans (by ring)
  have hx' : |offHalf q'.1| ≤ 5 / 16 := by
    have := abs_offHalf_le_add q'.1 q.1
    linarith [hq'.1]
  have hy' : |offHalf q'.2| ≤ 5 / 16 := by
    have := abs_offHalf_le_add q'.2 q.2
    linarith [hq'.2]
  rw [planeModel_of_window _ _ _ _ _ _ _ hx' hy', ex, ey]

end Formulas

namespace IsPlaneData

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ}

/-- The first band at the reparametrised parameter does not change when the variable moves by an
integer. -/
theorem band₁_add_int (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) (x t : ℝ) (k : ℤ) :
    b i₁ (S₁ (x + k), t) = b i₁ (S₁ x, t) := by
  obtain ⟨m, -, hs⟩ := h.shift₁
  have e : S₁ (x + k) = S₁ x + ((k * m : ℤ) : ℝ) := by
    rw [apply_add_intCast_of_shift hs]
    push_cast
    ring
  rw [e, h.crossing.bands.apply_add_int]

/-- The second band at the reparametrised parameter does not change when the variable moves by
an integer. -/
theorem band₂_add_int (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) (y t : ℝ) (k : ℤ) :
    b i₂ (S₂ (y + k), t) = b i₂ (S₂ y, t) := by
  obtain ⟨m, -, hs⟩ := h.shift₂
  have e : S₂ (y + k) = S₂ y + ((k * m : ℤ) : ℝ) := by
    rw [apply_add_intCast_of_shift hs]
    push_cast
    ring
  rw [e, h.crossing.bands.apply_add_int]

/-- Over the window the first band, reparametrised, is the upper strip of the crossing. -/
theorem band₁_eq_ball (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {x v : ℝ}
    (hx : |offHalf x| ≤ 5 / 16) (hv : |v| ≤ 1) :
    b i₁ (S₁ x, e₁ * v) = φ !₂[8 * offHalf x, v / 4, hill (8 * offHalf x)] := by
  have hx' := abs_le.1 hx
  have hv' := abs_le.1 hv
  have e := eq_offHalf_add x
  rw [e, h.band₁_add_int, h.window₁ _ (by rw [add_sub_cancel_left]; exact hx), add_sub_cancel_left,
    h.crossing.upper (8 * offHalf x) ⟨by linarith, by linarith⟩ v hv', ← e]
  rfl

/-- Over the window the second band, reparametrised, is the lower strip of the crossing. -/
theorem band₂_eq_ball (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {y v : ℝ}
    (hy : |offHalf y| ≤ 5 / 16) (hv : |v| ≤ 1) :
    b i₂ (S₂ y, e₂ * v) = φ !₂[v / 4, 8 * offHalf y, -hill (8 * offHalf y)] := by
  have hy' := abs_le.1 hy
  have hv' := abs_le.1 hv
  have e := eq_offHalf_add y
  rw [e, h.band₂_add_int, h.window₂ _ (by rw [add_sub_cancel_left]; exact hy), add_sub_cancel_left,
    h.crossing.lower (8 * offHalf y) ⟨by linarith, by linarith⟩ v hv', ← e]
  rfl

/-- Along the first line, away from the crossing point, the plane model is the first band: inside
the window too, where the band is flat in the ball. -/
theorem planeModel_of_first (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {q : ℝ × ℝ}
    (h1 : 1 / 8 ≤ |offHalf q.1|) (h2 : |offHalf q.2| ≤ 1 / 32) :
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q = b i₁ (S₁ q.1, 32 * e₁ * offHalf q.2) := by
  rcases le_or_gt |offHalf q.1| (5 / 16) with hW | hW
  · have e32 : 32 * e₁ * offHalf q.2 = e₁ * (32 * offHalf q.2) := by ring
    have e8 : 32 * offHalf q.2 / 4 = 8 * offHalf q.2 := by ring
    rw [planeModel_of_window _ _ _ _ _ _ _ hW (h2.trans (by norm_num)), e32,
      h.band₁_eq_ball hW (by rw [abs_mul]; norm_num; linarith),
      hill_of_one_le (by rw [abs_mul]; norm_num; linarith), e8]
  · exact planeModel_off_window_first hW (by linarith)

/-- Along the second line, away from the crossing point, the plane model is the second band:
inside the window too, where the band is flat in the ball. -/
theorem planeModel_of_second (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {q : ℝ × ℝ}
    (h1 : |offHalf q.1| ≤ 1 / 32) (h2 : 1 / 8 ≤ |offHalf q.2|) :
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q = b i₂ (S₂ q.2, 32 * e₂ * offHalf q.1) := by
  rcases le_or_gt |offHalf q.2| (5 / 16) with hW | hW
  · have e32 : 32 * e₂ * offHalf q.1 = e₂ * (32 * offHalf q.1) := by ring
    have e8 : 32 * offHalf q.1 / 4 = 8 * offHalf q.1 := by ring
    rw [planeModel_of_window _ _ _ _ _ _ _ (h1.trans (by norm_num)) hW, e32,
      h.band₂_eq_ball hW (by rw [abs_mul]; norm_num; linarith),
      hill_of_one_le (by rw [abs_mul]; norm_num; linarith), neg_zero, e8]
  · exact planeModel_off_window_second hW (by linarith)

/-- The plane model is invariant under the lattice. -/
theorem planeModel_add_lattice (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) (q : ℝ × ℝ)
    {v : ℝ × ℝ} (hv : v ∈ lattice) :
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (q + v) = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q := by
  obtain ⟨k, l, rfl⟩ := mem_lattice_iff_exists_eq_mk.1 hv
  simp only [planeModel, Prod.fst_add, Prod.snd_add, offHalf_add_int, h.band₁_add_int,
    h.band₂_add_int]

/-- The plane model takes the same value at two points which differ by a vector of the
lattice. -/
theorem planeModel_eq_of_sub_mem (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {q q' : ℝ × ℝ} (hl : q - q' ∈ lattice) :
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' := by
  have := h.planeModel_add_lattice q' hl
  rwa [add_sub_cancel] at this

/-! ### The plane model near a point -/

/-- The transverse sign of the upper strip is not zero. -/
theorem sign₁_ne_zero (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) : 32 * e₁ ≠ 0 := by
  have := h.crossing.sign₁
  refine mul_ne_zero (by norm_num) fun h0 => ?_
  rw [h0, abs_zero] at this
  exact zero_ne_one this

/-- The transverse sign of the lower strip is not zero. -/
theorem sign₂_ne_zero (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) : 32 * e₂ ≠ 0 := by
  have := h.crossing.sign₂
  refine mul_ne_zero (by norm_num) fun h0 => ?_
  rw [h0, abs_zero] at this
  exact zero_ne_one this

/-- The first band, reparametrised and rescaled, is smooth on the plane. -/
theorem contMDiff_first (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => b i₁ (S₁ q.1, 32 * e₁ * (q.2 - c)) :=
  (h.crossing.bands.1 i₁).comp (contDiff_bandPlane h.contDiff₁ (32 * e₁) c).contMDiff

/-- The second band, reparametrised and rescaled, is smooth on the plane. -/
theorem contMDiff_second (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => b i₂ (S₂ q.2, 32 * e₂ * (q.1 - a)) :=
  (h.crossing.bands.1 i₂).comp (contDiff_bandPlane' h.contDiff₂ (32 * e₂) a).contMDiff

/-- The first band, reparametrised and rescaled, has injective differential at the points which
it sends into the band. -/
theorem injective_mfderiv_first (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {c : ℝ}
    {q : ℝ × ℝ} (hq : |32 * e₁ * (q.2 - c)| ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun q : ℝ × ℝ => b i₁ (S₁ q.1, 32 * e₁ * (q.2 - c))) q) := by
  have hG := contDiff_bandPlane h.contDiff₁ (32 * e₁) c
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i₁ ∘ fun q : ℝ × ℝ => (S₁ q.1, 32 * e₁ * (q.2 - c))) q =
      _ := mfderiv_comp q ((h.crossing.bands.1 i₁).mdifferentiableAt (by simp))
        (hG.contMDiff.mdifferentiableAt (by simp))
  rw [show (fun q : ℝ × ℝ => b i₁ (S₁ q.1, 32 * e₁ * (q.2 - c))) =
    b i₁ ∘ fun q : ℝ × ℝ => (S₁ q.1, 32 * e₁ * (q.2 - c)) from rfl, hcomp, mfderiv_eq_fderiv]
  exact (h.crossing.bands.2.2.1 i₁ _ _ hq).comp
    (injective_fderiv_bandPlane h.contDiff₁ h.sign₁_ne_zero c (h.deriv_ne₁ q.1))

/-- The second band, reparametrised and rescaled, has injective differential at the points which
it sends into the band. -/
theorem injective_mfderiv_second (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {a : ℝ}
    {q : ℝ × ℝ} (hq : |32 * e₂ * (q.1 - a)| ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun q : ℝ × ℝ => b i₂ (S₂ q.2, 32 * e₂ * (q.1 - a))) q) := by
  have hG := contDiff_bandPlane' h.contDiff₂ (32 * e₂) a
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i₂ ∘ fun q : ℝ × ℝ => (S₂ q.2, 32 * e₂ * (q.1 - a))) q =
      _ := mfderiv_comp q ((h.crossing.bands.1 i₂).mdifferentiableAt (by simp))
        (hG.contMDiff.mdifferentiableAt (by simp))
  rw [show (fun q : ℝ × ℝ => b i₂ (S₂ q.2, 32 * e₂ * (q.1 - a))) =
    b i₂ ∘ fun q : ℝ × ℝ => (S₂ q.2, 32 * e₂ * (q.1 - a)) from rfl, hcomp, mfderiv_eq_fderiv]
  exact (h.crossing.bands.2.2.1 i₂ _ _ hq).comp
    (injective_fderiv_bandPlane' h.contDiff₂ h.sign₂_ne_zero a (h.deriv_ne₂ q.2))

/-- Near a point of the closed strip along the first line, away from the crossing points, the
plane model is, on the closed strip, the first band reparametrised and rescaled. -/
theorem eventually_planeModel_eq_first (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {q : ℝ × ℝ} (hy : |offHalf q.2| ≤ 1 / 32) (hx : 1 / 8 < |offHalf q.1|) :
    ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |offHalf q'.2| ≤ 1 / 32 →
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' =
        b i₁ (S₁ q'.1, 32 * e₁ * (q'.2 - (1 / 2 + round (q.2 - 1 / 2)))) := by
  have hε : 0 < min (|offHalf q.1| - 1 / 8) (1 / 4) := lt_min (by linarith) (by norm_num)
  filter_upwards [eventually_abs_sub_lt_prod q hε] with q' hq' hy'
  have h1 := min_le_left (|offHalf q.1| - 1 / 8) (1 / 4)
  have h2 := min_le_right (|offHalf q.1| - 1 / 8) (1 / 4)
  have hx' : 1 / 8 ≤ |offHalf q'.1| := by
    have := abs_offHalf_le_add q.1 q'.1
    rw [abs_sub_comm] at this
    linarith [hq'.1]
  have ey : offHalf q'.2 = q'.2 - (1 / 2 + round (q.2 - 1 / 2)) :=
    (offHalf_eq_of_abs_sub_lt (a := q.2) (by linarith [hq'.2])).trans (by ring)
  rw [h.planeModel_of_first hx' hy', ey]

/-- Near a point of the closed strip along the second line, away from the crossing points, the
plane model is, on the closed strip, the second band reparametrised and rescaled. -/
theorem eventually_planeModel_eq_second (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {q : ℝ × ℝ} (hx : |offHalf q.1| ≤ 1 / 32) (hy : 1 / 8 < |offHalf q.2|) :
    ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |offHalf q'.1| ≤ 1 / 32 →
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' =
        b i₂ (S₂ q'.2, 32 * e₂ * (q'.1 - (1 / 2 + round (q.1 - 1 / 2)))) := by
  have hε : 0 < min (|offHalf q.2| - 1 / 8) (1 / 4) := lt_min (by linarith) (by norm_num)
  filter_upwards [eventually_abs_sub_lt_prod q hε] with q' hq' hx'
  have h1 := min_le_left (|offHalf q.2| - 1 / 8) (1 / 4)
  have h2 := min_le_right (|offHalf q.2| - 1 / 8) (1 / 4)
  have hy' : 1 / 8 ≤ |offHalf q'.2| := by
    have := abs_offHalf_le_add q.2 q'.2
    rw [abs_sub_comm] at this
    linarith [hq'.2]
  have ex : offHalf q'.1 = q'.1 - (1 / 2 + round (q.1 - 1 / 2)) :=
    (offHalf_eq_of_abs_sub_lt (a := q.1) (by linarith [hq'.1])).trans (by ring)
  rw [h.planeModel_of_second hx' hy', ex]

/-- The points near a point of an open strip about the half-integers lie in the strip. -/
theorem _root_.Skein.KCF.eventually_abs_offHalf_le {a ε : ℝ} (ha : |offHalf a| < ε) :
    ∀ᶠ a' : ℝ in 𝓝 a, |offHalf a'| ≤ ε := by
  have hpos : 0 < ε - |offHalf a| := by linarith
  have := (continuous_id.continuousAt (x := a)).eventually (Metric.ball_mem_nhds a hpos)
  filter_upwards [this] with a' ha'
  have h1 := abs_offHalf_le_add a' a
  have h2 : |a' - a| < ε - |offHalf a| := by simpa [Real.dist_eq] using ha'
  linarith

/-- **The plane model is an immersion on its region.**  At every point of the region of the plane
model the model map is smooth and its differential is injective: near the point it is the plane
`Z = 0` of the ball, or one of the two bands reparametrised and rescaled. -/
theorem contMDiffAt_injective_mfderiv_planeModel
    (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {q : ℝ × ℝ} (hq : q ∈ planeRegion) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂) q ∧
      Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂) q) := by
  by_cases hW : |offHalf q.1| < 5 / 16 ∧ |offHalf q.2| < 5 / 16
  · -- the window
    obtain ⟨A, hA, -⟩ := h.crossing.ball.2.1
      (!₂[8 * (q.1 - (1 / 2 + round (q.1 - 1 / 2))), 8 * (q.2 - (1 / 2 + round (q.2 - 1 / 2))), 0])
    exact contMDiffAt_injective_mfderiv_of_eventuallyEq_comp (h.crossing.ball.1 _)
      (fun v w hvw => A.injective ((hA v).trans (hvw.trans (hA w).symm)))
      (contDiff_windowPlane _ _) (injective_fderiv_windowPlane _ _ q)
      (eventually_planeModel_eq_window hW.1 hW.2)
  have hq' : |offHalf q.2| < 1 / 32 ∨ |offHalf q.1| < 1 / 32 := by
    rcases hq with hq | hq | hq
    · exact absurd hq hW
    · exact Or.inl hq
    · exact Or.inr hq
  rcases hq' with hy | hx
  · -- the first band
    have hx : 1 / 8 < |offHalf q.1| := by
      by_contra hlt
      exact hW ⟨by linarith [not_lt.1 hlt], by linarith⟩
    have hev : planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ =ᶠ[𝓝 q]
        fun q' : ℝ × ℝ => b i₁ (S₁ q'.1, 32 * e₁ * (q'.2 - (1 / 2 + round (q.2 - 1 / 2)))) := by
      have h2 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |offHalf q'.2| ≤ 1 / 32 :=
        (continuous_snd.continuousAt (x := q)).eventually (eventually_abs_offHalf_le hy)
      filter_upwards [h.eventually_planeModel_eq_first hy.le hx, h2] with q' h1 h2
      exact h1 h2
    have hin : |32 * e₁ * (q.2 - (1 / 2 + round (q.2 - 1 / 2)))| ≤ 1 := by
      have e : q.2 - (1 / 2 + round (q.2 - 1 / 2)) = offHalf q.2 := by
        rw [offHalf]
        ring
      rw [e, abs_mul, abs_mul, h.crossing.sign₁]
      norm_num
      linarith
    exact ⟨((h.contMDiff_first _).contMDiffAt).congr_of_eventuallyEq hev, by
      rw [hev.mfderiv_eq]
      exact h.injective_mfderiv_first hin⟩
  · -- the second band
    have hy : 1 / 8 < |offHalf q.2| := by
      by_contra hlt
      exact hW ⟨by linarith, by linarith [not_lt.1 hlt]⟩
    have hev : planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ =ᶠ[𝓝 q]
        fun q' : ℝ × ℝ => b i₂ (S₂ q'.2, 32 * e₂ * (q'.1 - (1 / 2 + round (q.1 - 1 / 2)))) := by
      have h2 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |offHalf q'.1| ≤ 1 / 32 :=
        (continuous_fst.continuousAt (x := q)).eventually (eventually_abs_offHalf_le hx)
      filter_upwards [h.eventually_planeModel_eq_second hx.le hy, h2] with q' h1 h2
      exact h1 h2
    have hin : |32 * e₂ * (q.1 - (1 / 2 + round (q.1 - 1 / 2)))| ≤ 1 := by
      have e : q.1 - (1 / 2 + round (q.1 - 1 / 2)) = offHalf q.1 := by
        rw [offHalf]
        ring
      rw [e, abs_mul, abs_mul, h.crossing.sign₂]
      norm_num
      linarith
    exact ⟨((h.contMDiff_second _).contMDiffAt).congr_of_eventuallyEq hev, by
      rw [hev.mfderiv_eq]
      exact h.injective_mfderiv_second hin⟩

/-- The plane model is smooth at the points of its region. -/
theorem contMDiffAt_planeModel (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {q : ℝ × ℝ}
    (hq : q ∈ planeRegion) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂) q :=
  (h.contMDiffAt_injective_mfderiv_planeModel hq).1

/-- The plane model after a smooth map which stays in its region is smooth. -/
theorem contMDiff_planeModel_comp (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hmem : ∀ x, f x ∈ planeRegion) :
    ContMDiff 𝓘(ℝ, F) I ∞ fun x => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (f x) := fun x =>
  (h.contMDiffAt_planeModel (hmem x)).comp x hf.contMDiff.contMDiffAt

/-! ### Injectivity modulo the lattice -/

/-- The three kinds of points of the closed region of the plane model: the points of the closed
windows, the points of the closed strip along the first line off the windows, and the points of
the closed strip along the second line off the windows. -/
theorem _root_.Skein.KCF.planeDomain_cases {q : ℝ × ℝ} (hq : q ∈ planeDomain) :
    (|offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16) ∨
      (5 / 16 < |offHalf q.1| ∧ |offHalf q.2| ≤ 1 / 32) ∨
      (5 / 16 < |offHalf q.2| ∧ |offHalf q.1| ≤ 1 / 32) := by
  rcases hq with hq | hq | hq
  · exact Or.inl hq
  · rcases le_or_gt |offHalf q.1| (5 / 16) with h | h
    · exact Or.inl ⟨h, hq.trans (by norm_num)⟩
    · exact Or.inr (Or.inl ⟨h, hq⟩)
  · rcases le_or_gt |offHalf q.2| (5 / 16) with h | h
    · exact Or.inl ⟨hq.trans (by norm_num), h⟩
    · exact Or.inr (Or.inr ⟨h, hq⟩)

/-- The point of the plane `Z = 0` over a point of a closed window lies in the inner cube. -/
theorem _root_.Skein.KCF.windowPoint_mem_innerCube {x y : ℝ} (hx : |offHalf x| ≤ 5 / 16)
    (hy : |offHalf y| ≤ 5 / 16) :
    (!₂[8 * offHalf x, 8 * offHalf y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ innerCube := by
  intro k
  fin_cases k
  · show |8 * offHalf x| ≤ 5 / 2
    rw [abs_mul]
    norm_num
    linarith
  · show |8 * offHalf y| ≤ 5 / 2
    rw [abs_mul]
    norm_num
    linarith
  · show |(0 : ℝ)| ≤ 5 / 2
    norm_num

/-- A point of the first band over a parameter off the window does not lie in the image of the
inner cube. -/
theorem first_notMem_innerCube (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {x w : ℝ}
    (hx : 5 / 16 < |offHalf x|) (hw : |w| ≤ 1) : b i₁ (S₁ x, w) ∉ φ '' innerCube := by
  rintro ⟨p, hp, hpe⟩
  have hmem : b i₁ (S₁ x, w) ∈ φ '' standardBall :=
    ⟨p, innerCube_subset_standardBall hp, hpe⟩
  rcases h.crossing.exists_of_mem_ball hw hmem with ⟨-, X, hX, v, hv, k, hs, hwv⟩ | ⟨hi, -⟩
  · have hval : b i₁ (S₁ x, w) = φ (overStrip (X, v)) := by
      rw [hs, hwv, h.crossing.bands.apply_add_int, h.crossing.upper X hX v hv]
    have hstd : overStrip (X, v) ∈ standardBall := by
      intro j
      fin_cases j
      · exact (abs_le.2 hX).trans (by norm_num)
      · show |v / 4| ≤ 3
        rw [abs_div]
        have := abs_le.2 hv
        norm_num
        linarith
      · show |hill X| ≤ 3
        rw [abs_of_nonneg (hill_nonneg X)]
        exact (hill_le_one X).trans (by norm_num)
    have hpX : p = overStrip (X, v) :=
      h.crossing.ball.2.2 (innerCube_subset_standardBall hp) hstd (hpe.trans hval)
    have hX' : |X| ≤ 5 / 2 := by
      have := hp 0
      rwa [hpX] at this
    have hX8 : |1 / 2 + X / 8 - 1 / 2| ≤ 5 / 16 := by
      rw [add_sub_cancel_left, abs_div]
      norm_num
      linarith
    have hS : S₁ x = S₁ (1 / 2 + X / 8) + k := by
      rw [hs, h.window₁ _ hX8]
      ring
    obtain ⟨l, hl⟩ := exists_int_of_shift_eq h.contDiff₁ h.deriv_ne₁ h.shift₁ hS
    have hoff : offHalf x = X / 8 := by
      refine offHalf_eq l (by rw [hl]; ring) ?_
      rw [abs_div]
      norm_num
      linarith
    rw [hoff, abs_div] at hx
    norm_num at hx
    linarith
  · exact h.ne hi

/-- A point of the second band over a parameter off the window does not lie in the image of the
inner cube. -/
theorem second_notMem_innerCube (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {y w : ℝ}
    (hy : 5 / 16 < |offHalf y|) (hw : |w| ≤ 1) : b i₂ (S₂ y, w) ∉ φ '' innerCube := by
  rintro ⟨p, hp, hpe⟩
  have hmem : b i₂ (S₂ y, w) ∈ φ '' standardBall :=
    ⟨p, innerCube_subset_standardBall hp, hpe⟩
  rcases h.crossing.exists_of_mem_ball hw hmem with ⟨hi, -⟩ | ⟨-, Y, hY, v, hv, k, hs, hwv⟩
  · exact h.ne hi.symm
  · have hval : b i₂ (S₂ y, w) = φ (underStrip (Y, v)) := by
      rw [hs, hwv, h.crossing.bands.apply_add_int, h.crossing.lower Y hY v hv]
    have hstd : underStrip (Y, v) ∈ standardBall := by
      intro j
      fin_cases j
      · show |v / 4| ≤ 3
        rw [abs_div]
        have := abs_le.2 hv
        norm_num
        linarith
      · exact (abs_le.2 hY).trans (by norm_num)
      · show |-hill Y| ≤ 3
        rw [abs_neg, abs_of_nonneg (hill_nonneg Y)]
        exact (hill_le_one Y).trans (by norm_num)
    have hpY : p = underStrip (Y, v) :=
      h.crossing.ball.2.2 (innerCube_subset_standardBall hp) hstd (hpe.trans hval)
    have hY' : |Y| ≤ 5 / 2 := by
      have := hp 1
      rwa [hpY] at this
    have hY8 : |1 / 2 + Y / 8 - 1 / 2| ≤ 5 / 16 := by
      rw [add_sub_cancel_left, abs_div]
      norm_num
      linarith
    have hS : S₂ y = S₂ (1 / 2 + Y / 8) + k := by
      rw [hs, h.window₂ _ hY8]
      ring
    obtain ⟨l, hl⟩ := exists_int_of_shift_eq h.contDiff₂ h.deriv_ne₂ h.shift₂ hS
    have hoff : offHalf y = Y / 8 := by
      refine offHalf_eq l (by rw [hl]; ring) ?_
      rw [abs_div]
      norm_num
      linarith
    rw [hoff, abs_div] at hy
    norm_num at hy
    linarith

/-- The transverse parameter of the first band at a point of the closed strip along the first
line lies in `[-1, 1]`. -/
theorem abs_first_le (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {y : ℝ}
    (hy : |offHalf y| ≤ 1 / 32) : |32 * e₁ * offHalf y| ≤ 1 := by
  rw [abs_mul, abs_mul, h.crossing.sign₁]
  norm_num
  linarith

/-- The transverse parameter of the second band at a point of the closed strip along the second
line lies in `[-1, 1]`. -/
theorem abs_second_le (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {x : ℝ}
    (hx : |offHalf x| ≤ 1 / 32) : |32 * e₂ * offHalf x| ≤ 1 := by
  rw [abs_mul, abs_mul, h.crossing.sign₂]
  norm_num
  linarith

/-- **The plane model is injective modulo the lattice.**  Two points of the closed region have the
same image under the plane model exactly when they differ by a vector of the lattice. -/
theorem planeModel_eq_iff (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {q q' : ℝ × ℝ}
    (hq : q ∈ planeDomain) (hq' : q' ∈ planeDomain) :
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' ↔
      q - q' ∈ lattice := by
  refine ⟨fun heq => ?_, h.planeModel_eq_of_sub_mem⟩
  have hlat : ∀ {a a' c c' : ℝ}, offHalf a = offHalf a' → offHalf c = offHalf c' →
      ((a, c) : ℝ × ℝ) - (a', c') ∈ lattice := fun h1 h2 => by
    obtain ⟨k, hk⟩ := exists_sub_eq_of_sub_half_sub_round_eq h1
    obtain ⟨l, hl⟩ := exists_sub_eq_of_sub_half_sub_round_eq h2
    exact mem_lattice_of_eq_intCast hk hl
  have hWW : ∀ {q q' : ℝ × ℝ}, (|offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16) →
      (|offHalf q'.1| ≤ 5 / 16 ∧ |offHalf q'.2| ≤ 5 / 16) →
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' →
      q - q' ∈ lattice := by
    intro q q' hW hW' heq
    rw [planeModel_of_window _ _ _ _ _ _ _ hW.1 hW.2,
      planeModel_of_window _ _ _ _ _ _ _ hW'.1 hW'.2] at heq
    have hp := h.crossing.ball.2.2
      (innerCube_subset_standardBall (windowPoint_mem_innerCube hW.1 hW.2))
      (innerCube_subset_standardBall (windowPoint_mem_innerCube hW'.1 hW'.2)) heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hp
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact hlat (by linarith) (by linarith)
  have hAW : ∀ {q q' : ℝ × ℝ}, (5 / 16 < |offHalf q.1| ∧ |offHalf q.2| ≤ 1 / 32) →
      (|offHalf q'.1| ≤ 5 / 16 ∧ |offHalf q'.2| ≤ 5 / 16) →
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q ≠ planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' := by
    intro q q' hA hW' heq
    rw [planeModel_off_window_first hA.1 (by linarith [hA.2]),
      planeModel_of_window _ _ _ _ _ _ _ hW'.1 hW'.2] at heq
    exact h.first_notMem_innerCube hA.1 (h.abs_first_le hA.2)
      ⟨_, windowPoint_mem_innerCube hW'.1 hW'.2, heq.symm⟩
  have hBW : ∀ {q q' : ℝ × ℝ}, (5 / 16 < |offHalf q.2| ∧ |offHalf q.1| ≤ 1 / 32) →
      (|offHalf q'.1| ≤ 5 / 16 ∧ |offHalf q'.2| ≤ 5 / 16) →
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q ≠ planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' := by
    intro q q' hB hW' heq
    rw [planeModel_off_window_second hB.1 (by linarith [hB.2]),
      planeModel_of_window _ _ _ _ _ _ _ hW'.1 hW'.2] at heq
    exact h.second_notMem_innerCube hB.1 (h.abs_second_le hB.2)
      ⟨_, windowPoint_mem_innerCube hW'.1 hW'.2, heq.symm⟩
  have hAB : ∀ {q q' : ℝ × ℝ}, (5 / 16 < |offHalf q.1| ∧ |offHalf q.2| ≤ 1 / 32) →
      (5 / 16 < |offHalf q'.2| ∧ |offHalf q'.1| ≤ 1 / 32) →
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q ≠ planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q' := by
    intro q q' hA hB heq
    rw [planeModel_off_window_first hA.1 (by linarith [hA.2]),
      planeModel_off_window_second hB.1 (by linarith [hB.2])] at heq
    exact h.ne (h.crossing.bands.2.2.2.1 i₁ i₂ _ _ _ _ (h.abs_first_le hA.2)
      (h.abs_second_le hB.2) heq).1
  rcases planeDomain_cases hq with hW | hA | hB <;>
    rcases planeDomain_cases hq' with hW' | hA' | hB'
  · exact hWW hW hW' heq
  · exact absurd heq.symm (hAW hA' hW)
  · exact absurd heq.symm (hBW hB' hW)
  · exact absurd heq (hAW hA hW')
  · -- two points of the first band
    rw [planeModel_off_window_first hA.1 (by linarith [hA.2]),
      planeModel_off_window_first hA'.1 (by linarith [hA'.2])] at heq
    obtain ⟨-, ht, k, hk⟩ := h.crossing.bands.2.2.2.1 i₁ i₁ _ _ _ _ (h.abs_first_le hA.2)
      (h.abs_first_le hA'.2) heq
    obtain ⟨l, hl⟩ := exists_int_of_shift_eq h.contDiff₁ h.deriv_ne₁ h.shift₁ hk
    have hy : offHalf q.2 = offHalf q'.2 := mul_left_cancel₀ h.sign₁_ne_zero ht
    obtain ⟨m, hm⟩ := exists_sub_eq_of_sub_half_sub_round_eq hy
    exact mem_lattice_of_eq_intCast (m := -l) (by rw [hl]; push_cast; ring) hm
  · exact absurd heq (hAB hA hB')
  · exact absurd heq (hBW hB hW')
  · exact absurd heq.symm (hAB hA' hB)
  · -- two points of the second band
    rw [planeModel_off_window_second hB.1 (by linarith [hB.2]),
      planeModel_off_window_second hB'.1 (by linarith [hB'.2])] at heq
    obtain ⟨-, ht, k, hk⟩ := h.crossing.bands.2.2.2.1 i₂ i₂ _ _ _ _ (h.abs_second_le hB.2)
      (h.abs_second_le hB'.2) heq
    obtain ⟨l, hl⟩ := exists_int_of_shift_eq h.contDiff₂ h.deriv_ne₂ h.shift₂ hk
    have hx : offHalf q.1 = offHalf q'.1 := mul_left_cancel₀ h.sign₂_ne_zero ht
    obtain ⟨m, hm⟩ := exists_sub_eq_of_sub_half_sub_round_eq hx
    exact mem_lattice_of_eq_intCast (n := -l) hm (by rw [hl]; push_cast; ring)

/-- The values of the plane model on the closed region are interior points of the manifold. -/
theorem isInteriorPoint_planeModel (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {q : ℝ × ℝ} (hq : q ∈ planeDomain) :
    I.IsInteriorPoint (planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q) := by
  rcases planeDomain_cases hq with hW | hA | hB
  · rw [planeModel_of_window _ _ _ _ _ _ _ hW.1 hW.2]
    exact isInteriorPoint_of_preserves h.crossing.ball.1 h.crossing.ball.2.1
      BoundarylessManifold.isInteriorPoint
  · rw [planeModel_off_window_first hA.1 (by linarith [hA.2])]
    exact h.crossing.bands.2.2.2.2 i₁ _ _ (h.abs_first_le hA.2)
  · rw [planeModel_off_window_second hB.1 (by linarith [hB.2])]
    exact h.crossing.bands.2.2.2.2 i₂ _ _ (h.abs_second_le hB.2)

/-- The values of the plane model on the closed region do not lie on the other bands of the
family. -/
theorem planeModel_ne_band (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {q : ℝ × ℝ}
    (hq : q ∈ planeDomain) {k : Fin n} (hk₁ : k ≠ i₁) (hk₂ : k ≠ i₂) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    b k p ≠ planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q := by
  intro heq
  rcases planeDomain_cases hq with hW | hA | hB
  · rw [planeModel_of_window _ _ _ _ _ _ _ hW.1 hW.2] at heq
    have hmem : b k (p.1, p.2) ∈ φ '' standardBall :=
      ⟨_, innerCube_subset_standardBall (windowPoint_mem_innerCube hW.1 hW.2), heq.symm⟩
    rcases h.crossing.exists_of_mem_ball hp hmem with ⟨hi, -⟩ | ⟨hi, -⟩
    · exact hk₁ hi
    · exact hk₂ hi
  · rw [planeModel_off_window_first hA.1 (by linarith [hA.2])] at heq
    exact hk₁ (h.crossing.bands.2.2.2.1 k i₁ p.1 p.2 _ _ hp (h.abs_first_le hA.2) heq).1
  · rw [planeModel_off_window_second hB.1 (by linarith [hB.2])] at heq
    exact hk₂ (h.crossing.bands.2.2.2.1 k i₂ p.1 p.2 _ _ hp (h.abs_second_le hB.2) heq).1

/-! ### Bands carried by the plane model -/

/-- The plane model after a smooth map of the plane with injective derivative at a point which it
sends into the region of the plane model has injective differential at the point. -/
theorem injective_mfderiv_planeModel_comp (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {B : ℝ × ℝ → ℝ × ℝ} (hB : ContDiff ℝ ∞ B) {p : ℝ × ℝ} (hp : B p ∈ planeRegion)
    (hder : Function.Injective (fderiv ℝ B p)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun q => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B q)) p) := by
  obtain ⟨h1, h2⟩ := h.contMDiffAt_injective_mfderiv_planeModel hp
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ ∘ B) p = _ :=
    mfderiv_comp p (h1.mdifferentiableAt (by simp)) (hB.contMDiff.mdifferentiableAt (by simp))
  rw [show (fun q => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B q)) =
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ ∘ B from rfl, hcomp, mfderiv_eq_fderiv]
  exact h2.comp hder

/-- **Bands carried by the plane model, with the other bands.**  A planar band `B` modulo the
lattice which stays in the region of the plane model is carried by the model map to a band of the
manifold, which together with any bands of the family other than the two bands of the crossing
forms a family of bands. -/
theorem isBandFamily_cons_planeModel_comp (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι) (hι₁ : ∀ k, ι k ≠ i₁)
    (hι₂ : ∀ k, ι k ≠ i₂) {B : ℝ × ℝ → ℝ × ℝ}
    (hB : IsBandFamilyMod lattice (fun _ : Fin 1 => B)) (hmem : ∀ p, B p ∈ planeRegion) :
    IsBandFamily I (Fin.cons (fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B p))
      fun k => b (ι k) : Fin (m + 1) → ℝ × ℝ → M) := by
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  have hBc : ContDiff ℝ ∞ B := hB1 0
  have hBper : ∀ s t, B (s + 1, t) - B (s, t) ∈ lattice := hB2 0
  have hder : ∀ s t, |t| ≤ 1 → Function.Injective (fderiv ℝ B (s, t)) := hB3 0
  have hinj : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → B (s, t) - B (s', t') ∈ lattice →
      t = t' ∧ ∃ k : ℤ, s' = s + k := fun s t s' t' ht ht' hl => (hB4 0 0 s t s' t' ht ht' hl).2
  have hb := h.crossing.bands
  have hcore : ∀ q, B q ∈ planeDomain := fun q => planeRegion_subset_planeDomain (hmem q)
  set F : Fin (m + 1) → ℝ × ℝ → M :=
    Fin.cons (fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B p)) fun k => b (ι k) with hF
  have hF0 : F 0 = fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B p) := rfl
  have hFs : ∀ k, F k.succ = b (ι k) := fun k => Fin.cons_succ _ _ _
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [hF0]
      exact h.contMDiff_planeModel_comp hBc hmem
    · rw [hFs]
      exact hb.1 (ι k)
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [hF0]
      exact h.planeModel_eq_of_sub_mem (hBper s t)
    · rw [hFs]
      exact hb.2.1 (ι k) s t
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [hF0]
      exact h.injective_mfderiv_planeModel_comp hBc (hmem (s, t)) (hder s t ht)
    · rw [hFs]
      exact hb.2.2.1 (ι k) s t ht
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        rw [hF0] at heq
        exact ⟨rfl, hinj s t s' t' ht ht' ((h.planeModel_eq_iff (hcore _) (hcore _)).1 heq)⟩
      | succ k =>
        rw [hF0, hFs] at heq
        exact absurd heq.symm (h.planeModel_ne_band (hcore _) (hι₁ k) (hι₂ k) ht')
    | succ k =>
      induction j using Fin.cases with
      | zero =>
        rw [hF0, hFs] at heq
        exact absurd heq (h.planeModel_ne_band (hcore _) (hι₁ k) (hι₂ k) ht)
      | succ l =>
        rw [hFs, hFs] at heq
        obtain ⟨hkl, htt, hs⟩ := hb.2.2.2.1 (ι k) (ι l) s t s' t' ht ht' heq
        exact ⟨congrArg Fin.succ (hι hkl), htt, hs⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [hF0]
      exact h.isInteriorPoint_planeModel (hcore (s, t))
    · rw [hFs]
      exact hb.2.2.2.2 (ι k) s t ht

/-- **Bands carried by the plane model.**  A planar band modulo the lattice which stays in the
region of the plane model is carried by the model map to a band of the manifold. -/
theorem isBandFamily_planeModel_comp (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {B : ℝ × ℝ → ℝ × ℝ} (hB : IsBandFamilyMod lattice (fun _ : Fin 1 => B))
    (hmem : ∀ p, B p ∈ planeRegion) :
    IsBandFamily I (fun _ : Fin 1 => fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B p)) := by
  have key := h.isBandFamily_cons_planeModel_comp (I := I) (m := 0) (ι := Fin.elim0)
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) hB hmem
  have hF : (fun _ : Fin 1 => fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B p)) =
      (Fin.cons (fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B p))
        fun k => b (Fin.elim0 k) : Fin (0 + 1) → ℝ × ℝ → M) := by
    funext i
    exact Fin.cases rfl (fun k => k.elim0) i
  rw [hF]
  exact key

end IsPlaneData

/-! ### The plane model and the model of the crossing -/

/-- The reparametrisations of a model of a crossing of two different bands, normalised on the
window, are data of the plane model. -/
theorem IsCrossModel.isPlaneData {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ} {r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}
    {j : Surface.puncturedTorus × ℝ → M} (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j)
    (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    (hS₁ : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S₁ x = t₁ + c₁ * (8 * (x - 1 / 2)))
    (hS₂ : ∀ y, |y - 1 / 2| ≤ 5 / 16 → S₂ y = t₂ + c₂ * (8 * (y - 1 / 2))) :
    IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂ :=
  ⟨h, hne, hj.tube₁.contDiff, hj.tube₁.deriv_ne, hj.tube₁.shift, hS₁, hj.tube₂.contDiff,
    hj.tube₂.deriv_ne, hj.tube₂.shift, hS₂⟩

end Skein.KCF
