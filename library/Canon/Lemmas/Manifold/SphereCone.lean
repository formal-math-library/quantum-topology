/-
The radial projection onto the unit sphere and the charts of the ambient space that it induces.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Cone charts over charts of the unit sphere

A chart `χ` of the unit sphere of a Euclidean space `E` gives polar coordinates on the open cone
over its domain: a nonzero point `z` is described by `χ (z / ‖z‖)` and by its norm.  This file
builds these coordinates as an open partial homeomorphism of `E`, with the radial coordinate
shifted by a function on the sphere, and proves that they are smooth in both directions when the
chart and the function are.

## Main definitions and results

* `Manifold.SphereCone.radial`: the radial projection `z ↦ z / ‖z‖` onto the unit sphere.
* `Manifold.SphereCone.contMDiffOn_radial`: it is smooth off the origin.
* `Manifold.SphereCone.coneChart`: the chart `z ↦ (χ (z / ‖z‖), ‖z‖ - 1 + g (z / ‖z‖))`.
* `Manifold.SphereCone.contDiffOn_coneChart`, `Manifold.SphereCone.contDiffOn_coneChart_symm`:
  its smoothness.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace Manifold

namespace SphereCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial projection of a normed space onto its unit sphere, `z ↦ z / ‖z‖`; the origin is
sent to an arbitrary point `v` of the sphere. -/
def radial (v : sphere (0 : E) 1) (z : E) : sphere (0 : E) 1 :=
  haveI := Classical.propDecidable (z = 0)
  if h : z = 0 then v else ⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem coe_radial (v : sphere (0 : E) 1) {z : E} (h : z ≠ 0) :
    (radial v z : E) = ‖z‖⁻¹ • z := by
  simp [radial, h]

theorem radial_coe (v : sphere (0 : E) 1) (x : sphere (0 : E) 1) : radial v (x : E) = x := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  apply Subtype.ext
  rw [coe_radial v hx, norm_eq_of_mem_sphere x, inv_one, one_smul]

theorem radial_smul (v : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) (x : sphere (0 : E) 1) :
    radial v (r • (x : E)) = x := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have h : r • (x : E) ≠ 0 := smul_ne_zero hr.ne' hx
  apply Subtype.ext
  rw [coe_radial v h, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hr.le,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem norm_smul_radial (v : sphere (0 : E) 1) {z : E} (h : z ≠ 0) :
    ‖z‖ • (radial v z : E) = z := by
  rw [coe_radial v h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem contDiffOn_norm_inv_smul : ContDiffOn ℝ ∞ (fun z : E => ‖z‖⁻¹ • z) {z | z ≠ 0} := by
  intro z hz
  have h1 : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) z := contDiffAt_norm ℝ hz
  exact ((h1.inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id).contDiffWithinAt

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

theorem contMDiffOn_radial (v : sphere (0 : E) 1) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (radial v) {z | z ≠ 0} := by
  let U : TopologicalSpace.Opens E := ⟨{z | z ≠ 0}, isOpen_ne⟩
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z : U => ‖(z : E)‖⁻¹ • (z : E)) := by
    have := (contDiffOn_norm_inv_smul (E := E)).contMDiffOn
    exact this.comp_contMDiff contMDiff_subtype_val (fun z => z.2)
  have h2 : ∀ z : U, ‖(z : E)‖⁻¹ • (z : E) ∈ sphere (0 : E) 1 := by
    intro z
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]
  have h3 := h1.codRestrict_sphere (n := n) h2
  intro z hz
  have h4 : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ (fun x : U => radial v (x : E)) ⟨z, hz⟩ := by
    have : (fun x : U => radial v (x : E)) = Set.codRestrict _ _ h2 := by
      funext x
      apply Subtype.ext
      rw [coe_radial v x.2]
      rfl
    rw [this]
    exact h3 _
  exact (contMDiffAt_subtype_iff.1 h4).contMDiffWithinAt

omit [Fact (finrank ℝ E = n + 1)] in
theorem continuousOn_radial (v : sphere (0 : E) 1) : ContinuousOn (radial v) {z | z ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have h : ContinuousOn (fun z : E => ‖z‖⁻¹ • z) {z | z ≠ 0} :=
    (contDiffOn_norm_inv_smul (E := E)).continuousOn
  exact h.congr (fun z hz => coe_radial v hz)

/-- The chart of the ambient space made from a chart `χ` of the unit sphere and a function `g` on
the sphere: a nonzero point `z` with direction `x = z / ‖z‖` in the domain of `χ` is sent to the
pair of `χ x` and `‖z‖ - 1 + g x`. -/
def coneChart (v : sphere (0 : E) 1)
    (χ : OpenPartialHomeomorph (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : E) 1 → ℝ) (hg : Continuous g) :
    OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun z := (χ (radial v z), ‖z‖ - 1 + g (radial v z))
  invFun q := (q.2 + 1 - g (χ.symm q.1)) • (χ.symm q.1 : E)
  source := {z | z ≠ 0 ∧ radial v z ∈ χ.source}
  target := {q | q.1 ∈ χ.target ∧ 0 < q.2 + 1 - g (χ.symm q.1)}
  map_source' := by
    rintro z ⟨hz, hzs⟩
    refine ⟨χ.map_source hzs, ?_⟩
    simp only [χ.left_inv hzs]
    have : 0 < ‖z‖ := norm_pos_iff.2 hz
    linarith
  map_target' := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have h1 : radial v ((s + 1 - g (χ.symm y)) • (χ.symm y : E)) = χ.symm y := radial_smul v hs _
    refine ⟨smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere _), ?_⟩
    change radial v ((s + 1 - g (χ.symm y)) • (χ.symm y : E)) ∈ χ.source
    rw [h1]
    exact χ.map_target hy
  left_inv' := by
    rintro z ⟨hz, hzs⟩
    simp only [χ.left_inv hzs]
    have : ‖z‖ - 1 + g (radial v z) + 1 - g (radial v z) = ‖z‖ := by ring
    rw [this, norm_smul_radial v hz]
  right_inv' := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have h1 : radial v ((s + 1 - g (χ.symm y)) • (χ.symm y : E)) = χ.symm y := radial_smul v hs _
    simp only
    rw [h1, χ.right_inv hy, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs.le]
    congr 1
    ring
  open_source := by
    have h1 : IsOpen {z : E | z ≠ 0} := isOpen_ne
    exact (continuousOn_radial v).isOpen_inter_preimage h1 χ.open_source
  open_target := by
    have h1 : IsOpen (χ.target ×ˢ (Set.univ : Set ℝ)) := χ.open_target.prod isOpen_univ
    have h2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ => q.2 + 1 - g (χ.symm q.1))
        (χ.target ×ˢ (Set.univ : Set ℝ)) := by
      have h3 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ => χ.symm q.1)
          (χ.target ×ˢ (Set.univ : Set ℝ)) :=
        χ.continuousOn_symm.comp continuousOn_fst (fun q hq => hq.1)
      exact (continuousOn_snd.add continuousOn_const).sub (hg.comp_continuousOn h3)
    have := h2.isOpen_inter_preimage h1 (isOpen_Ioi (a := (0 : ℝ)))
    convert this using 1
    ext ⟨y, s⟩
    simp
  continuousOn_toFun := by
    have h0 : ContinuousOn (radial v) {z | z ≠ 0 ∧ radial v z ∈ χ.source} :=
      (continuousOn_radial v).mono (fun z hz => hz.1)
    refine ContinuousOn.prodMk ?_ ?_
    · exact χ.continuousOn.comp h0 (fun z hz => hz.2)
    · exact ((continuous_norm.continuousOn).sub continuousOn_const).add (hg.comp_continuousOn h0)
  continuousOn_invFun := by
    have h3 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ => χ.symm q.1)
        {q | q.1 ∈ χ.target ∧ 0 < q.2 + 1 - g (χ.symm q.1)} :=
      χ.continuousOn_symm.comp continuousOn_fst (fun q hq => hq.1)
    refine ContinuousOn.smul ?_ (continuous_subtype_val.comp_continuousOn h3)
    exact (continuousOn_snd.add continuousOn_const).sub (hg.comp_continuousOn h3)

theorem contDiffOn_coneChart (v : sphere (0 : E) 1)
    (χ : OpenPartialHomeomorph (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : E) 1 → ℝ) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hχ : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ χ χ.source) :
    ContDiffOn ℝ ∞ (coneChart v χ g hg.continuous) (coneChart v χ g hg.continuous).source := by
  have h0 : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (radial v) {z | z ≠ 0 ∧ radial v z ∈ χ.source} :=
    (contMDiffOn_radial v).mono (fun z hz => hz.1)
  have h1 : ContDiffOn ℝ ∞ (fun z : E => χ (radial v z)) {z | z ≠ 0 ∧ radial v z ∈ χ.source} :=
    contMDiffOn_iff_contDiffOn.1 (hχ.comp h0 (fun z hz => hz.2))
  have h2 : ContDiffOn ℝ ∞ (fun z : E => g (radial v z)) {z | z ≠ 0 ∧ radial v z ∈ χ.source} :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn h0)
  have h3 : ContDiffOn ℝ ∞ (fun z : E => ‖z‖) {z | z ≠ 0 ∧ radial v z ∈ χ.source} :=
    fun z hz => (contDiffAt_norm ℝ hz.1).contDiffWithinAt
  exact h1.prodMk ((h3.sub contDiffOn_const).add h2)

theorem contDiffOn_coneChart_symm (v : sphere (0 : E) 1)
    (χ : OpenPartialHomeomorph (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : E) 1 → ℝ) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hχ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ χ.symm χ.target) :
    ContDiffOn ℝ ∞ (coneChart v χ g hg.continuous).symm
      (coneChart v χ g hg.continuous).target := by
  have h0 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓡 n) ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => χ.symm q.1)
      {q | q.1 ∈ χ.target ∧ 0 < q.2 + 1 - g (χ.symm q.1)} :=
    hχ.comp contDiff_fst.contMDiff.contMDiffOn (fun q hq => hq.1)
  have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ => (χ.symm q.1 : E))
      {q | q.1 ∈ χ.target ∧ 0 < q.2 + 1 - g (χ.symm q.1)} :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn h0)
  have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ => g (χ.symm q.1))
      {q | q.1 ∈ χ.target ∧ 0 < q.2 + 1 - g (χ.symm q.1)} :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn h0)
  exact ((contDiff_snd.contDiffOn.add contDiffOn_const).sub h2).smul h1

end SphereCone

end Manifold
