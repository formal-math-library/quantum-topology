/-
The map of the total space of `O(-2)` to the product of two spheres, and its zero section.
-/
import Canon.Lemmas.Manifold3.EightResolution.BaseStage
import Canon.Lemmas.Manifold3.EightResolution.EndParam
import Canon.Lemmas.Manifold.SphereProduct
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The projection of `O(-2)` and its map to `S² × S²`

The base point of a point of `O(-2)` is the point `p` of the unit sphere of `ℝ³` with
stereographic coordinate `z`.  The fibre coordinate `w` gives a vector
`V = (2 (conj w - z² w), 4 Re (z w))` tangent to the sphere at `p`, and the pair
`(p, (V - p) / ‖V - p‖)` is a point of `S² × S²`, on the antidiagonal exactly at the zero
section.

* `Manifold3.EightResolution.Ruled.baseMap`, `sectionMap`: the projection and its section.
* `Manifold3.EightResolution.Ruled.pairMap`: the map to `S² × S²`.
* `Manifold3.EightResolution.Ruled.sectionHomotopy`: the deformation onto the zero section.
-/

open Set Topology Filter ComplexConjugate
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The inner product in a complex coordinate and a height. -/
theorem inner_sectionPoint (c c' : ℂ) (h h' : ℝ) :
    ⟪sectionPoint c h, sectionPoint c' h'⟫ = (c * conj c').re + h * h' := by
  rw [PiLp.inner_apply]
  simp [sectionPoint, Fin.sum_univ_three]
  ring

/-- The square of the length in a complex coordinate and a height. -/
theorem norm_sq_sectionPoint (c : ℂ) (h : ℝ) :
    ‖sectionPoint c h‖ ^ 2 = Complex.normSq c + h ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sectionPoint, Fin.sum_univ_three, Complex.normSq_apply]
  ring

/-- Points with the same complex coordinate and height agree. -/
theorem sectionPoint_inj {c c' : ℂ} {h h' : ℝ} :
    sectionPoint c h = sectionPoint c' h' ↔ c = c' ∧ h = h' := by
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => by rw [e.1, e.2]⟩
  · simpa using congrArg planeCoord e
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e

/-- A multiple of a point given by a complex coordinate and a height. -/
theorem map_smul_sectionPoint (r : ℝ) (c : ℂ) (h : ℝ) :
    r • sectionPoint c h = sectionPoint (r * c) (r * h) := by
  ext i; fin_cases i <;> simp [sectionPoint]

namespace Ruled

/-- The point of the sphere with stereographic coordinate `z`. -/
def zeroChartVec (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Complex.normSq z)⁻¹ • sectionPoint (2 * z) (Complex.normSq z - 1)

/-- The point of the sphere with stereographic coordinate `1 / a`. -/
def inftyChartVec (a : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Complex.normSq a)⁻¹ • sectionPoint (2 * conj a) (1 - Complex.normSq a)

/-- The projection to `ℝ³`. -/
def baseVec : Ruled → EuclideanSpace ℝ (Fin 3) :=
  ruledGluing.desc (fun x => inftyChartVec (Plane.coe x).1)
    (fun x => zeroChartVec (Plane.coe x).2)

/-- The two descriptions of the projection agree. -/
theorem baseVec_compat (x : Plane) (hx : x ∈ ruledGluing.U) :
    inftyChartVec (Plane.coe x).1 = zeroChartVec (Plane.coe (ruledGluing.σ x)).2 := by
  rw [mem_ruledGluing_U] at hx
  simp only [ruledGluing, Plane.coe_mk, blowup, inftyChartVec, zeroChartVec]
  set a := (Plane.coe x).1
  have hn : Complex.normSq a ≠ 0 := Complex.normSq_eq_zero.not.2 hx
  have hp : 0 < 1 + Complex.normSq a := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg a)
  ext i
  fin_cases i <;> simp [sectionPoint, Complex.inv_re, Complex.inv_im, map_inv₀] <;> field_simp <;>
    ring_nf <;> field_simp <;> ring

/-- The projection on the plane at infinity. -/
@[simp]
theorem baseVec_inl (p : ℂ × ℂ) : baseVec (inl p) = inftyChartVec p.1 := rfl

/-- The projection on the plane at zero. -/
@[simp]
theorem baseVec_inr (p : ℂ × ℂ) : baseVec (inr p) = zeroChartVec p.2 :=
  ruledGluing.desc_inr baseVec_compat _

/-- The projection lands in the unit sphere. -/
theorem norm_baseVec (x : Ruled) : ‖baseVec x‖ = 1 := by
  have h : ∀ (c : ℂ) (r s : ℝ), Complex.normSq c + r ^ 2 = s ^ 2 → 0 < s →
      ‖s⁻¹ • sectionPoint c r‖ = 1 := by
    intro c r s hs h0
    have h2 : ‖sectionPoint c r‖ = s := by
      have := norm_sq_sectionPoint c r
      rw [hs] at this
      exact (pow_left_inj₀ (norm_nonneg _) h0.le two_ne_zero).1 this
    rw [norm_smul, h2, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_cancel₀ h0.ne']
  obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · rw [baseVec_inl]
    refine h _ _ _ ?_ (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _))
    rw [map_mul, Complex.normSq_conj, Complex.normSq_ofNat]
    ring
  · rw [baseVec_inr]
    refine h _ _ _ ?_ (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _))
    rw [map_mul, Complex.normSq_ofNat]
    ring

/-- The tangent vector of a point. -/
def tangentVec : Ruled → EuclideanSpace ℝ (Fin 3) :=
  ruledGluing.desc
    (fun x => sectionPoint
      (2 * (conj ((Plane.coe x).2 * (Plane.coe x).1 ^ 2) - (Plane.coe x).2))
      (4 * ((Plane.coe x).1 * (Plane.coe x).2).re))
    (fun x => sectionPoint
      (2 * (conj (Plane.coe x).1 - (Plane.coe x).2 ^ 2 * (Plane.coe x).1))
      (4 * ((Plane.coe x).2 * (Plane.coe x).1).re))

/-- The two descriptions of the tangent vector agree. -/
theorem tangentVec_compat (x : Plane) (hx : x ∈ ruledGluing.U) :
    sectionPoint (2 * (conj ((Plane.coe x).2 * (Plane.coe x).1 ^ 2) - (Plane.coe x).2))
      (4 * ((Plane.coe x).1 * (Plane.coe x).2).re) =
    sectionPoint (2 * (conj (Plane.coe (ruledGluing.σ x)).1 -
        (Plane.coe (ruledGluing.σ x)).2 ^ 2 * (Plane.coe (ruledGluing.σ x)).1))
      (4 * ((Plane.coe (ruledGluing.σ x)).2 * (Plane.coe (ruledGluing.σ x)).1).re) := by
  rw [mem_ruledGluing_U] at hx
  simp only [ruledGluing, Plane.coe_mk, blowup]
  rw [sectionPoint_inj]
  exact ⟨by field_simp, by field_simp⟩

/-- The tangent vector on the plane at infinity. -/
@[simp]
theorem tangentVec_inl (p : ℂ × ℂ) :
    tangentVec (inl p) = sectionPoint (2 * (conj (p.2 * p.1 ^ 2) - p.2)) (4 * (p.1 * p.2).re) :=
  rfl

/-- The tangent vector on the plane at zero. -/
@[simp]
theorem tangentVec_inr (p : ℂ × ℂ) :
    tangentVec (inr p) = sectionPoint (2 * (conj p.1 - p.2 ^ 2 * p.1)) (4 * (p.2 * p.1).re) :=
  ruledGluing.desc_inr tangentVec_compat _

/-- The tangent vector is orthogonal to the base point. -/
theorem inner_baseVec_tangentVec (x : Ruled) : ⟪baseVec x, tangentVec x⟫ = 0 := by
  obtain ⟨⟨a, b⟩, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · simp only [baseVec_inl, tangentVec_inl, inftyChartVec, real_inner_smul_left, inner_sectionPoint]
    refine mul_eq_zero_of_right _ ?_
    simp [Complex.normSq_apply, pow_two]
    ring
  · simp only [baseVec_inr, tangentVec_inr, zeroChartVec, real_inner_smul_left, inner_sectionPoint]
    refine mul_eq_zero_of_right _ ?_
    simp [Complex.normSq_apply, pow_two]
    ring

/-- The tangent vector vanishes exactly on the zero section. -/
theorem tangentVec_eq_zero_iff {x : Ruled} : tangentVec x = 0 ↔ x ∈ zeroSection := by
  have key : ∀ u v : ℂ, conj (u * v) = v → conj (u * v) * conj u = v * conj u := by
    intro u v h; rw [h]
  have hfib : ∀ z w : ℂ, conj w = z ^ 2 * w → (z * w).re = 0 → w = 0 := by
    intro z w h1 h2
    have e : z * w + conj (z * w) = 0 := by rw [Complex.add_conj, h2]; simp
    rw [map_mul, h1] at e
    have e' : (z * w) * (1 + (Complex.normSq z : ℂ)) = 0 := by
      rw [← Complex.mul_conj]
      linear_combination e
    have hp : (1 + (Complex.normSq z : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.2
        (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
    rcases mul_eq_zero.1 ((mul_eq_zero.1 e').resolve_right hp) with h | h
    · rw [h] at h1
      simpa using h1
    · exact h
  have hzero : ∀ (c : ℂ) (h : ℝ), sectionPoint c h = 0 ↔ c = 0 ∧ h = 0 := by
    intro c h
    have : (0 : EuclideanSpace ℝ (Fin 3)) = sectionPoint 0 0 := by
      ext i; fin_cases i <;> simp [sectionPoint]
    rw [this, sectionPoint_inj]
  obtain ⟨⟨a, b⟩, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · rw [tangentVec_inl, inl_mem_zeroSection, hzero]
    refine ⟨fun h => ?_, fun h => by simp [show b = 0 from h]⟩
    obtain ⟨h1, h2⟩ := h
    refine hfib a b ?_ (by linarith)
    have h1' := (mul_eq_zero.1 h1).resolve_left two_ne_zero
    have h3 := congrArg conj (sub_eq_zero.1 h1')
    rw [Complex.conj_conj] at h3
    rw [← h3]
    ring
  · rw [tangentVec_inr, inr_mem_zeroSection, hzero]
    refine ⟨fun h => ?_, fun h => by simp [show a = 0 from h]⟩
    obtain ⟨h1, h2⟩ := h
    exact hfib b a (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left two_ne_zero)) (by linarith)

/-- A map of the total space is continuous if it is on both planes. -/
theorem continuous_of_planes {Z : Type*} [TopologicalSpace Z] {f : Ruled → Z}
    (hl : Continuous fun p => f (inl p)) (hr : Continuous fun p => f (inr p)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · exact isOpenEmbedding_inl.continuousAt_iff.1 hl.continuousAt
  · exact isOpenEmbedding_inr.continuousAt_iff.1 hr.continuousAt

/-- The projection is continuous. -/
theorem continuous_baseVec : Continuous baseVec := by
  have hp : ∀ c : ℂ, 1 + Complex.normSq c ≠ 0 := fun c =>
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg c)).ne'
  refine continuous_of_planes ?_ ?_
  · simp only [baseVec_inl, inftyChartVec, sectionPoint]
    fun_prop (disch := exact fun p => hp _)
  · simp only [baseVec_inr, zeroChartVec, sectionPoint]
    fun_prop (disch := exact fun p => hp _)

/-- The tangent vector is continuous. -/
theorem continuous_tangentVec : Continuous tangentVec := by
  refine continuous_of_planes ?_ ?_
  · simp only [tangentVec_inl, sectionPoint]
    fun_prop
  · simp only [tangentVec_inr, sectionPoint]
    fun_prop

/-- The vector `V - p` is not zero. -/
theorem sub_ne_zero_baseVec (x : Ruled) : tangentVec x - baseVec x ≠ 0 := by
  intro h
  have := inner_baseVec_tangentVec x
  rw [sub_eq_zero.1 h, real_inner_self_eq_norm_sq, norm_baseVec] at this
  norm_num at this

/-- The projection to the sphere. -/
def baseMap : C(Ruled, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun x => ⟨baseVec x, mem_sphere_zero_iff_norm.2 (norm_baseVec x)⟩,
    continuous_baseVec.subtype_mk _⟩

/-- The normalised vector `V - p`. -/
def tiltVec (x : Ruled) : EuclideanSpace ℝ (Fin 3) :=
  ‖tangentVec x - baseVec x‖⁻¹ • (tangentVec x - baseVec x)

/-- It lies in the unit sphere. -/
theorem norm_tiltVec (x : Ruled) : ‖tiltVec x‖ = 1 := by
  rw [tiltVec, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero_baseVec x))]

/-- It depends continuously on the point. -/
theorem continuous_tiltVec : Continuous tiltVec :=
  ((continuous_tangentVec.sub continuous_baseVec).norm.inv₀
    fun x => norm_ne_zero_iff.2 (sub_ne_zero_baseVec x)).smul
    (continuous_tangentVec.sub continuous_baseVec)

/-- The second component of the map to `S² × S²`. -/
def tiltMap : C(Ruled, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun x => ⟨tiltVec x, mem_sphere_zero_iff_norm.2 (norm_tiltVec x)⟩,
    continuous_tiltVec.subtype_mk _⟩

/-- The map to `S² × S²`. -/
def pairMap : C(Ruled, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := baseMap.prodMk tiltMap

/-- The map sends exactly the zero section to the antidiagonal. -/
theorem pairMap_mem_antidiagonalCompl_iff {x : Ruled} :
    pairMap x ∈ Manifold.antidiagonalCompl ↔ x ∉ zeroSection := by
  change ¬ (tiltVec x = -baseVec x) ↔ _
  rw [tiltVec]
  rw [← tangentVec_eq_zero_iff]
  refine not_congr ⟨fun h => ?_, fun h => by simp [h, norm_baseVec]⟩
  have h1 := congrArg (fun v => ⟪baseVec x, v⟫) h
  simp only [real_inner_smul_right, inner_sub_right, inner_neg_right, inner_baseVec_tangentVec,
    real_inner_self_eq_norm_sq, norm_baseVec, one_pow, zero_sub, mul_neg, mul_one, neg_inj] at h1
  rw [h1, one_smul, sub_eq_neg_self] at h
  exact h

/-- Only the origin of the plane at zero is sent to the pair of the south and north pole. -/
theorem eq_inr_zero_of_pairMap {x : Ruled} (h : baseVec x = sectionPoint 0 (-1))
    (hx : x ∈ zeroSection) : x = inr 0 := by
  obtain ⟨⟨a, b⟩, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · exfalso
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [inftyChartVec, sectionPoint] at h2
    have hn := Complex.normSq_nonneg a
    field_simp at h2
    linarith
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [zeroChartVec, sectionPoint] at h2
    have hn := Complex.normSq_nonneg b
    field_simp at h2
    have hb : b = 0 := Complex.normSq_eq_zero.1 (by linarith)
    rw [show a = 0 from inr_mem_zeroSection.1 hx, hb]
    rfl

/-- A point of the zero section is the origin at infinity or lies in the plane at zero. -/
theorem exists_eq_of_mem_zeroSection {x : Ruled} (hx : x ∈ zeroSection) :
    x = inl 0 ∨ ∃ z, x = inr (0, z) := by
  obtain ⟨⟨a, b⟩, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · obtain rfl : b = 0 := inl_mem_zeroSection.1 hx
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr ⟨a⁻¹, inl_eq_inr_iff.2 ⟨ha, by simp [blowup]⟩⟩
  · obtain rfl : a = 0 := inr_mem_zeroSection.1 hx
    exact Or.inr ⟨b, rfl⟩

/-- The stereographic coordinate is the complex coordinate over one minus the height. -/
theorem planeCoord_zeroChartVec (z : ℂ) :
    planeCoord (zeroChartVec z) = ((1 - zeroChartVec z 2 : ℝ) : ℂ) * z := by
  have hp : 1 + Complex.normSq z ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
  have h2 : 1 - zeroChartVec z 2 = (1 + Complex.normSq z)⁻¹ * 2 := by
    simp [zeroChartVec]
    field_simp
    ring
  rw [h2, zeroChartVec, map_smul, planeCoord_sectionPoint, Complex.real_smul]
  push_cast
  ring

/-- The height of a point with stereographic coordinate is not one. -/
theorem zeroChartVec_two_ne_one (z : ℂ) : zeroChartVec z 2 ≠ 1 := by
  have hn := Complex.normSq_nonneg z
  simp [zeroChartVec]
  field_simp
  intro h
  linarith

/-- The projection is injective on the zero section. -/
theorem injOn_baseMap : InjOn baseMap zeroSection := by
  intro x hx y hy h
  have hv : baseVec x = baseVec y := congrArg Subtype.val h
  have htop : baseVec (inl 0) 2 = 1 := by simp [inftyChartVec]
  rcases exists_eq_of_mem_zeroSection hx with rfl | ⟨z, rfl⟩ <;>
    rcases exists_eq_of_mem_zeroSection hy with rfl | ⟨z', rfl⟩
  · rfl
  · rw [hv, baseVec_inr] at htop
    exact absurd htop (zeroChartVec_two_ne_one z')
  · rw [← hv, baseVec_inr] at htop
    exact absurd htop (zeroChartVec_two_ne_one z)
  · rw [baseVec_inr, baseVec_inr] at hv
    have h1 := planeCoord_zeroChartVec z
    rw [hv, planeCoord_zeroChartVec z'] at h1
    have hne : ((1 - zeroChartVec z' 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm (zeroChartVec_two_ne_one z')))
    simp only at h1 ⊢
    rw [mul_left_cancel₀ hne h1]

/-- Every point of the sphere is the base point of a point of the zero section. -/
theorem surjOn_baseMap : SurjOn baseMap zeroSection univ := by
  intro y _
  obtain ⟨c, h, hy⟩ : ∃ c h, (y : EuclideanSpace ℝ (Fin 3)) = sectionPoint c h :=
    ⟨planeCoord y, (y : EuclideanSpace ℝ (Fin 3)) 2, by
      ext i; fin_cases i <;> simp [sectionPoint, planeCoord_apply]⟩
  have hn : Complex.normSq c + h ^ 2 = 1 := by
    rw [← norm_sq_sectionPoint, ← hy, norm_eq_of_mem_sphere, one_pow]
  rcases eq_or_ne h 1 with rfl | hh
  · refine ⟨inl 0, inl_mem_zeroSection.2 rfl, Subtype.ext ?_⟩
    have hc : c = 0 := Complex.normSq_eq_zero.1 (by linarith)
    subst hc
    change baseVec (inl 0) = _
    rw [hy]
    simp [inftyChartVec]
  · refine ⟨inr (0, ((1 - h)⁻¹ : ℝ) * c), inr_mem_zeroSection.2 rfl, Subtype.ext ?_⟩
    change baseVec (inr _) = _
    rw [hy, baseVec_inr, zeroChartVec]
    have h1 : (1 - h) ≠ 0 := sub_ne_zero.2 (Ne.symm hh)
    have hns : Complex.normSq (((1 - h)⁻¹ : ℝ) * c) = (1 + h) / (1 - h) := by
      rw [map_mul, Complex.normSq_ofReal, show Complex.normSq c = (1 - h) * (1 + h) by linarith]
      field_simp
    have e : (1 + (1 + h) / (1 - h))⁻¹ = (1 - h) / 2 := by
      rw [one_add_div h1, inv_div]
      ring
    rw [hns, e, map_smul_sectionPoint]
    refine sectionPoint_inj.2 ⟨?_, ?_⟩
    · have h1' : (1 - h : ℂ) ≠ 0 := by exact_mod_cast h1
      push_cast
      field_simp
    · field_simp
      ring

/-- The zero section is the sphere. -/
def zeroSectionHomeomorph : zeroSection ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  haveI : CompactSpace zeroSection := isCompact_iff_compactSpace.1 isCompact_zeroSection
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : zeroSection => baseMap x)
      ⟨fun x y h => Subtype.ext (injOn_baseMap x.2 y.2 h), fun y => by
        obtain ⟨x, hx, h⟩ := surjOn_baseMap (mem_univ y)
        exact ⟨⟨x, hx⟩, h⟩⟩)
    (baseMap.continuous.comp continuous_subtype_val)

/-- The section of the projection with values in the zero section. -/
def sectionMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Ruled) :=
  ⟨fun y => (zeroSectionHomeomorph.symm y).1,
    continuous_subtype_val.comp zeroSectionHomeomorph.symm.continuous⟩

/-- The section lands in the zero section. -/
theorem sectionMap_mem (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sectionMap y ∈ zeroSection := (zeroSectionHomeomorph.symm y).2

/-- The section is a section. -/
theorem baseMap_sectionMap (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    baseMap (sectionMap y) = y := zeroSectionHomeomorph.apply_symm_apply y

/-- On the zero section the section inverts the projection. -/
theorem sectionMap_baseMap {x : Ruled} (hx : x ∈ zeroSection) : sectionMap (baseMap x) = x :=
  injOn_baseMap (sectionMap_mem _) hx (baseMap_sectionMap _)

/-- Multiplication of the fibre coordinate by a real number. -/
def fibreScale (t : ℝ) : Ruled → Ruled :=
  ruledGluing.desc (fun x => inl ((Plane.coe x).1, t * (Plane.coe x).2))
    (fun x => inr (t * (Plane.coe x).1, (Plane.coe x).2))

/-- The two descriptions of the multiplication agree. -/
theorem fibreScale_compat (t : ℝ) (x : Plane) (hx : x ∈ ruledGluing.U) :
    inl ((Plane.coe x).1, t * (Plane.coe x).2) =
      inr (t * (Plane.coe (ruledGluing.σ x)).1, (Plane.coe (ruledGluing.σ x)).2) := by
  rw [mem_ruledGluing_U] at hx
  refine inl_eq_inr_iff.2 ⟨hx, ?_⟩
  simp [blowup, ruledGluing]
  ring

/-- The multiplication on the plane at infinity. -/
theorem fibreScale_inl (t : ℝ) (p : ℂ × ℂ) : fibreScale t (inl p) = inl (p.1, t * p.2) := rfl

/-- The multiplication on the plane at zero. -/
theorem fibreScale_inr (t : ℝ) (p : ℂ × ℂ) : fibreScale t (inr p) = inr (t * p.1, p.2) :=
  ruledGluing.desc_inr (fibreScale_compat t) _

/-- The multiplication is continuous in both variables. -/
theorem continuous_fibreScale : Continuous fun q : ℝ × Ruled => fibreScale q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
  · refine (IsOpenEmbedding.id.prodMap isOpenEmbedding_inl).continuousAt_iff
      (x := (t, p)).1 ?_
    exact (isOpenEmbedding_inl.continuous.comp (by fun_prop :
      Continuous fun q : ℝ × ℂ × ℂ => (q.2.1, (q.1 : ℂ) * q.2.2))).continuousAt
  · refine (IsOpenEmbedding.id.prodMap isOpenEmbedding_inr).continuousAt_iff
      (x := (t, p)).1 ?_
    refine ((isOpenEmbedding_inr.continuous.comp (by fun_prop :
      Continuous fun q : ℝ × ℂ × ℂ => ((q.1 : ℂ) * q.2.1, q.2.2))).congr fun q => ?_).continuousAt
    exact (fibreScale_inr q.1 q.2).symm

/-- Multiplication by zero is the projection to the zero section. -/
theorem fibreScale_zero (x : Ruled) : fibreScale 0 x = sectionMap (baseMap x) := by
  have hmem : fibreScale 0 x ∈ zeroSection := by
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · rw [fibreScale_inl, inl_mem_zeroSection]
      simp
    · rw [fibreScale_inr, inr_mem_zeroSection]
      simp
  have hbase : baseMap (fibreScale 0 x) = baseMap x := by
    refine Subtype.ext ?_
    change baseVec _ = baseVec _
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · rw [fibreScale_inl, baseVec_inl, baseVec_inl]
    · rw [fibreScale_inr, baseVec_inr, baseVec_inr]
  rw [← hbase, sectionMap_baseMap hmem]

/-- The deformation of the total space onto the zero section. -/
def sectionHomotopy : (sectionMap.comp baseMap).Homotopy (ContinuousMap.id Ruled) where
  toFun q := fibreScale q.1 q.2
  continuous_toFun := continuous_fibreScale.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := fibreScale_zero x
  map_one_left x := by
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · simp [fibreScale_inl]
    · simp [fibreScale_inr]

end Ruled

end EightResolution

end Manifold3
