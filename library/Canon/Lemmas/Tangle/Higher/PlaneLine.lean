import Canon.Tangle.Higher.Framing
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Lines of the plane as points of the Grassmannian

The lines of the plane `ℝ^1 × ℝ^1` spanned by the vectors `(1, -c)` are the normal lines of the
tilted lines `x = c y`.  They form a continuous family of points of the Grassmannian of lines of
the plane, which passes through the base line, spanned by `(1, 0)`, exactly at `c = 0`.

## Main definitions

* `HigherTangle.tiltNormal c`: the vector `(1, -c)`.
* `HigherTangle.tiltLine c`: the line spanned by `(1, -c)` as a point of the Grassmannian of lines
  of the plane; it depends continuously on `c`.
-/

namespace HigherTangle

open Module InnerProductSpace

/-! ### The base line of the plane -/

/-- The base line of the plane `ℝ^1 × ℝ^1` is spanned by the first coordinate vector. -/
theorem span_single_eq_basePlane :
    (ℝ ∙ (EuclideanSpace.single (Sum.inl 0) 1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)))) =
      basePlane 1 0 1 := by
  ext v
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ j
    simp
  · intro hv
    refine ⟨v (Sum.inl 0), ?_⟩
    ext i
    rcases i with a | b
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      simp
    · obtain rfl : b = Fin.natAdd 0 (0 : Fin 1) := Fin.ext (by simp)
      rw [hv 0]
      simp

/-! ### The lines spanned by the vectors `(1, -c)` -/

/-- The vector `(1, -c)` of the plane, normal to the line `x = c y`. -/
noncomputable def tiltNormal (c : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) :=
  EuclideanSpace.single (Sum.inl 0) 1 - c • EuclideanSpace.single (Sum.inr 0) 1

/-- The inner product with `(1, -c)` is the functional `(x, y) ↦ x - c y`. -/
theorem inner_tiltNormal (c : ℝ) (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    inner ℝ (tiltNormal c) v = v (Sum.inl 0) - c * v (Sum.inr 0) := by
  simp [tiltNormal, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- The vector `(1, -c)` is not zero. -/
theorem tiltNormal_ne_zero (c : ℝ) : tiltNormal c ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => v (Sum.inl 0)) h
  simp [tiltNormal] at this

/-- The vector `(1, -c)` depends continuously on `c`. -/
theorem continuous_tiltNormal : Continuous tiltNormal :=
  continuous_const.sub (continuous_id.smul continuous_const)

/-- The line spanned by `(1, -c)` as a point of the Grassmannian of lines of the plane. -/
noncomputable def tiltLine (c : ℝ) :
    RealGrassmannian (1 + 0) (EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  ⟨(ℝ ∙ tiltNormal c).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact finrank_span_singleton (tiltNormal_ne_zero c)⟩

/-- The plane of the point `tiltLine c` is the line spanned by `(1, -c)`. -/
theorem toSubmodule_tiltLine (c : ℝ) : (tiltLine c).toSubmodule = ℝ ∙ tiltNormal c :=
  Submodule.range_starProjection _

/-- The line spanned by `(1, -c)` depends continuously on `c`. -/
theorem continuous_tiltLine : Continuous tiltLine := by
  refine Continuous.subtype_mk ?_ _
  have h : (fun c : ℝ => (ℝ ∙ tiltNormal c).starProjection) = fun c =>
      (‖tiltNormal c‖ ^ 2)⁻¹ • rankOne ℝ (tiltNormal c) (tiltNormal c) := by
    funext c
    ext v
    rw [Submodule.starProjection_singleton]
    simp [rankOne_apply, div_eq_inv_mul, smul_smul]
  rw [h]
  have hn : Continuous fun c : ℝ => (‖tiltNormal c‖ ^ 2)⁻¹ :=
    ((continuous_norm.comp continuous_tiltNormal).pow 2).inv₀ fun c =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (tiltNormal_ne_zero c))
  have hr := (rankOne ℝ (E := EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)))
    (F := EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)))).continuous₂.comp
      (continuous_tiltNormal.prodMk continuous_tiltNormal)
  exact hn.smul hr

/-- The line spanned by `(1, -c)` is the base line only for `c = 0`. -/
theorem span_tiltNormal_eq_basePlane_iff (c : ℝ) :
    (ℝ ∙ tiltNormal c) = basePlane 1 0 1 ↔ c = 0 := by
  constructor
  · intro h
    have hm : tiltNormal c ∈ basePlane 1 0 1 := h ▸ Submodule.mem_span_singleton_self _
    have h0 := hm 0
    have h1 : (Sum.inr (Fin.natAdd 0 (0 : Fin 1)) : Fin 1 ⊕ Fin (0 + 1)) = Sum.inr 0 :=
      congrArg Sum.inr (Fin.ext (by simp))
    rw [h1] at h0
    simpa [tiltNormal] using h0
  · rintro rfl
    rw [← span_single_eq_basePlane]
    simp [tiltNormal]

end HigherTangle
