/-
Charts of a 4-manifold in complex coordinates.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Charts of a 4-manifold in complex coordinates

A chart with values in `ℝ⁴` can be cut down to one that is onto the whole model, and then written
as an open embedding of `ℂ × ℂ`.  Cutting down keeps the planes through the image of the centre.

## Main results

* `Published3.planeCoordinates`: the homeomorphism of `ℂ × ℂ` with `ℝ⁴`.
* `Published3.exists_isOpenEmbedding_of_chart`: from a chart at `x` to an open embedding of
  `ℂ × ℂ` with centre `x`.
* `Published3.exists_chart_of_isOpenEmbedding`: the way back.
* `Published3.planeArgument`: the argument of the first coordinate, off the plane `z = 0`.
-/

open Topology

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- The coordinates `(z, w)` of `ℂ × ℂ` as real coordinates of `ℝ⁴`, those of `w` first. -/
noncomputable def planeCoordinates : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun p := !₂[p.2.re, p.2.im, p.1.re, p.1.im]
  invFun y := (y 2 + y 3 * Complex.I, y 0 + y 1 * Complex.I)
  left_inv p := by simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A chart at `x` with values in `ℝ⁴` gives an open embedding of `ℂ × ℂ` with centre `x`, which
differs from it by a translation and a positive factor at each point. -/
theorem exists_isOpenEmbedding_of_chart {x : X}
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ Φ.source) :
    ∃ e : ℂ × ℂ → X, IsOpenEmbedding e ∧ e (0, 0) = x ∧
      ∀ p, e p ∈ Φ.source ∧ ∃ c : ℝ, c ≠ 0 ∧ Φ (e p) = c • planeCoordinates p + Φ x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hx)
  let Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
    OpenPartialHomeomorph.univBall (Φ x) r
  have hΨ : ∀ y, Ψ y ∈ Φ.target := fun y => hball <| by
    rw [← OpenPartialHomeomorph.univBall_target (Φ x) hr]
    exact Ψ.map_source (by simp [Ψ])
  have he : IsOpenEmbedding (Φ.symm ∘ Ψ) := by
    refine (Ψ.trans Φ.symm).isOpenEmbedding (Set.eq_univ_of_forall fun y => ?_)
    simp [Ψ, hΨ y]
  refine ⟨Φ.symm ∘ Ψ ∘ planeCoordinates, he.comp planeCoordinates.isOpenEmbedding, ?_, fun p =>
    ⟨Φ.map_target (hΨ _), r * (√(1 + ‖planeCoordinates p‖ ^ 2))⁻¹, ?_, ?_⟩⟩
  · have : planeCoordinates (0, 0) = 0 := by
      ext i
      fin_cases i <;> simp [planeCoordinates]
    simp [this, Ψ, OpenPartialHomeomorph.univBall_apply_zero, Φ.left_inv hx]
  · positivity
  · simp only [Function.comp_apply]
    rw [Φ.right_inv (hΨ _)]
    simp only [Ψ, OpenPartialHomeomorph.univBall, dif_pos hr]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall, smul_smul]

/-- An open embedding of `ℂ × ℂ` is the inverse of a chart onto `ℝ⁴`. -/
theorem exists_chart_of_isOpenEmbedding {e : ℂ × ℂ → X} (he : IsOpenEmbedding e) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), Φ.source = Set.range e ∧
      Φ.target = Set.univ ∧ ∀ p, Φ (e p) = planeCoordinates p := by
  refine ⟨(he.toOpenPartialHomeomorph e).symm.trans planeCoordinates.toOpenPartialHomeomorph,
    by simp, by simp, fun p => ?_⟩
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, he.toOpenPartialHomeomorph_left_inv]
  rfl

/-- If a chart carries `K` onto the part of `P` in its image, a point of the chart lies in `K`
exactly when its image lies in `P`. -/
theorem mem_iff_of_chart_image_eq {K : Set X} {P : Set (EuclideanSpace ℝ (Fin 4))}
    {Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))}
    (h : Φ '' (Φ.source ∩ K) = Φ.target ∩ P) {y : X} (hy : y ∈ Φ.source) : y ∈ K ↔ Φ y ∈ P :=
  ⟨fun hyK => (h.subset ⟨y, ⟨hy, hyK⟩, rfl⟩).2, fun hyP => by
    obtain ⟨y', ⟨hy', hy'K⟩, hyy'⟩ := h.superset ⟨Φ.map_source hy, hyP⟩
    rwa [← Φ.injOn hy' hy hyy']⟩

/-- If the points of `K` in a chart are those with image in `P`, the chart carries `K` onto the part
of `P` in its image. -/
theorem chart_image_eq_of_mem_iff {K : Set X} {P : Set (EuclideanSpace ℝ (Fin 4))}
    {Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))}
    (h : ∀ y ∈ Φ.source, y ∈ K ↔ Φ y ∈ P) : Φ '' (Φ.source ∩ K) = Φ.target ∩ P := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩
    exact ⟨Φ.map_source hx, (h x hx).1 hxK⟩
  · rintro ⟨hy, hyP⟩
    refine ⟨Φ.symm y, ⟨Φ.map_target hy, (h _ (Φ.map_target hy)).2 ?_⟩, Φ.right_inv hy⟩
    rwa [Φ.right_inv hy]

/-- The argument of the first coordinate, away from the plane `z = 0`. -/
noncomputable def planeArgument (E : Type*) [TopologicalSpace E] :
    C(↥{p : ℂ × E | p.1 = 0}ᶜ, Circle) where
  toFun p := ⟨p.1.1 / ‖p.1.1‖, by
    have : (p.1.1 : ℂ) ≠ 0 := p.2
    simp [Submonoid.unitSphere, this]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) _
    have : (p.1.1 : ℂ) ≠ 0 := p.2
    simpa using this

/-- At a point whose first coordinate has length one, the argument is this coordinate. -/
theorem planeArgument_eq {E : Type*} [TopologicalSpace E]
    {p : ↥{p : ℂ × E | p.1 = 0}ᶜ} {u : Circle} (h : (p : ℂ × E).1 = u) :
    planeArgument E p = u := by
  ext
  change (p.1.1 : ℂ) / ((‖p.1.1‖ : ℝ) : ℂ) = u
  rw [h, Circle.norm_coe, Complex.ofReal_one, div_one]

end Published3
