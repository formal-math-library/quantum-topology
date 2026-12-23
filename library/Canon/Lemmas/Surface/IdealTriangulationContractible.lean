/-
Ideal triangulations of contractible surfaces: the numbers of faces and edges; the circle without
two of its arcs.
-/
import Canon.Lemmas.Diagram.PlaneCurves
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Ideal triangulations of contractible surfaces

A contractible surface, such as a disc with some points of its boundary removed, has Euler
characteristic `1`, so an ideal triangulation of it with `d` boundary edges has `d - 2` faces and
`2 d - 3` edges; in particular it has at least three boundary edges.  The boundary edges of an
ideal triangulation are the connected components of the boundary, so a surface whose boundary is
the union of two preconnected sets has at most two of them.  The unit circle without two of its
arcs is such a union.

* `Surface.IdealTriangulation.card_faces_add_two_of_contractibleSpace`,
  `Surface.IdealTriangulation.three_le_card_isBoundaryEdge_of_contractibleSpace`: the counts for
  an ideal triangulation of a contractible surface.
* `Surface.IdealTriangulation.card_isBoundaryEdge_le_two`: at most two boundary edges when the
  boundary is the union of two preconnected sets.
* `Surface.exists_isPreconnected_circle_diff_arcs`: the circle without two of its arcs, given by
  intervals of angles of the round curve `Diagram.roundCurve`, is the union of two preconnected
  sets.
-/

open scoped Manifold
open AlgebraicTopology

universe u

namespace Surface.IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F E : Type*}

/-- The Euler characteristic of a contractible space is `1`. -/
theorem eulerCharacteristic_of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : eulerCharacteristic X = 1 := by
  unfold eulerCharacteristic
  rw [finsum_eq_single _ 0 fun n hn => by rw [bettiNumber_of_contractibleSpace hn X]; simp,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

/-- An ideal triangulation of a contractible surface, a disc, with `d` boundary edges has `d - 2`
faces. -/
theorem card_faces_add_two_of_contractibleSpace [ContractibleSpace S]
    (T : IdealTriangulation S F E) :
    Nat.card F + 2 = Nat.card {e : E // T.IsBoundaryEdge e} := by
  have h := T.card_faces_eq
  rw [eulerCharacteristic_of_contractibleSpace] at h
  omega

/-- An ideal triangulation of a contractible surface has at least three boundary edges. -/
theorem three_le_card_isBoundaryEdge_of_contractibleSpace [ContractibleSpace S]
    (T : IdealTriangulation S F E) : 3 ≤ Nat.card {e : E // T.IsBoundaryEdge e} := by
  have := T.finite_faces
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq s
  have : Nonempty F := ⟨f⟩
  have h : 0 < Nat.card F := Nat.card_pos
  have := T.card_faces_add_two_of_contractibleSpace
  omega

/-- When the boundary of a triangulated surface is the union of two preconnected sets, the
triangulation has at most two boundary edges: each boundary edge is a connected component of the
boundary. -/
theorem card_isBoundaryEdge_le_two [ChartedSpace (EuclideanHalfSpace 2) S]
    (T : IdealTriangulation S F E) {A₁ A₂ : Set S} (h₁ : IsPreconnected A₁)
    (h₂ : IsPreconnected A₂) (hA : A₁ ∪ A₂ = (𝓡∂ 2).boundary S) :
    Nat.card {e : E // T.IsBoundaryEdge e} ≤ 2 := by
  classical
  have := T.finite_edges
  have hpt : ∀ e : {e : E // T.IsBoundaryEdge e}, ∃ s, s ∈ T.edgeSet e.1 :=
    fun e => T.edgeSet_nonempty e.1
  choose s hs using hpt
  have hsb : ∀ e, s e ∈ A₁ ∪ A₂ := fun e => hA ▸ edgeSet_subset_boundary e.2 (hs e)
  have key : ∀ A : Set S, IsPreconnected A → A ⊆ (𝓡∂ 2).boundary S →
      ∀ e e', s e ∈ A → s e' ∈ A → e = e' := by
    intro A hA' hsub e e' he he'
    have h1 : A ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) (s e) :=
      hA'.subset_connectedComponentIn he hsub
    rw [connectedComponentIn_boundary_eq e.2 (hs e)] at h1
    by_contra hne
    exact Set.disjoint_left.1 (T.edgeSet_disjoint fun h => hne (Subtype.ext h)) (h1 he') (hs e')
  have hinj : Function.Injective fun e : {e : E // T.IsBoundaryEdge e} => decide (s e ∈ A₁) := by
    intro e e' h
    by_cases h1 : s e ∈ A₁
    · have h1' : s e' ∈ A₁ := by simpa [h1] using h.symm
      exact key A₁ h₁ (hA ▸ Set.subset_union_left) e e' h1 h1'
    · have h1' : s e' ∉ A₁ := by simpa [h1] using h.symm
      exact key A₂ h₂ (hA ▸ Set.subset_union_right) e e' ((hsb e).resolve_left h1)
        ((hsb e').resolve_left h1')
  calc Nat.card {e : E // T.IsBoundaryEdge e} ≤ Nat.card Bool :=
        Nat.card_le_card_of_injective _ hinj
    _ = 2 := by simp

end Surface.IdealTriangulation

namespace Surface

open Real Set Diagram

/-- The round curve `θ ↦ (cos θ, sin θ)` runs on the unit circle. -/
theorem roundCurve_norm (θ : ℝ) : ‖roundCurve θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [roundCurve]

/-- Every point of the unit circle is the point at some angle. -/
theorem exists_roundCurve_eq_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ θ, roundCurve θ = x := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h := hx
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
    simpa using h
  have hz : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    nlinarith
  have hz0 : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
  ext i
  fin_cases i
  · simp [roundCurve, Complex.cos_arg hz0, hz]
  · simp [roundCurve, Complex.sin_arg, hz]

/-- Two angles give the same point of the circle exactly when they differ by a multiple of
`2 π`. -/
theorem roundCurve_eq_iff {θ ψ : ℝ} :
    roundCurve θ = roundCurve ψ ↔ ∃ k : ℤ, θ - ψ = 2 * π * k := by
  rw [← Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · intro h
    have h0 : cos θ = cos ψ := by simpa [roundCurve] using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : sin θ = sin ψ := by simpa [roundCurve] using congrFun (congrArg WithLp.ofLp h) 1
    exact Real.Angle.cos_sin_inj (by simpa using h0) (by simpa using h1)
  · intro h
    have h0 : cos θ = cos ψ := by
      rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
    have h1 : sin θ = sin ψ := by
      rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
    simp [roundCurve, h0, h1]

/-- Every point of the unit circle has an angle in a given window of length `2 π`. -/
theorem exists_mem_Ico_roundCurve_eq (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ θ ∈ Ico a (a + 2 * π), roundCurve θ = x := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨θ₀, rfl⟩ := exists_roundCurve_eq_of_norm_eq_one hx
  refine ⟨toIcoMod h2π a θ₀, toIcoMod_mem_Ico h2π a θ₀,
    roundCurve_eq_iff.2 ⟨-toIcoDiv h2π a θ₀, ?_⟩⟩
  rw [toIcoMod]
  push_cast
  simp only [zsmul_eq_mul]
  ring

/-- Two angles at a distance less than `2 π` that give the same point of the circle are
equal. -/
theorem eq_of_roundCurve_eq {θ ψ : ℝ} (hlt : |θ - ψ| < 2 * π)
    (h : roundCurve θ = roundCurve ψ) : θ = ψ := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨k, hk⟩ := roundCurve_eq_iff.1 h
  rw [hk, abs_mul, abs_of_pos h2π] at hlt
  have hk1 : |(k : ℝ)| < 1 := by
    by_contra hge
    rw [not_lt] at hge
    nlinarith
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  rw [hk0] at hk
  simp at hk
  linarith

/-- The unit circle of the plane without two of its arcs, which may be reduced to points, may
touch and may coincide, is the union of two preconnected sets: the two open arcs between
them. -/
theorem exists_isPreconnected_circle_diff_arcs {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₁₂ : b₁ ≤ a₂)
    (h₂ : a₂ ≤ b₂) (h₂₁ : b₂ ≤ a₁ + 2 * π) :
    ∃ A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected A₁ ∧ IsPreconnected A₂ ∧
      A₁ ∪ A₂ = {x | ‖x‖ = 1 ∧ x ∉ roundCurve '' (Icc a₁ b₁ ∪ Icc a₂ b₂)} := by
  refine ⟨roundCurve '' Ioo b₁ a₂, roundCurve '' Ioo b₂ (a₁ + 2 * π),
    isPreconnected_Ioo.image _ contDiff_roundCurve.continuous.continuousOn,
    isPreconnected_Ioo.image _ contDiff_roundCurve.continuous.continuousOn, ?_⟩
  ext x
  constructor
  · rintro (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · refine ⟨roundCurve_norm θ, ?_⟩
      rintro ⟨ψ, hψ, h⟩
      have hψ' : a₁ ≤ ψ ∧ ψ ≤ b₂ := by
        rcases hψ with hψ | hψ
        · exact ⟨hψ.1, by linarith [hψ.2]⟩
        · exact ⟨by linarith [hψ.1], hψ.2⟩
      have heq : ψ = θ :=
        eq_of_roundCurve_eq (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]) h
      subst heq
      rcases hψ with hψ | hψ
      · linarith [hψ.2, hθ.1]
      · linarith [hψ.1, hθ.2]
    · refine ⟨roundCurve_norm θ, ?_⟩
      rintro ⟨ψ, hψ, h⟩
      have hψ' : a₁ ≤ ψ ∧ ψ ≤ b₂ := by
        rcases hψ with hψ | hψ
        · exact ⟨hψ.1, by linarith [hψ.2]⟩
        · exact ⟨by linarith [hψ.1], hψ.2⟩
      have heq : ψ = θ :=
        eq_of_roundCurve_eq (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]) h
      subst heq
      linarith [hψ'.2, hθ.1]
  · rintro ⟨hx, hxP⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ico_roundCurve_eq a₁ hx
    have hn1 : θ ∉ Icc a₁ b₁ := fun h => hxP ⟨θ, Or.inl h, rfl⟩
    have hn2 : θ ∉ Icc a₂ b₂ := fun h => hxP ⟨θ, Or.inr h, rfl⟩
    have hb1 : b₁ < θ := by
      by_contra hle
      exact hn1 ⟨hθ.1, not_lt.1 hle⟩
    by_cases h : θ < a₂
    · exact Or.inl ⟨θ, ⟨hb1, h⟩, rfl⟩
    · have hb2 : b₂ < θ := by
        by_contra hle
        exact hn2 ⟨not_lt.1 h, not_lt.1 hle⟩
      exact Or.inr ⟨θ, ⟨hb2, hθ.2⟩, rfl⟩

end Surface
