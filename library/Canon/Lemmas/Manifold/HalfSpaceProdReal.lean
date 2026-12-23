/-
A half-space times the line, as a half-space of the next dimension.
-/
import Canon.Manifold.ModelChange
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# From a half-space times the line to a half-space

* `Manifold.HalfSpaceProdRealOverHalfSpace`: a space charted over `[0, ∞) × ℝ^(k-1) × ℝ`,
  charted instead over the half-space of dimension `k + 1`.  It is a manifold of the same
  smoothness with the same boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

/-- The homeomorphism `{y ∈ ℝ^k | 0 ≤ y 0} × ℝ ≃ₜ {z ∈ ℝ^n | 0 ≤ z 0}` which distributes the
coordinates of the half-space and the real coordinate according to a bijection
`e : Fin k ⊕ Fin 1 ≃ Fin n` sending the coordinate `0` of the half-space to the coordinate `0`. -/
def halfSpaceProdReal {k n : ℕ} [NeZero k] [NeZero n]
    (e : Fin k ⊕ Fin 1 ≃ Fin n) (he : e (Sum.inl 0) = 0) :
    ModelProd (EuclideanHalfSpace k) ℝ ≃ₜ EuclideanHalfSpace n where
  toFun p := ⟨WithLp.toLp 2 fun i => Sum.elim p.1.val.ofLp (fun _ => p.2) (e.symm i), by
    have h0 : e.symm 0 = Sum.inl 0 := by rw [← he, Equiv.symm_apply_apply]
    simpa [h0] using p.1.property⟩
  invFun z := (⟨WithLp.toLp 2 fun j => z.val (e (Sum.inl j)), by simpa [he] using z.property⟩,
    z.val (e (Sum.inr 0)))
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext j; simp
    · simp
  right_inv z := by
    refine Subtype.ext ?_
    ext i
    obtain ⟨s, rfl⟩ := e.surjective i
    cases s with
    | inl j => simp
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      simp [hj]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    obtain ⟨s, rfl⟩ := e.surjective i
    cases s with
    | inl j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_fst)
    | inr j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

section HalfSpaceProdReal

variable {k n : ℕ} [NeZero k] [NeZero n] (e : Fin k ⊕ Fin 1 ≃ Fin n) (he : e (Sum.inl 0) = 0)

/-- `halfSpaceProdReal e he` is smooth from the product model to the half-space model. -/
theorem contMDiffOn_halfSpaceProdReal (K : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanHalfSpace k) ℝ)) :
    ContMDiffOn ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ n) K (halfSpaceProdReal e he) s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin k) × ℝ =>
      (WithLp.toLp 2 fun i => Sum.elim p.1.ofLp (fun _ => p.2) (e.symm i) :
        EuclideanSpace ℝ (Fin n)))
    (halfSpaceProdReal e he).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp contDiff_fst
  | inr j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    exact contDiff_snd

/-- The inverse of `halfSpaceProdReal e he` is smooth from the half-space model to the product
model. -/
theorem contMDiffOn_halfSpaceProdReal_symm (K : WithTop ℕ∞) (s : Set (EuclideanHalfSpace n)) :
    ContMDiffOn (𝓡∂ n) ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) K (halfSpaceProdReal e he).symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun z : EuclideanSpace ℝ (Fin n) =>
      ((WithLp.toLp 2 fun j => z.ofLp (e (Sum.inl j)) : EuclideanSpace ℝ (Fin k)),
        z.ofLp (e (Sum.inr 0))))
    (halfSpaceProdReal e he).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp_apply 2

/-- The hypothesis of `ModelChange` for `halfSpaceProdReal e he`, which is defined everywhere. -/
theorem chartAt_mem_source_halfSpaceProdReal (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace k) ℝ) P] (x : P) :
    chartAt (ModelProd (EuclideanHalfSpace k) ℝ) x x ∈
      (halfSpaceProdReal e he).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over `[0, ∞) × ℝ^(k-1) × ℝ` (such as `N × ℝ`, or the mapping torus of a
diffeomorphism of `N`, for a `k`-manifold `N` with boundary), charted instead over the half-space
of dimension `n` through `halfSpaceProdReal e he`. -/
abbrev HalfSpaceProdRealOverHalfSpace (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace k) ℝ) P] : Type _ :=
  ModelChange (halfSpaceProdReal e he).toOpenPartialHomeomorph P
    (chartAt_mem_source_halfSpaceProdReal e he P)

namespace HalfSpaceProdRealOverHalfSpace

variable (P : Type*) [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanHalfSpace k) ℝ) P]

/-- Over the half-space, the space is a manifold of the same smoothness. -/
instance instIsManifold {K : WithTop ℕ∞} [IsManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) K P] :
    IsManifold (𝓡∂ n) K (HalfSpaceProdRealOverHalfSpace e he P) :=
  ModelChange.isManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ n)
    (ψ := (halfSpaceProdReal e he).toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdReal e he K _) (contMDiffOn_halfSpaceProdReal_symm e he K _) P _

/-- The identity of `P`, as a diffeomorphism onto `HalfSpaceProdRealOverHalfSpace e he P`. -/
def diffeomorph (K : WithTop ℕ∞) [IsManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) K P] :
    P ≃ₘ^K⟮(𝓡∂ k).prod 𝓘(ℝ, ℝ), 𝓡∂ n⟯ HalfSpaceProdRealOverHalfSpace e he P :=
  ModelChange.diffeomorph ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ n)
    (ψ := (halfSpaceProdReal e he).toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdReal e he K _) (contMDiffOn_halfSpaceProdReal_symm e he K _) P _

/-- The boundary of `HalfSpaceProdRealOverHalfSpace e he P` is the boundary of `P`. -/
theorem boundary_eq [IsManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) 1 P] :
    (𝓡∂ n).boundary (HalfSpaceProdRealOverHalfSpace e he P) =
      ModelChange.equiv _ P _ '' ((𝓡∂ k).prod 𝓘(ℝ, ℝ)).boundary P :=
  ModelChange.boundary_eq (ψ := (halfSpaceProdReal e he).toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdReal e he 1 _)
    (contMDiffOn_halfSpaceProdReal_symm e he 1 _) one_ne_zero P _

/-- If `P` has no boundary, neither has `HalfSpaceProdRealOverHalfSpace e he P`. -/
instance instBoundarylessManifold [IsManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) 1 P]
    [BoundarylessManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) P] :
    BoundarylessManifold (𝓡∂ n) (HalfSpaceProdRealOverHalfSpace e he P) := by
  apply ModelWithCorners.Boundaryless.of_boundary_eq_empty
  rw [boundary_eq, ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

end HalfSpaceProdRealOverHalfSpace

end HalfSpaceProdReal

end Manifold
