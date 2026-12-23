/-
The covariantly constant sections of an empty marked surface.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# The empty surface as a pointed curve

An empty marked surface has one pointed curve up to the choice of an empty atlas, without further
points, and its covariantly constant sections are the multiples of the section of value `1`.

## Main definitions and results

* `FarTopology.ConformalBlocks.EmptySurface.curve`: the pointed curve.
* `FarTopology.ConformalBlocks.EmptySurface.constantSection`: the section of a given value.
* `FarTopology.ConformalBlocks.EmptySurface.eq_constantSection`: every section is one of these.
* `FarTopology.ConformalBlocks.EmptySurface.isFrameExponent_iff`: the exponent of subgroups is `0`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT

namespace FarTopology.ConformalBlocks.EmptySurface

variable (S : MarkedSurface) [IsEmpty S.surface.carrier]

/-- An empty marked surface has no point of a pointed curve without further points. -/
theorem isEmpty_pointIndex : IsEmpty (PointIndex S 0) :=
  ⟨fun i => match i with
    | Sum.inl p => isEmptyElim (α := S.surface.carrier) p.1
    | Sum.inr k => Fin.elim0 k⟩

/-- A complex atlas with no chart on an empty space. -/
abbrev atlas : ChartedSpace ℂ S.surface.carrier where
  atlas := ∅
  chartAt := isEmptyElim
  mem_chart_source := isEmptyElim
  chart_mem_atlas := isEmptyElim

/-- The pointed curve on an empty marked surface. -/
def curve : PointedCurve S 0 :=
  have := isEmpty_pointIndex S
  { complexStructure :=
      { chartedSpace := atlas S
        isRiemannSurface :=
          letI := atlas S
          { toIsManifold := { compatible := fun {e} {_} he _ => absurd he (Set.notMem_empty e) }
            toT2Space := inferInstance }
        contMDiffOn_chart := fun _ he => absurd he (Set.notMem_empty _)
        preservesAt_chart := fun _ he => absurd he (Set.notMem_empty _) }
    insertion := ⟨(⟨isEmptyElim, fun i => isEmptyElim i⟩, isEmptyElim), isEmptyElim⟩
    point_inl := fun p => isEmptyElim (α := S.surface.carrier) p.1
    exists_point_mem := fun x => isEmptyElim (α := S.surface.carrier) x
    coord_ray := fun p => isEmptyElim (α := S.surface.carrier) p.1 }

variable {S}

/-- An empty marked surface has no marked point. -/
theorem isEmpty_points : IsEmpty S.points :=
  ⟨fun p => isEmptyElim (α := S.surface.carrier) p.1⟩

/-- A pointed curve on an empty surface has no further point. -/
theorem eq_zero {m : ℕ} (c : PointedCurve S m) : m = 0 := by
  by_contra h
  exact IsEmpty.false (α := S.surface.carrier) (c.point (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩))

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (l : S.points → Weight N K)

/-- The constant form without arguments, and zero with arguments. -/
def constantForm (m : ℕ) (a : ℂ) :
    MultilinearMap ℂ (fun i : PointIndex S m => slModule hN (pointWeight hN l i)) ℂ :=
  if h : m = 0 then
    have : IsEmpty (PointIndex S m) := by
      subst h
      exact isEmpty_pointIndex S
    MultilinearMap.constOfIsEmpty ℂ _ a
  else 0

/-- The section of value `a` on an empty surface, covariantly constant. -/
def constantSection (a : ℂ) : flatSections hN l :=
  ⟨fun m _ => PiTensorProduct.lift (constantForm hN l m a), by
    have := isEmpty_points (S := S)
    refine ⟨fun m c => ?_, fun m m' j c c' _ u u' _ _ _ => ?_, fun m c hc =>
      (isHorizontal_iff hc S.isIntegralLagrangian).2 fun t V ℓ σ _ _ u => ?_⟩
    · obtain rfl := eq_zero c
      refine (Submodule.mem_dualAnnihilator _).2 fun w hw => ?_
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨_, _, _, _, _, _, rfl⟩ := hx; simp
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r _ _ hx => rw [map_smul, hx, smul_zero]
    · obtain rfl := eq_zero c
      obtain rfl := eq_zero c'
      simp [constantForm]
    · obtain rfl := eq_zero (c t)
      have h : connectionOperator hN l ℓ σ = 0 := by simp [connectionOperator, motionOperator]
      rw [h, LinearMap.zero_apply, map_zero]
      exact hasDerivAt_const t _⟩

/-- The value of a constant section. -/
theorem constantSection_apply (a : ℂ) (c : PointedCurve S 0)
    (v : ∀ i : PointIndex S 0, slModule hN (pointWeight hN l i)) :
    (constantSection hN l a).1 0 c (PiTensorProduct.tprod ℂ v) = a := by
  simp [constantSection, constantForm]

/-- A covariantly constant section takes one value on all pointed curves of an empty surface. -/
theorem apply_eq_apply_curve (Φ : flatSections hN l) (c : PointedCurve S 0)
    (v v' : ∀ i : PointIndex S 0, slModule hN (pointWeight hN l i)) :
    Φ.1 0 c (PiTensorProduct.tprod ℂ v) = Φ.1 0 (curve S) (PiTensorProduct.tprod ℂ v') :=
  Φ.2.2.1 0 0 (Function.Embedding.refl _) (curve S) c
    ⟨fun x => isEmptyElim (α := S.surface.carrier) x,
      (isEmpty_pointIndex S).elim⟩
    v' v (fun p => isEmptyElim (α := S.surface.carrier) p.1) isEmptyElim
    fun k => isEmptyElim k

/-- Every covariantly constant section is the constant one of its value. -/
theorem eq_constantSection (Φ : flatSections hN l)
    (v : ∀ i : PointIndex S 0, slModule hN (pointWeight hN l i)) :
    Φ = constantSection hN l (Φ.1 0 (curve S) (PiTensorProduct.tprod ℂ v)) := by
  refine Subtype.ext (funext fun m => funext fun c => ?_)
  obtain rfl := eq_zero c
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simpa [constantSection_apply] using apply_eq_apply_curve hN l Φ c w v

/-- Any two subgroups of the first cohomology of an empty surface are compared by the exponent
zero, and by no other. -/
theorem isFrameExponent_iff {C : ChartedSpace ℂ S.surface.carrier}
    (L L' : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)) (Λ : ℂ) :
    IsFrameExponent S.surface L L' Λ ↔ Λ = 0 := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ one_ne_zero
  have hL : ∀ M, S.surface.IsCupLagrangian M := fun M =>
    Subsingleton.elim S.lagrangian M ▸ S.isIntegralLagrangian
  let D : ComplexStructure S.surface :=
    { chartedSpace := C
      isRiemannSurface :=
        { toIsManifold := isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e _ _ _ z _ =>
            isEmptyElim (α := S.surface.carrier) (e.symm (𝓘(ℂ).symm z))
          toT2Space := inferInstance }
      contMDiffOn_chart := fun _ _ x _ => isEmptyElim (α := S.surface.carrier) x
      preservesAt_chart := fun _ _ x _ => isEmptyElim (α := S.surface.carrier) x }
  have h := IsPeriodRatio.isFrameExponent D (hL L) (hL L')
    (R := (0 : Matrix (Fin 0) (Fin 0) ℂ)) ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, linearIndependent_empty_type, Subsingleton.elim _ _,
      linearIndependent_empty_type, Subsingleton.elim _ _, isEmptyElim, isEmptyElim, isEmptyElim⟩
  rw [show frameExponent (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 by
    simp [frameExponent, frameArgument]] at h
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

end FarTopology.ConformalBlocks.EmptySurface

end
