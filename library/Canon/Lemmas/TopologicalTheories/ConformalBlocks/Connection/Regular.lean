/-
The connection operator of a motion of a constant path kills the vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.NormalOrder
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.VectorField
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates

/-!
# Regular fields act by zero

A motion of a constant path is a meromorphic vector field of the curve.  By the normal ordering
of its Sugawara operator it acts on the vacua as minus `c / 12` times the residues of the series
of the projective connection against it, so the connection operator of such a motion is zero.

## Main results

* `FarTopology.ConformalBlocks.finrank_sl`: the dimension of `sl(N)`.
* `FarTopology.ConformalBlocks.apply_connectionOperator_eq_zero_of_periods`.
* `FarTopology.ConformalBlocks.connectionOperator_eq_zero_of_isMotion_const`.
-/

open Set Filter Topology BordismB CFT LieAlgebra QuantumGroup
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The dimension of `sl(N)`. -/
theorem finrank_sl {N : ℕ} (hN : 1 ≤ N) :
    (Module.finrank ℂ (SpecialLinear.sl (Fin N) ℂ) : ℂ) = (N : ℂ) ^ 2 - 1 := by
  have hne : Matrix.traceLinearMap (Fin N) ℂ ℂ ≠ 0 := fun h => by
    have h1 := congrArg (fun φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ =>
      φ (Matrix.single ⟨0, hN⟩ ⟨0, hN⟩ 1)) h
    simp at h1
  have h3 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at h3
  have h4 : Module.finrank ℂ (SpecialLinear.sl (Fin N) ℂ) =
      Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin N) ℂ ℂ)) := rfl
  rw [h4, eq_sub_iff_add_eq, sq]
  exact_mod_cast h3

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ}

/-- The operator of a motion is, with the sign changed, the tuple of Sugawara operators of its
series divided by the coordinate. -/
theorem motionOperator_eq_neg_tupleOperator [DecidableEq (PointIndex S m)]
    (l : S.points → Weight N K) (ℓ : PointIndex S m → LaurentSeries ℂ) :
    motionOperator hN l ℓ = -tupleOperator (fun i => slModule hN (pointWeight hN l i))
      (fun i => LaurentSeries.seriesOperator
        (exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i))
        (HahnSeries.single (-1 : ℤ) (1 : ℂ) * ℓ i)) := by
  rw [motionOperator, tupleOperator_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.neg_apply,
    factorMap_tprod]
  rw [← MultilinearMap.map_update_neg]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    rfl
  · rw [@Function.update_of_ne, @Function.update_of_ne] <;> first | exact hj | rfl

/-- The expansions of a motion of a constant path are those of the speeds of the coordinates along
its field. -/
theorem isExpansionAtZero_of_isMotion_const {c : PointedCurve S m} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ : PointIndex S m → LaurentSeries ℂ} (h : PointedCurve.IsMotion (fun _ => c) t V ℓ)
    (i : PointIndex S m) :
    (ℓ i).IsExpansionAtZero fun s =>
      coordinateDifferential (c.coord i) (c.coordInv i s) (V (c.coordInv i s)) :=
  (h.2 i).of_eventuallyEq (Eventually.of_forall fun s => by
    simp only [PointedCurve.flowSpeed, deriv_const]
    exact zero_add _)

/-- **A motion of a constant path acts by zero on the vacua**, the forms without poles and without
periods on the Lagrangian subgroup off the points being zero. -/
theorem apply_connectionOperator_eq_zero_of_periods {c : PointedCurve S m}
    (hzero : letI := c.complexStructure.chartedSpace
      ∀ θ ∈ holomorphicForms S.surface.carrier,
        HasZeroPeriods S.surface θ (range c.point)ᶜ S.lagrangian → θ = 0)
    {l : S.points → Weight N K} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion (fun _ => c) t V ℓ)
    (hσ : IsNormalisedConnectionAt c σ) {Φ : Module.Dual ℂ (StateSpace hN l m)}
    (hΦ : Φ ∈ vacua hN c l) (u : StateSpace hN l m) :
    Φ (connectionOperator hN l ℓ σ u) = 0 := by
  classical
  let := Classical.decEq (PointIndex S m)
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hC := c.complexStructure.hasRegularCharts
  have hs := c.complexStructure.contMDiffOn_chart
  have hVhol : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => coordinateDifferential (chartAt ℂ x) y (V y)) x := by
    intro x hx
    have he := chart_mem_atlas ℂ x
    have hxe := mem_chart_source ℂ x
    have hd := PointedCurve.differentiableAt_mfderiv_of_isMotion_const hV.1
      (IsManifold.chart_mem_maximalAtlas x)
      (contMDiffOn_symm_of_bijective (hs _ he) fun y hy =>
        bijective_coordinateDifferential_of_preservesAt
          (c.complexStructure.preservesAt_chart _ he y hy))
      (hs _ he) ((chartAt ℂ x).map_source hxe)
      (by rw [(chartAt ℂ x).left_inv hxe]; exact hx)
    refine ((mdifferentiableAt_iff_differentiableAt.2 hd).comp x
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) he hxe)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hxe] with y hy
    have hgen : ∀ z, z = y → coordinateDifferential (chartAt ℂ x) y (V y) =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ x) z (V z) : ℂ) := by
      rintro z rfl
      rfl
    exact hgen _ ((chartAt ℂ x).left_inv hy)
  choose hpt η co hη hneg hco using hσ
  obtain ⟨base, T, hdata, hT⟩ := exists_isFieldData P hC hs hzero hVhol
    (fun i => isExpansionAtZero_of_isMotion_const hV i) hη
  have : NeZero N := ⟨by omega⟩
  have hsum : (K : ℂ) + (N : ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.2 (by omega)
  have hΦ' : Φ ∈ (tupleRelations (fun i => slRep hN (pointWeight hN l i))
      P.expansions).dualAnnihilator := by
    rw [← conformalRelations_eq_tupleRelations]
    exact hΦ
  have h := Connection.apply_tupleOperator_eq_smul SpecialLinear.traceForm_nondegenerate
    (Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ))
    (fun i => slRep hN (pointWeight hN l i)) (fun i => isSmoothModule_slRep hN _) (N : ℂ) hsum
    (fun i => exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i)) hdata hneg
    (fun j k => by rw [hco j k]; simp only [hT]) hΦ' u
  rw [Fintype.card_fin, finrank_sl (by omega : 1 ≤ N)] at h
  rw [connectionOperator, LinearMap.add_apply, map_add,
    motionOperator_eq_neg_tupleOperator, LinearMap.neg_apply, map_neg,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
  refine Eq.trans (congrArg (fun z => -z + _) h) ?_
  rw [centralCharge]
  ring

/-- **A motion of a constant path acts by zero on the vacua.** -/
theorem connectionOperator_eq_zero_of_isMotion_const {c : PointedCurve S m}
    {l : S.points → Weight N K} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion (fun _ => c) t V ℓ)
    (hσ : IsNormalisedConnectionAt c σ) {Φ : Module.Dual ℂ (StateSpace hN l m)}
    (hΦ : Φ ∈ vacua hN c l) (u : StateSpace hN l m) :
    Φ (connectionOperator hN l ℓ σ u) = 0 :=
  apply_connectionOperator_eq_zero_of_periods
    (fun _ hθ h => eq_zero_of_hasZeroPeriods_compl c.complexStructure S.isIntegralLagrangian
      (finite_range _) hθ h) hV hσ hΦ u

end FarTopology.ConformalBlocks

end
