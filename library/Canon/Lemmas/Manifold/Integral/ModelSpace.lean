/-
Sums of chart integrals on a normed vector space, seen as a manifold over itself.
-/
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Manifold.Orientation.Euclidean
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Measure
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integration on the model vector space

On a finite-dimensional real normed space `E`, seen as a manifold over itself, a differential
form of top degree is a map `α : E → E [⋀^Fin k]→L[ℝ] F`.  When `α` is continuous with compact
support, a sum of chart integrals of `α` over a partition of unity is the Lebesgue integral of
the coefficient of `α` on a basis, with the sign of this basis for the orientation
(`Manifold.chartSum_modelSpace`).

The same holds on the model space `H` of a model with corners, such as a half-space or a
quadrant, where the integral is taken over the interior of the range of the model
(`Manifold.chartSum_model`); for the closed half-space `x₀ ≥ 0` of `ℝᵐ`, a manifold with
boundary, it is the Lebesgue integral over the open half-space (`Manifold.chartSum_halfSpace`).

On the flat torus `ℝᵐ / ℤᵐ`, a closed manifold, it is the Lebesgue integral over the unit cube
of the pull-back of the form to `ℝᵐ` (`Manifold.chartSum_flatTorus`), and the integral over the
unit cube of the exterior derivative of a periodic form is zero
(`Manifold.setIntegral_unitCube_extDeriv`), which is Stokes' formula on the torus.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A continuous form on the model vector space is continuous in charts. -/
theorem continuousInCharts_modelSpace {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F}
    (hα : Continuous α) : ContinuousInCharts 𝓘(ℝ, E) (M := E) α := by
  intro c v
  refine ((continuous_eval_const v).comp hα).continuousOn.congr fun x _ => ?_
  show α x (fun i => tangentCoordChange 𝓘(ℝ, E) c x x (v i)) = α x v
  congr 1
  funext i
  rw [tangentCoordChange_modelSpace_eq_id]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- **Integration on the model vector space.**  For a continuous form `α` of top degree with
compact support on the vector space `E`, the sum of the chart integrals of `α` over any partition
of unity is the integral of the coefficient of `α` on a basis `b`, with the sign of `b` for the
orientation, for the Lebesgue measure of `b`. -/
theorem chartSum_modelSpace (o : Orientation 𝓘(ℝ, E) E) {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F}
    (hα : Continuous α) (hc : HasCompactSupport α) (h : k = finrank ℝ E)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*} (ρ : PartitionOfUnity ι E) (c : ι → E) :
    chartSum 𝓘(ℝ, E) o α h b' b'.addHaar (fun i => ⇑(ρ i)) c =
      ∫ z, frameSign (o.toFun z) b • α z (fun i => b (Fin.cast h i)) ∂b.addHaar := by
  have hρ : ρ.IsSubordinate fun i => (extChartAt 𝓘(ℝ, E) (c i)).source := by
    intro i
    show tsupport _ ⊆ (extChartAt 𝓘(ℝ, E) (c i)).source
    rw [extChartAt_source, chartAt_self_eq]
    exact subset_univ _
  rw [chartSum_basis 𝓘(ℝ, E) o α h b b']
  rw [chartSum_eq_setIntegral_of_parametrization 𝓘(ℝ, E) o (continuousInCharts_modelSpace hα)
    hc h b ρ c hρ (g := id) MeasurableSet.univ (fun z _ => mdifferentiableAt_id)
    (injOn_id _) (fun x => by simp)]
  rw [Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [id_eq, mfderiv_id]
  rfl

/-- **Integration on Euclidean space.**  For a continuous form `α` of top degree with compact
support on `ℝᵐ` with its standard orientation, the sum of the chart integrals of `α` over any
partition of unity is the Lebesgue integral of its coefficient on the standard basis:
`∫ f dx₁ ∧ ⋯ ∧ dxₘ = ∫ f`. -/
theorem chartSum_euclidean (m : ℕ)
    {α : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous α) (hc : HasCompactSupport α)
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)))
    {ι : Type*} (ρ : PartitionOfUnity ι (EuclideanSpace ℝ (Fin m)))
    (c : ι → EuclideanSpace ℝ (Fin m)) :
    chartSum (𝓡 m) (Orientation.euclidean m) α finrank_euclideanSpace_fin.symm b' b'.addHaar
        (fun i => ⇑(ρ i)) c =
      ∫ x, α x (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  have hm : m = finrank ℝ (EuclideanSpace ℝ (Fin m)) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume
  have hor : ∀ z, (Orientation.euclidean m).toFun z = b.orientation := by
    intro z
    rw [hb, Basis.orientation_reindex]
    rfl
  rw [chartSum_modelSpace (Orientation.euclidean m) hα hc hm b b' ρ c, hvol]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hs : frameSign ((Orientation.euclidean m).toFun z) ⇑b = 1 :=
    frameSign_basis_of_eq (hor z).symm
  have hv : (fun i => b (Fin.cast hm i)) = fun i : Fin m => EuclideanSpace.single i (1 : ℝ) := by
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  exact ((congrArg (fun t : ℝ => t • α z (fun i => b (Fin.cast hm i))) hs).trans
    (one_smul ℝ _)).trans (congrArg (α z) hv)

section Corners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- At an interior point of its range, the inverse of a model with corners has the identity as
differential. -/
theorem hasMFDerivAt_model_symm {z : E} (hz : z ∈ interior (range I)) :
    HasMFDerivAt 𝓘(ℝ, E) I I.symm z (ContinuousLinearMap.id ℝ E) :=
  (I.hasMFDerivWithinAt_symm (interior_subset hz)).hasMFDerivAt (mem_interior_iff_mem_nhds.1 hz)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Integration on a model space with boundary or corners.**  Let `H` be the model space of a
model with corners `I`, such as a half-space or a quadrant, whose range in the model vector space
has a boundary of measure zero.  For a form `α` of top degree on `H` which is continuous in
charts and vanishes outside a compact set, the sum of the chart integrals of `α` over any
partition of unity is the integral over the interior of the range of `I` of the coefficient of
`α` on a basis `b`, with the sign of `b` for the orientation, for the Lebesgue measure of `b`. -/
theorem chartSum_model (o : Orientation I H) {k : ℕ}
    {α : (x : H) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*} (ρ : PartitionOfUnity ι H) (c : ι → H)
    (hnull : b.addHaar (range I \ interior (range I)) = 0) :
    chartSum I o α h b' b'.addHaar (fun i => ⇑(ρ i)) c =
      ∫ z in interior (range I),
        frameSign (o.toFun (I.symm z)) b • α (I.symm z) (fun i => b (Fin.cast h i))
          ∂b.addHaar := by
  have hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source := by
    intro i
    show tsupport _ ⊆ (extChartAt I (c i)).source
    rw [extChartAt_source, chartAt_self_eq]
    exact subset_univ _
  rw [chartSum_basis I o α h b b']
  rw [chartSum_eq_setIntegral_of_parametrization I o hα hc h b ρ c hρ (g := I.symm)
    isOpen_interior.measurableSet (fun z hz => (hasMFDerivAt_model_symm I hz).mdifferentiableAt)
    (fun z hz w hw hzw => by
      rw [← I.right_inv (interior_subset hz), ← I.right_inv (interior_subset hw), hzw])
    (fun x => by
      refine measure_mono_null ?_ hnull
      rintro y ⟨hy, hy'⟩
      have hyr : y ∈ range I := by
        rw [extChartAt_target] at hy
        exact hy.2
      exact ⟨hyr, fun hyi => hy' ⟨y, hyi, rfl⟩⟩)]
  refine setIntegral_congr_fun isOpen_interior.measurableSet fun z hz => ?_
  simp only [(hasMFDerivAt_model_symm I hz).mfderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a model space, viewed as a manifold over itself, the derivative at any point of the change
of coordinates between two preferred charts is the identity. -/
theorem tangentCoordChange_model (c x z : H) (v : E) : tangentCoordChange I c x z v = v := by
  rw [tangentCoordChange_def]
  have h : fderivWithin ℝ (extChartAt I x ∘ (extChartAt I c).symm) (range I)
      (extChartAt I c z) = fderivWithin ℝ id (range I) (extChartAt I c z) := by
    apply fderivWithin_congr
    · intro y hy
      obtain ⟨w, rfl⟩ := hy
      simp [chartAt_self_eq]
    · simp [chartAt_self_eq]
  rw [h, fderivWithin_id]
  · rfl
  · exact I.uniqueDiffOn _ (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous form on a model space is continuous in charts. -/
theorem continuousInCharts_model {k : ℕ} {α : H → E [⋀^Fin k]→L[ℝ] F}
    (hα : Continuous α) : ContinuousInCharts I (M := H) α := by
  intro c v
  refine ((continuous_eval_const v).comp hα).continuousOn.congr fun x _ => ?_
  show α x (fun i => tangentCoordChange I c x x (v i)) = α x v
  congr 1
  funext i
  exact tangentCoordChange_model I c x x (v i)

/-- A closed half-space is `σ`-compact. -/
instance euclideanHalfSpace_sigmaCompactSpace (n : ℕ) [NeZero n] :
    SigmaCompactSpace (EuclideanHalfSpace n) :=
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous
  hcl.isClosedEmbedding_subtypeVal.sigmaCompactSpace

/-- **Integration on a half-space.**  For a continuous form `α` of top degree with compact
support on the closed half-space `x₀ ≥ 0` of `ℝᵐ`, a manifold with boundary, oriented by the
standard basis, the sum of the chart integrals of `α` over any partition of unity is the
Lebesgue integral of its coefficient on the standard basis over the open half-space
`x₀ > 0`. -/
theorem chartSum_halfSpace (m : ℕ) [NeZero m]
    {α : EuclideanHalfSpace m → EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous α) (hc : HasCompactSupport α)
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)))
    {ι : Type*} (ρ : PartitionOfUnity ι (EuclideanHalfSpace m))
    (c : ι → EuclideanHalfSpace m) :
    chartSum (𝓡∂ m) (Orientation.ofModel (𝓡∂ m) ((Orientation.euclidean m).toFun 0)) α
        finrank_euclideanSpace_fin.symm b' b'.addHaar (fun i => ⇑(ρ i)) c =
      ∫ y in {y : EuclideanSpace ℝ (Fin m) | 0 < y 0},
        α ((𝓡∂ m).symm y) (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  have hm : m = finrank ℝ (EuclideanSpace ℝ (Fin m)) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume
  have hor : (Orientation.euclidean m).toFun 0 = b.orientation := by
    rw [hb, Basis.orientation_reindex]
    rfl
  have hconv : Convex ℝ (range (𝓡∂ m)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact EuclideanHalfSpace.convex
  have hnull : b.addHaar (range (𝓡∂ m) \ interior (range (𝓡∂ m))) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left subset_closure)
      (Convex.addHaar_frontier b.addHaar hconv)
  rw [chartSum_model (𝓡∂ m) _ (continuousInCharts_model (𝓡∂ m) hα) hc hm b b' ρ c hnull, hvol,
    interior_range_modelWithCornersEuclideanHalfSpace]
  refine setIntegral_congr_fun
    (interior_range_modelWithCornersEuclideanHalfSpace m ▸ isOpen_interior.measurableSet)
    fun z _ => ?_
  have hs : frameSign ((Orientation.euclidean m).toFun 0) ⇑b = 1 :=
    frameSign_basis_of_eq hor.symm
  have hv : (fun i => b (Fin.cast hm i)) = fun i : Fin m => EuclideanSpace.single i (1 : ℝ) := by
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  exact ((congrArg (fun t : ℝ => t • α ((𝓡∂ m).symm z) (fun i => b (Fin.cast hm i))) hs).trans
    (one_smul ℝ _)).trans (congrArg (α ((𝓡∂ m).symm z)) hv)

end Corners

section Torus

open scoped Pointwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A form on the flat torus whose pull-back to `ℝᵐ` is continuous is continuous in charts. -/
theorem continuousInCharts_flatTorus {m k : ℕ}
    {α : (q : FlatTorus m) → TangentSpace (𝓡 m) q [⋀^Fin k]→L[ℝ] F}
    (hα : Continuous (FlatTorus.pullback α)) : ContinuousInCharts (𝓡 m) α := by
  intro c v
  have h1 : ContinuousOn (fun q => FlatTorus.pullback α (extChartAt (𝓡 m) c q) v)
      (extChartAt (𝓡 m) c).source :=
    ((continuous_eval_const v).comp hα).comp_continuousOn (continuousOn_extChartAt c)
  refine h1.congr fun q hq => ?_
  have key : ∀ q' : FlatTorus m, q' = q →
      α q (fun i => tangentCoordChange (𝓡 m) c q q (v i)) =
        (α q' : EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] F) v := by
    rintro q' rfl
    congr 1
    funext i
    rw [FlatTorus.tangentCoordChange_eq_id hq (mem_extChartAt_source _)]
    rfl
  exact key _ (FlatTorus.proj_extChartAt c hq)

/-- The unit cube `[0, 1)ᵐ` of `ℝᵐ`, a fundamental domain of the flat torus, is measurable. -/
theorem measurableSet_unitCube (m : ℕ) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := by
  have h : {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} =
      ⋂ i, (fun z : EuclideanSpace ℝ (Fin m) => z i) ⁻¹' Ico (0 : ℝ) 1 := by
    ext z
    simp
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.measurable
      measurableSet_Ico

/-- The covering projection of the flat torus is injective on the unit cube. -/
theorem FlatTorus.injOn_proj_unitCube (m : ℕ) :
    InjOn (FlatTorus.proj : EuclideanSpace ℝ (Fin m) → FlatTorus m)
      {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := by
  intro x hx y hy hxy
  have h := FlatTorus.proj_eq_proj_iff.1 hxy
  ext i
  obtain ⟨n, hn⟩ := h i
  have hx1 := hx i
  have hy1 := hy i
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by rw [← hn]; linarith [hx1.1, hy1.2]
    have h2 : (-1 : ℝ) < n := by rw [← hn]; linarith [hx1.2, hy1.1]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [hn0] at hn
  simp at hn
  linarith

/-- The chosen representative of a point of the flat torus lies in the unit cube. -/
theorem FlatTorus.lift_mem_unitCube {m : ℕ} (q : FlatTorus m) :
    FlatTorus.lift q ∈ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := by
  intro i
  have h := (AddCircle.equivIco (1 : ℝ) 0 (q i)).2
  exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩



/-- The unit cube is the fundamental domain of the lattice spanned by the standard basis. -/
theorem unitCube_eq_fundamentalDomain (m : ℕ) :
    {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} =
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
  ext z
  simp [ZSpan.mem_fundamentalDomain]

/-- A function on `ℝᵐ` which is invariant under the translations by the vectors of the standard
basis is invariant under the translations by the lattice that they span. -/
theorem apply_add_of_mem_span {m : ℕ} {X : Type*} (f : EuclideanSpace ℝ (Fin m) → X)
    (hper : ∀ z j, f (z + EuclideanSpace.single j (1 : ℝ)) = f z)
    {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin m) ℝ).toBasis))
    (x : EuclideanSpace ℝ (Fin m)) : f (g + x) = f x := by
  induction hg using Submodule.span_induction generalizing x with
  | mem g hg =>
    obtain ⟨j, rfl⟩ := hg
    rw [add_comm]
    simpa using hper x j
  | zero => rw [zero_add]
  | add g₁ g₂ _ _ h₁ h₂ => rw [add_assoc, h₁, h₂]
  | smul k g _ h =>
    have hneg : ∀ x, f (-g + x) = f x := fun x => by
      have := h (-g + x)
      rw [add_neg_cancel_left] at this
      exact this.symm
    have hnat : ∀ (l : ℕ) x, f ((l : ℤ) • g + x) = f x := by
      intro l
      induction l with
      | zero => intro x; simp
      | succ l ih =>
        intro x
        rw [Nat.cast_succ, add_smul, one_smul, add_assoc, ih, h]
    have hnat' : ∀ (l : ℕ) x, f (-((l : ℤ) • g) + x) = f x := by
      intro l
      induction l with
      | zero => intro x; simp
      | succ l ih =>
        intro x
        rw [Nat.cast_succ, add_smul, one_smul, neg_add, add_assoc, ih, hneg]
    obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact hnat l x
    · rw [neg_smul]
      exact hnat' l x



/-- The closed unit cube of `ℝᵐ` is compact, and contains the unit cube `[0, 1)ᵐ`. -/
theorem exists_isCompact_unitCube_subset (m : ℕ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K ∧
      {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} ⊆ K := by
  refine ⟨(WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ''
    (Set.pi univ fun _ => Icc (0 : ℝ) 1),
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _), ?_⟩
  intro z hz
  exact ⟨WithLp.ofLp z, fun i _ => Ico_subset_Icc_self (hz i), rfl⟩

omit [NormedSpace ℝ F] in
/-- A continuous function on `ℝᵐ` is integrable on the unit cube. -/
theorem integrableOn_unitCube {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f) :
    IntegrableOn f {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := by
  obtain ⟨K, hK, hUK⟩ := exists_isCompact_unitCube_subset m
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hUK

/-- **Translations.**  The integral over the unit cube of a function on `ℝᵐ` which is periodic
in every coordinate, with period one, does not change when the function is translated. -/
theorem setIntegral_unitCube_comp_add {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → F)
    (hper : ∀ z j, f (z + EuclideanSpace.single j (1 : ℝ)) = f z)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, f (z + v) =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, f z := by
  rw [unitCube_eq_fundamentalDomain]
  set b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis with hb
  have hD := ZSpan.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin m)))
  have h1 : ∫ z in v +ᵥ ZSpan.fundamentalDomain b, f z =
      ∫ z in ZSpan.fundamentalDomain b, f (v + z) :=
    (measurePreserving_add_left volume v).setIntegral_image_emb
      (MeasurableEquiv.addLeft v).measurableEmbedding f (ZSpan.fundamentalDomain b)
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) (EuclideanSpace ℝ (Fin m))
      (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
    inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (EuclideanSpace ℝ (Fin m)) volume)
  have h2 : ∫ z in ZSpan.fundamentalDomain b, f z = ∫ z in v +ᵥ ZSpan.fundamentalDomain b, f z :=
    hD.setIntegral_eq (hD.vadd_of_comm v) fun g x => apply_add_of_mem_span f hper g.2 x
  rw [h2, h1]
  simp only [add_comm]

/-- **Periodic functions.**  The integral over the unit cube of a derivative of a continuously
differentiable function on `ℝᵐ` which is periodic in every coordinate, with period one, is
zero. -/
theorem setIntegral_unitCube_fderiv {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → F}
    (hf : ContDiff ℝ 1 f) (hper : ∀ z j, f (z + EuclideanSpace.single j (1 : ℝ)) = f z)
    (e : EuclideanSpace ℝ (Fin m)) :
    ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, fderiv ℝ f z e = 0 := by
  obtain ⟨K, hK, hUK⟩ := exists_isCompact_unitCube_subset m
  have hcont : Continuous fun w => fderiv ℝ f w e :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- a bound for the derivative near the cube
  have hK' : IsCompact ((fun p : EuclideanSpace ℝ (Fin m) × ℝ => p.1 + p.2 • e) ''
      (K ×ˢ Icc (-1 : ℝ) 1)) :=
    (hK.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas := measurableSet_unitCube m
  have hfin : volume {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} ≠ ⊤ :=
    ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1})
    (F := fun (s : ℝ) z => f (z + s • e)) (F' := fun (s : ℝ) z => fderiv ℝ f (z + s • e) e)
    (x₀ := (0 : ℝ)) (bound := fun _ => C) (s := Metric.ball (0 : ℝ) 1)
    (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun s =>
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (by
      have : Continuous fun z : EuclideanSpace ℝ (Fin m) => f (z + (0 : ℝ) • e) :=
        hf.continuous.comp (by fun_prop)
      exact integrableOn_unitCube this)
    (hcont.comp (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun z hz s hs =>
      hC _ ⟨(z, s), ⟨hUK hz, by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
        exact ⟨hs.1.le, hs.2.le⟩⟩, rfl⟩))
    (integrableOn_const hfin)
    (Filter.Eventually.of_forall fun z s _ => by
      have h1 : HasDerivAt (fun s : ℝ => z + s • e) ((1 : ℝ) • e) s :=
        ((hasDerivAt_id s).smul_const e).const_add z
      have h2 := ((hf.differentiable one_ne_zero (z + s • e)).hasFDerivAt).comp_hasDerivAt s h1
      rw [one_smul] at h2
      exact h2)
  have hconst : (fun s : ℝ =>
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, f (z + s • e)) =
      fun _ => ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, f z :=
    funext fun s => setIntegral_unitCube_comp_add f hper (s • e)
  have h0 := key.2
  rw [hconst] at h0
  have h3 := h0.unique (hasDerivAt_const (0 : ℝ) _)
  simpa using h3

/-- **Stokes' formula on the torus, in coordinates.**  For a continuously differentiable form
`β` on `ℝᵐ` which is periodic in every coordinate, with period one, the integral over the unit
cube of the coefficient of `dβ` on any family of vectors is zero. -/
theorem setIntegral_unitCube_extDeriv {m k : ℕ}
    {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] F}
    (hβ : ContDiff ℝ 1 β) (hper : ∀ z j, β (z + EuclideanSpace.single j (1 : ℝ)) = β z)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) :
    ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, _root_.extDeriv β z v = 0 := by
  have hg : ∀ i : Fin (k + 1), ContDiff ℝ 1 fun z => β z (i.removeNth v) := fun i =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin m)) F (i.removeNth v)).contDiff.comp hβ
  have h1 : ∀ z, _root_.extDeriv β z v =
      ∑ i, (-1) ^ i.val • fderiv ℝ (fun z => β z (i.removeNth v)) z (v i) := fun z =>
    extDeriv_apply (hβ.differentiable one_ne_zero z) v
  have hint : ∀ i : Fin (k + 1), IntegrableOn
      (fun z => fderiv ℝ (fun z => β z (i.removeNth v)) z (v i))
      {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := fun i =>
    integrableOn_unitCube (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  calc ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, _root_.extDeriv β z v
      = ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
          ∑ i : Fin (k + 1), (((-1 : ℤ) ^ i.val : ℤ) : ℝ) •
            fderiv ℝ (fun z => β z (i.removeNth v)) z (v i) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [h1, Int.cast_smul_eq_zsmul]
    _ = ∑ i : Fin (k + 1), ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
          (((-1 : ℤ) ^ i.val : ℤ) : ℝ) • fderiv ℝ (fun z => β z (i.removeNth v)) z (v i) :=
        integral_finsetSum _ fun i _ => (hint i).smul _
    _ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [integral_smul, setIntegral_unitCube_fderiv (hg i)
          (fun z j => congrArg (fun ζ => ζ (i.removeNth v)) (hper z j)), smul_zero]

/-- **Integration on the flat torus.**  For a form `α` of top degree on the torus `ℝᵐ / ℤᵐ`
with its standard orientation, whose pull-back to `ℝᵐ` is continuous, the sum of the chart
integrals of `α` over any partition of unity subordinate to the charts is the Lebesgue integral
over the unit cube `[0, 1)ᵐ` of the coefficient of the pull-back on the standard basis. -/
theorem chartSum_flatTorus (m : ℕ)
    {α : (q : FlatTorus m) → TangentSpace (𝓡 m) q [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous (FlatTorus.pullback α))
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)))
    {ι : Type*} (ρ : PartitionOfUnity ι (FlatTorus m)) (c : ι → FlatTorus m)
    (hρ : ρ.IsSubordinate fun i => (extChartAt (𝓡 m) (c i)).source) :
    chartSum (𝓡 m) (FlatTorus.orientation m) α finrank_euclideanSpace_fin.symm b' b'.addHaar
        (fun i => ⇑(ρ i)) c =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        FlatTorus.pullback α z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  have hm : m = finrank ℝ (EuclideanSpace ℝ (Fin m)) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume
  have hor : (Orientation.euclidean m).toFun 0 = b.orientation := by
    rw [hb, Basis.orientation_reindex]
    rfl
  rw [chartSum_basis (𝓡 m) _ α hm b b']
  rw [chartSum_eq_setIntegral_of_parametrization (𝓡 m) (FlatTorus.orientation m)
    (continuousInCharts_flatTorus hα) isClosed_closure.isCompact hm b ρ c hρ
    (g := FlatTorus.proj) (measurableSet_unitCube m)
    (fun z _ => (FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
    (FlatTorus.injOn_proj_unitCube m)
    (fun x => by
      refine measure_mono_null ?_ (measure_empty (μ := b.addHaar))
      rintro y ⟨-, hy'⟩
      exact hy' ⟨FlatTorus.lift ((extChartAt (𝓡 m) x).symm y), FlatTorus.lift_mem_unitCube _,
        FlatTorus.proj_lift _⟩)]
  rw [hvol]
  refine setIntegral_congr_fun (measurableSet_unitCube m) fun z _ => ?_
  have hs : frameSign ((Orientation.euclidean m).toFun 0) ⇑b = 1 :=
    frameSign_basis_of_eq hor.symm
  have hv : (fun i => b (Fin.cast hm i)) = fun i : Fin m => EuclideanSpace.single i (1 : ℝ) := by
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  simp only [FlatTorus.mfderiv_proj]
  exact ((congrArg (fun t : ℝ => t • FlatTorus.pullback α z (fun i => b (Fin.cast hm i))) hs).trans
    (one_smul ℝ _)).trans (congrArg (FlatTorus.pullback α z) hv)


/-- The unit cube of `ℝᵐ` has volume one. -/
theorem volume_unitCube (m : ℕ) :
    volume {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} = 1 := by
  have h : {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1} =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ) ⁻¹'
        (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext z
    simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

end Torus

end Manifold
