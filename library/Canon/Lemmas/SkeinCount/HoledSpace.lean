/-
The complement of a real three-space in ℂ³ as a symplectic manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# A symplectic manifold with a two-sphere

The points of `ℂ³` with imaginary part other than `(1, 0, 0)` form an open subset which contains
`ℝ³` and the two half-spaces over it in the directions `± i ∂/∂x₃`.  It is homotopy equivalent to a
two-sphere about the missing imaginary part.
-/

noncomputable section

open Set Module Filter Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Holed

open Flat

/-- The points with imaginary part other than `(1, 0, 0)`. -/
def space : TopologicalSpace.Opens (Fin 3 → ℂ) :=
  ⟨{z | (fun k => (z k).im) ≠ Pi.single 0 1}, isOpen_ne_fun (by fun_prop) continuous_const⟩

/-- The inverse chart of an open subset of `ℂ³` has the identity as derivative. -/
theorem mfderiv_extChartAt_symm (U : TopologicalSpace.Opens (Fin 3 → ℂ)) (x : U) {y : Fin 3 → ℂ}
    (hy : y ∈ U) : mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).symm y =
      ContinuousLinearMap.id ℝ (Fin 3 → ℂ) := by
  have ht : ∀ z ∈ U, z ∈ (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).target := fun z hz => by
    simpa [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
      OpenPartialHomeomorph.subtypeRestr_def] using hz
  have hU : ∀ᶠ z in 𝓝 y, z ∈ U := U.isOpen.mem_nhds hy
  have hd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (hU.mono fun z hz => ht z hz)).mdifferentiableAt (by simp)
  have h := mfderiv_comp y
    ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiableAt (by simp)) hd
  have he : Subtype.val ∘ (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).symm =ᶠ[𝓝 y] id :=
    hU.mono fun z hz => (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).right_inv (ht z hz)
  rw [he.mfderiv_eq, mfderiv_id, Manifold.mfderiv_opens_subtype_val] at h
  exact (ContinuousLinearMap.id_comp _).symm.trans h.symm

/-- In the charts of an open subset of `ℂ³` its standard form is constant. -/
theorem localTwoForm_eventuallyEq (U : TopologicalSpace.Opens (Fin 3 → ℂ)) (x : U) :
    Manifold.localTwoForm 𝓘(ℝ, Fin 3 → ℂ) U (fun _ => form) x
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x x)] fun _ => form := by
  have hx : (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x x) ∈ U := x.2
  refine Eventually.mono (U.isOpen.mem_nhds hx) fun y hy => ?_
  ext v
  simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [mfderiv_extChartAt_symm U x hy]
  rfl

/-- The standard form on an open subset of `ℂ³`. -/
def openForm (U : TopologicalSpace.Opens (Fin 3 → ℂ)) : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U where
  toFun _ := form
  contDiffWithinAt x := (contDiffAt_const.congr_of_eventuallyEq
    (localTwoForm_eventuallyEq U x)).contDiffWithinAt
  closed x := by
    have h := localTwoForm_eventuallyEq U x
    rw [(h.filter_mono nhdsWithin_le_nhds).extDerivWithin_eq h.self_of_nhds]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate _ v h := form_nondegenerate v h

/-- Multiplication by `i` on an open subset. -/
def openStructure (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    ∀ x : U, TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x :=
  fun _ => mulI

theorem isAlmostComplexStructure (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    IsAlmostComplexStructure (openStructure U) where
  comp_self x := Flat.isAlmostComplexStructure.comp_self x.1
  contMDiff x₀ := by
    rw [Bundle.contMDiffAt_section]
    refine (contMDiffAt_const (c := mulI)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    have hx : x ∈ (chartAt (Fin 3 → ℂ) x₀).source := by
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
      exact trivial
    have e : achart (Fin 3 → ℂ) x₀ = achart (Fin 3 → ℂ) x := Subtype.ext rfl
    have hc : ∀ v, (tangentBundleCore 𝓘(ℝ, Fin 3 → ℂ) U).coordChange (achart (Fin 3 → ℂ) x)
        (achart (Fin 3 → ℂ) x) x v = v :=
      (tangentBundleCore 𝓘(ℝ, Fin 3 → ℂ) U).coordChange_self _ x (mem_achart_source _ x)
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, e,
      TangentBundle.symmL_trivializationAt_eq_core hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
    exact (hc _).trans (congrArg mulI (hc v))

theorem isTamed (U : TopologicalSpace.Opens (Fin 3 → ℂ)) : (openForm U).IsTamed (openStructure U) :=
  ⟨isAlmostComplexStructure U, fun x v hv => Flat.isTamed.pos x.1 v hv⟩


/-- A smooth map into an open subset has the derivative of the map into `ℂ³`. -/
theorem mfderiv_val_comp {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    {U : TopologicalSpace.Opens (Fin 3 → ℂ)} {f : N → U} {x : N}
    (hf : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℂ) f x) :
    mfderiv I 𝓘(ℝ, Fin 3 → ℂ) (fun y => (f y).1) x = mfderiv I 𝓘(ℝ, Fin 3 → ℂ) f x := by
  have h := mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiableAt (by simp)) hf
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact h.trans (ContinuousLinearMap.id_comp _)

/-- A map into an open subset is smooth if it is smooth into `ℂ³`. -/
theorem contMDiff_of_val {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    {U : TopologicalSpace.Opens (Fin 3 → ℂ)} {f : N → U}
    (hf : ContMDiff I 𝓘(ℝ, Fin 3 → ℂ) ∞ fun y => (f y).1) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℂ) ∞ f :=
  fun x => (ContMDiffAt.subtypeVal_comp_iff _ _ x).1 (hf x)

/-- A real point has imaginary part zero. -/
def real (x : EuclideanSpace ℝ (Fin 3)) : space :=
  ⟨Flat.real x, fun h => zero_ne_one ((congrFun h 0).trans (Pi.single_eq_same 0 1))⟩

/-- The first coordinate of the two half-spaces over `ℝ³` is real. -/
theorem im_chainMap_zero (w : Chain) : (Flat.chainMap w 0).im = 0 := by
  rcases w with v | v
  · exact congrArg Complex.im (congrFun (halfLinear_apply 1 v.val) 0)
  · exact congrArg Complex.im (congrFun (halfLinear_apply (-1) v.val) 0)

/-- The two half-spaces over `ℝ³`. -/
def chainMap (w : Chain) : space :=
  ⟨Flat.chainMap w, fun h => zero_ne_one
    ((im_chainMap_zero w).symm.trans ((congrFun h 0).trans (Pi.single_eq_same 0 1)))⟩

theorem contMDiff_real : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ real :=
  contMDiff_of_val Flat.real.contMDiff

theorem contMDiff_chainMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ chainMap :=
  contMDiff_of_val Flat.contMDiff_chainMap

theorem mfderiv_real (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real x :=
  (mfderiv_val_comp (contMDiff_real.mdifferentiableAt (by simp))).symm

theorem mfderiv_chainMap (w : Chain) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap w = mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Flat.chainMap w :=
  (mfderiv_val_comp (contMDiff_chainMap.mdifferentiableAt (by simp))).symm

theorem isLagrangian : (openForm space).IsLagrangianEmbedding (𝓡 3) real := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := Flat.isLagrangian
  refine ⟨⟨.of_comp contMDiff_real.continuous continuous_subtype_val h1, contMDiff_real,
    fun y => ?_⟩, h4, fun y v w => ?_⟩
  · rw [mfderiv_real]
    exact h3 y
  · rw [mfderiv_real]
    exact h5 y v w

theorem isProperMap_chainMap : IsProperMap chainMap :=
  isProperMap_of_comp_of_inj contMDiff_chainMap.continuous continuous_subtype_val
    Flat.isProperMap_chainMap Subtype.val_injective

theorem isClosedEmbedding_real : IsClosedEmbedding real := by
  have h : IsClosedEmbedding Flat.real :=
    Flat.real.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 real_injective)
  exact .of_continuous_injective_isClosedMap contMDiff_real.continuous
    (fun x y hxy => h.injective (congrArg Subtype.val hxy))
    (isProperMap_of_comp_of_inj contMDiff_real.continuous continuous_subtype_val
      h.isProperMap Subtype.val_injective).isClosedMap

theorem chainMap_boundaryParam (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    chainMap (boundaryParam m) = real (Sum.elim id id m) :=
  Subtype.ext (Flat.chainMap_boundaryParam m)

theorem chainMap_notMem (w : Chain) (hw : w ∉ range boundaryParam) : chainMap w ∉ range real :=
  fun ⟨x, hx⟩ => Flat.chainMap_notMem w hw ⟨x, congrArg Subtype.val hx⟩

/-- The half-spaces start along `± i ∂/∂x₃`. -/
theorem exists_inward (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) ν) :
    ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), 0 < r ∧
      -(show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap (boundaryParam m) ν) =
        (Sum.elim (fun _ => 1) (fun _ => -1) m * r) • mulI
          (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) field) +
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) w) := by
  rw [mfderiv_chainMap, mfderiv_real]
  exact Flat.exists_inward m ν hν

theorem symplectic_dual (m : EuclideanSpace ℝ (Fin 3)) (w : TangentSpace (𝓡 3) m) :
    (openForm space).toFun (real m) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m w,
      openStructure space (real m) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m field)] =
      metric.inner m field w := by
  rw [mfderiv_real]
  exact Flat.symplectic_dual m w

end SkeinsOnBranes.Holed
