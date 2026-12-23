import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTrivialityRealInfinity
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# The inner products of the universal bundle

The standard form of `ℝ^∞` makes its planes inner product spaces with the topology they have as
subspaces, and these inner products vary continuously over the infinite Grassmannian.

## Main definitions and results

* `BO.universalBundle.innerProductSpace`: the inner product on a plane.
* `BO.universalBundle.isContinuousRiemannianBundle`: it varies continuously.
-/

open Bundle Topology Bornology
open scoped RealInfinity BO.universalBundle

noncomputable section

namespace BO.universalBundle

variable {n : ℕ}

/-- The inner product of `ℝ^∞` on a plane. -/
@[reducible] def innerCore (X : BO n) : InnerProductSpace.Core ℝ (universalBundle n X) where
  inner v w := RealInfinity.form v w
  conj_inner_symm v w := RealInfinity.form_comm _ _
  re_inner_nonneg v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (RealInfinity.form_self_pos fun h => hv (Subtype.ext h)).le
  add_left u v w := by simp
  smul_left u v r := by simp
  definite v h := by
    by_contra hv
    exact (RealInfinity.form_self_pos fun h => hv (Subtype.ext h)).ne' h

/-- The square of the norm of a plane is continuous. -/
theorem continuousAt_innerCore (X : BO n) :
    ContinuousAt (fun v : universalBundle n X => (innerCore X).inner v v) 0 :=
  (RealInfinity.continuous_form_self.comp continuous_subtype_val).continuousAt

/-- A plane is isometric to Euclidean space. -/
theorem exists_linearEquiv (X : BO n) : ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] universalBundle n X,
    ∀ v, RealInfinity.form (f v) (f v) = ‖v‖ ^ 2 := by
  have := finiteDimensional X
  let : NormedAddCommGroup (universalBundle n X) := (innerCore X).toNormedAddCommGroup
  let : InnerProductSpace ℝ (universalBundle n X) := .ofCore (innerCore X).toCore
  let b := (stdOrthonormalBasis ℝ (universalBundle n X)).reindex (finCongr (finrank_eq X))
  exact ⟨b.repr.symm.toLinearEquiv, fun v =>
    (real_inner_self_eq_norm_sq (b.repr.symm v)).trans (by rw [LinearIsometryEquiv.norm_map])⟩

/-- The unit ball of a plane is bounded. -/
theorem isVonNBounded_innerCore (X : BO n) :
    IsVonNBounded ℝ {v : universalBundle n X | RCLike.re ((innerCore X).inner v v) < 1} := by
  obtain ⟨f, hf⟩ := exists_linearEquiv X
  let F : EuclideanSpace ℝ (Fin n) →L[ℝ] universalBundle n X :=
    ⟨f.toLinearMap, LinearMap.continuous_of_finiteDimensional _⟩
  refine ((NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin n)) 1).image F).subset ?_
  intro v hv
  have h : ‖f.symm v‖ ^ 2 < 1 := by
    rw [← hf, f.apply_symm_apply]
    exact hv
  exact ⟨f.symm v, mem_ball_zero_iff.2 ((sq_lt_one_iff₀ (norm_nonneg _)).1 h),
    f.apply_symm_apply v⟩

/-- The norm of `ℝ^∞` on a plane. -/
instance normedAddCommGroup (X : BO n) : NormedAddCommGroup (universalBundle n X) :=
  (innerCore X).toNormedAddCommGroupOfTopology (continuousAt_innerCore X)
    (isVonNBounded_innerCore X)

/-- The inner product of `ℝ^∞` on a plane. -/
instance innerProductSpace (X : BO n) : InnerProductSpace ℝ (universalBundle n X) :=
  .ofCoreOfTopology (innerCore X) (continuousAt_innerCore X) (isVonNBounded_innerCore X)

/-- The vectors with given coordinates in a chart vary continuously. -/
theorem continuousAt_chartInvFun (X : BO n) (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun Y : BO n => ((chartInvFun X (Y, v)).2 : RealInfinity)) X :=
  ContinuousAt.comp (f := fun Y : BO n => (Y, v))
    (g := fun q : BO n × EuclideanSpace ℝ (Fin n) => ((chartInvFun X q).2 : RealInfinity))
    ((continuousOn_chartInvFun_snd X).continuousAt
      (((isOpen_chartBase X).prod isOpen_univ).mem_nhds ⟨mem_chartBase_self X, trivial⟩))
    (continuousAt_id.prodMk continuousAt_const)

/-- The inner products of the vectors with given coordinates in a chart vary continuously. -/
theorem continuousAt_form_chartInvFun (X : BO n) (v w : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun Y : BO n => RealInfinity.form ((chartInvFun X (Y, v)).2 : RealInfinity)
      ((chartInvFun X (Y, w)).2 : RealInfinity)) X :=
  ContinuousAt.comp (g := fun p : RealInfinity × RealInfinity => RealInfinity.form p.1 p.2)
    (f := fun Y : BO n => (((chartInvFun X (Y, v)).2 : RealInfinity),
      ((chartInvFun X (Y, w)).2 : RealInfinity)))
    RealInfinity.continuous_form.continuousAt
    ((continuousAt_chartInvFun X v).prodMk (continuousAt_chartInvFun X w))

/-- The vector with given coordinates in a chart. -/
theorem coe_chart_symm (X : BO n) {Y : BO n} (hY : Y ∈ chartBase X)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((chart X).symm Y v : RealInfinity) = (chartInvFun X (Y, v)).2 :=
  congrArg (fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (universalBundle n) =>
    (p.2 : RealInfinity)) ((chart X).mk_symm hY v)

/-- The inner products of the planes vary continuously. -/
instance isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (universalBundle n) := by
  refine ⟨fun X => innerSL ℝ, continuous_iff_continuousAt.2 fun X₀ => ?_, fun X v w => rfl⟩
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, continuousAt_clm_apply.2 fun v => continuousAt_clm_apply.2 fun w => ?_⟩
  refine (continuousAt_form_chartInvFun X₀ v w).congr ?_
  filter_upwards [(isOpen_chartBase X₀).mem_nhds (mem_chartBase_self X₀)] with Y hY
  rw [inCoordinates_apply_eq₂ hY hY (Set.mem_univ _), ← coe_chart_symm X₀ hY,
    ← coe_chart_symm X₀ hY]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  rfl

end BO.universalBundle

end
