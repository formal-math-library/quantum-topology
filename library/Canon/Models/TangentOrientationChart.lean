import Canon.Manifold.Orientation
import Canon.Models.TangentOrientationDichotomy

/-!
# Tangent orientations and orientations read in charts

`TangentOrientation I M m` asks that the orientations of the tangent spaces be locally constant
against continuous frames; `Manifold.Orientation I M` asks that the derivatives of the changes of
coordinates carry the orientation at nearby points to the orientation at the point. For a model
space of finite dimension `m` the two say the same:

* `TangentOrientation.toChartOrientation`, `TangentOrientation.ofChartOrientation`: the passage in
  the two directions, with the same orientations of the tangent spaces;
* `TangentOrientation.exists_toFun_eq_iff_orientation`: a field of orientations of the tangent
  spaces belongs to a tangent orientation exactly when it belongs to an orientation read in charts;
* `TangentOrientation.preserves_toChartOrientation_iff`: `Manifold.Orientation.Preserves` is
  `TangentOrientation.IsPreservedBy` together with invertibility of the derivative at every point.
-/

open Set Topology Module Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TangentOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- Near a point `x₀` a tangent orientation is constant in the chart at `x₀`: the derivative of
the change of coordinates from the chart at a nearby point `y` to the chart at `x₀` carries the
orientation at `y` to the orientation at `x₀`. -/
theorem eventually_map_tangentCoordChange (o : TangentOrientation I M (finrank ℝ E)) (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, ∃ A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I y x₀ y v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (o.toFun y) = o.toFun x₀ := by
  let c : Basis (Fin (finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  obtain ⟨ε, hε, h⟩ := eventually_orientation_eq_iff o x₀ c
  have hS : (chartAt H x₀).source ∈ 𝓝 x₀ :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have h0 := h.self_of_nhds
  filter_upwards [h, hS] with y hy hyS
  let A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀ :=
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hyS).toLinearEquiv
  have hA' : ∀ v, A v = (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y v :=
    fun v => congrFun
      ((trivializationAt E (TangentSpace I) x₀).coe_continuousLinearEquivAt_eq (R := ℝ) hyS) v
  have hA : ∀ v, A v = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v := fun v => (hA' v).trans
    (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt hyS) v)
  refine ⟨A, fun v => ?_, ?_⟩
  · exact (hA' v).trans
      (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hyS) v)
  · let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) := c.map A.symm
    have key : b.orientation = o.toFun y ↔ (b.map A).orientation = o.toFun x₀ := by
      rw [(hy b).2, (h0 (b.map A)).2]
      have h1 : (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ ((b.map A) i)) =
          fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (b i) := funext fun i => by
        rw [mfderiv_extChartAt_self, Basis.map_apply, hA]
        rfl
      rw [h1]
    rcases eq_or_eq_neg_basis b (o.toFun y) with h1 | h1
    · rw [h1, ← Basis.orientation_map]
      exact key.1 h1.symm
    · rw [h1, Orientation.map_neg, ← Basis.orientation_map]
      have h2 : (b.map A).orientation ≠ o.toFun x₀ := fun h2 =>
        Module.Ray.ne_neg_self _ ((key.2 h2).trans h1)
      exact ((eq_or_eq_neg_basis (b.map A) (o.toFun x₀)).resolve_left (Ne.symm h2)).symm

/-- A tangent orientation of full rank, as an orientation in the sense of charts
(`Manifold.Orientation`): the same orientations of the tangent spaces. -/
def toChartOrientation (o : TangentOrientation I M (finrank ℝ E)) : Manifold.Orientation I M where
  toFun := o.toFun
  locally_const := eventually_map_tangentCoordChange o

/-- An orientation in the sense of charts, as a tangent orientation: the same orientations of the
tangent spaces; near `x₀` the frame is the constant frame of the chart at `x₀`. -/
def ofChartOrientation (o : Manifold.Orientation I M) : TangentOrientation I M (finrank ℝ E) where
  toFun := o.toFun
  exists_frame x₀ := by
    classical
    let c : Basis (Fin (finrank ℝ E)) ℝ E := Module.finBasis ℝ E
    let e := trivializationAt E (TangentSpace I) x₀
    have hS : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
    refine ⟨_, Filter.inter_mem hS (o.locally_const x₀),
      fun i y => ⟨y, e.symm y (c i)⟩, fun i => ?_,
      decide ((c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀)).orientation = o.toFun x₀),
      fun y hy => ?_⟩
    · have h1 : ContinuousOn (fun z : M × E => TotalSpace.mk' E z.1 (e.symm z.1 z.2))
          (e.baseSet ×ˢ univ) := e.continuousOn_symm
      exact (h1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => ⟨hy.1, mem_univ _⟩)
    · obtain ⟨hyS, A, hA, hAo⟩ := hy
      let B : TangentSpace I y ≃ₗ[ℝ] E := (e.continuousLinearEquivAt ℝ y hyS).toLinearEquiv
      let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) := c.map B.symm
      have hb : ∀ i, b i = e.symm y (c i) := fun i =>
        (congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hyS) (c i)).trans
          (e.symmL_apply (R := ℝ) hyS (c i))
      have hAB : ∀ v, A v = B v := fun v => by
        rw [hA]
        exact ((congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hyS) v).trans
          (DFunLike.congr_fun
            (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hyS) v)).symm
      have hmap : b.map A = (c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀)) :=
        Basis.eq_of_apply_eq fun i => by
          rw [Basis.map_apply, hAB]
          exact B.apply_symm_apply (c i)
      refine ⟨b, fun i => ⟨rfl, hb i⟩, ?_⟩
      rw [decide_eq_true_iff, ← hmap, Basis.orientation_map, ← hAo]
      exact (Orientation.map (Fin (finrank ℝ E)) A).injective.eq_iff.symm

/-- The orientations of the tangent spaces that make up a tangent orientation of full rank are
exactly those that make up an orientation in the sense of charts. -/
theorem exists_toFun_eq_iff_orientation
    (r : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    (∃ o : TangentOrientation I M (finrank ℝ E), o.toFun = r) ↔
      ∃ o' : Manifold.Orientation I M, o'.toFun = r :=
  ⟨fun ⟨o, h⟩ => ⟨o.toChartOrientation, h⟩, fun ⟨o', h⟩ => ⟨ofChartOrientation o', h⟩⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- A map preserves two orientations in the sense of charts (`Manifold.Orientation.Preserves`)
exactly when it preserves them as tangent orientations and its derivative is everywhere a linear
isomorphism. -/
theorem preserves_toChartOrientation_iff (o : TangentOrientation I M (finrank ℝ E))
    (o' : TangentOrientation I N (finrank ℝ E)) (f : M → N) :
    o.toChartOrientation.Preserves o'.toChartOrientation f ↔
      o.IsPreservedBy o' f ∧ ∀ x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x),
        ∀ v, A v = mfderiv I I f x v := by
  have hre : ∀ (x : M) (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x)),
      Orientation.reindex ℝ (TangentSpace I (f x)) (finCongr A.finrank_eq)
        (Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) =
      Orientation.map (Fin (finrank ℝ E)) A (o.toFun x) := fun x A =>
    DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ) (M := TangentSpace I (f x))
      (ι := Fin (finrank ℝ E))) _
  rw [isPreservedBy_iff_map]
  constructor
  · intro hP
    refine ⟨fun x A hA => ?_, fun x => ?_⟩
    · obtain ⟨A', hA', h⟩ := hP x
      obtain rfl : A' = A := LinearEquiv.ext fun v => (hA' v).trans (hA v).symm
      exact (hre x A').symm.trans h
    · obtain ⟨A, hA, -⟩ := hP x
      exact ⟨A, hA⟩
  · rintro ⟨h1, h2⟩ x
    obtain ⟨A, hA⟩ := h2 x
    exact ⟨A, hA, (hre x A).trans (h1 x A hA)⟩

end TangentOrientation
