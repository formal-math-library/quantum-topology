/-
The two ways of saying that orientations of tangent spaces are locally constant in charts.
-/
import Canon.Lemmas.Manifold.CoordChangeOrientation
import Canon.Manifold.Orientation
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Manifold orientations and the orientations of `Canon.Manifold.Orientation`

On a `C¹` manifold of finite dimension, a family of orientations of the tangent spaces is a
`ManifoldOrientation`, whose condition is on bases and the derivatives of extended charts, exactly
when it is a `Manifold.Orientation`, whose condition is on changes of coordinates of the tangent
bundle (`ManifoldOrientation.exists_toFun_eq_iff`).
-/

open Set Filter Module
open scoped Manifold Topology ContDiff

namespace ManifoldOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- At a point `y` of the domain of the preferred chart at `x`, the determinant, against a
basis `b`, of the images of a basis `b'` under the derivative of the extended chart at `x` is the
determinant of the images under the change of tangent coordinates. -/
theorem det_mfderiv_extChartAt {x y : M} (hy : y ∈ (chartAt H x).source)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) :
    (b.det fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (b' i)) =
      b.det (b'.map (Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hy)) := by
  congr 1
  funext i
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy]
  rfl

/-- An orientation of every tangent space is a manifold orientation exactly when it is an
orientation of the manifold in the sense of changes of tangent coordinates: the two conditions
say the same thing. -/
theorem exists_toFun_eq_iff (r : M → Orientation ℝ E (Fin (finrank ℝ E))) :
    (∃ o : ManifoldOrientation I M, o.toFun = r) ↔
      ∃ o : Manifold.Orientation I M, o.toFun = r := by
  constructor
  · rintro ⟨o, rfl⟩
    refine ⟨⟨o.toFun, fun x => ?_⟩, rfl⟩
    filter_upwards [o.eventually_det_pos x,
      (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hys
    refine ⟨(Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hys :
      E ≃ₗ[ℝ] E), fun _ => rfl, ?_⟩
    change Orientation.map _ (Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hys)
      (o.toFun y) = o.toFun x
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
    · have hs : Subsingleton E := finrank_zero_iff.1 h0
      have hM : y = x := by
        have : Subsingleton H := I.injective.subsingleton
        exact (chartAt H x).injOn hys (mem_chart_source H x) (Subsingleton.elim _ _)
      subst hM
      have he : Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hys =
          LinearEquiv.refl ℝ E := LinearEquiv.ext fun v => Subsingleton.elim _ _
      rw [he, Orientation.map_refl]
      rfl
    · have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 h0
      have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
      let b := (o.toFun x).someBasis hc
      let b' := (o.toFun y).someBasis hc
      have h := hy b b' ((o.toFun x).someBasis_orientation hc)
        ((o.toFun y).someBasis_orientation hc)
      rw [det_mfderiv_extChartAt hys] at h
      rw [← (o.toFun y).someBasis_orientation hc, ← Basis.orientation_map,
        ← (o.toFun x).someBasis_orientation hc]
      exact ((b.orientation_eq_iff_det_pos _).2 h).symm
  · rintro ⟨o, rfl⟩
    refine ⟨⟨o.toFun, fun x => ?_⟩, rfl⟩
    filter_upwards [o.locally_const x,
      (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y ⟨A, hA, hAo⟩ hys
    intro b b' hb hb'
    rw [det_mfderiv_extChartAt hys]
    refine (b.orientation_eq_iff_det_pos _).1 ?_
    rw [Basis.orientation_map, hb, hb']
    have he : A = Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hys :=
      LinearEquiv.ext hA
    rw [he] at hAo
    exact hAo.symm

end ManifoldOrientation
