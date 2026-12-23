/-
Orientations of a manifold as sign functions with respect to an orientation of the model space.
-/
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Orientations and sign functions

Every tangent space of a manifold is the model vector space `E`.  With respect to a fixed
orientation `ω` of `E`, an orientation of a finite-dimensional manifold is therefore a sign at
each point, and the continuity condition in the definition of an orientation says that near each
point `x₀` the product of the signs at `x` and at `x₀` is the sign of the determinant of the
change of coordinates of the tangent bundle from the preferred chart at `x` to the preferred
chart at `x₀`.

## Main definitions and results

* `Manifold.det_tangentCoordChange_mul_det`, `Manifold.eventually_det_tangentCoordChange_mul_pos`:
  the determinant of the change of coordinates of the tangent bundle does not vanish and keeps
  its sign locally.
* `Manifold.Orientation.sign o ω x`: the sign of the orientation `o` at `x` with respect to `ω`.
* `Manifold.Orientation.eventually_sign_mul_det_pos`: the signs of an orientation satisfy the
  continuity condition.
* `Manifold.Orientation.exists_of_sign`: a real function on the manifold whose signs satisfy
  the continuity condition gives an orientation.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- The determinants of the two changes of coordinates of the tangent bundle between two
preferred charts are inverse to each other. -/
theorem det_tangentCoordChange_mul_det {x x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₀ : y ∈ (chartAt H x₀).source) :
    (tangentCoordChange I x₀ x y).det * (tangentCoordChange I x x₀ y).det = 1 := by
  have h : (tangentCoordChange I x₀ x y).comp (tangentCoordChange I x x₀ y) =
      ContinuousLinearMap.id ℝ E := by
    ext1 v
    have h1 : y ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source ∩ (extChartAt I x).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hy, hy₀⟩, hy⟩
    exact (tangentCoordChange_comp (I := I) (v := v) h1).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))
  have h2 := congrArg ContinuousLinearMap.det h
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h2

omit [FiniteDimensional ℝ E] in
/-- The determinant of the change of coordinates of the tangent bundle between two preferred
charts keeps its sign near each point of the two chart domains. -/
theorem eventually_det_tangentCoordChange_mul_pos {x x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₀ : y ∈ (chartAt H x₀).source) :
    ∀ᶠ y' in 𝓝 y, 0 < (tangentCoordChange I x x₀ y').det * (tangentCoordChange I x x₀ y).det := by
  have hmem : y ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source := by
    simp only [extChartAt_source]
    exact ⟨hy, hy₀⟩
  have hopen : IsOpen ((extChartAt I x).source ∩ (extChartAt I x₀).source) :=
    (isOpen_extChartAt_source x).inter (isOpen_extChartAt_source x₀)
  have hc : ContinuousAt (fun y' => (tangentCoordChange I x x₀ y').det *
      (tangentCoordChange I x x₀ y).det) y :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousOn_tangentCoordChange (I := I) x x₀).continuousAt
        (hopen.mem_nhds hmem))).mul continuousAt_const
  have hne : (tangentCoordChange I x x₀ y).det ≠ 0 :=
    right_ne_zero_of_mul_eq_one (det_tangentCoordChange_mul_det hy hy₀)
  exact hc.eventually (lt_mem_nhds (mul_self_pos.2 hne))

open Classical in
/-- The sign of the orientation `o` of a manifold at the point `x` with respect to the
orientation `ω` of the model vector space: `1` if the orientation of the tangent space at `x`,
which is the model vector space, is `ω`, and `-1` otherwise. -/
def Orientation.sign (o : Orientation I M) (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (x : M) : ℝ :=
  if @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun x) ω then 1 else -1

omit [FiniteDimensional ℝ E] in
/-- The sign of an orientation is `1` where it is the given orientation of the model space. -/
theorem Orientation.sign_of_eq {o : Orientation I M}
    {ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {x : M}
    (h : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun x) ω) : o.sign ω x = 1 :=
  if_pos h

omit [FiniteDimensional ℝ E] in
/-- The sign of an orientation is `-1` where it is not the given orientation of the model
space. -/
theorem Orientation.sign_of_ne {o : Orientation I M}
    {ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {x : M}
    (h : ¬ @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun x) ω) : o.sign ω x = -1 :=
  if_neg h

/-- **The signs of an orientation.**  Near each point `x₀`, the product of the signs of an
orientation at `x` and at `x₀` has the sign of the determinant of the change of coordinates of
the tangent bundle from the preferred chart at `x` to the preferred chart at `x₀`. -/
theorem Orientation.eventually_sign_mul_det_pos (o : Orientation I M)
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, 0 < o.sign ω x * o.sign ω x₀ * (tangentCoordChange I x x₀ x).det := by
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := by simp
  have hne : ω ≠ -ω := Module.Ray.ne_neg_self ω
  filter_upwards [o.locally_const x₀] with x hx
  obtain ⟨A, hA, hmap⟩ := hx
  let A' : E ≃ₗ[ℝ] E := A
  have hdet : LinearMap.det (A' : E →ₗ[ℝ] E) = (tangentCoordChange I x x₀ x).det :=
    congrArg LinearMap.det (LinearMap.ext hA)
  have hmap' : ∀ w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      o.toFun x = w → o.toFun x₀ = w' →
      _root_.Orientation.map (Fin (finrank ℝ E)) A' w = w' := fun w w' h1 h2 => by
    rw [← h1, ← h2]
    exact hmap
  have hpos : _root_.Orientation.map (Fin (finrank ℝ E)) A' ω = ω →
      0 < (tangentCoordChange I x x₀ x).det := fun h => by
    rw [← hdet]
    exact (_root_.Orientation.map_eq_iff_det_pos ω A' hcard).1 h
  have hneg : _root_.Orientation.map (Fin (finrank ℝ E)) A' ω = -ω →
      (tangentCoordChange I x x₀ x).det < 0 := fun h => by
    rw [← hdet]
    exact (_root_.Orientation.map_eq_neg_iff_det_neg ω A' hcard).1 h
  have hcases : ∀ w : _root_.Orientation ℝ E (Fin (finrank ℝ E)), w = ω ∨ w = -ω := fun w =>
    _root_.Orientation.eq_or_eq_neg w ω hcard
  rcases hcases (o.toFun x) with h1 | h1 <;> rcases hcases (o.toFun x₀) with h2 | h2
  · rw [Orientation.sign_of_eq h1, Orientation.sign_of_eq h2]
    have := hpos (hmap' ω ω h1 h2)
    linarith
  · rw [Orientation.sign_of_eq h1, Orientation.sign_of_ne (h2 ▸ fun h => hne h.symm)]
    have := hneg (hmap' ω (-ω) h1 h2)
    linarith
  · rw [Orientation.sign_of_ne (h1 ▸ fun h => hne h.symm), Orientation.sign_of_eq h2]
    have h3 := hmap' (-ω) ω h1 h2
    rw [_root_.Orientation.map_neg] at h3
    have h4 : _root_.Orientation.map (Fin (finrank ℝ E)) A' ω = -ω :=
      (neg_neg (_root_.Orientation.map (Fin (finrank ℝ E)) A' ω)).symm.trans
        (congrArg (fun w : _root_.Orientation ℝ E (Fin (finrank ℝ E)) => -w) h3)
    have := hneg h4
    linarith
  · rw [Orientation.sign_of_ne (h1 ▸ fun h => hne h.symm),
      Orientation.sign_of_ne (h2 ▸ fun h => hne h.symm)]
    have h3 := hmap' (-ω) (-ω) h1 h2
    rw [_root_.Orientation.map_neg] at h3
    have := hpos (neg_injective h3)
    linarith

/-- **An orientation from signs.**  Let `ε` be a real function on a finite-dimensional manifold
such that near each point `x₀` the product `ε x * ε x₀` has the sign of the determinant of the
change of coordinates of the tangent bundle from the preferred chart at `x` to the preferred
chart at `x₀`.  Then the manifold has an orientation which is the orientation `ω` of the model
vector space at the points where `ε` is positive and its opposite at the other points. -/
theorem Orientation.exists_of_sign (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (ε : M → ℝ)
    (h : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, 0 < ε x * ε x₀ * (tangentCoordChange I x x₀ x).det) :
    ∃ o : Orientation I M, ∀ x, o.toFun x = if 0 < ε x then ω else -ω := by
  classical
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := by simp
  refine ⟨⟨fun x => if 0 < ε x then ω else -ω, fun x₀ => ?_⟩, fun x => rfl⟩
  filter_upwards [h x₀, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)]
    with x hx hxs
  refine ⟨tangentCoordChangeEquiv hxs, fun v => rfl, ?_⟩
  let A' : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hxs
  have hdet : LinearMap.det (A' : E →ₗ[ℝ] E) = (tangentCoordChange I x x₀ x).det := rfl
  have hpos : 0 < (tangentCoordChange I x x₀ x).det →
      _root_.Orientation.map (Fin (finrank ℝ E)) A' ω = ω := fun h =>
    (_root_.Orientation.map_eq_iff_det_pos ω A' hcard).2 (by rwa [hdet])
  have hneg : (tangentCoordChange I x x₀ x).det < 0 →
      _root_.Orientation.map (Fin (finrank ℝ E)) A' ω = -ω := fun h =>
    (_root_.Orientation.map_eq_neg_iff_det_neg ω A' hcard).2 (by rwa [hdet])
  show _root_.Orientation.map (Fin (finrank ℝ E)) A' (if 0 < ε x then ω else -ω) =
    if 0 < ε x₀ then ω else -ω
  by_cases h1 : 0 < ε x <;> by_cases h2 : 0 < ε x₀
  · rw [if_pos h1, if_pos h2]
    exact hpos (by
      by_contra hd
      nlinarith [mul_pos h1 h2, not_lt.1 hd])
  · rw [if_pos h1, if_neg h2]
    exact hneg (by
      by_contra hd
      nlinarith [mul_nonneg h1.le (not_lt.1 hd), not_lt.1 h2])
  · rw [if_neg h1, if_pos h2, _root_.Orientation.map_neg, hneg (by
      by_contra hd
      nlinarith [mul_nonneg h2.le (not_lt.1 hd), not_lt.1 h1])]
    exact neg_neg ω
  · rw [if_neg h1, if_neg h2, _root_.Orientation.map_neg, hpos (by
      by_contra hd
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h1) (not_lt.1 h2), not_lt.1 hd])]

end Manifold
