import Canon.Lemmas.Triangulation.StrictDifferential

/-!
# Curves whose barycentric coordinates move with constant velocity

In a triangulated manifold the barycentric coordinates of a point can be moved with any constant
velocity of sum zero that changes only non-zero coordinates.  A function of class `C¹` is
differentiable along such a curve when the triangulation is of class `C¹`.

## Main results

* `TriangulationB.exists_curve`: the curves.
* `TriangulationB.hasDerivAt_of_forall_eventually`: derivatives along them.
-/

open Set Filter Topology Metric AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {x : M} {c : Fin T.numVertices → ℝ}

/-- A point is determined by its barycentric coordinates. -/
theorem injective_coordinates : Function.Injective (coordinates T) := fun _ _ h =>
  T.toHomeomorph.symm.injective (Subtype.ext h)

/-- Points with nearly the same barycentric coordinates are near each other. -/
theorem exists_forall_norm_coordinates_sub_lt {x : M} {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ β > 0, ∀ y, ‖coordinates T y - coordinates T x‖ < β → y ∈ W := by
  have h := T.toHomeomorph.continuous.tendsto (T.toHomeomorph.symm x)
  rw [T.toHomeomorph.apply_symm_apply] at h
  obtain ⟨β, hβ, hball⟩ := Metric.mem_nhds_iff.1 (h hW)
  refine ⟨β, hβ, fun y hy => ?_⟩
  have : T.toHomeomorph.symm y ∈ ball (T.toHomeomorph.symm x) β := by
    rwa [mem_ball, Subtype.dist_eq, dist_eq_norm]
  simpa using hball this

/-- The coordinates of a point can be moved with a constant velocity that changes only coordinates
which do not vanish. -/
theorem exists_curve (hc : ∀ v, coordinates T x v = 0 → c v = 0) (hsum : ∑ v, c v = 0) :
    ∃ γ : ℝ → M, ∀ᶠ a in 𝓝 0, coordinates T (γ a) = coordinates T x + a • c := by
  obtain ⟨s, hs, hx⟩ := exists_coordinates_mem (T := T) x
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ v, 0 ≤ coordinates T x v + (a • c) v :=
    eventually_all.2 fun v => by
      by_cases hv : coordinates T x v = 0
      · exact Eventually.of_forall fun a => by simp [hv, hc v hv]
      · exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
          |>.eventually_const_lt (by simpa using (hx.1.1 v).lt_of_ne' hv)).mono
            fun a ha => le_of_lt ha
  have hpt : ∀ a : ℝ, ∃ y, (∀ v, 0 ≤ coordinates T x v + (a • c) v) →
      coordinates T y = coordinates T x + a • c := fun a => by
    by_cases ha : ∀ v, 0 ≤ coordinates T x v + (a • c) v
    · obtain ⟨y, hy⟩ := exists_coordinates_eq hs (add_mem_closedFace hx (v := a • c)
        (fun v hv => by simp [hc v (hx.2 v hv)]) (by simp [← Finset.mul_sum, hsum]) fun v _ => ha v)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h ha⟩
  choose γ hγ using hpt
  exact ⟨γ, hev.mono fun a ha => hγ a ha⟩

variable {γ : ℝ → M}

/-- A curve with the coordinates of `x` at time zero starts at `x`. -/
theorem eq_of_eventually_coordinates
    (hγ : ∀ᶠ a in 𝓝 (0 : ℝ), coordinates T (γ a) = coordinates T x + a • c) : γ 0 = x :=
  injective_coordinates (by simpa using hγ.self_of_nhds)

/-- A curve whose coordinates move with constant velocity is continuous at time zero. -/
theorem tendsto_of_eventually_coordinates
    (hγ : ∀ᶠ a in 𝓝 (0 : ℝ), coordinates T (γ a) = coordinates T x + a • c) :
    Tendsto γ (𝓝 0) (𝓝 x) := fun W hW => by
  obtain ⟨β, hβ, h⟩ := exists_forall_norm_coordinates_sub_lt (T := T) hW
  have h1 : Tendsto (fun a : ℝ => ‖a • c‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => ‖a • c‖ := by fun_prop
    simpa using this.tendsto 0
  have h2 : ∀ᶠ a in 𝓝 (0 : ℝ), γ a ∈ W := by
    filter_upwards [hγ, h1.eventually_lt_const hβ] with a ha ha'
    exact h _ (by rwa [ha, add_sub_cancel_left])
  exact h2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : M → F}

/-- If the differences of `h` near `x` are approximated by a vector in the direction `c`, with an
error up to `η`, then the derivative of `h` in this direction is within `η` of this vector. -/
theorem norm_sub_le_of_eventually {d w : F} {η : ℝ} (hη : 0 ≤ η)
    (hγ : ∀ᶠ a in 𝓝 (0 : ℝ), coordinates T (γ a) = coordinates T x + a • c)
    (hd : HasDerivAt (fun a => h (γ a)) d 0)
    (hw : ∀ᶠ a in 𝓝 (0 : ℝ), ‖h (γ a) - h x - a • w‖ ≤ η * ‖a • c‖) :
    ‖d - w‖ ≤ η * ‖c‖ := by
  have h1 : HasDerivAt (fun a : ℝ => h (γ a) - a • w) (d - (1 : ℝ) • w) 0 :=
    hd.sub ((hasDerivAt_id (0 : ℝ)).smul_const w)
  rw [one_smul] at h1
  refine h1.le_of_lip' (by positivity) ?_
  filter_upwards [hw] with a ha
  rw [eq_of_eventually_coordinates hγ, zero_smul, sub_zero, sub_zero, sub_right_comm]
  exact ha.trans_eq (by rw [norm_smul]; ring)

/-- A function that is strictly differentiable along the triangulation is differentiable along the
curves whose coordinates move with constant velocity. -/
theorem hasDerivAt_of_forall_eventually {L : (Fin T.numVertices → ℝ) →L[ℝ] F}
    (hL : ∀ ε > 0, ∀ᶠ p in 𝓝 (x, x),
      (∀ v, coordinates T x v = 0 → coordinates T p.1 v = coordinates T p.2 v) →
        ‖h p.1 - h p.2 - L (coordinates T p.1 - coordinates T p.2)‖ ≤
          ε * ‖coordinates T p.1 - coordinates T p.2‖)
    (hc : ∀ v, coordinates T x v = 0 → c v = 0)
    (hγ : ∀ᶠ a in 𝓝 (0 : ℝ), coordinates T (γ a) = coordinates T x + a • c) :
    HasDerivAt (fun a => h (γ a)) (L c) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h0 : 0 < ε / (‖c‖ + 1) := by positivity
  have h1 : Tendsto (fun a => (γ a, x)) (𝓝 0) (𝓝 (x, x)) :=
    (tendsto_of_eventually_coordinates hγ).prodMk_nhds tendsto_const_nhds
  filter_upwards [hγ, h1.eventually (hL _ h0)] with a ha ha'
  have h2 := ha' fun v hv => by simp [ha, hc v hv]
  rw [ha, add_sub_cancel_left, map_smul] at h2
  rw [eq_of_eventually_coordinates hγ, sub_zero]
  refine h2.trans ?_
  rw [norm_smul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg a, norm_nonneg c, mul_nonneg hε.le (norm_nonneg a)]

end TriangulationB
