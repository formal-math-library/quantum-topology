import Canon.Geometry.Manifold.Topological
import Canon.Lemmas.Checks.TopManifold.LastCoordinates
import Canon.Lemmas.TopManifold.Basic

/-!
# Topological manifolds with boundary, by charts onto open sets and onto the whole models

`TopManifold.IsTopologicalManifold` asks for charts onto open subsets of the Euclidean space or of
the half-space of the first coordinate, `Topology.IsManifoldWithBoundary` for neighbourhoods
homeomorphic to the whole Euclidean space or to the whole half-space of the last coordinate.  The
two notions agree in every dimension, and so do their boundaries.

## Main results

* `SharedLemmasB.isTopologicalManifold_iff_isManifoldWithBoundary`.
* `SharedLemmasB.boundary_eq_manifoldBoundary`.
-/

open Set Metric Topology TopManifold

namespace SharedLemmasB

variable {n : ℕ} {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]

/-- A homeomorphism from an open neighbourhood of a point onto a model is a chart. -/
theorem exists_chart_of_homeomorph {U : Set X} (hU : IsOpen U) (e : U ≃ₜ H) {x : X} (hx : x ∈ U) :
    ∃ Φ : OpenPartialHomeomorph X H, x ∈ Φ.source := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    e.toOpenPartialHomeomorph, ?_⟩
  simpa using hx

/-- A chart whose image contains a neighbourhood of the point that is homeomorphic to the model
restricts to a homeomorphism onto the whole model. -/
theorem exists_homeomorph_of_chart (Φ : OpenPartialHomeomorph X H) {x : X} (hx : x ∈ Φ.source)
    {B : Set H} (hB : IsOpen B) (hBx : Φ x ∈ B) (hBΦ : B ⊆ Φ.target) (e : B ≃ₜ H) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ H) := by
  let Ψ := Φ.trans (OpenPartialHomeomorph.ofSet B hB)
  have hΨ : Ψ.target = B := by
    simpa [Ψ] using hBΦ
  exact ⟨Ψ.source, Ψ.open_source, ⟨hx, hBx⟩,
    ⟨Ψ.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr hΨ).trans e)⟩⟩

/-- A ball is homeomorphic to the whole space. -/
noncomputable def ballHomeomorph (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ball c r ≃ₜ EuclideanSpace ℝ (Fin n) :=
  let e := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin n)) c r
  (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c hr).symm).trans
    (e.symm.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr
      (OpenPartialHomeomorph.univBall_source c r)).trans (Homeomorph.Set.univ _)))

/-- The homeomorphism of a ball around a point of the bounding hyperplane respects the
half-space. -/
theorem ballHomeomorph_nonneg_iff [NeZero n] {c : EuclideanSpace ℝ (Fin n)} (hc : c 0 = 0) {r : ℝ}
    (hr : 0 < r) (y : ball c r) : 0 ≤ ballHomeomorph c hr y 0 ↔ 0 ≤ y.1 0 := by
  obtain ⟨z, rfl⟩ := (ballHomeomorph c hr).symm.surjective y
  rw [Homeomorph.apply_symm_apply]
  have h : ((ballHomeomorph c hr).symm z).1 = r • (√(1 + ‖z‖ ^ 2))⁻¹ • z + c := by
    change OpenPartialHomeomorph.univBall c r z = _
    rw [OpenPartialHomeomorph.univBall, dif_pos hr]
    rfl
  have h1 : 0 < r * (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
  rw [h, PiLp.add_apply, hc, add_zero, smul_smul, PiLp.smul_apply, smul_eq_mul,
    mul_nonneg_iff_of_pos_left h1]

/-- A half-ball around a point of the bounding hyperplane is homeomorphic to the half-space. -/
noncomputable def halfBallHomeomorph [NeZero n] {c : EuclideanSpace ℝ (Fin n)} (hc : c 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    ((fun y : EuclideanHalfSpace n => y.1) ⁻¹' ball c r) ≃ₜ EuclideanHalfSpace n where
  toFun y := ⟨ballHomeomorph c hr ⟨y.1.1, y.2⟩, (ballHomeomorph_nonneg_iff hc hr _).2 y.1.2⟩
  invFun z := ⟨⟨((ballHomeomorph c hr).symm z.1).1, by
    rw [← ballHomeomorph_nonneg_iff hc hr, Homeomorph.apply_symm_apply]
    exact z.2⟩, ((ballHomeomorph c hr).symm z.1).2⟩
  left_inv y := Subtype.ext (Subtype.ext (by simp))
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The half-spaces of the last and of the first coordinate. -/
noncomputable def halfSpaceHomeomorph (m : ℕ) :
    upperHalfSpace (m + 1) ≃ₜ EuclideanHalfSpace (m + 1) :=
  (Checks.TopManifold.reverse (m + 1)).subtype fun y => by
    rw [Checks.TopManifold.reverse_apply_zero]
    refine ⟨fun h => h _ rfl, fun h i hi => ?_⟩
    rwa [show i = Fin.last m from Fin.ext (by simpa using hi)]

/-- **The two notions of a topological manifold with boundary agree.** -/
theorem isTopologicalManifold_iff_isManifoldWithBoundary :
    TopManifold.IsTopologicalManifold n X ↔ Topology.IsManifoldWithBoundary n X := by
  constructor
  · refine fun h => ⟨h.2.1, h.1, fun x => ?_⟩
    rcases h.2.2 x with ⟨Φ, hx⟩ | ⟨_, Φ, hx, h0⟩
    · obtain ⟨r, hr, hrΦ⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
      obtain ⟨U, hU, hxU, e⟩ := exists_homeomorph_of_chart Φ hx isOpen_ball (mem_ball_self hr) hrΦ
        (ballHomeomorph (Φ x) hr)
      exact ⟨U, hU, hxU, .inl e⟩
    · obtain ⟨V, hV, hVΦ⟩ := isOpen_induced_iff.1 Φ.open_target
      obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV (Φ x).1 (hVΦ.ge (Φ.map_source hx))
      obtain ⟨U, hU, hxU, ⟨e⟩⟩ := exists_homeomorph_of_chart Φ hx
        (isOpen_ball.preimage continuous_subtype_val) (mem_ball_self hr)
        ((preimage_mono hrV).trans hVΦ.le) (halfBallHomeomorph h0 hr)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      exact ⟨U, hU, hxU, .inr ⟨e.trans (halfSpaceHomeomorph m).symm⟩⟩
  · refine fun h => ⟨h.secondCountableTopology, h.t2Space, fun x => ?_⟩
    obtain ⟨U, hU, hx, he⟩ := h.exists_homeomorph x
    rcases he with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact .inl (exists_chart_of_homeomorph hU e hx)
    · rcases n with _ | m
      · have h0 : upperHalfSpace 0 = univ := eq_univ_of_forall fun _ i => i.elim0
        exact .inl (exists_chart_of_homeomorph hU
          (e.trans ((Homeomorph.setCongr h0).trans (Homeomorph.Set.univ _))) hx)
      · obtain ⟨Φ, hΦ⟩ := exists_chart_of_homeomorph hU (e.trans (halfSpaceHomeomorph m)) hx
        exact (exists_chart_of_mem_source Φ hΦ).imp_right fun h => ⟨inferInstance, h⟩

/-- **The boundaries agree**: the points with a chart onto a half-space that takes them to the
hyperplane are those without a Euclidean neighbourhood. -/
theorem boundary_eq_manifoldBoundary [NeZero n] (h : TopManifold.IsTopologicalManifold n X) :
    TopManifold.boundary n X = Topology.manifoldBoundary n X := by
  ext x
  rw [h.mem_boundary_iff x]
  refine not_congr ⟨fun ⟨Φ, hx⟩ => ?_, fun ⟨U, hU, hx, ⟨e⟩⟩ => exists_chart_of_homeomorph hU e hx⟩
  obtain ⟨r, hr, hrΦ⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  exact exists_homeomorph_of_chart Φ hx isOpen_ball (mem_ball_self hr) hrΦ
    (ballHomeomorph (Φ x) hr)

end SharedLemmasB
