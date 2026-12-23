/-
Links of Euclidean space in the thickened sphere, through the cut of the torus along a parallel.
Support for the tests on destabilisation along a vertical annulus.
-/
import Canon.Lemmas.Virtual.TorusCut
import Canon.Lemmas.Virtual.TorusLift
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneLift

/-!
# Classical links in the thickened torus destabilise to the sphere  A link of `ℝ³` is moved into the thickened torus by the map of
`Canon.Lemmas.Virtual.TorusLift`, which wraps the plane around the torus and misses one meridian
and one longitude.  The curve which it misses in the second factor, the parallel `w = -1` of the
meridian, is the curve of the cut of `Canon.Lemmas.Virtual.TorusCut`: cutting the torus along it
and capping gives the sphere.  So the link in the thickened torus is carried along by the cut to
a link in the thickened sphere, at the same levels.

There are two cuts, which differ by the reflection of the sphere in the plane of the equator; one
of them preserves orientation, from the standard orientation of the torus to that of the sphere,
and the other one reverses it.

* `sphereShadow`, `sphereLiftLink ε hε L`, `sphereLift ε hε L`: the link `L` of `ℝ³` moved into
  the thickened sphere by the cut with sign `ε`.
* `torusCut_spec`, `torusLift_cut_spec`: the conditions on the cut and on the two links which do
  not involve orientation, written out, so that they can be used where the notions themselves
  are not imported.
* `exists_reversesAt_torusCut`: one of the two cuts reverses orientation; the other one preserves
  it, by `exists_preservesAt_torusCut`.
* `exists_torusLift_gaussDiagram_writhe_one`: a knot in the thickened torus, over the
  figure-eight curve, with a Gauss diagram of writhe `1`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Virtual.Witnesses

variable {n : ℕ} {ε : ℝ}

/-! ### The shadow on the sphere -/

/-- The shadow in the torus of a link of `ℝ³` lies in the source of the cut: its second
coordinate `e^{i 2 arctan y}` is never `-1`. -/
theorem liftShadow_mem_source (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : liftShadow L i t ∈ (torusCut ε hε).source :=
  circleExp_ne_neg_one (abs_wrapAngle_lt _)

/-- The shadow in the torus of a link of `ℝ³` does not meet the parallel `w = -1` of the
meridian. -/
theorem liftShadow_notMem_carrier
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : liftShadow L i t ∉ torusParallelLink.carrier := by
  rw [carrier_torusParallelLink]
  exact circleExp_ne_neg_one (abs_wrapAngle_lt _)

/-- The shadow on the sphere of a component of a link in `ℝ³`: the image under the cut of its
shadow in the torus. -/
def sphereShadow (ε : ℝ) (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : S2 :=
  torusCut ε hε (liftShadow L i t)

/-- The shadow on the sphere is a smooth curve. -/
theorem contMDiff_sphereShadow (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (sphereShadow ε hε L i) :=
  (torusCut ε hε).contMDiffOn_toFun.comp_contMDiff (contMDiff_liftShadow L i)
    fun t => liftShadow_mem_source hε L i t

/-- Where the shadow in the torus has nonzero velocity, so has the shadow on the sphere: the cut
is a local diffeomorphism. -/
theorem mfderiv_sphereShadow_ne_zero (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) (h : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (liftShadow L i) t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (sphereShadow ε hε L i) t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hx := liftShadow_mem_source hε L i t
  have hg : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) (torusCut ε hε) (liftShadow L i t) :=
    (((torusCut ε hε).contMDiffOn_toFun).contMDiffAt
      ((torusCut ε hε).open_source.mem_nhds hx)).mdifferentiableAt hn
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (liftShadow L i) t :=
    ((contMDiff_liftShadow L i).mdifferentiable hn) t
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (sphereShadow ε hε L i) t =
      (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) (torusCut ε hε) (liftShadow L i t)).comp
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (liftShadow L i) t) :=
    mfderiv_comp t hg hf
  intro h0
  apply h
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) (torusCut ε hε) (liftShadow L i t)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (liftShadow L i) t v) = 0 := by
    have h2 := congrArg (fun A => A v) hcomp
    rw [h0] at h2
    exact h2.symm
  exact (bijective_mfderiv_torusCut hε hx).1 (h1.trans (map_zero _).symm)

/-! ### A link of Euclidean space in the thickened sphere -/

/-- A link of `ℝ³` moved into the thickened sphere: the link in the thickened torus, which does
not meet the thickened parallel `w = -1`, carried along by the cut of the torus along this
parallel.  The point `(x, y, z)` of the link goes to the point of the sphere at height
`ε arctan y / 2` over the point `e^{i 2 arctan x}` of the equator, at the level
`1/2 + arctan z / π`. -/
def sphereLiftLink (ε : ℝ) (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) n :=
  shadowLink (sphereShadow ε hε L) (fun i t => liftLevel (L i t 2))
    (contMDiff_sphereShadow hε L)
    (fun i => contMDiff_liftLevel_comp (contDiff_link_coord L i 2))
    (fun i t => by
      unfold sphereShadow liftShadow
      rw [L.periodic i t])
    (fun i t => by
      show liftLevel (L i (t + 2 * Real.pi) 2) = liftLevel (L i t 2)
      rw [L.periodic i t])
    (fun i t => (mfderiv_liftShadow_or_level_ne_zero L i t).imp
      (mfderiv_sphereShadow_ne_zero hε L i t) id)
    (fun _ _ _ _ h hh => L.injective (link_eq_of_liftShadow_eq L
      ((torusCut ε hε).injOn (liftShadow_mem_source hε L _ _) (liftShadow_mem_source hε L _ _) h)
      hh))

/-- A link of `ℝ³` with at least one component, moved into the thickened sphere with its
standard orientation. -/
def sphereLift (ε : ℝ) (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    SurfaceLink :=
  spherePair (sphereLiftLink ε hε L) (fun i t => liftLevel_mem_Ioo (L i t 2)) 0

/-! ### The cut -/

/-- The part of the conditions on a cut which does not involve orientation, for each of the two
cuts of the torus: the source is the complement of the parallel, and the target is the complement
of two disjoint smooth closed discs, the polar caps of the sphere. -/
theorem torusCut_spec (hε : |ε| = 1) :
    (torusCut ε hε).source = torusParallelLink.carrierᶜ ∧
      ∃ D₁ D₂ : Set S2,
        (∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
          Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
          d '' Metric.closedBall 0 1 = D₁) ∧
        (∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
          Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
          d '' Metric.closedBall 0 1 = D₂) ∧
        Disjoint D₁ D₂ ∧ (torusCut ε hε).target = (D₁ ∪ D₂)ᶜ := by
  have hpi : -1 < -(Real.pi / 4) := by linarith [Real.pi_lt_four]
  have hpi' : -(Real.pi / 4) < 1 := by linarith [Real.pi_pos]
  refine ⟨torusCut_source_eq hε, _, _, exists_disc_cap southPole hpi hpi',
    exists_disc_cap northPole hpi hpi', ?_, torusCut_target_eq hε⟩
  rw [Set.disjoint_left]
  intro y h1 h2
  have h1' : inner ℝ (southPole : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤
      -(Real.pi / 4) := h1
  have h2' : inner ℝ (northPole : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤
      -(Real.pi / 4) := h2
  rw [inner_southPole] at h1'
  rw [inner_northPole] at h2'
  linarith [Real.pi_pos]

/-- The cut reverses orientation at every point of its source as soon as it does so at the point
`(1, 1)`: its source is connected. -/
theorem reversesAt_torusCut_of_one (hε : |ε| = 1)
    (h₀ : Surface.torusOrientation.PreservesAt (-Manifold.sphereOrientation 2) (torusCut ε hε)
      (1, 1)) {x : Circle × Circle} (hx : x ∈ (torusCut ε hε).source) :
    Surface.torusOrientation.PreservesAt (-Manifold.sphereOrientation 2) (torusCut ε hε) x :=
  Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected (torusCut ε hε).open_source
    isPreconnected_torusCut_source ((torusCut ε hε).contMDiffOn_toFun.of_le (by simp))
    (fun _ hy => bijective_mfderiv_torusCut hε hy) (one_mem_torusCut_source hε) h₀ hx

/-- One of the two cuts reverses orientation, from the standard orientation of the torus to the
standard orientation of the sphere, at every point of its source. -/
theorem exists_reversesAt_torusCut :
    ∃ (ε : ℝ) (hε : |ε| = 1), ∀ x ∈ (torusCut ε hε).source,
      Surface.torusOrientation.PreservesAt (-Manifold.sphereOrientation 2) (torusCut ε hε) x := by
  have hx₀ := one_mem_torusCut_source abs_one
  rcases Manifold.Orientation.preservesAt_or_neg Surface.torusOrientation
    (Manifold.sphereOrientation 2) (bijective_mfderiv_torusCut abs_one hx₀) with h | h
  · have hε : |(-1 : ℝ)| = 1 := by simp
    refine ⟨-1, hε, fun x hx => reversesAt_torusCut_of_one hε ?_ hx⟩
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hι : Surface.torusOrientation.PreservesAt (-Surface.torusOrientation)
        (Torus.linMap 1 0 0 (-1)) (1, 1) :=
      Surface.reverses_torusOrientation_linMap (by norm_num) (1, 1)
    have hι1 : Torus.linMap 1 0 0 (-1) ((1 : Circle), (1 : Circle)) = (1, 1) := by
      simp [Torus.linMap]
    have h' : (-Surface.torusOrientation).PreservesAt (-Manifold.sphereOrientation 2)
        (torusCut 1 abs_one) (Torus.linMap 1 0 0 (-1) (1, 1)) := by
      rw [hι1]
      exact Manifold.Orientation.preservesAt_neg_neg_iff.2 h
    have hd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) (torusCut 1 abs_one)
        (Torus.linMap 1 0 0 (-1) (1, 1)) := by
      rw [hι1]
      exact (((torusCut 1 abs_one).contMDiffOn_toFun).contMDiffAt
        ((torusCut 1 abs_one).open_source.mem_nhds hx₀)).mdifferentiableAt hn
    have hcomp := h'.comp hι hd ((Torus.contMDiff_linMap 1 0 0 (-1)).mdifferentiableAt hn)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(torusCut 1 abs_one).open_source.mem_nhds hx₀] with p hp
    exact (cutMap_neg_one hp).symm
  · exact ⟨1, abs_one, fun x hx => reversesAt_torusCut_of_one abs_one h hx⟩

/-! ### The link of Euclidean space, cut -/

/-- A link of `ℝ³` in the thickened torus and the cut of the torus along the parallel `w = -1`,
for each of the two cuts.  The source of the cut is the complement of the parallel and its target
is the complement of two disjoint smooth closed discs; the projection of the link to the torus
lies in the source of the cut, that is, it does not meet the parallel; and the link in the
thickened sphere is the link in the thickened torus carried along by the cut, at the same levels
and with the same labels and parameters.  The orientations are not part of this statement. -/
theorem torusLift_cut_spec (hε : |ε| = 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ((torusCut ε hε).source = torusParallelLink.carrierᶜ ∧
      ∃ D₁ D₂ : Set S2,
        (∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
          Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
          d '' Metric.closedBall 0 1 = D₁) ∧
        (∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
          Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
          d '' Metric.closedBall 0 1 = D₂) ∧
        Disjoint D₁ D₂ ∧ (torusCut ε hε).target = (D₁ ∪ D₂)ᶜ) ∧
      (∀ i t, ((torusLift L).link i t).1 ∈ (torusCut ε hε).source) ∧
      (∀ i t, ((torusLift L).link i t).1 ∉ torusParallelLink.carrier) ∧
      ∀ i t, (sphereLift ε hε L).link i t =
        (torusCut ε hε ((torusLift L).link i t).1, ((torusLift L).link i t).2) :=
  ⟨torusCut_spec hε, fun i t => liftShadow_mem_source hε L i t,
    fun i t => liftShadow_notMem_carrier L i t, fun _ _ => rfl⟩

/-! ### A knot with a crossing in the thickened torus -/

/-- There is a knot of `ℝ³` whose image in the thickened torus has a Gauss diagram of writhe `1`:
a knot over the figure-eight curve, whose single crossing is positive.  The Gauss diagram is
written out as in `torusLift_gaussDiagram_iff`: the projection to the torus is regular, and the
arrows record its crossings, each running from the higher to the lower point, with sign `1`
exactly for a positive pair of projected tangent vectors. -/
theorem exists_torusLift_gaussDiagram_writhe_one :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (G : GaussDiagramB 1),
      ((torusLift L).IsRegular ∧
        ∃ (ends : Fin 1 → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
          (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
            (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
            (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
            (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
              ((torusLift L).proj i (θ (a, false)) = (torusLift L).proj j (θ (a, true)) ∧
                  (torusLift L).height j (θ (a, true)) <
                    (torusLift L).height i (θ (a, false))) ∧
                (G.sign a = 1 ↔
                  ∃ (w : TangentSpace (torusLift L).model ((torusLift L).proj i (θ (a, false)))
                      [⋀^Fin (finrank ℝ (torusLift L).E)]→ₗ[ℝ] ℝ) (hw : w ≠ 0),
                    (torusLift L).orientation.toFun ((torusLift L).proj i (θ (a, false))) =
                        rayOfNeZero ℝ w hw ∧
                      0 < w fun k => if (k : ℕ) = 0 then (torusLift L).tangent i (θ (a, false))
                        else (torusLift L).tangent j (θ (a, true)))) ∧
            ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
              ((torusLift L).proj i s = (torusLift L).proj j t ∧
                (torusLift L).height j t < (torusLift L).height i s) →
              ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧
                θ (a, true) = t) ∧
        G.writhe = 1 := by
  obtain ⟨L, hL⟩ := Diagram.Example.kinkPlane.exists_isProjectionOf
  obtain ⟨G, hG⟩ := Diagram.Example.kinkPlane.exists_gaussDiagram fun i s _ _ =>
    Diagram.Example.kinkPlane.localWrithe (Diagram.Example.kinkPlane i s) = 1
  refine ⟨L, G, (torusLift_gaussDiagram_iff L _ hL G).2 hG, ?_⟩
  rw [(Diagram.Example.kinkPlane.arrows_eq_crossingNumber_and_writhe_eq G hG).2]
  exact Diagram.Example.kinkPlane_writhe

end Virtual.Witnesses
