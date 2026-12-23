import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Topology.Covering.Quotient

/-!
# The half-turn manifold

The quotient of the three-torus `ℝ³ / ℤ³` by the half turn `(x, y, z) ↦ (x + 1/2, -y, -z)`, a
fixed point free involution: a compact flat three-manifold, covered by `ℝ³`, whose tangent frames
turn by a half turn about the first axis along the loop in the first direction.  Its preferred
charts are local sections of the covering projection from `ℝ³`, so its changes of coordinates
are translations and screw motions, and everything on it can be computed on `ℝ³` or on the
torus.

## Main definitions

* `Manifold.FlatTorus.halfTurn`: the half turn of the three-torus.
* `Manifold.HalfTurn`: the half-turn manifold, compact and Hausdorff, with instances
  `ChartedSpace (EuclideanSpace ℝ (Fin 3))` and `IsManifold (𝓡 3) n`.
* `Manifold.HalfTurn.mk`, `Manifold.HalfTurn.proj`: the projections from the torus and from
  `ℝ³`; `Manifold.HalfTurn.rot`, `Manifold.HalfTurn.screw`: the rotation by a half turn about the
  first axis and the screw motion of `ℝ³` covering the half turn.
* `Manifold.HalfTurn.metric`, `Manifold.HalfTurn.orientation`: the flat Riemannian metric and the
  standard orientation.
* `Manifold.HalfTurn.pullback η`, `Manifold.HalfTurn.toTorus η`: the pull-backs to `ℝ³` and to
  the torus of a differential form `η` on the half-turn manifold.

## Main results

* `Manifold.HalfTurn.isLocalDiffeomorph_proj`: the projection from `ℝ³` is a local
  diffeomorphism.
* `Manifold.HalfTurn.isDeckLinear_tangentCoordChange`,
  `Manifold.HalfTurn.isDeckLinear_mfderiv_proj`: the changes of coordinates of tangent vectors,
  and the differential of the projection, are the identity or the rotation by a half turn.
* `Manifold.HalfTurn.isSmoothForm_iff`, `Manifold.HalfTurn.pullback_extDeriv`: a form is smooth
  if and only if its pull-back to `ℝ³` is, and the exterior derivative commutes with the
  pull-back.
* `Manifold.HalfTurn.pullback_toTorus_screw`: the pull-back to the torus of a form is invariant
  under the half turn.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The half turn of the three-torus: the map `(x, y, z) ↦ (x + 1/2, -y, -z)`, a screw motion
along the first circle.  It is an involution without fixed points. -/
def halfTurn (q : FlatTorus 3) : FlatTorus 3 :=
  fun i => if i = 0 then q i + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else -q i

/-- The half turn is an involution. -/
theorem halfTurn_halfTurn (q : FlatTorus 3) : halfTurn (halfTurn q) = q := by
  funext i
  by_cases h : i = 0
  · have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_add]
      norm_num
    simp only [halfTurn, h, if_true]
    rw [add_assoc, h1, add_zero]
  · simp [halfTurn, h]

/-- The half turn has no fixed point. -/
theorem halfTurn_ne (q : FlatTorus 3) : halfTurn q ≠ q := by
  intro h
  have h0 := congrFun h 0
  simp only [halfTurn, if_true] at h0
  have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := add_eq_left.mp h0
  rw [AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℝ) = 1 := by
      simp only [zsmul_eq_mul, mul_one] at hn
      linarith
    exact_mod_cast this
  omega

/-- The half turn is continuous. -/
theorem continuous_halfTurn : Continuous halfTurn := by
  change Continuous (fun q : UnitAddTorus (Fin 3) => (fun i : Fin 3 =>
    if i = 0 then q i + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else -q i : UnitAddTorus (Fin 3)))
  refine continuous_pi fun i => ?_
  by_cases h : i = 0
  · simp only [h, if_true]
    exact (continuous_apply 0).add continuous_const
  · simp only [h, if_false]
    exact (continuous_apply i).neg

/-- The action of the group `ℤ / 2` on the three-torus in which the non-zero element acts by
the half turn. -/
@[reducible] def halfTurnAction : AddAction (ZMod 2) (FlatTorus 3) where
  vadd u q := if u = 0 then q else halfTurn q
  zero_vadd q := if_pos rfl
  add_vadd u v q := by
    change (if u + v = 0 then q else halfTurn q) =
      if u = 0 then (if v = 0 then q else halfTurn q)
      else halfTurn (if v = 0 then q else halfTurn q)
    have h2 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl <;>
      simp [halfTurn_halfTurn, h11, h10]

attribute [local instance] halfTurnAction

/-- The action of `0` is trivial and that of `1` is the half turn. -/
theorem halfTurnAction_vadd (u : ZMod 2) (q : FlatTorus 3) :
    u +ᵥ q = if u = 0 then q else halfTurn q :=
  rfl

/-- The group `ℤ / 2` acts on the three-torus by homeomorphisms. -/
theorem continuousConstVAdd_halfTurnAction : ContinuousConstVAdd (ZMod 2) (FlatTorus 3) :=
  ⟨fun u => by
    by_cases h : u = 0
    · simp only [halfTurnAction_vadd, h, if_true]
      exact continuous_id
    · simp only [halfTurnAction_vadd, h, if_false]
      exact continuous_halfTurn⟩

/-- The action of `ℤ / 2` on the three-torus is free. -/
theorem isCancelVAdd_halfTurnAction : IsCancelVAdd (ZMod 2) (FlatTorus 3) where
  left_cancel' u q q' h := by
    have := congrArg (-u +ᵥ ·) h
    simpa using this
  right_cancel' u v q h := by
    rw [halfTurnAction_vadd, halfTurnAction_vadd] at h
    have h2 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl
    · rfl
    · simp only [if_true, h10, if_false] at h
      exact absurd h.symm (halfTurn_ne q)
    · simp only [if_true, h10, if_false] at h
      exact absurd h (halfTurn_ne q)
    · rfl

end FlatTorus

attribute [local instance] FlatTorus.halfTurnAction FlatTorus.continuousConstVAdd_halfTurnAction
  FlatTorus.isCancelVAdd_halfTurnAction

/-- The half-turn manifold: the quotient of the three-torus `ℝ³ / ℤ³` by the half turn
`(x, y, z) ↦ (x + 1/2, -y, -z)`, a compact flat three-manifold. -/
def HalfTurn : Type := AddAction.orbitRel.Quotient (ZMod 2) (FlatTorus 3)

namespace HalfTurn

instance : TopologicalSpace HalfTurn :=
  inferInstanceAs (TopologicalSpace (AddAction.orbitRel.Quotient (ZMod 2) (FlatTorus 3)))

instance : CompactSpace HalfTurn :=
  inferInstanceAs (CompactSpace (Quotient (AddAction.orbitRel (ZMod 2) (FlatTorus 3))))

instance : T2Space HalfTurn :=
  inferInstanceAs (T2Space (Quotient (AddAction.orbitRel (ZMod 2) (FlatTorus 3))))

/-- The projection of the three-torus onto the half-turn manifold. -/
def mk (q : FlatTorus 3) : HalfTurn := Quotient.mk (AddAction.orbitRel (ZMod 2) (FlatTorus 3)) q

/-- The projection of the three-torus onto the half-turn manifold is surjective. -/
theorem mk_surjective : Function.Surjective mk :=
  Quotient.mk_surjective

/-- Two points of the torus have the same image in the half-turn manifold exactly when they
are equal or exchanged by the half turn. -/
theorem mk_eq_mk_iff {q q' : FlatTorus 3} :
    mk q = mk q' ↔ q' = q ∨ q' = FlatTorus.halfTurn q := by
  refine (Quotient.eq'' (s₁ := AddAction.orbitRel (ZMod 2) (FlatTorus 3))).trans ?_
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [FlatTorus.halfTurnAction_vadd] at hu
    by_cases h : u = 0
    · left
      simpa [h] using hu
    · right
      have h1 : FlatTorus.halfTurn q' = q := by simpa [h] using hu
      rw [← h1, FlatTorus.halfTurn_halfTurn]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      rw [FlatTorus.halfTurnAction_vadd]
      simp [FlatTorus.halfTurn_halfTurn]

/-- The half turn does not change the image in the half-turn manifold. -/
theorem mk_halfTurn (q : FlatTorus 3) : mk (FlatTorus.halfTurn q) = mk q :=
  (mk_eq_mk_iff.mpr (Or.inr rfl)).symm

/-- The projection of the three-torus onto the half-turn manifold is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph mk :=
  (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd (G := ZMod 2)
    (E := FlatTorus 3)).isCoveringMap.isLocalHomeomorph

/-- The rotation of `ℝ³` by a half turn about the first axis, `(x, y, z) ↦ (x, -y, -z)`, as a
linear isometry. -/
def rot : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- The coordinates of the rotated vector. -/
theorem rot_apply (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rot z i = if i = 0 then z i else -z i := by
  change (if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (z i) = _
  split_ifs <;> rfl

/-- The rotation by a half turn is an involution. -/
theorem rot_rot (z : EuclideanSpace ℝ (Fin 3)) : rot (rot z) = z := by
  ext i
  rw [rot_apply, rot_apply]
  split_ifs <;> simp

/-- The screw motion of `ℝ³` which covers the half turn of the torus:
`(x, y, z) ↦ (x + 1/2, -y, -z)`. -/
def screw (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rot z + EuclideanSpace.single 0 (1 / 2 : ℝ)

/-- The screw motion covers the half turn of the torus. -/
theorem proj_screw (z : EuclideanSpace ℝ (Fin 3)) :
    FlatTorus.proj (screw z) = FlatTorus.halfTurn (FlatTorus.proj z) := by
  funext i
  change (((rot z + EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 3)) i : ℝ) :
    AddCircle (1 : ℝ)) = if i = 0 then (z i : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
      else -(z i : AddCircle (1 : ℝ))
  by_cases h : i = 0
  · subst h
    simp [rot_apply]
  · simp [rot_apply, h]

/-- The covering projection of `ℝ³` onto the half-turn manifold. -/
def proj (z : EuclideanSpace ℝ (Fin 3)) : HalfTurn := mk (FlatTorus.proj z)

/-- A section of the covering projection. -/
def lift (Q : HalfTurn) : EuclideanSpace ℝ (Fin 3) := FlatTorus.lift (Quotient.out Q)

/-- The section `lift` is a right inverse of the covering projection. -/
theorem proj_lift (Q : HalfTurn) : proj (lift Q) = Q := by
  rw [proj, lift, FlatTorus.proj_lift]
  exact Quotient.out_eq Q

/-- The covering projection of `ℝ³` onto the half-turn manifold is surjective. -/
theorem proj_surjective : Function.Surjective proj :=
  fun Q => ⟨lift Q, proj_lift Q⟩

/-- The covering projection of `ℝ³` onto the half-turn manifold is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  isLocalHomeomorph_mk.comp FlatTorus.isLocalHomeomorph_proj

/-- The covering projection is invariant under the screw motion. -/
theorem proj_screw_eq (z : EuclideanSpace ℝ (Fin 3)) : proj (screw z) = proj z := by
  rw [proj, proj_screw, mk_halfTurn, proj]

/-- Two points of `ℝ³` have the same image in the half-turn manifold exactly when they have the
same image in the torus, or the second has the same image in the torus as the first moved by the
screw motion. -/
theorem proj_eq_proj_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    proj x = proj y ↔
      FlatTorus.proj y = FlatTorus.proj x ∨ FlatTorus.proj y = FlatTorus.proj (screw x) := by
  rw [proj, proj, mk_eq_mk_iff, proj_screw]

/-- The coordinates of the image of a point under the screw motion. -/
theorem screw_apply (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    screw z i = if i = 0 then z i + 1 / 2 else -z i := by
  change rot z i + (EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)) i = _
  rw [rot_apply]
  by_cases h : i = 0
  · subst h
    simp
  · simp [h]

/-- Two points `x` and `y` of `ℝ³` have the same image in the half-turn manifold exactly when
`y - x` has integer coordinates, or `y - (x₀ + 1/2, -x₁, -x₂)` has. -/
theorem proj_eq_proj_iff_exists {x y : EuclideanSpace ℝ (Fin 3)} :
    proj x = proj y ↔ (∀ i, ∃ n : ℤ, y i - x i = n) ∨
      ((∃ n : ℤ, y 0 - x 0 - 1 / 2 = n) ∧ (∃ n : ℤ, y 1 + x 1 = n) ∧ ∃ n : ℤ, y 2 + x 2 = n) := by
  rw [proj_eq_proj_iff, eq_comm (a := FlatTorus.proj y), eq_comm (a := FlatTorus.proj y),
    FlatTorus.proj_eq_proj_iff, FlatTorus.proj_eq_proj_iff]
  refine or_congr Iff.rfl ⟨fun h => ⟨?_, ?_, ?_⟩, fun h i => ?_⟩
  · obtain ⟨n, hn⟩ := h 0
    exact ⟨n, by rw [← hn, screw_apply]; simp; ring⟩
  · obtain ⟨n, hn⟩ := h 1
    exact ⟨n, by rw [← hn, screw_apply]; simp⟩
  · obtain ⟨n, hn⟩ := h 2
    exact ⟨n, by rw [← hn, screw_apply]; simp⟩
  · fin_cases i
    · obtain ⟨n, hn⟩ := h.1
      exact ⟨n, by rw [← hn, screw_apply]; simp; ring⟩
    · obtain ⟨n, hn⟩ := h.2.1
      exact ⟨n, by rw [← hn, screw_apply]; simp⟩
    · obtain ⟨n, hn⟩ := h.2.2
      exact ⟨n, by rw [← hn, screw_apply]; simp⟩

/-- The linear parts of the symmetries of the covering projection: the identity and the rotation
by a half turn about the first axis. -/
def IsDeckLinear (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∨
    L = (rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

/-- Two points of `ℝ³` with the same image in the half-turn manifold are exchanged by an affine
isometry, a translation or a screw motion, which commutes with the projection. -/
theorem exists_deck {x y : EuclideanSpace ℝ (Fin 3)} (h : proj x = proj y) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), IsDeckLinear L ∧
      ∀ z : EuclideanSpace ℝ (Fin 3), proj (y + L (z - x)) = proj z := by
  rcases proj_eq_proj_iff.mp h with h1 | h1
  · refine ⟨_, Or.inl rfl, fun z => ?_⟩
    have h2 := FlatTorus.exists_translation h1.symm z
    change mk (FlatTorus.proj _) = mk (FlatTorus.proj z)
    rw [← h2]
    congr 2
    simp only [ContinuousLinearMap.coe_id', id_eq]
    abel
  · refine ⟨_, Or.inr rfl, fun z => ?_⟩
    have h2 := FlatTorus.exists_translation h1.symm (screw z)
    rw [← proj_screw_eq z]
    change mk (FlatTorus.proj _) = mk (FlatTorus.proj (screw z))
    rw [← h2]
    congr 2
    change y + rot (z - x) = rot z + EuclideanSpace.single 0 (1 / 2 : ℝ) +
      (y - (rot x + EuclideanSpace.single 0 (1 / 2 : ℝ)))
    rw [map_sub]
    abel

/-- The charts of the half-turn manifold: the local sections of the covering projection from
`ℝ³`. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) HalfTurn :=
  isLocalHomeomorph_proj.chartedSpaceOfRightInverse proj_lift

/-- The points of a fibre of the covering projection are exchanged by smooth maps commuting with
the projection. -/
theorem exists_contMDiffAt_deck (n : WithTop ℕ∞) (x y : EuclideanSpace ℝ (Fin 3))
    (h : proj x = proj y) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffAt (𝓡 3) (𝓡 3) n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, proj (φ z) = proj z := by
  obtain ⟨L, -, hL⟩ := exists_deck h
  refine ⟨fun z => y + L (z - x), ?_, by simp, Eventually.of_forall hL⟩
  exact (contDiff_const.add
    (L.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff.contMDiffAt

/-- The half-turn manifold is a manifold of every class of differentiability: its changes of
coordinates are translations and screw motions. -/
instance (n : WithTop ℕ∞) : IsManifold (𝓡 3) n HalfTurn :=
  isLocalHomeomorph_proj.isManifold_chartedSpaceOfRightInverse proj_lift
    (exists_contMDiffAt_deck n)

/-- The covering projection of `ℝ³` onto the half-turn manifold is smooth. -/
theorem contMDiff_proj (n : WithTop ℕ∞) : ContMDiff (𝓡 3) (𝓡 3) n proj :=
  isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse proj_lift rfl
    (exists_contMDiffAt_deck n)

/-- The covering projection of `ℝ³` onto the half-turn manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (n : WithTop ℕ∞) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) n proj :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_of_chartedSpaceOfRightInverse proj_lift rfl
    (exists_contMDiffAt_deck n)

/-- The covering projection of `ℝ³` onto the half-turn manifold is continuous. -/
theorem continuous_proj : Continuous proj :=
  isLocalHomeomorph_proj.continuous

/-- The preferred chart of the half-turn manifold at `Q` is the local section of the covering
projection through the representative `lift Q`. -/
theorem chartAt_eq (Q : HalfTurn) :
    chartAt (EuclideanSpace ℝ (Fin 3)) Q =
      (isLocalHomeomorph_proj.localInverseAt (lift Q)).trans
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3))) :=
  rfl

/-- The inverse of every preferred chart of the half-turn manifold is the covering projection. -/
theorem extChartAt_symm_apply (Q : HalfTurn) (z : EuclideanSpace ℝ (Fin 3)) :
    (extChartAt (𝓡 3) Q).symm z = proj z := by
  simp only [extChartAt, chartAt_eq, mfld_simps]
  rw [isLocalHomeomorph_proj.localInverseAt_symm]

/-- The covering projection undoes every preferred chart of the half-turn manifold. -/
theorem proj_extChartAt (Q : HalfTurn) {Q' : HalfTurn}
    (h : Q' ∈ (extChartAt (𝓡 3) Q).source) : proj (extChartAt (𝓡 3) Q Q') = Q' := by
  rw [← extChartAt_symm_apply Q]
  exact (extChartAt (𝓡 3) Q).left_inv h

/-- Near a point `w₀` whose image lies in the domain of the preferred chart at `Q`, that chart
composed with the covering projection is an affine isometry: a translation or a screw motion. -/
theorem eventually_extChartAt_proj (Q : HalfTurn) {w₀ : EuclideanSpace ℝ (Fin 3)}
    (h : proj w₀ ∈ (extChartAt (𝓡 3) Q).source) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), IsDeckLinear L ∧
      ∀ᶠ w in 𝓝 w₀, extChartAt (𝓡 3) Q (proj w) = extChartAt (𝓡 3) Q (proj w₀) + L (w - w₀) := by
  have hs : proj w₀ ∈ (isLocalHomeomorph_proj.localInverseAt (lift Q)).source := by
    simpa only [extChartAt, chartAt_eq, mfld_simps] using h
  have hc : ∀ z : HalfTurn,
      extChartAt (𝓡 3) Q z = isLocalHomeomorph_proj.localInverseAt (lift Q) z := by
    intro z
    simp only [extChartAt, chartAt_eq, mfld_simps]
  obtain ⟨L, hL, hdeck⟩ := exists_deck (x := w₀)
    (y := isLocalHomeomorph_proj.localInverseAt (lift Q) (proj w₀))
    (isLocalHomeomorph_proj.apply_localInverseAt_of_mem hs).symm
  refine ⟨L, hL, ?_⟩
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := w₀)
    (y := isLocalHomeomorph_proj.localInverseAt (lift Q) (proj w₀))
    (φ := fun w => isLocalHomeomorph_proj.localInverseAt (lift Q) (proj w₀) + L (w - w₀))
    (continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))).continuousAt
    (by simp) (Eventually.of_forall hdeck)
    ((isLocalHomeomorph_proj.localInverseAt (lift Q)).map_source hs)
  filter_upwards [key] with w hw
  rw [hc, hc, hw]

/-- Near a point `w₀` whose image lies in the domain of the preferred chart at `Q`, that chart
composed with the covering projection has for derivative the identity or the rotation by a half
turn. -/
theorem exists_hasFDerivAt_extChartAt_proj (Q : HalfTurn) {w₀ : EuclideanSpace ℝ (Fin 3)}
    (h : proj w₀ ∈ (extChartAt (𝓡 3) Q).source) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), IsDeckLinear L ∧
      HasFDerivAt (fun w => extChartAt (𝓡 3) Q (proj w)) L w₀ := by
  obtain ⟨L, hL, hev⟩ := eventually_extChartAt_proj Q h
  refine ⟨L, hL, HasFDerivAt.congr_of_eventuallyEq ?_ hev⟩
  exact (L.hasFDerivAt.comp w₀ ((hasFDerivAt_id w₀).sub_const w₀)).const_add _

/-- The changes of coordinates between the preferred charts of the half-turn manifold are
translations and screw motions, so their derivatives are the identity or the rotation by a half
turn. -/
theorem isDeckLinear_tangentCoordChange {x y z : HalfTurn}
    (hx : z ∈ (extChartAt (𝓡 3) x).source) (hy : z ∈ (extChartAt (𝓡 3) y).source) :
    IsDeckLinear (tangentCoordChange (𝓡 3) x y z) := by
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hp : proj (extChartAt (𝓡 3) x z) = z := proj_extChartAt x hx
  obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_extChartAt_proj y (w₀ := extChartAt (𝓡 3) x z)
    (by rw [hp]; exact hy)
  have hfun : (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm) =
      fun w => extChartAt (𝓡 3) y (proj w) := by
    funext w
    rw [Function.comp_apply, extChartAt_symm_apply]
  rw [hfun, hd.fderiv]
  exact hL

/-- The derivative of the change of coordinates between two preferred charts of the half-turn
manifold is the identity or the rotation by a half turn. -/
theorem isDeckLinear_fderiv_chart_transition {x y z : HalfTurn}
    (hx : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    (hy : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :
    IsDeckLinear (fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin 3)) y ∘
      (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm) (chartAt (EuclideanSpace ℝ (Fin 3)) x z)) := by
  have h := isDeckLinear_tangentCoordChange (x := x) (y := y) (z := z) (by simpa using hx)
    (by simpa using hy)
  rw [tangentCoordChange_def] at h
  simpa only [mfld_simps, fderivWithin_univ] using h

/-- In the preferred charts the covering projection is a translation or a screw motion near
every point, so its differential is the identity or the rotation by a half turn. -/
theorem isDeckLinear_mfderiv_proj (z : EuclideanSpace ℝ (Fin 3)) :
    IsDeckLinear (mfderiv (𝓡 3) (𝓡 3) proj z) := by
  have hz : proj z ∈ (extChartAt (𝓡 3) (proj z)).source := mem_extChartAt_source (proj z)
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) proj z :=
    (contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have h1 : mfderiv (𝓡 3) (𝓡 3) proj z =
      fderivWithin ℝ (extChartAt (𝓡 3) (proj z) ∘ proj) (range (𝓡 3)) z := hd.mfderiv
  obtain ⟨L, hL, hder⟩ := exists_hasFDerivAt_extChartAt_proj (proj z) (w₀ := z) hz
  rw [h1, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfun : (extChartAt (𝓡 3) (proj z) ∘ proj) = fun w => extChartAt (𝓡 3) (proj z) (proj w) :=
    rfl
  rw [hfun, hder.fderiv]
  exact hL

/-- The identity and the rotation by a half turn fix the first coordinate. -/
theorem IsDeckLinear.apply_zero {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : IsDeckLinear L) (v : EuclideanSpace ℝ (Fin 3)) : L v 0 = v 0 := by
  rcases hL with rfl | rfl
  · rfl
  · exact (rot_apply v 0).trans (if_pos rfl)

/-- The identity and the rotation by a half turn are involutions. -/
theorem IsDeckLinear.apply_apply {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : IsDeckLinear L) (v : EuclideanSpace ℝ (Fin 3)) : L (L v) = v := by
  rcases hL with rfl | rfl
  · rfl
  · exact rot_rot v

/-- The identity and the rotation by a half turn preserve the inner product. -/
theorem IsDeckLinear.inner_map_map {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : IsDeckLinear L) (v w : EuclideanSpace ℝ (Fin 3)) : inner ℝ (L v) (L w) = inner ℝ v w := by
  rcases hL with rfl | rfl
  · rfl
  · exact rot.inner_map_map v w

/-- The rotation by a half turn about the first axis has determinant one. -/
theorem det_rot : LinearMap.det (rot.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, rot_apply]

/-- The rotation by a half turn about the first axis preserves every orientation of `ℝ³`. -/
theorem map_rot_orientation (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) rot.toLinearEquiv o =
      o :=
  (_root_.Orientation.map_eq_iff_det_pos o _ (by simp)).mpr (by rw [det_rot]; exact one_pos)

section Metric

open Bundle

set_option backward.isDefEq.respectTransparency false in
/-- The flat Riemannian metric of the half-turn manifold: on every tangent space, which is
`ℝ³`, it is the Euclidean inner product.  The covering projection is a local isometry from
`ℝ³`. -/
def metric : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun Q : HalfTurn => TangentSpace (𝓡 3) Q) where
  inner _ := FlatTorus.innerForm 3
  symm _ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).symm 0
  pos _ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).pos 0
  isVonNBounded _ :=
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).isVonNBounded 0
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := FlatTorus.innerForm 3)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy]
    exact (isDeckLinear_fderiv_chart_transition hy (mem_chart_source _ y)).inner_map_map v w

/-- The flat metric is the Euclidean inner product on every tangent space. -/
theorem metric_inner (Q : HalfTurn) (v w : EuclideanSpace ℝ (Fin 3)) :
    metric.inner Q v w = inner ℝ v w :=
  rfl

/-- The standard orientation of the half-turn manifold: every tangent space, which is `ℝ³`,
carries the orientation of the standard basis, so that the covering projection from `ℝ³` with
its standard orientation preserves orientation. -/
def orientation : Orientation (𝓡 3) HalfTurn where
  toFun _ := (Orientation.euclidean 3).toFun 0
  locally_const x₀ := by
    filter_upwards [(extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with x hx
    rcases isDeckLinear_tangentCoordChange (mem_extChartAt_source x) hx with h | h
    · refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fun v => ?_, ?_⟩
      · rw [h]
        rfl
      · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
          (M := EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) _
    · refine ⟨rot.toLinearEquiv, fun v => ?_, ?_⟩
      · rw [h]
        rfl
      · exact map_rot_orientation _

/-- The standard orientation of the half-turn manifold is, on every tangent space, the standard
orientation of `ℝ³`. -/
theorem orientation_toFun (Q : HalfTurn) (z : EuclideanSpace ℝ (Fin 3)) :
    orientation.toFun Q = (Orientation.euclidean 3).toFun z :=
  rfl

end Metric

/-- The differential of the covering projection at the image of a point under a symmetry `φ` of
the projection, composed with the derivative of `φ`, is the differential at the point. -/
theorem mfderiv_proj_comp {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : HasFDerivAt φ D x) (h : ∀ w, proj (φ w) = proj w) :
    (mfderiv (𝓡 3) (𝓡 3) proj (φ x)).comp D = mfderiv (𝓡 3) (𝓡 3) proj x := by
  have hcomp : proj ∘ φ = proj := funext h
  have hp : MDifferentiableAt (𝓡 3) (𝓡 3) proj (φ x) :=
    (contMDiff_proj 1 (φ x)).mdifferentiableAt one_ne_zero
  have hφ' : MDifferentiableAt (𝓡 3) (𝓡 3) φ x := hφ.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp x hp hφ'
  rw [hcomp, mfderiv_eq_fderiv, hφ.fderiv] at h1
  exact h1.symm

/-- The differential of the covering projection is the same at two points with the same image
in the torus. -/
theorem mfderiv_proj_eq_of_proj_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h : FlatTorus.proj x = FlatTorus.proj y) :
    (mfderiv (𝓡 3) (𝓡 3) proj x :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) proj y := by
  have h1 := mfderiv_proj_comp (φ := fun w => w + (y - x))
    (D := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (x := x)
    ((hasFDerivAt_id x).add_const (y - x)) (fun w => by
      change mk (FlatTorus.proj (w + (y - x))) = mk (FlatTorus.proj w)
      rw [FlatTorus.exists_translation h w])
  rw [add_sub_cancel] at h1
  exact h1.symm

/-- The differential of the covering projection at the image of a point under the screw motion,
composed with the rotation by a half turn, is the differential at the point. -/
theorem mfderiv_proj_screw (z : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) proj (screw z)).comp
        (rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) proj z :=
  mfderiv_proj_comp (φ := screw)
    ((rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)).hasFDerivAt.add_const _) proj_screw_eq

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pull-back to `ℝ³` of a differential form on the half-turn manifold along the covering
projection: its value at `z` is the value of the form at the image of `z`, composed with the
differential of the projection, which is the identity or the rotation by a half turn. -/
def pullback (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V :=
  Manifold.pullback (𝓡 3) (𝓡 3) proj η

/-- The value of the pull-back at `z`. -/
theorem pullback_apply (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V)
    (z : EuclideanSpace ℝ (Fin 3)) :
    pullback η z = (η (proj z)).compContinuousLinearMap (mfderiv (𝓡 3) (𝓡 3) proj z) :=
  rfl

/-- The pull-back of the zero form is zero. -/
theorem pullback_zero :
    pullback (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) = 0 :=
  Manifold.pullback_zero proj

/-- The pull-back of forms is additive. -/
theorem pullback_add (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    pullback (η + η') = pullback η + pullback η' :=
  Manifold.pullback_add proj η η'

/-- The pull-back of forms commutes with subtraction. -/
theorem pullback_sub (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    pullback (η - η') = pullback η - pullback η' := by
  funext z
  ext v
  rfl

/-- The pull-back of forms commutes with multiplication by real numbers. -/
theorem pullback_smul (c : ℝ) (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    pullback (c • η) = c • pullback η :=
  Manifold.pullback_smul proj c η

/-- A form on the half-turn manifold is determined by its pull-back. -/
theorem pullback_injective : Function.Injective
    (pullback : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) → _) := by
  intro η η' h
  funext Q
  obtain ⟨z, rfl⟩ := proj_surjective Q
  ext w
  have hL := isDeckLinear_mfderiv_proj z
  have h1 := DFunLike.congr_fun (congrFun h z) (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (w i))
  have h2 : (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (mfderiv (𝓡 3) (𝓡 3) proj z (w i))) = w :=
    funext fun i => hL.apply_apply (w i)
  change η (proj z) (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (mfderiv (𝓡 3) (𝓡 3) proj z (w i))) =
    η' (proj z) (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (mfderiv (𝓡 3) (𝓡 3) proj z (w i))) at h1
  rw [h2] at h1
  exact h1

/-- The value of a form at the image of `z` is the value of its pull-back at `z` on the images
of the vectors under the differential of the projection, an involution. -/
theorem apply_eq_pullback_apply (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V)
    (z : EuclideanSpace ℝ (Fin 3)) (w : Fin k → EuclideanSpace ℝ (Fin 3)) :
    η (proj z) w = pullback η z (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (w i)) := by
  have h2 : (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (mfderiv (𝓡 3) (𝓡 3) proj z (w i))) = w :=
    funext fun i => (isDeckLinear_mfderiv_proj z).apply_apply (w i)
  change η (proj z) w =
    η (proj z) (fun i => mfderiv (𝓡 3) (𝓡 3) proj z (mfderiv (𝓡 3) (𝓡 3) proj z (w i)))
  rw [h2]

/-- A form on the half-turn manifold is smooth if and only if its pull-back to `ℝ³` is a smooth
map. -/
theorem isSmoothForm_iff (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm (𝓡 3) η ↔ ContDiff ℝ ∞ (pullback η) := by
  rw [← isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := k)]
  exact ⟨fun h => h.pullback (contMDiff_proj ∞),
    fun h => isSmoothForm_of_pullback le_rfl (isLocalDiffeomorph_proj ∞) proj_surjective h⟩

/-- The exterior derivative commutes with the pull-back to `ℝ³`: the pull-back of `dη` is the
exterior derivative, in the sense of Mathlib, of the pull-back of `η`. -/
theorem pullback_extDeriv {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm (𝓡 3) η) :
    pullback (Manifold.extDeriv (𝓡 3) η) = _root_.extDeriv (pullback η) := by
  exact (extDeriv_pullback hη (contMDiff_proj ∞)).symm.trans
    (extDeriv_self (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := k) (pullback η))

/-- The pull-back of a form on the half-turn manifold takes the same value at two points of
`ℝ³` with the same image in the torus. -/
theorem pullback_eq_of_proj_eq (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V)
    {x y : EuclideanSpace ℝ (Fin 3)} (h : FlatTorus.proj x = FlatTorus.proj y) :
    pullback η x = pullback η y := by
  have key : ∀ Q Q' : HalfTurn, Q = Q' →
      ∀ L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), L = L' →
      ((η Q).compContinuousLinearMap L : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V) =
        (η Q').compContinuousLinearMap L' := by
    rintro Q _ rfl L _ rfl
    rfl
  exact key _ _ (congrArg mk h) _ _ (mfderiv_proj_eq_of_proj_eq h)

/-- The pull-back of a form on the half-turn manifold is invariant under the screw motion: its
value at the image of `z`, composed with the rotation by a half turn, is its value at `z`. -/
theorem pullback_screw (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (pullback η (screw z)).compContinuousLinearMap
        (rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      pullback η z := by
  have key : ∀ Q Q' : HalfTurn, Q = Q' →
      ∀ L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), L = L' →
      ((η Q).compContinuousLinearMap L : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V) =
        (η Q').compContinuousLinearMap L' := by
    rintro Q _ rfl L _ rfl
    rfl
  exact key _ _ (proj_screw_eq z) _ _ (mfderiv_proj_screw z)

/-- The pull-back to the three-torus of a differential form on the half-turn manifold along the
double cover: the form on the torus with the same pull-back to `ℝ³`. -/
def toTorus (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin k]→L[ℝ] V :=
  fun q => pullback η (FlatTorus.lift q)

/-- A form on the half-turn manifold and its pull-back to the torus have the same pull-back to
`ℝ³`. -/
theorem pullback_toTorus (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    FlatTorus.pullback (toTorus η) = pullback η := by
  funext z
  exact pullback_eq_of_proj_eq η (FlatTorus.proj_lift (FlatTorus.proj z))

/-- The value of the pull-back to the torus at the image of `z` is the value at `z` of the
pull-back to `ℝ³`. -/
theorem toTorus_apply_proj (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V)
    (z : EuclideanSpace ℝ (Fin 3)) : toTorus η (FlatTorus.proj z) = pullback η z :=
  congrFun (pullback_toTorus η) z

/-- The pull-back to the torus of the zero form is zero. -/
theorem toTorus_zero :
    toTorus (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) = 0 := by
  funext q
  exact congrFun pullback_zero _

/-- The pull-back to the torus is additive. -/
theorem toTorus_add (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    toTorus (η + η') = toTorus η + toTorus η' := by
  funext q
  exact congrFun (pullback_add η η') _

/-- The pull-back to the torus commutes with subtraction. -/
theorem toTorus_sub (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    toTorus (η - η') = toTorus η - toTorus η' := by
  funext q
  exact congrFun (pullback_sub η η') _

/-- The pull-back to the torus commutes with multiplication by real numbers. -/
theorem toTorus_smul (c : ℝ) (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    toTorus (c • η) = c • toTorus η := by
  funext q
  exact congrFun (pullback_smul c η) _

/-- A form on the half-turn manifold is determined by its pull-back to the torus. -/
theorem toTorus_injective : Function.Injective
    (toTorus : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) → _) := by
  intro η η' h
  apply pullback_injective
  rw [← pullback_toTorus, ← pullback_toTorus, h]

/-- A form on the half-turn manifold is smooth if and only if its pull-back to the torus is. -/
theorem isSmoothForm_toTorus_iff (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm (𝓡 3) (toTorus η) ↔ IsSmoothForm (𝓡 3) η := by
  rw [FlatTorus.isSmoothForm_iff, isSmoothForm_iff, pullback_toTorus]

/-- The exterior derivative commutes with the pull-back to the torus. -/
theorem toTorus_extDeriv {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm (𝓡 3) η) :
    toTorus (Manifold.extDeriv (𝓡 3) η) = Manifold.extDeriv (𝓡 3) (toTorus η) := by
  apply FlatTorus.pullback_injective
  rw [pullback_toTorus, pullback_extDeriv hη, FlatTorus.pullback_extDeriv, pullback_toTorus]

/-- The pull-back to the torus of a form on the half-turn manifold is invariant under the half
turn: its pull-back to `ℝ³` at the image of `z` under the screw motion, composed with the
rotation by a half turn, is its pull-back to `ℝ³` at `z`. -/
theorem pullback_toTorus_screw (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (FlatTorus.pullback (toTorus η) (screw z)).compContinuousLinearMap
        (rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      FlatTorus.pullback (toTorus η) z := by
  rw [pullback_toTorus]
  exact pullback_screw η z

end Forms

end HalfTurn

end Manifold
