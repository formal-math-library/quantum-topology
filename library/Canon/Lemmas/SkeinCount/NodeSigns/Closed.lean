/-
A sphere and a torus that pass the Lagrangian.
-/
import Canon.Lemmas.BareCurves.SignFacts
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign
import Canon.Lemmas.SkeinCount.NodeSigns.NodedParts

/-!
# Closed curves that pass the Lagrangian

While the almost complex structure moves, an interior point of a rigid holomorphic curve may pass
the Lagrangian threefold.  Then curves with a hole at this point branch off, on one side of this
time.  In an adequate perturbation scheme their weight is that of the curve up to a sign, which
depends on the direction of the passage and on the side alone (*Skeins on branes*, p. 25).

The signs `SkeinCount.HasSign` are not such weights: for a closed component of genus `g` there is a
further sign `(-1) ^ (g - 1)`, so a sphere and a torus that pass in the same direction have no
common rule.  If closed components of genus `g` count with `(-1) ^ (g - 1)` times their sign, then
there is one rule for all curves.

## Main results

* `SkeinsOnBranes.NodeSigns.Passage.eventually_hasSign`: the signs of the curves with a hole.
* `SkeinsOnBranes.NodeSigns.not_exists_rule`: the case of a sphere and a torus.
* `SkeinsOnBranes.NodeSigns.Passage.eventually_closedSign_mul`: the rule for all curves.

This file contains a structure for lemmas only.
-/

open AlgebraicTopology BareCurves Filter Manifold FurtherProofs.OoguriVafa Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes.NodeSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}

/-- **A passage.**  The curve `u` of the sign `σ` is rigid and holomorphic for the structure `J t₀`
and moves by `w` with the structures `J t`.  At the time `t₀` its interior point `p` passes the
threefold in the direction `f`: if a tangent vector of `u` at `p` is `x + J y`, and the velocity of
`p` is `x' + J z`, then `x`, `y`, `z` are a frame of the sign `f`.  The curves `B` with a hole at
`p` are holomorphic and live on the side `ε` of this time. -/
structure Passage (i : M → X) (s : SpinStructureB o p₀) (u : BareMap (range i)) (σ f ε : ℤˣ) where
  /-- The almost complex structures. -/
  J : ℝ → EndoField E X
  /-- The time of the passage. -/
  t₀ : ℝ
  isSmoothFamily : IsSmoothFamily J t₀
  eventually_isTamed : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
    η.IsLagrangianEmbedding (𝓡 3) i
  eventually_exists_volume : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω
  isHolomorphic : u.IsHolomorphic fun _ => J t₀
  injective : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)
  hasSign : HasSign (J t₀) u.toFun i s σ
  /-- The motion of the curve. -/
  w : ℝ → u.carrier → X
  isMotion : IsMotion J t₀ u w
  isElliptic : IsElliptic E t₀ u w
  /-- The point that passes the threefold. -/
  p : u.carrier
  mem_interior : p ∈ (𝓡∂ 2).interior u.carrier
  exists_frame : ∃ (m : M) (x y x' z : EuclideanSpace ℝ (Fin 3)), i m = u.toFun p ∧
    (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) =
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) +
        (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y)) ∧
    velocity E (fun t => w t p) t₀ = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x') +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m z)) ∧
    HasFrameSign o m x y z f
  /-- The curves with a hole. -/
  B : Hole J i t₀ u
  eventually_isHolomorphic : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J (B.time r)
  pos : 0 < (ε : ℝ) * deriv B.time 0

variable {s : SpinStructureB o p₀} {u v : BareMap (range i)} {σ τ f ε : ℤˣ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] in
/-- The hole opens at the interior point of the curve on the threefold. -/
theorem disc_zero_eq {J : ℝ → EndoField E X} {t₀ : ℝ} {w : ℝ → u.carrier → X}
    (h : IsElliptic E t₀ u w) (B : Hole J i t₀ u) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).interior u.carrier) (hpL : u.toFun p ∈ range i) : B.disc 0 = p := by
  obtain ⟨-, q, -, hq, -⟩ := h
  have h0 : (0 : ℂ) ∈ Metric.ball 0 B.radius := Metric.mem_ball_self B.radius_pos
  have h1 := B.path_disc 0 (Metric.mem_ball_self (pow_pos B.radius_pos 2)) 0 h0 (by simp)
  rw [B.path_zero] at h1
  rw [(hq p hp).1 hpL]
  refine (hq _ (B.disc_mem_interior 0 h0)).1
    ((B.isFlatChart.mem_range_iff _ h1.1).2 fun j => ?_)
  fin_cases j <;> simp [h1.2]

/-- The hole opens at the point that passes the threefold. -/
theorem Passage.disc_zero (P : Passage (E := E) i s u σ f ε) : P.B.disc 0 = P.p :=
  let ⟨m, _, _, _, _, hm, _⟩ := P.exists_frame
  disc_zero_eq P.isElliptic P.B P.mem_interior ⟨m, hm⟩

/-- **Curves with a hole** at a point of the curve `u` of the sign `σ` have the sign `-(σ f ε)`, and
`-((-1) ^ (g - 1) σ f ε)` if the point lies on a closed component of genus `g`. -/
theorem Passage.eventually_hasSign [T2Space X] (P : Passage (E := E) i s u σ f ε) :
    ∀ᶠ r in 𝓝[>] 0, HasSign (P.J (P.B.time r)) (P.B.curve r).toFun i s
      (-(closedSign P.p * σ * f * ε)) := by
  obtain ⟨m, x, y, x', z, hm, hx, hz, hf⟩ := P.exists_frame
  have hc : HasHoleSign (P.J P.t₀) i o P.t₀ u P.w (closedSign P.p * f) :=
    ⟨P.p, P.mem_interior, m, x, y, x', z, hm, hx, hz, by
      rwa [← mul_assoc, Int.units_mul_self, one_mul]⟩
  refine (Supplements.eventually_hasSign_hole P.isSmoothFamily P.eventually_isTamed
    P.eventually_exists_volume P.isHolomorphic P.injective P.hasSign P.isMotion P.isElliptic hc P.B
    P.eventually_isHolomorphic P.pos).mono fun r hr => ?_
  convert hr using 2
  ac_rfl

/-- **One rule for all curves.**  Count each closed component of genus `g` with `(-1) ^ (g - 1)`.
Then the weight of the curves with a hole is `-(f ε)` times that of `u`. -/
theorem Passage.eventually_closedSign_mul [T2Space X] (P : Passage (E := E) i s u σ f ε) :
    ∀ᶠ r in 𝓝[>] 0, ∃ τ, HasSign (P.J (P.B.time r)) (P.B.curve r).toFun i s τ ∧
      IsTotalCount.closedSign (P.B.curve r) * τ = -(f * ε) * (IsTotalCount.closedSign u * σ) := by
  have hr : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (P.B.radius ^ 2) := Ioo_mem_nhdsGT (pow_pos P.B.radius_pos 2)
  filter_upwards [P.eventually_hasSign, hr] with r h hr
  refine ⟨_, h, ?_⟩
  rw [closedSign_eq_finprod, closedSign_eq_finprod, ← finprod_closedSign_hole P.B hr, P.disc_zero,
    mul_neg, neg_mul]
  ac_rfl

/-- A holomorphic curve has at most one sign, when the threefold is Lagrangian for a form that tames
the almost complex structure. -/
theorem eq_of_hasSign {J : EndoField E X} {η : SymplecticForm 𝓘(ℝ, E) X} (hη : η.IsTamed J)
    (hi : η.IsLagrangianEmbedding (𝓡 3) i) (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (h : HasSign J u.toFun i s σ)
    (h' : HasSign J u.toFun i s τ) : σ = τ := by
  have h1 := (hasSign_iff_hasSignFor J i u.toFun s σ).1 h
  have h2 := (hasSign_iff_hasSignFor J i u.toFun s τ).1 h'
  exact eq_of_hasSignFor (isBorderedCurve_of_isHolomorphic hi h1.1 hη hu hu')
    (isSpinTest_spinStructure s) h1.2.2.2 h2.2.2.2

/-- The signs of the curves with a hole, for a closed connected curve. -/
theorem Passage.eq_of_eventually [T2Space X] [ConnectedSpace u.carrier]
    (hu : (𝓡∂ 2).boundary u.carrier = ∅) (P : Passage (E := E) i s u σ f ε) {κ : ℤˣ}
    (h : ∀ᶠ r in 𝓝[>] 0, HasSign (P.J (P.B.time r)) (P.B.curve r).toFun i s (κ * σ)) :
    κ = -((-1) ^ (eulerCharacteristic u.carrier / 2) * f * ε) := by
  have ht := (P.B.contDiffOn_time.contDiffAt
    (Metric.ball_mem_nhds 0 (pow_pos P.B.radius_pos 2))).continuousAt
  rw [ContinuousAt, P.B.time_zero] at ht
  have hη : ∀ᶠ r in 𝓝[>] 0, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (P.J (P.B.time r)) ∧
    η.IsLagrangianEmbedding (𝓡 3) i := nhdsWithin_le_nhds (ht.eventually P.eventually_isTamed)
  have hr : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (P.B.radius ^ 2) := Ioo_mem_nhdsGT (pow_pos P.B.radius_pos 2)
  obtain ⟨r, h1, h2, h3, ⟨η, hη, hi⟩, hr⟩ :=
    (h.and (P.eventually_hasSign.and (P.eventually_isHolomorphic.and (hη.and hr)))).exists
  have h4 := eq_of_hasSign hη hi h3 (P.B.isClean r hr).2.2.1 h1 h2
  have h5 : closedSign P.p = (-1) ^ (eulerCharacteristic u.carrier / 2) := by
    rw [closedSign, if_neg (by simp [hu]), PreconnectedSpace.connectedComponent_eq_univ,
      eulerCharacteristic_eq_of_homotopyEquiv (Homeomorph.Set.univ u.carrier).toHomotopyEquiv]
  rw [h5] at h4
  refine mul_right_cancel (b := σ) (h4.trans ?_)
  rw [neg_mul]
  ac_rfl

/-- **A sphere and a torus have no common rule.**  They are closed and pass the threefold in the
same direction, with the curves with a hole on the same side of this time.  Then there is no `κ`
such that for both the sign of the curves with a hole is `κ` times the sign of the closed curve. -/
theorem not_exists_rule [T2Space X] [ConnectedSpace u.carrier] [ConnectedSpace v.carrier]
    (hu : (𝓡∂ 2).boundary u.carrier = ∅) (hu' : eulerCharacteristic u.carrier = 2)
    (hv : (𝓡∂ 2).boundary v.carrier = ∅) (hv' : eulerCharacteristic v.carrier = 0)
    (P : Passage (E := E) i s u σ f ε) (Q : Passage (E := E) i s v τ f ε) :
    ¬ ∃ κ : ℤˣ,
      (∀ᶠ r in 𝓝[>] 0, HasSign (P.J (P.B.time r)) (P.B.curve r).toFun i s (κ * σ)) ∧
        ∀ᶠ r in 𝓝[>] 0, HasSign (Q.J (Q.B.time r)) (Q.B.curve r).toFun i s (κ * τ) := by
  rintro ⟨κ, h, h'⟩
  have h1 := P.eq_of_eventually hu h
  have h2 := Q.eq_of_eventually hv h'
  rw [hu'] at h1
  rw [hv'] at h2
  have h3 := h1.symm.trans h2
  norm_num at h3

end SkeinsOnBranes.NodeSigns
