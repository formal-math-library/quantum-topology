/-
The local degree of an injective continuous map of an open set is one or minus one.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.SphereDegree

/-!
# The local degree of an injective continuous map

Let `E` be a real inner product space of finite dimension at least two and let `g` be continuous
and injective on an open set `U` of `E`.  At each point of `U` either `g` or its composite with a
linear isometry `R` of determinant `-1` has local degree one, in the sense of
`IsOrientationPreservingAt`, and not both; which of them does is constant on preconnected
subsets of `U`.  No derivative is used.

The direction `u ↦ (g (x + r u) - g x) / ‖g (x + r u) - g x‖` of `g` on a small sphere around `x`
has a left inverse up to homotopy, the direction of the inverse of `g`, which exists by
invariance of domain; so it is homotopic to the identity or to the restriction of `R`
(`SphereCollapse.homotopic_id_or_of_comp_homotopic_id`).

## Main results

* `LocalDegree.exists_sphereDir`, `LocalDegree.isOrientationPreservingAt_of_homotopic_id`,
  `LocalDegree.exists_homotopic_id`: local degree one is read off the direction on any small
  sphere.
* `LocalDegree.isOrientationPreservingAt_or_comp`,
  `LocalDegree.not_isOrientationPreservingAt_comp`: the dichotomy.
* `LocalDegree.eventually_isOrientationPreservingAt`,
  `LocalDegree.isOrientationPreservingAt_of_isPreconnected`: local degree one is an open
  condition, constant on preconnected subsets.
-/

open Metric Filter Topology Set Module
open scoped unitInterval

namespace LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction of a nonzero vector. -/
noncomputable def direction : C({z : E // z ≠ 0}, sphere (0 : E) 1) :=
  ⟨fun z => ⟨‖(z : E)‖⁻¹ • (z : E),
    mem_sphere_zero_iff_norm.2 (SphereDegree.norm_inv_smul_eq_one z.2)⟩,
    ((continuous_norm.comp continuous_subtype_val).inv₀ fun z =>
      norm_ne_zero_iff.2 z.2).smul continuous_subtype_val |>.subtype_mk _⟩

/-- A unit vector as a nonzero vector. -/
def unitVector : C(sphere (0 : E) 1, {z : E // z ≠ 0}) :=
  ⟨fun u => ⟨u, ne_zero_of_mem_unit_sphere u⟩, continuous_subtype_val.subtype_mk _⟩

/-- The value of the direction. -/
theorem coe_direction (z : {z : E // z ≠ 0}) :
    (direction z : E) = ‖(z : E)‖⁻¹ • (z : E) :=
  rfl

/-- A positive multiple of a unit vector has that vector as direction. -/
theorem coe_direction_eq {z : {z : E // z ≠ 0}} {c : ℝ} (hc : 0 < c) {u : sphere (0 : E) 1}
    (h : (z : E) = c • (u : E)) : direction z = u := by
  refine Subtype.ext ?_
  rw [coe_direction, h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hc.le,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- Nonzero vectors are pushed to their directions. -/
theorem unitVector_comp_direction :
    ((unitVector (E := E)).comp direction).Homotopic (ContinuousMap.id _) := by
  refine NonvanishingHomotopy.homotopic_of_segment fun t ht z => ?_
  have hz : (0 : ℝ) < ‖(z : E)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 z.2)
  change (1 - t) • (‖(z : E)‖⁻¹ • (z : E)) + t • (z : E) ≠ 0
  rw [smul_smul, ← add_smul]
  refine smul_ne_zero ?_ z.2
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; simpa using hz.ne'
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hz.le) h).ne'

/-- `f` is the direction of `g` on the sphere of radius `r` around `x`. -/
def IsSphereDir (g : E → E) (x : E) (r : ℝ) (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) : Prop :=
  ∀ u, (f u : E) = ‖g (x + r • (u : E)) - g x‖⁻¹ • (g (x + r • (u : E)) - g x)

/-- A sphere has one direction map. -/
theorem IsSphereDir.unique {g : E → E} {x : E} {r : ℝ}
    {f f' : C(sphere (0 : E) 1, sphere (0 : E) 1)} (h : IsSphereDir g x r f)
    (h' : IsSphereDir g x r f') : f = f' :=
  ContinuousMap.ext fun u => Subtype.ext ((h u).trans (h' u).symm)

variable {g : E → E} {U : Set E}

/-- The point at distance `r` from `x` in the direction of a unit vector. -/
theorem add_smul_mem_closedBall (x : E) {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) :
    x + r • (u : E) ∈ closedBall x r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere,
    mul_one, Real.norm_of_nonneg hr]

/-- An injective map does not take the value at the centre on a sphere. -/
theorem sub_ne_zero_of_injOn (hi : InjOn g U) {x : E} {r : ℝ} (hr : 0 < r)
    (hU : closedBall x r ⊆ U) (u : sphere (0 : E) 1) : g (x + r • (u : E)) - g x ≠ 0 := by
  refine sub_ne_zero.2 fun h => ?_
  have := hi (hU (add_smul_mem_closedBall x hr.le u)) (hU (mem_closedBall_self hr.le)) h
  rw [add_eq_left, smul_eq_zero] at this
  exact this.elim hr.ne' (ne_zero_of_mem_unit_sphere u)

/-- An injective continuous map has a direction on every sphere that bounds a ball in the set. -/
theorem exists_sphereDir (hc : ContinuousOn g U) (hi : InjOn g U) {x : E} {r : ℝ} (hr : 0 < r)
    (hU : closedBall x r ⊆ U) :
    ∃ f : C(sphere (0 : E) 1, sphere (0 : E) 1), IsSphereDir g x r f :=
  ⟨direction.comp ⟨fun u => ⟨g (x + r • (u : E)) - g x, sub_ne_zero_of_injOn hi hr hU u⟩,
    ((hc.comp_continuous (by fun_prop) fun u =>
      hU (add_smul_mem_closedBall x hr.le u)).sub continuous_const).subtype_mk _⟩, fun _ => rfl⟩

/-- The direction on a sphere does not change up to homotopy when the centre and the radius move
along segments with the balls staying in the set. -/
theorem IsSphereDir.homotopic (hc : ContinuousOn g U) (hi : InjOn g U) {x x' : E} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r')
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      closedBall ((1 - t) • x + t • x') ((1 - t) * r + t * r') ⊆ U)
    {f f' : C(sphere (0 : E) 1, sphere (0 : E) 1)} (h : IsSphereDir g x r f)
    (h' : IsSphereDir g x' r' f') : f.Homotopic f' := by
  let c : ℝ → E := fun t => (1 - t) • x + t • x'
  let ρ : ℝ → ℝ := fun t => (1 - t) * r + t * r'
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · simp [ρ, ← h0, hr]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hr.le) (mul_pos h0 hr')
  have hcont : Continuous fun p : I × sphere (0 : E) 1 =>
      g (c p.1 + ρ p.1 • (p.2 : E)) - g (c p.1) :=
    (hc.comp_continuous (by fun_prop) fun p =>
      hU p.1 p.1.2 (add_smul_mem_closedBall _ (hρ p.1 p.1.2).le p.2)).sub
    (hc.comp_continuous (by fun_prop) fun p =>
      hU p.1 p.1.2 (mem_closedBall_self (hρ p.1 p.1.2).le))
  refine ⟨⟨direction.comp ⟨fun p => ⟨g (c p.1 + ρ p.1 • (p.2 : E)) - g (c p.1),
    sub_ne_zero_of_injOn hi (hρ p.1 p.1.2) (hU p.1 p.1.2) p.2⟩, hcont.subtype_mk _⟩,
    fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
  · simp [coe_direction, c, ρ, h u]
  · simp [coe_direction, c, ρ, h' u]

variable [FiniteDimensional ℝ E]

/-- Local degree one at `x` follows when the direction on a sphere around `x` is homotopic to
the identity. -/
theorem isOrientationPreservingAt_of_homotopic_id (hc : ContinuousOn g U) (hi : InjOn g U)
    {x : E} {r : ℝ} (hr : 0 < r) (hU : closedBall x r ⊆ U)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : IsSphereDir g x r f)
    (h : f.Homotopic (ContinuousMap.id _)) : IsOrientationPreservingAt g x := by
  have hxU : x ∈ U := hU (mem_closedBall_self hr.le)
  have hcx : ContinuousAt g x := hc.continuousAt
    (mem_of_superset (ball_mem_nhds x hr) (ball_subset_closedBall.trans hU))
  have hsub : ∀ y : {y : E // y ∈ ball x r \ {x}}, (y : E) - x ≠ 0 := fun y =>
    sub_ne_zero.2 y.2.2
  let b : C({y : E // y ∈ ball x r \ {x}}, {z : E // z ≠ 0}) :=
    ⟨fun y => ⟨(y : E) - x, hsub y⟩, (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have hmem : ∀ y : {y : E // y ∈ ball x r \ {x}}, (y : E) ∈ U := fun y =>
    hU (ball_subset_closedBall y.2.1)
  let a : C({y : E // y ∈ ball x r \ {x}}, {z : E // z ≠ 0}) :=
    ⟨fun y => ⟨g y - g x, sub_ne_zero.2 fun e => y.2.2 (hi (hmem y) hxU e)⟩,
      ((hc.comp_continuous continuous_subtype_val hmem).sub continuous_const).subtype_mk _⟩
  -- slide each point out to the sphere of radius `r`
  let ρ : I × {y : E // y ∈ ball x r \ {x}} → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖(p.2 : E) - x‖ + p.1 * r
  have hρ : ∀ p, 0 < ρ p ∧ ρ p ≤ r := fun p => by
    have h1 : 0 < ‖(p.2 : E) - x‖ := norm_pos_iff.2 (hsub p.2)
    have h2 : ‖(p.2 : E) - x‖ < r := by simpa [dist_eq_norm] using mem_ball.1 p.2.2.1
    constructor <;>
      nlinarith [p.1.2.1, p.1.2.2, mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 h2.le)]
  have hball : ∀ p, closedBall x (ρ p) ⊆ U := fun p =>
    (closedBall_subset_closedBall (hρ p).2).trans hU
  let s : I × {y : E // y ∈ ball x r \ {x}} → E := fun p =>
    x + ρ p • (direction (b p.2) : E)
  have hs : Continuous s := by
    have : Continuous fun p : I × {y : E // y ∈ ball x r \ {x}} => (direction (b p.2) : E) :=
      continuous_subtype_val.comp ((direction.comp b).continuous.comp continuous_snd)
    exact continuous_const.add ((by fun_prop : Continuous ρ).smul this)
  have h1 : (direction.comp a).Homotopic (f.comp (direction.comp b)) := by
    refine ⟨⟨direction.comp ⟨fun p => ⟨g (s p) - g x,
        sub_ne_zero_of_injOn hi (hρ p).1 (hball p) (direction (b p.2))⟩,
      ((hc.comp_continuous hs fun p => hball p (add_smul_mem_closedBall _ (hρ p).1.le _)).sub
        continuous_const).subtype_mk _⟩, fun y => ?_, fun y => Subtype.ext ?_⟩⟩
    · refine congrArg direction (Subtype.ext ?_)
      change g (x + ((1 - (0 : ℝ)) * ‖(y : E) - x‖ + 0 * r) • (‖(y : E) - x‖⁻¹ • ((y : E) - x)))
        - g x = g y - g x
      rw [sub_zero, one_mul, zero_mul, add_zero, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (hsub y)), one_smul, add_sub_cancel]
    · simp [coe_direction, s, ρ, hf _]
  have hab : a.Homotopic b := by
    have e1 : a.Homotopic (unitVector.comp (direction.comp a)) :=
      (unitVector_comp_direction.comp (ContinuousMap.Homotopic.refl a)).symm
    have e2 : (unitVector.comp (direction.comp a)).Homotopic
        (unitVector.comp (direction.comp b)) :=
      (ContinuousMap.Homotopic.refl unitVector).comp
        (h1.trans (h.comp (ContinuousMap.Homotopic.refl (direction.comp b))))
    exact e1.trans (e2.trans (unitVector_comp_direction.comp (ContinuousMap.Homotopic.refl b)))
  exact ⟨hcx, r, hr, a, b, fun _ => rfl, fun _ => rfl, hab⟩

/-- If `g` has local degree one at `x`, its direction on every sphere around `x` that bounds a
ball in the set is homotopic to the identity. -/
theorem exists_homotopic_id (hc : ContinuousOn g U) (hi : InjOn g U) {x : E}
    (hg : IsOrientationPreservingAt g x) {r : ℝ} (hr : 0 < r) (hU : closedBall x r ⊆ U) :
    ∃ f : C(sphere (0 : E) 1, sphere (0 : E) 1),
      IsSphereDir g x r f ∧ f.Homotopic (ContinuousMap.id _) := by
  obtain ⟨ε, hε, hF⟩ := hg.exists_sphere_homotopy
  set r' := min r (ε / 2) with hr'def
  have hr' : 0 < r' := lt_min hr (half_pos hε)
  obtain ⟨F, hFc, hF0, h0, h1⟩ :=
    hF r' hr' ((min_le_right _ _).trans_lt (half_lt_self hε))
  have hU' : closedBall x r' ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hU
  obtain ⟨f, hf⟩ := exists_sphereDir hc hi hr hU
  obtain ⟨f', hf'⟩ := exists_sphereDir hc hi hr' hU'
  refine ⟨f, hf, (IsSphereDir.homotopic hc hi hr hr' (fun t ht => ?_) hf hf').trans ?_⟩
  · rw [← add_smul, sub_add_cancel, one_smul]
    refine (closedBall_subset_closedBall ?_).trans hU
    nlinarith [ht.1, ht.2, min_le_left r (ε / 2)]
  · refine ⟨⟨direction.comp ⟨fun p => ⟨F p, hF0 p⟩, hFc.subtype_mk _⟩,
      fun u => Subtype.ext ?_, fun u => coe_direction_eq hr' (h1 u)⟩⟩
    simp [coe_direction, h0, hf' u]

/-- Local degree one is an open condition for injective continuous maps of open sets. -/
theorem eventually_isOrientationPreservingAt (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) {x : E} (hx : x ∈ U) (hg : IsOrientationPreservingAt g x) :
    ∀ᶠ p in 𝓝 x, IsOrientationPreservingAt g p := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨f, hf, hfid⟩ := exists_homotopic_id hc hi hg (half_pos hR)
    ((closedBall_subset_closedBall (half_le_self hR.le)).trans hRU)
  filter_upwards [ball_mem_nhds x (half_pos hR)] with p hp
  have hball : ∀ t ∈ Icc (0 : ℝ) 1,
      closedBall ((1 - t) • p + t • x) ((1 - t) * (R / 2) + t * (R / 2)) ⊆ U := by
    intro t ht y hy
    refine hRU ?_
    rw [← add_mul, sub_add_cancel, one_mul] at hy
    have h1 : dist ((1 - t) • p + t • x) x ≤ dist p x := by
      rw [dist_eq_norm, dist_eq_norm,
        show (1 - t) • p + t • x - x = (1 - t) • (p - x) by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y ((1 - t) • p + t • x) x, mem_ball.1 hp]
  have hp0 : closedBall p (R / 2) ⊆ U := by simpa using hball 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨f', hf'⟩ := exists_sphereDir hc hi (half_pos hR) hp0
  exact isOrientationPreservingAt_of_homotopic_id hc hi (half_pos hR) hp0 hf'
    ((IsSphereDir.homotopic hc hi (half_pos hR) (half_pos hR) hball hf' hf).trans hfid)

/-- The restriction of a linear isometry of determinant `-1` to the unit sphere is an involution
up to homotopy. -/
theorem comp_self_homotopic_id (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1)
    {φ : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hφ : ∀ u, (φ u : E) = R u) :
    (φ.comp φ).Homotopic (ContinuousMap.id _) := by
  let L : E →L[ℝ] E := ((R.trans R : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E)
  have hdet : L.det = 1 := by
    change LinearMap.det ((R.toLinearEquiv : E →ₗ[ℝ] E).comp
      (R.toLinearEquiv : E →ₗ[ℝ] E)) = 1
    rw [LinearMap.det_comp, hR]
    norm_num
  have hcL : ContinuousOn L univ := L.continuous.continuousOn
  have hiL : InjOn L univ := (R.trans R).injective.injOn
  obtain ⟨f, hf, hid⟩ := exists_homotopic_id hcL hiL
    (L.isOrientationPreservingAt_of_det_pos (hdet ▸ one_pos) 0) one_pos (subset_univ _)
  have e : φ.comp φ = f := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    rw [hf u]
    simp [L, hφ]
  rwa [e]

/-- **The dichotomy.** In dimension at least two, at every point of an open set an injective
continuous map, or its composite with a linear isometry of determinant `-1`, has local degree
one. -/
theorem isOrientationPreservingAt_or_comp (hE : 2 ≤ finrank ℝ E) (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : E} (hx : x ∈ U) (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1) :
    IsOrientationPreservingAt g x ∨ IsOrientationPreservingAt (R ∘ g) x := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hV : IsOpen (g '' U) := Brouwer.isOpen_image_of_injOn hU hc hi
  obtain ⟨T, hT, hTV⟩ := Metric.isOpen_iff.1 hV (g x) (mem_image_of_mem g hx)
  obtain ⟨δ, hδ, hδT⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (hU.mem_nhds hx)) T hT
  set r := min r₀ (δ / 2) with hrdef
  have hr : 0 < r := lt_min hr₀ (half_pos hδ)
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hr₀U
  obtain ⟨f, hf⟩ := exists_sphereDir hc hi hr hrU
  -- the inverse of `g` on the image
  set k := Function.invFunOn g U
  have hk : ∀ y ∈ U, k (g y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hgk : ∀ z ∈ g '' U, g (k z) = z := fun z hz => Function.invFunOn_eq hz
  have hkc : ContinuousOn k (g '' U) := by
    rw [continuousOn_open_iff hV]
    intro W hW
    have : g '' U ∩ k ⁻¹' W = g '' (U ∩ W) := by
      ext z
      constructor
      · rintro ⟨hz, hzW⟩
        exact ⟨k z, ⟨Function.invFunOn_mem hz, hzW⟩, hgk z hz⟩
      · rintro ⟨y, ⟨hy, hyW⟩, rfl⟩
        exact ⟨mem_image_of_mem g hy, by rw [mem_preimage, hk y hy]; exact hyW⟩
    rw [this]
    exact Brouwer.isOpen_image_of_injOn (hU.inter hW) (hc.mono inter_subset_left)
      (hi.mono inter_subset_left)
  -- the direction of the inverse on the sphere of radius `T / 2`
  have hρ : (0 : ℝ) < T / 2 := half_pos hT
  have hball : closedBall (g x) (T / 2) ⊆ g '' U :=
    (closedBall_subset_ball (half_lt_self hT)).trans hTV
  have hki : InjOn k (g '' U) := fun a ha b hb e => by rw [← hgk a ha, ← hgk b hb, e]
  obtain ⟨ψ, hψ⟩ := exists_sphereDir hkc hki hρ hball
  -- their composite slides to the identity
  let w : I × sphere (0 : E) 1 → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (T / 2) + p.1 * ‖g (x + r • (p.2 : E)) - g x‖
  have hgcont : Continuous fun u : sphere (0 : E) 1 => g (x + r • (u : E)) :=
    hc.comp_continuous (by fun_prop) fun u => hrU (add_smul_mem_closedBall x hr.le u)
  have hw : ∀ p, 0 < w p ∧ w p < T := fun p => by
    have h1 : 0 < ‖g (x + r • (p.2 : E)) - g x‖ :=
      norm_pos_iff.2 (sub_ne_zero_of_injOn hi hr hrU p.2)
    have h2 : ‖g (x + r • (p.2 : E)) - g x‖ < T := by
      rw [← dist_eq_norm]
      refine hδT ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hr.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    rcases eq_or_lt_of_le p.1.2.1 with h0 | h0
    · simp only [w, ← h0]
      constructor <;> linarith
    · simp only [w]
      constructor <;> nlinarith [p.1.2.2]
  have hwb : ∀ p, closedBall (g x) (w p) ⊆ g '' U := fun p =>
    (closedBall_subset_ball (hw p).2).trans hTV
  have hwc : Continuous fun p : I × sphere (0 : E) 1 => g x + w p • (f p.2 : E) := by
    have hn : Continuous fun p : I × sphere (0 : E) 1 => ‖g (x + r • (p.2 : E)) - g x‖ :=
      ((hgcont.comp continuous_snd).sub continuous_const).norm
    exact continuous_const.add ((((continuous_const.sub (by fun_prop)).mul continuous_const).add
      ((by fun_prop : Continuous fun p : I × sphere (0 : E) 1 => (p.1 : ℝ)).mul hn)).smul
      (by fun_prop))
  have hψf : (ψ.comp f).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨direction.comp ⟨fun p => ⟨k (g x + w p • (f p.2 : E)) - k (g x),
        sub_ne_zero_of_injOn hki (hw p).1 (hwb p) (f p.2)⟩,
      ((hkc.comp_continuous hwc fun p => hwb p (add_smul_mem_closedBall _ (hw p).1.le _)).sub
        continuous_const).subtype_mk _⟩, fun u => Subtype.ext ?_,
      fun u => coe_direction_eq hr ?_⟩⟩
    · simp [coe_direction, w, hψ _]
    · have hne := norm_ne_zero_iff.2 (sub_ne_zero_of_injOn hi hr hrU u)
      change k (g x + ((1 - (1 : ℝ)) * (T / 2) + 1 * ‖g (x + r • (u : E)) - g x‖) • (f u : E))
        - k (g x) = r • (u : E)
      rw [sub_self, zero_mul, zero_add, one_mul, hf u, smul_smul, mul_inv_cancel₀ hne, one_smul,
        add_sub_cancel, hk _ (hrU (add_smul_mem_closedBall x hr.le u)), hk x hx,
        add_sub_cancel_left]
  let φ : C(sphere (0 : E) 1, sphere (0 : E) 1) := ⟨fun u => ⟨R u, by simp⟩, by fun_prop⟩
  have hφ : ∀ u, (φ u : E) = R u := fun _ => rfl
  have hφid : ¬ φ.Homotopic (ContinuousMap.id _) := fun h =>
    SphereDegree.not_homotopic_id_of_det_ne_one R (by rw [hR]; norm_num) φ hφ h.symm
  rcases SphereCollapse.homotopic_id_or_of_comp_homotopic_id hE hψf
      (comp_self_homotopic_id R hR hφ) hφid with h | h
  · exact Or.inl (isOrientationPreservingAt_of_homotopic_id hc hi hr hrU hf h)
  · refine Or.inr (isOrientationPreservingAt_of_homotopic_id (f := φ.comp f)
      (R.continuous.comp_continuousOn hc) (fun a ha b hb e => hi ha hb (R.injective e)) hr hrU
      (fun u => ?_)
      (((ContinuousMap.Homotopic.refl φ).comp h).trans (comp_self_homotopic_id R hR hφ)))
    change R (f u : E) = _
    rw [hf u, map_smul, Function.comp_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]

/-- **The dichotomy, uniqueness.** An injective continuous map of an open set and its composite
with a linear isometry of determinant `-1` do not both have local degree one at a point. -/
theorem not_isOrientationPreservingAt_comp (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) {x : E} (hx : x ∈ U) (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1)
    (h : IsOrientationPreservingAt g x) : ¬ IsOrientationPreservingAt (R ∘ g) x := by
  intro h'
  set k := Function.invFunOn g U
  have hk : ∀ y ∈ U, k (g y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hV : g '' U ∈ 𝓝 (g x) :=
    (Brouwer.isOpen_image_of_injOn hU hc hi).mem_nhds (mem_image_of_mem g hx)
  have hgk : ∀ᶠ z in 𝓝 (g x), g (k z) = z :=
    mem_of_superset hV fun z hz => Function.invFunOn_eq hz
  have hkcont : ∀ᶠ z in 𝓝 (g x), ContinuousAt k z := by
    refine mem_of_superset hV ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ofPred_eq, ContinuousAt, hk y hy]
    intro N hN
    have hW : IsOpen (U ∩ interior N) := hU.inter isOpen_interior
    rw [Filter.mem_map]
    refine mem_of_superset ((Brouwer.isOpen_image_of_injOn hW (hc.mono inter_subset_left)
      (hi.mono inter_subset_left)).mem_nhds
        (mem_image_of_mem g ⟨hy, mem_interior_iff_mem_nhds.2 hN⟩)) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_preimage, hk w hw.1]
    exact interior_subset hw.2
  have hkOP : IsOrientationPreservingAt k (g x) := h.of_leftInverse (hk x hx) hkcont hgk
  have h'' : IsOrientationPreservingAt (R ∘ g) (k (g x)) := (hk x hx).symm ▸ h'
  have h2 : IsOrientationPreservingAt (id ∘ R) (g x) :=
    (h''.comp hkOP).congr (hgk.mono fun z hz => congrArg R hz)
  have := R.det_eq_one_of_isOrientationPreservingAt_comp (isOrientationPreservingAt_id _) h2
  rw [hR] at this
  norm_num at this

/-- **Constancy.** In dimension at least two local degree one is constant on preconnected
subsets of the open set. -/
theorem isOrientationPreservingAt_of_isPreconnected (hE : 2 ≤ finrank ℝ E) (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {S : Set E} (hS : IsPreconnected S) (hSU : S ⊆ U)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (h : IsOrientationPreservingAt g x) :
    IsOrientationPreservingAt g y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (zero_lt_two.trans_le hE)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  have hRc : ContinuousOn (R ∘ g) U := R.continuous.comp_continuousOn hc
  have hRi : InjOn (R ∘ g) U := fun a ha b hb e => hi ha hb (R.injective e)
  have hA : IsOpen {p | p ∈ U ∧ IsOrientationPreservingAt g p} :=
    isOpen_iff_mem_nhds.2 fun p hp =>
      (eventually_mem_set.2 (hU.mem_nhds hp.1)).and
        (eventually_isOrientationPreservingAt hU hc hi hp.1 hp.2)
  have hB : IsOpen {p | p ∈ U ∧ IsOrientationPreservingAt (R ∘ g) p} :=
    isOpen_iff_mem_nhds.2 fun p hp =>
      (eventually_mem_set.2 (hU.mem_nhds hp.1)).and
        (eventually_isOrientationPreservingAt hU hRc hRi hp.1 hp.2)
  refine (hS.subset_left_of_subset_union hA hB ?_ ?_ ⟨x, hx, hSU hx, h⟩ hy).2
  · rw [Set.disjoint_left]
    exact fun p hp hp' => not_isOrientationPreservingAt_comp hU hc hi hp.1 R hR hp.2 hp'.2
  · exact fun p hp => (isOrientationPreservingAt_or_comp hE hU hc hi (hSU hp) R hR).imp
      (fun h' => ⟨hSU hp, h'⟩) fun h' => ⟨hSU hp, h'⟩

end LocalDegree
