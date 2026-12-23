import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Completion
import Canon.Other.Proofs.Lemmas.Topology.IsometricAction

/-!
# The holonomy group of a completed structure

When every end of a deformed structure is a cusp or has a coprime pair as coefficient, the image
of the holonomy uniformizes its orbit space. The developed points are the points off the orbits of
the axes of the filled ends, and two axis points share an orbit only along one end, displaced by
the complex length of an element of its lattice.

## Main results

* `Canon.DeformedEnd.IsDevelopedEnds.isUniformizingGroup_range`
* `Canon.DeformedEnd.IsDevelopedEnds.exists_smul_eq_of_holonomy_developingMap`
* `Canon.DeformedEnd.IsDevelopedEnds.notMem_range_developingMap_iff`
* `Canon.DeformedEnd.IsDevelopedEnds.eq_of_holonomy_axisPoint`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g k : ι → SL(2, ℂ)}
  {h H : ι → ℝ} {m l : ι → Γ} {τ T u : ι → ℂ} {D : HyperbolicDevelopingPair Γ}

/-- The point with signed distance `x` on the axis of the filled end `i`. -/
def axisPoint (k : ι → SL(2, ℂ)) (u : ι → ℂ) (i : ι) (x : ℝ) : UpperHalfSpace3 :=
  (k i * translationMatrix (-(u i)⁻¹)) •
    (⟨0, Real.exp x, Real.exp_pos x⟩ : UpperHalfSpace3)

/-- In the frame of its end an axis point lies over `-1 / u`. -/
theorem inv_smul_axisPoint (i : ι) (x : ℝ) :
    (k i)⁻¹ • axisPoint k u i x =
      (⟨-(u i)⁻¹, Real.exp x, Real.exp_pos x⟩ : UpperHalfSpace3) := by
  rw [axisPoint, mul_smul, inv_smul_smul]
  ext1
  · rw [translationMatrix_smul_base, zero_add]
  · rw [translationMatrix_smul_height]

/-- A cusp has no axis. -/
theorem endCore_eq_empty {i : ι} (hu : u i = 0) : endCore k u i = ∅ := by
  simp [endCore, hu, core_zero]

/-- The axis of a filled end. -/
theorem endCore_eq_range {i : ι} (hu : u i ≠ 0) : endCore k u i = range (axisPoint k u i) := by
  ext w
  constructor
  · intro hw
    refine ⟨Real.log ((k i)⁻¹ • w).height, smul_left_cancel (k i)⁻¹ ?_⟩
    rw [inv_smul_axisPoint]
    refine UpperHalfSpace3.ext (mul_left_cancel₀ hu ?_) ?_
    · have hw' : u i * ((k i)⁻¹ • w).base + 1 = 0 := hw
      rw [mul_neg, mul_inv_cancel₀ hu]
      linear_combination -hw'
    · exact Real.exp_log ((k i)⁻¹ • w).height_pos
  · rintro ⟨x, rfl⟩
    show u i * ((k i)⁻¹ • axisPoint k u i x).base + 1 = 0
    rw [inv_smul_axisPoint, mul_neg, mul_inv_cancel₀ hu, neg_add_cancel]

namespace IsDevelopedEnds

variable [Finite ι] (hD : IsCuspData Γ g h m l τ) (hE : IsDevelopedEnds g τ H D k T u)

include hD hE

/-- Developed points in one orbit of the holonomy group come from one orbit. -/
theorem exists_smul_eq_of_holonomy_developingMap {p q : UpperHalfSpace3} {δ : Γ}
    (e : D.holonomy δ (D.developingMap q) = D.developingMap p) : ∃ δ' : Γ, δ' • q = p := by
  rw [← D.map_smul] at e
  obtain ⟨κ, -, hκ⟩ := exists_smul_eq_of_developingMap_eq hD hE e.symm
  exact ⟨κ * δ, by rw [mul_smul, hκ]⟩

/-- The points not developed are the translates of the axes of the filled ends. -/
theorem notMem_range_developingMap_iff {z : UpperHalfSpace3} :
    z ∉ range D.developingMap ↔
      ∃ (δ : Γ) (i : ι) (x : ℝ), u i ≠ 0 ∧ D.holonomy δ (axisPoint k u i x) = z := by
  rw [mem_range_developingMap_iff hD hE]
  push Not
  constructor
  · rintro ⟨i, γ, hγ⟩
    have hu : u i ≠ 0 := fun h0 => by simp [endCore_eq_empty h0] at hγ
    rw [endCore_eq_range hu] at hγ
    obtain ⟨x, hx⟩ := hγ
    refine ⟨γ⁻¹, i, x, hu, ?_⟩
    rw [hx, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · rintro ⟨δ, i, x, hu, rfl⟩
    refine ⟨i, δ⁻¹, ?_⟩
    rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, endCore_eq_range hu]
    exact ⟨x, rfl⟩

/-- Axis points in one orbit belong to one end and differ by the translation length of an element
of its lattice. -/
theorem eq_of_holonomy_axisPoint {i j : ι} {x y : ℝ} (hi : u i ≠ 0) (hj : u j ≠ 0) {δ : Γ}
    (e : D.holonomy δ (axisPoint k u j y) = axisPoint k u i x) :
    i = j ∧ ∃ a b : ℤ, x - y = (u i * (a + b * T i)).re := by
  have hy : axisPoint k u j y ∈ endCore k u j := endCore_eq_range hj ▸ ⟨y, rfl⟩
  have hx : axisPoint k u i x ∈ endCore k u i := endCore_eq_range hi ▸ ⟨x, rfl⟩
  obtain ⟨rfl, n, hn⟩ := eq_of_endCore hD hE hy (j := i) (δ := δ)
    (e ▸ endCore_subset_endTube i _ hx)
  refine ⟨rfl, n.1, n.2, ?_⟩
  rw [hn, endHolonomy_apply] at e
  have hh := congrArg (fun w => ((k j)⁻¹ • w).height) e
  simp only [inv_smul_smul, inv_smul_axisPoint, (bendIso_apply _ _ _).2, ← Real.exp_add] at hh
  linarith [Real.exp_injective hh]

/-- The holonomy group acts freely. -/
theorem holonomy_eq_one_of_apply_eq {δ : Γ} {w : UpperHalfSpace3}
    (hw : D.holonomy δ w = w) : D.holonomy δ = 1 := by
  by_cases hr : w ∈ range D.developingMap
  · obtain ⟨p, rfl⟩ := hr
    rw [← D.map_smul] at hw
    obtain ⟨κ, hκ, hκp⟩ := exists_smul_eq_of_developingMap_eq hD hE hw
    have : δ⁻¹ * κ = 1 := D.isUniformizingGroup.eq_one_of_smul_eq _ p (by
      rw [mul_smul, hκp, inv_smul_smul])
    rwa [inv_mul_eq_one.1 this]
  rw [mem_range_developingMap_iff hD hE] at hr
  push Not at hr
  obtain ⟨i, γ, hγ⟩ := hr
  set v := D.holonomy γ w
  have hfix : D.holonomy (γ * δ * γ⁻¹) v = v := by
    simp only [v, map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self, hw]
  obtain ⟨-, x, hx⟩ := eq_of_endCore hD hE hγ (j := i) (δ := γ * δ * γ⁻¹)
    (hfix.symm ▸ endCore_subset_endTube i _ hγ)
  rw [hx, endHolonomy_apply] at hfix
  have hone := bendIso_eq_one_of_fixed (hE.modulus_im_ne_zero i) (hE.isIntegral i)
    (show (k i)⁻¹ • v ∈ core (u i) from hγ) (x := x.1) (y := x.2)
    (by rw [← smul_left_cancel_iff (k i), hfix, smul_inv_smul])
  rw [endHolonomy, hone, mul_one, mul_inv_cancel, map_mul, map_mul, map_inv] at hx
  exact conj_eq_one_iff.1 hx

/-- Only finitely many elements of the holonomy group move a given point a little. -/
theorem exists_finite_dist_lt (w : UpperHalfSpace3) :
    ∃ r > 0, {e : D.holonomy.range | dist (e • w) w < r}.Finite := by
  suffices ∃ r > 0, ∃ F : Set (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3), F.Finite ∧
      ∀ δ : Γ, dist (D.holonomy δ w) w < r → D.holonomy δ ∈ F by
    obtain ⟨r, hr, F, hF, hFmem⟩ := this
    refine ⟨r, hr, (hF.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro ⟨_, δ, rfl⟩ he
    exact hFmem δ he
  by_cases hw : w ∈ range D.developingMap
  · obtain ⟨p, rfl⟩ := hw
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
      (D.isLocalHomeomorph.isOpenMap _ (isOpen_ball (x := p) (ε := 1))) _
      ⟨p, mem_ball_self one_pos, rfl⟩
    have := D.isUniformizingGroup.properlyDiscontinuous
    refine ⟨r, hr, D.holonomy '' {γ : Γ | ((γ • ·) '' {p} ∩ closedBall p 1).Nonempty},
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
        (isCompact_closedBall p 1)).image _, fun δ hδ => ?_⟩
    obtain ⟨q, hq, hqd⟩ := hsub (mem_ball.2 hδ)
    rw [← D.map_smul] at hqd
    obtain ⟨κ, hκ, hκq⟩ := exists_smul_eq_of_developingMap_eq hD hE hqd
    refine ⟨κ * δ, ⟨(κ * δ) • p, ⟨p, rfl, rfl⟩, ?_⟩, by rw [map_mul, hκ, one_mul]⟩
    rw [mul_smul, hκq]
    exact ball_subset_closedBall hq
  rw [mem_range_developingMap_iff hD hE] at hw
  push Not at hw
  obtain ⟨i, γ, hγ⟩ := hw
  set v := D.holonomy γ w with hv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_endTube i (endLevel h H i)) v
    (endCore_subset_endTube i _ hγ)
  have hc : u i ≠ 0 := fun h0 => by simp [endCore_eq_empty h0] at hγ
  refine ⟨r, hr, (fun e => (D.holonomy γ)⁻¹ *
      (toIsometryEquiv (k i) * e * (toIsometryEquiv (k i))⁻¹) * D.holonomy γ) '' _,
    (finite_bendIso_small (hE.modulus_im_ne_zero i) hc (hE.isIntegral i) r).image _, fun δ hδ => ?_⟩
  have hd : dist (D.holonomy (γ * δ * γ⁻¹) v) v < r := by
    simpa only [hv, map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
      (D.holonomy γ).isometry.dist_eq] using hδ
  obtain ⟨-, x, hx⟩ := eq_of_endCore hD hE hγ (j := i) (δ := γ * δ * γ⁻¹) (hball hd)
  refine ⟨bendIso (u i) (x.1 + x.2 * T i), ⟨x.1, x.2, rfl, ?_⟩, ?_⟩
  · refine (abs_re_le_dist _ _ ((k i)⁻¹ • v)).trans ?_
    rw [← dist_smul (k i), smul_inv_smul, ← endHolonomy_apply, ← hx, dist_comm]
    exact hd.le
  · show (D.holonomy γ)⁻¹ * endHolonomy k u i (x.1 + x.2 * T i) * D.holonomy γ = _
    rw [← hx, map_mul, map_mul, map_inv]
    group

/-- The holonomy group uniformizes its orbit space. -/
theorem isUniformizingGroup_range :
    IsUniformizingGroup D.holonomy.range
      (MulAction.orbitRel.Quotient D.holonomy.range UpperHalfSpace3) where
  properlyDiscontinuous :=
    have : IsIsometricSMul D.holonomy.range UpperHalfSpace3 := ⟨fun e => e.1.isometry⟩
    properlyDiscontinuousSMul_of_finite_dist_lt (exists_finite_dist_lt hD hE)
  eq_one_of_smul_eq := fun ⟨_, δ, hδ⟩ p hp => by
    subst hδ
    exact Subtype.ext (holonomy_eq_one_of_apply_eq hD hE hp)
  nonempty_homeomorph := ⟨Homeomorph.refl _⟩

end IsDevelopedEnds

end Canon.DeformedEnd

end
