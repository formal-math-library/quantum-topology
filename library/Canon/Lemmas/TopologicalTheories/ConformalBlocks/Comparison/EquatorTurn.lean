/-
Turns of the two-sphere about the points of its equator.
-/
import Canon.Lemmas.Manifold.SphereAxisTwist
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Turns of the sphere about points of the equator

For a point `q(α) = (0, cos α, sin α)` of the equator of the unit sphere and an angle function
`θ`, the turn `Surface.equatorTurn α θ` rotates each circle of points at height `h = ⟨q(α), p⟩`
over `q(α)` by the angle `θ h`, by the right-hand rule about `q(α)`.  With angle functions which
vanish off a cap these are the pieces out of which the moves of marked spheres are made: two
turns in disjoint caps commute, and a half turn of a cap carries the turns of the smaller caps
inside it to the turns of the reflected caps.

## Main definitions and results

* `Surface.equatorPoint α`, `Surface.equatorFrame α`: the point of the equator and the rotation
  carrying it to `(1, 0, 0)`.
* `Surface.equatorTurn α θ`: the turn; `Surface.equatorTurn_equatorTurn`: turns about one point
  add their angles; `Surface.equatorTurn_rotAxis`: the rotations about the polar axis carry turns
  to turns.
* `Surface.equatorHalfTurn_equatorHalfTurn`: two half turns about points of the equator compose to
  the rotation about the polar axis by twice the angle between them.
* `Surface.equatorTurn_comm`, `Surface.equatorTurn_conj`: the two rules for turns of caps.
* `Surface.inner_le_of_add_le`, `Surface.le_inner_of_le`: disjointness and nesting of caps.
* `Manifold.sphereEquatorTurn α θ hθ`: the turn as a diffeomorphism of the sphere;
  `Manifold.preserves_sphereEquatorTurn`: it preserves the standard orientation.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric InnerProductGeometry

noncomputable section

namespace Surface

/-- The point of the equator of the unit sphere at the angle `α`. -/
def equatorPoint (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, Real.cos α, Real.sin α]

/-- The rotation carrying the point of the equator at the angle `α` to `(1, 0, 0)`, the direction
of growing angle to `(0, 1, 0)` and `(1, 0, 0)` to `(0, 0, 1)`. -/
def equatorFrame (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (rotAxis (-α)).trans coordCycle

/-- The frame at a point of the equator in coordinates. -/
theorem equatorFrame_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorFrame α p =
      !₂[Real.cos α * p 1 + Real.sin α * p 2, -Real.sin α * p 1 + Real.cos α * p 2, p 0] := by
  ext i
  fin_cases i <;> simp [equatorFrame, rotAxis_apply]

/-- The inverse of the frame in coordinates. -/
theorem equatorFrame_symm_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (equatorFrame α).symm p =
      !₂[p 2, Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1] := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rw [equatorFrame_apply]
  ext i
  fin_cases i <;> simp <;> linear_combination -(p _) * Real.sin_sq_add_cos_sq α

/-- The point of the equator is a unit vector. -/
@[simp]
theorem norm_equatorPoint (α : ℝ) : ‖equatorPoint α‖ = 1 := by
  simp [equatorPoint, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The first coordinate in the frame is the height over the point of the equator. -/
theorem equatorFrame_zero (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorFrame α p 0 = ⟪equatorPoint α, p⟫ := by
  simp [equatorFrame_apply, equatorPoint, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The height of a point of the equator over another one. -/
theorem inner_equatorPoint (α β : ℝ) :
    ⟪equatorPoint α, equatorPoint β⟫ = Real.cos (α - β) := by
  simp [equatorPoint, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
  ring

/-- The rotations about the polar axis move the points of the equator along it. -/
theorem rotAxis_equatorPoint (a α : ℝ) : rotAxis a (equatorPoint α) = equatorPoint (α + a) := by
  ext i
  fin_cases i <;> simp [equatorPoint, rotAxis_apply, Real.cos_add, Real.sin_add] <;> ring

/-- The **turn about the point of the equator at the angle `α`**: the point `p` is rotated about
`q(α)` by the angle `θ ⟨q(α), p⟩`, by the right-hand rule. -/
def equatorTurn (α : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (equatorFrame α).symm (axisTwist θ (equatorFrame α p))

/-- A turn keeps the height over its centre. -/
@[simp]
theorem inner_equatorTurn (α : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪equatorPoint α, equatorTurn α θ p⟫ = ⟪equatorPoint α, p⟫ := by
  rw [← equatorFrame_zero, equatorTurn, LinearIsometryEquiv.apply_symm_apply,
    axisTwist_apply_zero, equatorFrame_zero]

/-- A turn keeps the norm. -/
@[simp]
theorem norm_equatorTurn (α : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖equatorTurn α θ p‖ = ‖p‖ := by
  rw [equatorTurn, LinearIsometryEquiv.norm_map, norm_axisTwist, LinearIsometryEquiv.norm_map]

/-- A turn at a point depends on the angle at its height alone. -/
theorem equatorTurn_congr {α : ℝ} {θ η : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hc : Real.cos (θ ⟪equatorPoint α, p⟫) = Real.cos (η ⟪equatorPoint α, p⟫))
    (hs : Real.sin (θ ⟪equatorPoint α, p⟫) = Real.sin (η ⟪equatorPoint α, p⟫)) :
    equatorTurn α θ p = equatorTurn α η p := by
  rw [← equatorFrame_zero] at hc hs
  simp only [equatorTurn, axisTwist_apply, hc, hs]

/-- Where the angle is a multiple of a full turn, the turn fixes the point. -/
theorem equatorTurn_of_cos_eq_one {α : ℝ} {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : Real.cos (θ ⟪equatorPoint α, p⟫) = 1) : equatorTurn α θ p = p := by
  rw [equatorTurn, axisTwist_of_cos_eq_one (by rwa [equatorFrame_zero]),
    LinearIsometryEquiv.symm_apply_apply]

/-- A turn fixes its centre. -/
theorem equatorTurn_equatorPoint (α : ℝ) (θ : ℝ → ℝ) :
    equatorTurn α θ (equatorPoint α) = equatorPoint α := by
  have h : equatorFrame α (equatorPoint α) = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [equatorFrame_apply, equatorPoint] 
    · linear_combination Real.sin_sq_add_cos_sq α
    · ring
  rw [equatorTurn, LinearIsometryEquiv.symm_apply_eq, h]
  ext i
  fin_cases i <;> simp [axisTwist_apply]

/-- **Turns about one point add their angles.** -/
theorem equatorTurn_equatorTurn (α : ℝ) (θ η : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorTurn α θ (equatorTurn α η p) = equatorTurn α (fun t => θ t + η t) p := by
  simp only [equatorTurn, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  simp only [axisTwist, show ∀ (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)), rotAxis a q 0 = q 0 from
    fun a q => by simp [rotAxis_apply]]
  exact congrArg (fun f => f (equatorFrame α p)) (rotAxisLinear_comp _ _)

/-- The turn by the angle zero is the identity. -/
theorem equatorTurn_zero (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorTurn α (fun _ => 0) p = p :=
  equatorTurn_of_cos_eq_one Real.cos_zero

/-- The turn by the opposite angles undoes a turn. -/
theorem equatorTurn_neg_equatorTurn (α : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorTurn α (fun t => -θ t) (equatorTurn α θ p) = p := by
  rw [equatorTurn_equatorTurn]
  exact equatorTurn_of_cos_eq_one (by simp)

/-- **The rotations about the polar axis carry turns to turns.** -/
theorem equatorTurn_rotAxis (α a : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorTurn (α + a) θ (rotAxis a p) = rotAxis a (equatorTurn α θ p) := by
  have h : ∀ q, equatorFrame (α + a) (rotAxis a q) = equatorFrame α q := fun q => by
    ext i
    fin_cases i <;> simp [equatorFrame_apply, rotAxis_apply, Real.cos_add, Real.sin_add]
    · linear_combination (Real.cos α * q 1 + Real.sin α * q 2) * Real.sin_sq_add_cos_sq a
    · linear_combination (-Real.sin α * q 1 + Real.cos α * q 2) * Real.sin_sq_add_cos_sq a
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rw [h, h, equatorTurn, LinearIsometryEquiv.apply_symm_apply]

/-- The half turn about the point of the equator at the angle `α`. -/
def equatorHalfTurn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 0, Real.cos (2 * α) * p 1 + Real.sin (2 * α) * p 2,
    Real.sin (2 * α) * p 1 - Real.cos (2 * α) * p 2]

/-- Where the angle is an odd multiple of a half turn, the turn is the half turn. -/
theorem equatorTurn_of_cos_eq_neg_one {α : ℝ} {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : Real.cos (θ ⟪equatorPoint α, p⟫) = -1) : equatorTurn α θ p = equatorHalfTurn α p := by
  rw [← equatorFrame_zero] at h
  have hs : Real.sin (θ (equatorFrame α p 0)) = 0 := by
    have h1 := Real.sin_sq_add_cos_sq (θ (equatorFrame α p 0))
    rw [h] at h1
    nlinarith
  rw [equatorTurn, axisTwist_apply, h, hs, equatorFrame_symm_apply]
  ext i
  fin_cases i <;> simp [equatorFrame_apply, equatorHalfTurn, Real.cos_two_mul', Real.sin_two_mul]
    <;> ring

/-- **Two half turns about points of the equator compose to a rotation about the polar axis** by
twice the angle from the first centre to the second. -/
theorem equatorHalfTurn_equatorHalfTurn (α β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorHalfTurn β (equatorHalfTurn α p) = rotAxis (2 * β - 2 * α) p := by
  ext i
  fin_cases i <;> simp [equatorHalfTurn, rotAxis_apply, Real.cos_sub, Real.sin_sub] <;> ring

/-- The half turn is its own inverse. -/
theorem equatorHalfTurn_equatorHalfTurn_self (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorHalfTurn α (equatorHalfTurn α p) = p := by
  rw [equatorHalfTurn_equatorHalfTurn, sub_self]
  ext i
  fin_cases i <;> simp [rotAxis_apply]

/-- The half turn keeps the height over its centre. -/
theorem inner_equatorHalfTurn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪equatorPoint α, equatorHalfTurn α p⟫ = ⟪equatorPoint α, p⟫ := by
  rw [← equatorTurn_of_cos_eq_neg_one (θ := fun _ => Real.pi) Real.cos_pi, inner_equatorTurn]

/-- The half turn keeps the norm. -/
theorem norm_equatorHalfTurn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖equatorHalfTurn α p‖ = ‖p‖ := by
  rw [← equatorTurn_of_cos_eq_neg_one (θ := fun _ => Real.pi) Real.cos_pi, norm_equatorTurn]

/-- The half turn about one point carries the frame at another to the frame at the reflected
one. -/
theorem equatorFrame_equatorHalfTurn (α β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorFrame (2 * α - β) (equatorHalfTurn α p) =
      !₂[equatorFrame β p 0, -equatorFrame β p 1, -equatorFrame β p 2] := by
  ext i
  fin_cases i <;>
    simp [equatorFrame_apply, equatorHalfTurn, Real.cos_sub, Real.sin_sub]
  · linear_combination (Real.cos β * p 1 + Real.sin β * p 2) *
      Real.sin_sq_add_cos_sq (2 * α)
  · linear_combination (Real.sin β * p 1 - Real.cos β * p 2) *
      Real.sin_sq_add_cos_sq (2 * α)

/-- The height of a half-turned point over the reflected centre. -/
theorem inner_reflect_equatorHalfTurn (α β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪equatorPoint (2 * α - β), equatorHalfTurn α p⟫ = ⟪equatorPoint β, p⟫ := by
  rw [← equatorFrame_zero, equatorFrame_equatorHalfTurn, ← equatorFrame_zero]
  simp

/-- The half turn about one point carries turns about another to turns about the reflected
one. -/
theorem equatorTurn_equatorHalfTurn (α β : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorTurn (2 * α - β) θ (equatorHalfTurn α p) =
      equatorHalfTurn α (equatorTurn β θ p) := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rw [equatorFrame_equatorHalfTurn, equatorFrame_equatorHalfTurn, equatorTurn,
    LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [axisTwist_apply] <;> ring

/-- **A turn commutes with the turns of the caps on which it is the identity**: caps off its own,
or caps in which its angle is a full turn. -/
theorem equatorTurn_comm {α β b : ℝ} {θ η : ℝ → ℝ} (hη : ∀ t ≤ b, Real.cos (η t) = 1)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ = 1 → b < ⟪equatorPoint β, q⟫ →
      Real.cos (θ ⟪equatorPoint α, q⟫) = 1) (hp : ‖p‖ = 1) :
    equatorTurn α θ (equatorTurn β η p) = equatorTurn β η (equatorTurn α θ p) := by
  by_cases h : b < ⟪equatorPoint β, p⟫
  · rw [equatorTurn_of_cos_eq_one (θ := θ) (hd p hp h),
      equatorTurn_of_cos_eq_one (θ := θ) (hd _ (by simpa using hp) (by simpa using h))]
  · rw [equatorTurn_of_cos_eq_one (θ := η) (hη _ (not_lt.1 h))]
    refine (equatorTurn_of_cos_eq_one (hη _ (le_of_not_gt fun h' => h ?_))).symm
    have h'' := hd _ (by simpa using hp) h'
    rw [inner_equatorTurn] at h''
    rwa [equatorTurn_of_cos_eq_one h''] at h'

/-- **A half turn of a cap carries the turns of the caps inside it to the turns of the reflected
caps.** -/
theorem equatorTurn_conj {α β b c : ℝ} {θ η : ℝ → ℝ} (hθ : ∀ t, b ≤ t → Real.cos (θ t) = -1)
    (hη : ∀ t ≤ c, Real.cos (η t) = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ = 1 → c < ⟪equatorPoint β, q⟫ →
      b ≤ ⟪equatorPoint α, q⟫) (hp : ‖p‖ = 1) :
    equatorTurn α θ (equatorTurn β η p) =
      equatorTurn (2 * α - β) η (equatorTurn α θ p) := by
  have hin : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ = 1 → c < ⟪equatorPoint β, q⟫ →
      equatorTurn α θ q = equatorHalfTurn α q := fun q hq h =>
    equatorTurn_of_cos_eq_neg_one (hθ _ (hd q hq h))
  by_cases h : c < ⟪equatorPoint β, p⟫
  · rw [hin _ (by simpa using hp) (by simpa using h), hin p hp h, equatorTurn_equatorHalfTurn]
  · rw [equatorTurn_of_cos_eq_one (θ := η) (hη _ (not_lt.1 h))]
    refine (equatorTurn_of_cos_eq_one (hη _ (le_of_not_gt fun h' => h ?_))).symm
    set q := equatorHalfTurn α (equatorTurn α θ p)
    have hq : c < ⟪equatorPoint β, q⟫ := by
      rw [← inner_reflect_equatorHalfTurn α β q, equatorHalfTurn_equatorHalfTurn_self]
      exact h'
    have hq1 : ‖q‖ = 1 := by simpa [q, norm_equatorHalfTurn] using hp
    have e := hin q hq1 hq
    rw [equatorHalfTurn_equatorHalfTurn_self] at e
    have := congrArg (equatorTurn α fun t => -θ t) e
    rw [equatorTurn_neg_equatorTurn, equatorTurn_neg_equatorTurn] at this
    exact this ▸ hq

/-- Points inside a cap of radius less than `A` about one centre are outside the cap of radius
`B` about another, if the centres are at least `A + B` apart. -/
theorem inner_le_of_add_le {α β A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ Real.pi)
    (hd : Real.cos (α - β) ≤ Real.cos (A + B)) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1)
    (h : Real.cos A < ⟪equatorPoint α, q⟫) : ⟪equatorPoint β, q⟫ ≤ Real.cos B := by
  by_contra! h'
  have e : ∀ γ, ⟪equatorPoint γ, q⟫ = Real.cos (angle (equatorPoint γ) q) := fun γ => by
    rw [cos_angle, norm_equatorPoint, hq]
    simp
  rw [e] at h h'
  have mem : ∀ γ, angle (equatorPoint γ) q ∈ Set.Icc 0 Real.pi := fun γ =>
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hA' := (Real.strictAntiOn_cos.lt_iff_gt ⟨hA, by linarith⟩ (mem α)).1 h
  have hB' := (Real.strictAntiOn_cos.lt_iff_gt ⟨hB, by linarith⟩ (mem β)).1 h'
  have hsum := angle_le_angle_add_angle (equatorPoint α) q (equatorPoint β)
  rw [angle_comm q] at hsum
  have hcos : Real.cos (angle (equatorPoint α) (equatorPoint β)) = Real.cos (α - β) := by
    rw [cos_angle, norm_equatorPoint, norm_equatorPoint, inner_equatorPoint]
    simp
  rw [← hcos] at hd
  have := (Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith, hAB⟩).1 hd
  linarith

/-- The cap of radius `A` about one centre lies in the cap of radius `B` about another, if the
centres are at most `B - A` apart. -/
theorem le_inner_of_le {α β A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ Real.pi)
    (hd : Real.cos (B - A) ≤ Real.cos (α - β)) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1)
    (h : Real.cos A < ⟪equatorPoint β, q⟫) : Real.cos B ≤ ⟪equatorPoint α, q⟫ := by
  have e : ∀ γ, ⟪equatorPoint γ, q⟫ = Real.cos (angle (equatorPoint γ) q) := fun γ => by
    rw [cos_angle, norm_equatorPoint, hq]
    simp
  rw [e] at h ⊢
  have hA' := (Real.strictAntiOn_cos.lt_iff_gt ⟨hA, by linarith⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 h
  have hsum := angle_le_angle_add_angle (equatorPoint α) (equatorPoint β) q
  have hcos : Real.cos (angle (equatorPoint α) (equatorPoint β)) = Real.cos (α - β) := by
    rw [cos_angle, norm_equatorPoint, norm_equatorPoint, inner_equatorPoint]
    simp
  rw [← hcos] at hd
  have := (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 hd
  exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hB (by linarith)

/-- A turn with smooth angles is smooth. -/
theorem contDiff_equatorTurn (α : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (equatorTurn α θ) :=
  (equatorFrame α).symm.contDiff.comp ((contDiff_axisTwist hθ).comp (equatorFrame α).contDiff)

end Surface

namespace Manifold

attribute [local instance] fact_finrank_euclideanSpace_succ

/-- The restriction of a turn about a point of the equator to the unit sphere, as a bijection. -/
def sphereEquatorTurnEquiv (α : ℝ) (θ : ℝ → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1
    where
  toFun x := ⟨Surface.equatorTurn α θ x.1, mem_sphere_zero_iff_norm.2
    ((Surface.norm_equatorTurn α θ x.1).trans (mem_sphere_zero_iff_norm.1 x.2))⟩
  invFun x := ⟨Surface.equatorTurn α (fun t => -θ t) x.1, mem_sphere_zero_iff_norm.2
    ((Surface.norm_equatorTurn α _ x.1).trans (mem_sphere_zero_iff_norm.1 x.2))⟩
  left_inv x := Subtype.ext (Surface.equatorTurn_neg_equatorTurn α θ x.1)
  right_inv x := Subtype.ext (by
    simpa using Surface.equatorTurn_neg_equatorTurn α (fun t => -θ t) x.1)

/-- The restriction of a turn with smooth angles to the sphere is smooth. -/
theorem contMDiff_sphereEquatorTurnEquiv (α : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereEquatorTurnEquiv α θ) := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => Surface.equatorTurn α θ x.1) :=
    (Surface.contDiff_equatorTurn α hθ).contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere fun x => (sphereEquatorTurnEquiv α θ x).2

/-- The **turn of the sphere about a point of the equator** with the smooth angle function `θ`, as
a diffeomorphism. -/
def sphereEquatorTurn (α : ℝ) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 where
  toEquiv := sphereEquatorTurnEquiv α θ
  contMDiff_toFun := contMDiff_sphereEquatorTurnEquiv α hθ
  contMDiff_invFun := contMDiff_sphereEquatorTurnEquiv α hθ.neg

/-- The turn of the sphere acts on a point as the turn of three-space does. -/
theorem sphereEquatorTurn_val (α : ℝ) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :
    (sphereEquatorTurn α θ hθ x).1 = Surface.equatorTurn α θ x.1 :=
  rfl

/-- A turn about a point of the equator whose angle is a multiple of a full turn near the
antipode preserves the standard orientation of the sphere. -/
theorem preserves_sphereEquatorTurn {α : ℝ} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (h : ∀ᶠ t in nhds (-1 : ℝ), Real.cos (θ t) = 1) :
    (sphereOrientation 2).Preserves (sphereOrientation 2) (sphereEquatorTurn α θ hθ) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) := connectedSpace_sphere 2
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
    ⟨-Surface.equatorPoint α, by simp⟩
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
      inner ℝ (Surface.equatorPoint α) y.1 :=
    continuous_const.inner continuous_subtype_val
  have hx : inner ℝ (Surface.equatorPoint α) x₀.1 = (-1 : ℝ) := by simp [x₀]
  have he : id =ᶠ[nhds x₀] (sphereEquatorTurn α θ hθ :
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) := by
    filter_upwards [(hc.tendsto' x₀ (-1) hx).eventually h] with y hy
    exact Subtype.ext (Surface.equatorTurn_of_cos_eq_one hy).symm
  intro x
  exact (((sphereOrientation 2).preservesAt_id x₀).congr_of_eventuallyEq he
    ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => (sphereEquatorTurn α θ hθ).isLocalDiffeomorph y) (Set.mem_univ x₀) (Set.mem_univ x)

end Manifold
