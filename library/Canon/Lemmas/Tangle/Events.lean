/-
Events of a smooth family of tangles: the times at which the projection to the `(x, z)`-plane
fails to be generic in the mildest possible way, and the hybrids used to pass such a time.
-/
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve

/-!
# Events of a family of tangles

Along a generic isotopy of tangles the projection to the `(x, z)`-plane is generic except at
finitely many times.  At such a time exactly one of three things happens at one point of the
plane: one branch of the projection has a cusp, two branches are tangent, or three branches pass
through the point.  This file states these events for a family `F : ℝ → TangleB a c` in terms of
the moving plane curves `TangleB.projCurve F k`, the projections of the components, and of the
system maps of `Canon.Lemmas.Reidemeister.Smooth.MovingCurve`.

## Main definitions

* `TangleB.det2L`: the determinant `TangleB.det2` as an area form on the plane `ℝ × ℝ`.
* `TangleB.projCurve F k`: the projection of the `k`-th component of the family, as a moving plane
  curve.
* `TangleB.GenericOff T x`: the projection of `T` is generic away from the point `x` of the plane.
* `TangleB.IsCuspEvent`, `TangleB.IsTangencyEvent`, `TangleB.IsTripleEvent`: the three nondegenerate
  events; `TangleB.IsEventTime F e`: at time `e` exactly one event happens, at one point of the
  plane, and the projection is generic away from it.
* `TangleB.IsCollared F η ζ`: near the top and bottom faces all members of the family consist of
  vertical segments over the end points.
* `TangleB.hybridCurve`, `TangleB.IsHybrid`: the tangle that follows the family up to the time
  `p.2` near a point of the plane and up to the time `p.1` away from it.
-/

open Set Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The determinant of two vectors of the plane `ℝ × ℝ`, as a continuous bilinear form. -/
noncomputable def det2L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The bilinear form `det2L` is the determinant. -/
@[simp]
theorem det2L_apply (u v : ℝ × ℝ) : det2L u v = det2 u v := by
  simp [det2L, det2]

/-- The determinant is an area form on the plane `ℝ × ℝ`. -/
theorem isAreaForm_det2L : IsAreaForm det2L where
  finrank_eq := by simp
  self u := by simp [det2, mul_comm]
  exists_ne := ⟨(1, 0), (0, 1), by simp [det2]⟩

/-- The projection to the `(x, z)`-plane as a continuous linear map. -/
noncomputable def projL : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The linear map `projL` is the projection. -/
@[simp]
theorem projL_apply (p : ℝ × ℝ × ℝ) : projL p = proj p := rfl

/-- The projection to the `(x, z)`-plane of the `k`-th component of a family of tangles, as a
moving plane curve: the point of parameter `t` at time `u`. -/
def projCurve (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u t : ℝ) : ℝ × ℝ :=
  proj (familyCurve F k u t)

/-- The components of a smooth family of tangles are jointly smooth. -/
theorem IsSmoothFamily.contDiff_familyCurve {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (k : Fin a ⊕ Fin c) : ContDiff ℝ ∞ fun p : ℝ × ℝ => familyCurve F k p.1 p.2 := by
  cases k with
  | inl i => exact hF.2.2.1 i
  | inr j => exact hF.2.2.2 j

/-- The projections of the components of a smooth family of tangles are moving plane curves. -/
theorem IsSmoothFamily.contDiff_projCurve {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (k : Fin a ⊕ Fin c) : ContDiff ℝ ∞ fun p : ℝ × ℝ => projCurve F k p.1 p.2 :=
  projL.contDiff.comp (hF.contDiff_familyCurve k)

/-- The projection of the tangle `T` is generic away from the point `x` of the plane: the three
conditions of `TangleB.HasGenericProjection` hold for the points of `T` that do not lie over
`x`. -/
def GenericOff (T : TangleB a c) (x : ℝ × ℝ) : Prop :=
  (∀ j ∈ T.jets, proj j.1 ≠ x → proj j.2 ≠ 0) ∧
  (∀ j ∈ T.jets, ∀ j' ∈ T.jets, j.1 ≠ j'.1 → proj j.1 = proj j'.1 → proj j.1 ≠ x →
    det2 (proj j.2) (proj j'.2) ≠ 0) ∧
  ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, ∀ r ∈ T.carrier,
    proj p = proj q → proj q = proj r → proj p ≠ x → p = q ∨ q = r ∨ p = r

/-- A tangle in generic position is generic away from every point. -/
theorem HasGenericProjection.genericOff {T : TangleB a c} (h : T.HasGenericProjection)
    (x : ℝ × ℝ) : T.GenericOff x :=
  ⟨fun j hj _ => h.1 j hj, fun j hj j' hj' hne hp _ => h.2.1 j hj j' hj' hne hp,
    fun p hp q hq r hr h₁ h₂ _ => h.2.2 p hp q hq r hr h₁ h₂⟩

/-- At time `e` the `k`-th component of the family has a nondegenerate cusp at the parameter
`t₀`: the projected velocity vanishes there, the zero of the velocity is nondegenerate as a
function of time and parameter, the second and third derivatives of the projected curve are
linearly independent, and no other point of the tangle lies over the cusp. -/
structure IsCuspEvent (F : ℝ → TangleB a c) (e : ℝ) (k : Fin a ⊕ Fin c) (t₀ : ℝ) : Prop where
  /-- The parameter lies in the parameter set of the component. -/
  mem : t₀ ∈ familyDomain k
  /-- The projected velocity vanishes. -/
  deriv_eq_zero : deriv (projCurve F k e) t₀ = 0
  /-- The zero of the projected velocity is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (cuspMap (projCurve F k)) (e, t₀))
  /-- The second and third derivatives are linearly independent. -/
  det_ne_zero :
    det2 (iteratedDeriv 2 (projCurve F k e) t₀) (iteratedDeriv 3 (projCurve F k e) t₀) ≠ 0
  /-- No other point of the tangle lies over the cusp. -/
  alone : ∀ k' t', t' ∈ familyDomain k' → projCurve F k' e t' = projCurve F k e t₀ →
    familyCurve F k' e t' = familyCurve F k e t₀

/-- At time `e` the components `k₁` and `k₂` of the family have a nondegenerate tangency at the
parameters `t₁` and `t₂`: two distinct points of the tangle lie over one point of the plane, the
projected velocities there are nonzero and parallel, the tangency is nondegenerate as a zero of
`Reidemeister.Smooth.tangencyMap` in either order of the two branches, and no third point of the
tangle lies over the point. -/
structure IsTangencyEvent (F : ℝ → TangleB a c) (e : ℝ) (k₁ : Fin a ⊕ Fin c) (t₁ : ℝ)
    (k₂ : Fin a ⊕ Fin c) (t₂ : ℝ) : Prop where
  /-- The first parameter lies in the parameter set of its component. -/
  mem₁ : t₁ ∈ familyDomain k₁
  /-- The second parameter lies in the parameter set of its component. -/
  mem₂ : t₂ ∈ familyDomain k₂
  /-- The two points of the tangle are distinct. -/
  ne : familyCurve F k₁ e t₁ ≠ familyCurve F k₂ e t₂
  /-- The two points lie over the same point of the plane. -/
  proj_eq : projCurve F k₁ e t₁ = projCurve F k₂ e t₂
  /-- The first projected velocity does not vanish. -/
  deriv_ne_zero₁ : deriv (projCurve F k₁ e) t₁ ≠ 0
  /-- The second projected velocity does not vanish. -/
  deriv_ne_zero₂ : deriv (projCurve F k₂ e) t₂ ≠ 0
  /-- The projected velocities are parallel. -/
  det_eq_zero : det2 (deriv (projCurve F k₁ e) t₁) (deriv (projCurve F k₂ e) t₂) = 0
  /-- The tangency is nondegenerate. -/
  injective_fderiv : Function.Injective
    (fderiv ℝ (tangencyMap det2L (projCurve F k₁) (projCurve F k₂)) (e, t₁, t₂))
  /-- The tangency is nondegenerate, the branches taken in the other order. -/
  injective_fderiv' : Function.Injective
    (fderiv ℝ (tangencyMap det2L (projCurve F k₂) (projCurve F k₁)) (e, t₂, t₁))
  /-- No third point of the tangle lies over the point of tangency. -/
  alone : ∀ k' t', t' ∈ familyDomain k' → projCurve F k' e t' = projCurve F k₁ e t₁ →
    familyCurve F k' e t' = familyCurve F k₁ e t₁ ∨ familyCurve F k' e t' = familyCurve F k₂ e t₂

/-- At time `e` the family has a nondegenerate triple point at the parameters `t 0`, `t 1`, `t 2`
of the components `k 0`, `k 1`, `k 2`: three distinct points of the tangle lie over one point of
the plane, the projected velocities are pairwise linearly independent, the triple point is
nondegenerate as a zero of `Reidemeister.Smooth.tripleMap` for every order of the three branches,
and no fourth point of the tangle lies over the point. -/
structure IsTripleEvent (F : ℝ → TangleB a c) (e : ℝ) (k : Fin 3 → Fin a ⊕ Fin c)
    (t : Fin 3 → ℝ) : Prop where
  /-- The parameters lie in the parameter sets of their components. -/
  mem : ∀ l, t l ∈ familyDomain (k l)
  /-- The three points of the tangle are distinct. -/
  ne : ∀ l l', l ≠ l' → familyCurve F (k l) e (t l) ≠ familyCurve F (k l') e (t l')
  /-- The three points lie over the same point of the plane. -/
  proj_eq : ∀ l, projCurve F (k l) e (t l) = projCurve F (k 0) e (t 0)
  /-- The projected velocities are pairwise linearly independent. -/
  det_ne_zero : ∀ l l', l ≠ l' →
    det2 (deriv (projCurve F (k l) e) (t l)) (deriv (projCurve F (k l') e) (t l')) ≠ 0
  /-- The triple point is nondegenerate, for every order of the branches. -/
  injective_fderiv : ∀ σ : Equiv.Perm (Fin 3), Function.Injective
    (fderiv ℝ (tripleMap (projCurve F (k (σ 0))) (projCurve F (k (σ 1))) (projCurve F (k (σ 2))))
      (e, t (σ 0), t (σ 1), t (σ 2)))
  /-- No fourth point of the tangle lies over the triple point. -/
  alone : ∀ k' t', t' ∈ familyDomain k' → projCurve F k' e t' = projCurve F (k 0) e (t 0) →
    ∃ l, familyCurve F k' e t' = familyCurve F (k l) e (t l)

/-- At time `e` exactly one event happens in the family `F`, at the point `x` of the plane: a
nondegenerate cusp, a nondegenerate tangency or a nondegenerate triple point over `x`, the
projection of `F e` being generic away from `x`. -/
def IsEventAt (F : ℝ → TangleB a c) (e : ℝ) (x : ℝ × ℝ) : Prop :=
  (F e).GenericOff x ∧
    ((∃ k t₀, IsCuspEvent F e k t₀ ∧ projCurve F k e t₀ = x) ∨
      (∃ k₁ t₁ k₂ t₂, IsTangencyEvent F e k₁ t₁ k₂ t₂ ∧ projCurve F k₁ e t₁ = x) ∨
      ∃ k t, IsTripleEvent F e k t ∧ projCurve F (k 0) e (t 0) = x)

/-- The time `e` is an event time of the family `F`: exactly one event happens, at one point of
the plane. -/
def IsEventTime (F : ℝ → TangleB a c) (e : ℝ) : Prop :=
  ∃ x, IsEventAt F e x

/-- The family `F` is collared: for the parameters within `η` of the two ends every arc of every
member runs on the vertical line through its end point, in the plane `y = 0`, and all other
points of the members stay at distance at least `ζ` from the top and bottom faces. -/
def IsCollared (F : ℝ → TangleB a c) (η ζ : ℝ) : Prop :=
  0 < η ∧ η < 1 / 2 ∧ 0 < ζ ∧
  (∀ u i, ∀ t ∈ Icc (0 : ℝ) η,
    ((F u).arc i t).1 = ((F u).arc i 0).1 ∧ ((F u).arc i t).2.1 = 0) ∧
  (∀ u i, ∀ t ∈ Icc (1 - η) (1 : ℝ),
    ((F u).arc i t).1 = ((F u).arc i 1).1 ∧ ((F u).arc i t).2.1 = 0) ∧
  (∀ u i, ∀ t ∈ Icc η (1 - η),
    ζ ≤ ((F u).arc i t).2.2 ∧ ((F u).arc i t).2.2 ≤ (F u).height - ζ) ∧
  ∀ u j t, ζ ≤ ((F u).circle j t).2.2 ∧ ((F u).circle j t).2.2 ≤ (F u).height - ζ

/-- The time at which the hybrid of the family `F` for the cut-off function `χ` and the pair of
times `p` sits at the parameter `τ` of the `k`-th component: `p.1` where `χ` vanishes at the
projection of the point of `F e`, and `p.2` where `χ` is `1` there. -/
def hybridTime (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c) (p : ℝ × ℝ)
    (τ : ℝ) : ℝ :=
  p.1 + (p.2 - p.1) * χ (projCurve F k e τ)

/-- The `k`-th component of the hybrid of the family `F` for the cut-off function `χ` and the
pair of times `p`: the point of parameter `τ` is taken at the time `hybridTime F e χ k p τ`. -/
def hybridCurve (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c) (p : ℝ × ℝ)
    (τ : ℝ) : ℝ × ℝ × ℝ :=
  familyCurve F k (hybridTime F e χ k p τ) τ

/-- The tangle `H` is the hybrid of the family `F` for the cut-off function `χ` and the pair of
times `p`: it lies in the box of the family and its components are the curves
`TangleB.hybridCurve`. -/
def IsHybrid (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (H : TangleB a c) : Prop :=
  H.width = (F e).width ∧ H.height = (F e).height ∧
  (∀ i τ, H.arc i τ = hybridCurve F e χ (Sum.inl i) p τ) ∧
  ∀ j τ, H.circle j τ = hybridCurve F e χ (Sum.inr j) p τ

/-- On the diagonal the hybrid curve is the curve of the family. -/
theorem hybridCurve_diag (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (u τ : ℝ) : hybridCurve F e χ k (u, u) τ = familyCurve F k u τ := by
  simp [hybridCurve, hybridTime]

/-- The difference of the depths of two points is at most their distance. -/
theorem abs_depth_sub_le (p q : ℝ × ℝ × ℝ) : |p.2.1 - q.2.1| ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- A member of a smooth family is its own hybrid for a pair of equal times. -/
theorem isHybrid_diag {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (e : ℝ) (χ : ℝ × ℝ → ℝ) (s : ℝ) :
    IsHybrid F e χ (s, s) (F s) :=
  ⟨hF.width_eq s e, hF.height_eq s e, fun i τ => (hybridCurve_diag F e χ (Sum.inl i) s τ).symm,
    fun j τ => (hybridCurve_diag F e χ (Sum.inr j) s τ).symm⟩

end TangleB
