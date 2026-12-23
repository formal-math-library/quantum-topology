/-
Coordinates of an end which are adapted to a class.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.TorusEnd
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndPeriods

/-!
# Coordinates adapted to a class

Linear coordinates of an end are class coordinates of a real class when they keep the height, are
positive, the periods of the second coordinate are dense and the class takes on each class of the
torus the first coordinate of its period.  The coordinates of a datum are such, and may turn along
the end.  They are adapted when they also keep the field along the end.  A class which is non-zero
on the torus has adapted coordinates.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.IsClassCoord`,
  `SeibergWitten.TorsionSide.TorusManifold.IsPeriodCoord`: the coordinates.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_isPeriodCoord`: they exist.
* `SeibergWitten.TorsionSide.TorusManifold.IsPeriodCoord.angle_eq`: the combination of the two
  angles which is the first coordinate.
-/

open scoped Manifold ContDiff
open Set Manifold Module AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable (P : TorusManifold)

/-- The differential of an end in linear coordinates. -/
theorem mfderiv_endMap_apply (i : Fin P.numEnds) (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (y v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i A) y v =
      mfderiv endModel (𝓡 3) (P.torusEnd i) (torusCover (A y))
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (A y) (A v)) := by
  have hd1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) A y
      (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 A.hasFDerivAt
  have hd2 := (contMDiff_torusCover.mdifferentiableAt (x := A y) (by simp)).hasMFDerivAt
  have hd3 := ((P.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp)
    (torusCover (A y))).hasMFDerivAt
  rw [((hd3.comp _ hd2).comp y hd1).mfderiv (f := P.endMap i A)]
  rfl

variable {e : Fin 3 → P.Field}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : ℕ}
  (b : Basis (Fin n) ℤ P.H) (x : Fin n → ℝ) (i : Fin P.numEnds)

/-- Coordinates of the end `i` which carry the class `x`. -/
structure IsClassCoord (C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : Prop where
  /-- They keep the height. -/
  apply_two : ∀ y, C y 2 = y 2
  /-- The periods along the second coordinate are dense. -/
  dense : Dense (range fun k : ℤ × ℤ => C.symm ![(k.1 : ℝ), k.2, 0] 1)
  /-- They are positive. -/
  det_pos : ∀ y ∈ slab 1, 0 < (collarMatrix he (P.endMap i C) y).det
  /-- The class is the first coordinate of the periods. -/
  periods_eq : ∀ p q : integralH1 Torus →+ ℤ, IsWindingHom (fun z : Torus => (z.1 : ℂ)) p →
    IsWindingHom (fun z : Torus => (z.2 : ℂ)) q → ∀ c,
      b.constr ℤ x (P.classMap (integralH1.map (P.torus i) c)) = C.symm ![(p c : ℝ), q c, 0] 0

/-- Coordinates of the end `i` adapted to the class `x`. -/
structure IsPeriodCoord (C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : Prop
    extends P.IsClassCoord he b x i C where
  /-- They keep the field along the end. -/
  single_two : C (Pi.single 2 1) = Pi.single 2 1

/-- **A class which is non-zero on the torus of an end has adapted coordinates.** -/
theorem exists_isPeriodCoord
    (hx : ∃ c : integralH1 Torus, b.constr ℤ x (P.classMap (integralH1.map (P.torus i) c)) ≠ 0) :
    ∃ C, P.IsPeriodCoord he b x i C := by
  obtain ⟨F, a, a', -, -, hval, -, -⟩ := P.exists_circleMaps b x
  obtain ⟨p, q, -, -, hp, hq, -⟩ := exists_torus_classes
  have hab : a i ≠ 0 ∨ a' i ≠ 0 := by
    obtain ⟨c, hc⟩ := hx
    rw [hval i p q hp hq] at hc
    by_contra h
    push Not at h
    exact hc (by rw [h.1, h.2]; ring)
  obtain ⟨C, hC2, hCe, hcol, -, -, hdet, hdense, hform⟩ := P.exists_endCoordinates i he hab
  refine ⟨C, ⟨hC2, hdense, hdet, fun p q hp hq c => ?_⟩, hCe⟩
  set w : Fin 3 → ℝ := ![(p c : ℝ), q c, 0]
  obtain ⟨v', hv', heq⟩ := hform 0 (C.symm w)
  have hv : v' = mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (C 0) w := by
    refine (((P.isLocalDiffeomorph_torusEnd i) (torusCover (C 0))).mfderivToContinuousLinearEquiv
      (by simp)).injective ?_
    refine hv'.symm.trans ((P.mfderiv_endMap_apply i C 0 (C.symm w)).trans ?_)
    exact congrArg (fun z : Fin 3 → ℝ => mfderiv endModel (𝓡 3) (P.torusEnd i) (torusCover (C 0))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (C 0) z)) (C.apply_symm_apply w)
  rw [hv, (angularForm_torusCover _ _).1, (angularForm_torusCover _ _).2] at heq
  rw [hval i p q hp hq, ← heq]
  simp [w]

variable {P} {he} {b} {x} {i}

/-- **The combination of the angles which is the first coordinate.** -/
theorem IsPeriodCoord.angle_eq {C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (h : P.IsPeriodCoord he b x i C) {a a' : ℝ}
    (ha : ∀ (p q : integralH1 Torus →+ ℤ), IsWindingHom (fun z : Torus => (z.1 : ℂ)) p →
      IsWindingHom (fun z : Torus => (z.2 : ℂ)) q → ∀ c,
        b.constr ℤ x (P.classMap (integralH1.map (P.torus i) c)) = a * p c + a' * q c)
    (v : Fin 3 → ℝ) : a * C v 0 + a' * C v 1 = v 0 := by
  obtain ⟨p, q, c₁, c₂, hp, hq, h1, h2, h3, h4⟩ := exists_torus_classes
  have e1 := (ha p q hp hq c₁).symm.trans (h.periods_eq p q hp hq c₁)
  have e2 := (ha p q hp hq c₂).symm.trans (h.periods_eq p q hp hq c₂)
  simp [h1, h2] at e1
  simp [h3, h4] at e2
  have h0 : C.symm ![(1 : ℝ), 0, 0] = C.symm (Pi.single 0 1) := congrArg C.symm (by
    funext l
    fin_cases l <;> simp)
  have h0' : C.symm ![(0 : ℝ), 1, 0] = C.symm (Pi.single 1 1) := congrArg C.symm (by
    funext l
    fin_cases l <;> simp)
  have hC : ∀ w, C.symm w 0 = w 0 * a + w 1 * a' := fun w => by
    have h2' : C.symm (Pi.single 2 1) = Pi.single 2 1 :=
      C.symm_apply_eq.2 h.single_two.symm
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_smul, Fin.sum_univ_three, h2', ← h0, ← h0', ← e1, ← e2]
  have := hC (C v)
  rw [C.symm_apply_apply] at this
  rw [this]
  ring

end SeibergWitten.TorsionSide.TorusManifold
