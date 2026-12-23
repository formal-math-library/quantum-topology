/-
Two-forms at pairs of points shaped by the coordinates of solid tori.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.AngleWedge
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubeContraction
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubePairs
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Correction

/-!
# Two-forms shaped along solid tori

A two-form `η` of pairs of points is shaped along the solid torus `T i` with one-form `ψ` over a
set `Y` if for `‖w‖ < ρ` and `y ∈ Y` it is at the pair `(T i (θ, w), y)` the sum of
`(dθ / 2π) ∧ ψ y` and its slice at the base point of the core.  It is shaped along two solid tori
with number `k` if at pairs of their points it is `k (dθ / 2π) ∧ (dθ' / 2π)`.

## Main definitions and results

* `Knot.Tube.deriv T i`: the differential of a solid torus.
* `Knot.Tube.IsTubeShaped`, `Knot.Tube.IsPairShaped`.
* `Knot.Tube.IsPairShaped.swap`: exchange of the two solid tori.
* `Knot.Tube.IsTubeShaped.of_pullback`: the first read on the covering by the cylinder.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Tube L)

/-- The differential of a solid torus. -/
def deriv (i : Fin n) (q : ℝ × ℂ) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q

/-- At the pairs of a point of the solid torus of radius `ρ` and a point of `Y` the form is
`(dθ / 2π) ∧ ψ` plus its slice at the base point of the core. -/
def IsTubeShaped (i : Fin n) (ρ : ℝ) (Y : Set M)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∀ (θ : ℝ) (w : ℂ), ‖w‖ < ρ → ∀ y ∈ Y,
    ∀ u v : (ℝ × ℂ) × EuclideanSpace ℝ (Fin 3),
      η (T i (θ, w), y) ![(T.deriv i (θ, w) u.1, u.2), (T.deriv i (θ, w) v.1, v.2)] =
        u.1.1 / (2 * Real.pi) * ψ y ![v.2] - v.1.1 / (2 * Real.pi) * ψ y ![u.2] +
          η (T i (0, 0), y) ![(0, u.2), (0, v.2)]

/-- At the pairs of points of the two solid tori of radius `ρ` the form is `k` times the wedge of
the two angles, in turns. -/
def IsPairShaped (i j : Fin n) (ρ : ℝ)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℝ) : Prop :=
  ∀ p q : ℝ × ℂ, ‖p.2‖ < ρ → ‖q.2‖ < ρ → ∀ u v : (ℝ × ℂ) × (ℝ × ℂ),
    η (T i p, T j q) ![(T.deriv i p u.1, T.deriv j q u.2), (T.deriv i p v.1, T.deriv j q v.2)] =
      k / (2 * Real.pi) ^ 2 * (u.1.1 * v.2.1 - v.1.1 * u.2.1)

variable {T} {i j : Fin n} {ρ ρ' k : ℝ} {Y Y' : Set M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- Shapes hold on smaller sets. -/
theorem IsTubeShaped.mono (h : T.IsTubeShaped i ρ Y η ψ) (hρ : ρ' ≤ ρ) (hY : Y' ⊆ Y) :
    T.IsTubeShaped i ρ' Y' η ψ :=
  fun θ w hw y hy => h θ w (hw.trans_le hρ) y (hY hy)

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Exchange**: an antisymmetric form shaped along two solid tori is so along them in the other
order, with the same number. -/
theorem IsPairShaped.swap
    (hs : pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap η = -η)
    (h : T.IsPairShaped i j ρ η k) : T.IsPairShaped j i ρ η k := by
  intro q p hq hp u v
  have e1 := congrArg (fun θ => θ (T j q, T i p)
    ![(T.deriv j q u.1, T.deriv i p u.2), (T.deriv j q v.1, T.deriv i p v.2)]) hs
  have e2 := h p q hp hq (u.2, u.1) (v.2, v.1)
  have e3 : ![(T.deriv i p u.2, T.deriv j q u.1), (T.deriv i p v.2, T.deriv j q v.1)] =
    fun l => ((![(T.deriv j q u.1, T.deriv i p u.2), (T.deriv j q v.1, T.deriv i p v.2)] l).2,
      (![(T.deriv j q u.1, T.deriv i p u.2), (T.deriv j q v.1, T.deriv i p v.2)] l).1) :=
    funext fun l => by fin_cases l <;> rfl
  refine neg_inj.1 ((e1.symm.trans ((pullback_swap_apply η _ _).trans
    ((congrArg (η (T i p, T j q)) e3).symm.trans e2))).trans ?_)
  ring

/-- The shape read on the covering of the pairs by the cylinder. -/
theorem IsTubeShaped.of_pullback
    (h : ∀ y ∈ Y, ∀ (w : ℂ) (θ : ℝ), ‖w‖ < ρ →
      pullback (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (T.pairMap i) η ((y, w), θ) =
        pullback (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
            (fun q : (M × ℂ) × ℝ => (T i (0, 0), q.1.1)) η ((y, w), θ) +
          pullback (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) tubeProj
            (angleWedge ψ) ((y, w), θ)) :
    T.IsTubeShaped i ρ Y η ψ := by
  intro θ w hw y hy u v
  set p : (M × ℂ) × ℝ := ((y, w), θ) with hp
  set a : Fin 2 → (EuclideanSpace ℝ (Fin 3) × ℂ) × ℝ :=
    ![((u.2, u.1.2), u.1.1), ((v.2, v.1.2), v.1.1)] with ha
  have e := congrArg
    (fun A : TangentSpace (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) p [⋀^Fin 2]→L[ℝ] ℝ => A a)
    (h y hy w θ hw)
  have e := ((pullback_apply _ _ p a).symm.trans e).trans
    ((ContinuousAlternatingMap.add_apply _ _ a).trans
      (congrArg₂ (fun r r' : ℝ => r + r') (pullback_apply _ _ p a) (pullback_apply _ _ p a)))
  have e1 : (fun l => mfderiv (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (T.pairMap i) p
      (a l)) = ![(T.deriv i (θ, w) u.1, u.2), (T.deriv i (θ, w) v.1, v.2)] :=
    funext fun l => by
      refine (T.mfderiv_pairMap_apply i p (a l)).trans ?_
      fin_cases l <;> rfl
  have hb : HasMFDerivAt (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
      (fun q : (M × ℂ) × ℝ => (T i (0, 0), q.1.1)) p _ :=
    (hasMFDerivAt_const (I' := 𝓡 3) (T i (0, 0)) p).prodMk
      ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
        (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p))
  have e0 : (fun l => mfderiv (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
      (fun q : (M × ℂ) × ℝ => (T i (0, 0), q.1.1)) p (a l)) = ![(0, u.2), (0, v.2)] :=
    funext fun l => by
      rw [hb.mfderiv]
      fin_cases l <;> rfl
  have ht : HasMFDerivAt (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) tubeProj p _ :=
    ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
      (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p)).prodMk
      (hasMFDerivAt_snd (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p)
  have e2 : (fun l => mfderiv (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) tubeProj p
      (a l)) = ![(u.2, u.1.1), (v.2, v.1.1)] :=
    funext fun l => by
      rw [ht.mfderiv]
      fin_cases l <;> rfl
  rw [e1, e0, e2] at e
  refine e.trans ?_
  rw [add_comm]
  refine congrArg (fun A : ℝ => A + η (T i (0, 0), y) ![(0, u.2), (0, v.2)]) ?_
  rw [angleWedge_apply, Fin.sum_univ_two]
  show (-1 : ℤ) ^ 0 • (u.1.1 / (2 * Real.pi) * ψ y _) +
    (-1 : ℤ) ^ 1 • (v.1.1 / (2 * Real.pi) * ψ y _) = _
  rw [pow_zero, pow_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  congr 3 <;> refine funext fun l => ?_ <;> fin_cases l <;> rfl

end Knot.Tube

end
