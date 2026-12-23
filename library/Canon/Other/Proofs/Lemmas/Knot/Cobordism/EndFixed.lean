import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Diffeomorphisms of space-time fixing a level

A diffeomorphism fixing a horizontal space pointwise fixes horizontal vectors there; if it also
preserves the slab `0 ≤ t ≤ 1` and the level is one of its ends, it keeps vectors rising in time
rising.
-/

noncomputable section

open Set

namespace Canon.EndFixed

/-- The differential of the inverse inverts the differential. -/
theorem fderiv_symm_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : V ≃ V}
    (he : Differentiable ℝ e) (he' : Differentiable ℝ e.symm) (p u : V) :
    fderiv ℝ e.symm (e p) (fderiv ℝ e p u) = u := by
  have h := ((he' (e p)).hasFDerivAt.comp p (he p).hasFDerivAt)
  rw [show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply] at h
  exact congrArg (fun L : V →L[ℝ] V => L u) (h.unique (hasFDerivAt_id p))

/-- The differential inverts the differential of the inverse. -/
theorem fderiv_fderiv_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : V ≃ V}
    (he : Differentiable ℝ e) (he' : Differentiable ℝ e.symm) (q u : V) :
    fderiv ℝ e (e.symm q) (fderiv ℝ e.symm q u) = u :=
  fderiv_symm_fderiv (e := e.symm) he' he q u

/-- The differential at a point inverts the differential of the inverse at its image. -/
theorem fderiv_apply_fderiv_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : V ≃ V}
    (he : Differentiable ℝ e) (he' : Differentiable ℝ e.symm) (p u : V) :
    fderiv ℝ e p (fderiv ℝ e.symm (e p) u) = u := by
  simpa using fderiv_fderiv_symm he he' (e p) u

/-- A map fixing a level pointwise fixes horizontal vectors there. -/
theorem fderiv_horizontal {f : SpaceTime → SpaceTime} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x, t)) (hfix : ∀ y, f (y, t) = (y, t))
    (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ f (x, t) (v, 0) = (v, 0) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (y, t))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 := hf.hasFDerivAt.comp x h1
  rw [show (f ∘ fun y : EuclideanSpace ℝ (Fin 3) => (y, t)) = fun y => (y, t) from funext hfix]
    at h2
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] SpaceTime => L v) (h2.unique h1)

/-- A diffeomorphism fixing an end of the slab pointwise and preserving the slab keeps vectors
rising in time rising at that end. -/
theorem fderiv_rising {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm)
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t = 0 ∨ t = 1)
    (hfix : ∀ y, e (y, t) = (y, t)) (x : EuclideanSpace ℝ (Fin 3)) {u : SpaceTime} (hu : 0 < u.2) :
    0 < (fderiv ℝ e (x, t) u).2 := by
  set D := fderiv ℝ e (x, t) with hD
  have hsplit : ∀ u : SpaceTime, (D u).2 = u.2 * (D (0, 1)).2 := fun u => by
    have h : u = (u.1, 0) + u.2 • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    conv_lhs => rw [h, map_add, map_smul, hD, fderiv_horizontal (he _) hfix, ← hD]
    simp
  have hf : HasDerivAt (fun s : ℝ => (e (x, s)).2) (D (0, 1)).2 t := by
    have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt t
      ((he (x, t)).hasFDerivAt.comp_hasDerivAt t h1)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, (e (x, s)).2 ∈ Icc (0 : ℝ) 1 := fun s hs => (hslab (x, s)).2 hs
  have hnonneg : 0 ≤ (D (0, 1)).2 := by
    have hfd := hf.hasDerivWithinAt (s := Icc 0 1) |>.hasFDerivWithinAt
    rcases ht with rfl | rfl
    · have hmin : IsLocalMinOn (fun s : ℝ => (e (x, s)).2) (Icc 0 1) 0 :=
        eventually_nhdsWithin_of_forall fun s hs => by simpa [hfix x] using (hin s hs).1
      simpa using hmin.hasFDerivWithinAt_nonneg hfd (y := (1 : ℝ))
        (mem_posTangentConeAt_of_segment_subset (by simp))
    · have hmax : IsLocalMaxOn (fun s : ℝ => (e (x, s)).2) (Icc 0 1) 1 :=
        eventually_nhdsWithin_of_forall fun s hs => by simpa [hfix x] using (hin s hs).2
      simpa using hmax.hasFDerivWithinAt_nonpos hfd (y := (-1 : ℝ))
        (mem_posTangentConeAt_of_segment_subset
          (by simp [segment_symm]))
  refine (hsplit u).symm ▸ mul_pos hu (hnonneg.lt_of_ne' fun h0 => ?_)
  have h1 := fderiv_fderiv_symm he he' (x, t) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
  rw [show e.symm (x, t) = (x, t) from e.symm_apply_eq.2 (hfix x).symm, ← hD] at h1
  have h2 := hsplit (fderiv ℝ e.symm (x, t) (0, 1))
  rw [h1, h0, mul_zero] at h2
  exact one_ne_zero h2

end Canon.EndFixed
