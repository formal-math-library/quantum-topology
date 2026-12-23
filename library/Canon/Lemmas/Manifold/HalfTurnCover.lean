/-
Functions on the half-turn manifold and on the three-torus, its double cover.
-/
import Canon.Lemmas.Manifold.HalfTurnFrame
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Functions on the half-turn manifold and on its double cover

The half-turn manifold is the quotient of the three-torus by the half turn, and its twisted
frame lifts to the torus: the lift of the `i`-th field is the combination of the coordinate
fields of the torus with the coefficients of the `i`-th row of the rotation by the angle
`2 π q₀` about the first axis.  This file relates functions and their derivatives on the two
manifolds.

## Main definitions

* `Manifold.HalfTurn.torusTwist q`: the rotation by the angle `2 π q₀` at the point `q` of the
  torus.
* `Manifold.HalfTurn.torusTwistDeriv i F`: the derivative of a function `F` on the torus along
  the lift of the `i`-th field of the twisted frame.
* `Manifold.HalfTurn.fiberAvg F`: the function on the half-turn manifold whose value at a point
  is the average of the function `F` on the torus over the two points above it.
* `Manifold.HalfTurn.torusComponents c`: the components in the coordinate frame of the torus of
  the pull-back of the two-form with components `c` in the twisted frame.

## Main results

* `Manifold.HalfTurn.frameDeriv_frame_mk`: derivatives along the twisted frame are computed on
  the torus.
* `Manifold.HalfTurn.torusTwistDeriv_comp_halfTurn`: the lifted frame is invariant under the
  half turn.
* `Manifold.HalfTurn.contMDiff_fiberAvg`: the average over the fibres of a smooth function is
  smooth.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rotation by the angle `2 π q₀` about the first axis of `ℝ³`, at the point `q` of the
three-torus with first coordinate `q₀`: its rows are the coefficients in the coordinate frame
of the torus of the lifts of the fields of the twisted frame of the half-turn manifold. -/
def torusTwist (q : FlatTorus 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  twistMatrix (FlatTorus.lift q 0)

/-- The rotation at the image in the torus of a point of `ℝ³`. -/
theorem torusTwist_proj (z : EuclideanSpace ℝ (Fin 3)) :
    torusTwist (FlatTorus.proj z) = twistMatrix (z 0) := by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj z)) 0
  rw [torusTwist, ← twistMatrix_add_intCast _ n, ← hn]
  congr 1
  ring

/-- The half turn multiplies the last two columns of the rotation by `-1`. -/
theorem torusTwist_halfTurn (q : FlatTorus 3) (i j : Fin 3) :
    torusTwist (FlatTorus.halfTurn q) i j =
      if j = 0 then torusTwist q i j else -torusTwist q i j := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  rw [← proj_screw, torusTwist_proj, torusTwist_proj, screw_apply, if_pos rfl,
    twistMatrix_add_half]

/-- The coefficients of the rotation, read on `ℝ³`, are the coordinates of the twisted frame. -/
theorem torusTwist_comp_proj (i j : Fin 3) :
    (fun q => torusTwist q i j) ∘ FlatTorus.proj = fun z => twist i z j := by
  funext z
  simp only [Function.comp_apply, torusTwist_proj, twist_apply]

/-- The coefficients of the rotation are smooth functions on the torus. -/
theorem contMDiff_torusTwist (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q => torusTwist q i j := by
  rw [FlatTorus.contMDiff_iff_contDiff_comp_proj, torusTwist_comp_proj]
  exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
    (contDiff_twist i)

/-- The derivatives of the coefficients of the rotation along the coordinate fields of the
torus: they only depend on the first coordinate, and turn with it. -/
theorem frameDeriv_torusTwist (m i j : Fin 3) (q : FlatTorus 3) :
    frameDeriv FlatTorus.torusFrame m (fun q => torusTwist q i j) q =
      if m = 0 then 2 * Real.pi * ∑ k, twistDeriv i k * torusTwist q k j else 0 := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  rw [FlatTorus.frameDeriv_torusFrame_proj, torusTwist_comp_proj]
  have hd : DifferentiableAt ℝ (twist i) z := (contDiff_twist i).differentiable (by simp) z
  have h1 : fderiv ℝ (fun w => twist i w j) z =
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ (twist i) z) :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp z
      hd.hasFDerivAt).fderiv
  rw [h1, ContinuousLinearMap.comp_apply, fderiv_twist]
  by_cases hm : m = 0
  · subst hm
    simp [torusTwist_proj, twist_apply, Finset.mul_sum]
  · simp [hm]

/-- The derivative of a function `F` on the three-torus along the lift of the `i`-th field of
the twisted frame of the half-turn manifold: the combination of its derivatives along the
coordinate fields with the coefficients of the `i`-th row of the rotation. -/
def torusTwistDeriv (i : Fin 3) (F : FlatTorus 3 → V) (q : FlatTorus 3) : V :=
  ∑ m, torusTwist q i m • frameDeriv FlatTorus.torusFrame m F q

/-- Derivatives along the twisted frame of the half-turn manifold are computed on the torus:
the derivative of `f` along the `i`-th field, at the image of `q`, is the derivative at `q` of
the composite of `f` with the projection along the lifted field. -/
theorem frameDeriv_frame_mk (i : Fin 3) (f : HalfTurn → V) (q : FlatTorus 3) :
    frameDeriv frame i f (mk q) = torusTwistDeriv i (f ∘ mk) q := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  have h1 : frameDeriv frame i f (mk (FlatTorus.proj z)) = fderiv ℝ (f ∘ proj) z (twist i z) :=
    frameDeriv_frame_proj i f z
  have h2 : (f ∘ mk) ∘ FlatTorus.proj = f ∘ proj := rfl
  have h3 : twist i z = ∑ m, twistMatrix (z 0) i m • EuclideanSpace.single m (1 : ℝ) := by
    ext l
    simp [twist_apply, Finset.sum_apply, Pi.single_apply]
  rw [h1, torusTwistDeriv]
  simp only [FlatTorus.frameDeriv_torusFrame_proj, torusTwist_proj, h2]
  rw [h3, map_sum]
  simp only [map_smul]

/-- The derivative along a coordinate field of the torus of the composite of a function with
the half turn: the half turn fixes the first coordinate field and reverses the two others. -/
theorem frameDeriv_torusFrame_comp_halfTurn (m : Fin 3) (F : FlatTorus 3 → V)
    (q : FlatTorus 3) :
    frameDeriv FlatTorus.torusFrame m (F ∘ FlatTorus.halfTurn) q =
      (if m = 0 then (1 : ℝ) else -1) •
        frameDeriv FlatTorus.torusFrame m F (FlatTorus.halfTurn q) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  rw [← proj_screw, FlatTorus.frameDeriv_torusFrame_proj, FlatTorus.frameDeriv_torusFrame_proj]
  have h : (F ∘ FlatTorus.halfTurn) ∘ FlatTorus.proj =
      (fun y => (F ∘ FlatTorus.proj) (y + EuclideanSpace.single 0 (1 / 2 : ℝ))) ∘
        rot.toContinuousLinearEquiv := by
    funext y
    simp only [Function.comp_apply, ← proj_screw]
    rfl
  rw [h, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right,
    ContinuousLinearMap.comp_apply]
  have hrot : (rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single m (1 : ℝ)) =
      (if m = 0 then (1 : ℝ) else -1) • EuclideanSpace.single m (1 : ℝ) := by
    ext l
    change rot (EuclideanSpace.single m (1 : ℝ)) l = _
    rw [rot_apply]
    by_cases hm : m = 0 <;> by_cases hl : l = 0 <;> by_cases hlm : l = m <;>
      simp_all
  rw [hrot, map_smul]
  rfl

/-- The lifted twisted frame of the torus is invariant under the half turn: the derivative of
`F ∘ halfTurn` along a lifted field at `q` is the derivative of `F` at the image of `q`. -/
theorem torusTwistDeriv_comp_halfTurn (i : Fin 3) (F : FlatTorus 3 → V) (q : FlatTorus 3) :
    torusTwistDeriv i (F ∘ FlatTorus.halfTurn) q = torusTwistDeriv i F (FlatTorus.halfTurn q) := by
  simp only [torusTwistDeriv, frameDeriv_torusFrame_comp_halfTurn, torusTwist_halfTurn]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m = 0 <;> simp [h]

/-- The average over the fibres of the projection of the three-torus onto the half-turn
manifold: the value of `fiberAvg F` at a point is the mean of the values of `F` at the two
points of the torus above it. -/
def fiberAvg (F : FlatTorus 3 → V) (Q : HalfTurn) : V :=
  (1 / 2 : ℝ) • (F (Quotient.out Q) + F (FlatTorus.halfTurn (Quotient.out Q)))

/-- The average over the fibres at the image of a point `q` of the torus is the mean of the
values at `q` and at its image under the half turn. -/
theorem fiberAvg_mk (F : FlatTorus 3 → V) (q : FlatTorus 3) :
    fiberAvg F (mk q) = (1 / 2 : ℝ) • (F q + F (FlatTorus.halfTurn q)) := by
  have h : mk q = mk (Quotient.out (mk q)) := (Quotient.out_eq' (mk q)).symm
  rcases mk_eq_mk_iff.1 h with h1 | h1
  · rw [fiberAvg, h1]
  · rw [fiberAvg, h1, FlatTorus.halfTurn_halfTurn, add_comm]

/-- The average over the fibres of a smooth function on the torus is a smooth function on the
half-turn manifold. -/
theorem contMDiff_fiberAvg {F : FlatTorus 3 → V} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (fiberAvg F) := by
  rw [contMDiff_iff_contDiff_comp_proj]
  have hF' : ContDiff ℝ ∞ (F ∘ FlatTorus.proj) :=
    (FlatTorus.contMDiff_iff_contDiff_comp_proj F).1 hF
  have h : fiberAvg F ∘ proj = fun z => (1 / 2 : ℝ) •
      ((F ∘ FlatTorus.proj) z + (F ∘ FlatTorus.proj)
        (rot.toContinuousLinearEquiv z + EuclideanSpace.single 0 (1 / 2 : ℝ))) := by
    funext z
    change fiberAvg F (mk (FlatTorus.proj z)) = _
    rw [fiberAvg_mk, ← proj_screw]
    rfl
  rw [h]
  exact (hF'.add (hF'.comp ((rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3)).contDiff.add contDiff_const))).const_smul _

/-- The components in the coordinate frame of the torus of the pull-back of a two-form of the
half-turn manifold with components `c` in the twisted frame: the components of a two-form on the
pairs of fields `e (i + 1), e (i + 2)` of an orthonormal frame turn like the coefficients of a
vector, so the components of the pull-back are `∑ j, R j i * c j` for the rotation `R`. -/
def torusComponents (c : HalfTurn → Fin 3 → ℝ) (q : FlatTorus 3) : Fin 3 → ℝ :=
  fun i => ∑ j, torusTwist q j i * c (mk q) j

/-- The first component of the pull-back is the first component of the form, and the two
others change sign under the half turn. -/
theorem torusComponents_halfTurn (c : HalfTurn → Fin 3 → ℝ) (q : FlatTorus 3) (i : Fin 3) :
    torusComponents c (FlatTorus.halfTurn q) i =
      if i = 0 then torusComponents c q i else -torusComponents c q i := by
  simp only [torusComponents, torusTwist_halfTurn, mk_halfTurn]
  by_cases h : i = 0 <;> simp [h]

/-- The first component of the pull-back is the first component of the form. -/
theorem torusComponents_zero (c : HalfTurn → Fin 3 → ℝ) (q : FlatTorus 3) :
    torusComponents c q 0 = c (mk q) 0 := by
  simp [torusComponents, torusTwist, twistMatrix, Fin.sum_univ_three]

end HalfTurn

end Manifold
