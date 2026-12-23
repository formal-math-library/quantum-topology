/-
Space without a line: a circle around the line and a circle beside it are not related by
`C_k`-moves.
-/
import Canon.Lemmas.Clasper.TreeWinding
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Euclidean

/-!
# Circles in space without a line

Space without the vertical axis is a connected 3-manifold in which a closed curve goes a number
of times around the missing axis.  Surgery on a strict tree clasper changes a link inside a
neighbourhood of the clasper on which the angle about the axis is a continuous real function,
so this number is the same for the closed components of two links related by a `C_k`-move
(`Clasper.Link.CEquivalent.sameWinding`).  The unit circle around the axis and a unit circle
beside the axis are therefore `C_k`-equivalent for no `k`.

## Main definitions and results

* `Clasper.offAxis`: space without the vertical axis, an open subset of `ℝ³`.
* `Clasper.isConnected_offAxis`: space without the vertical axis is connected.
* `Clasper.roundCircle`, `Clasper.sideCircle`: the unit circle of the horizontal plane about
  the origin, which goes once around the axis, and the one about the point `(3, 0, 0)`, which
  does not go around it, as links in space without the axis.
* `Clasper.not_sameWinding_roundCircle_sideCircle`: the two circles do not wind equally often
  with respect to the angle about the axis.
* `Clasper.not_cEquivalent_roundCircle_sideCircle`: they are `C_k`-equivalent for no `k`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- Space without the vertical axis: the open subset of `ℝ³` of the points `x` with
`(x 0, x 1) ≠ (0, 0)`, a connected 3-manifold. -/
def offAxis : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | x 0 ≠ 0 ∨ x 1 ≠ 0},
    (isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const).union
      (isOpen_ne_fun (EuclideanSpace.proj (1 : Fin 3)).continuous continuous_const)⟩

/-- Space without the vertical axis is connected: it is the image of the product of the
punctured plane and the line. -/
theorem isConnected_offAxis : IsConnected (offAxis : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h0 : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _
  have h1 : IsConnected (({0}ᶜ : Set ℂ) ×ˢ (Set.univ : Set ℝ)) := h0.prod isConnected_univ
  let f : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[p.1.re, p.1.im, p.2]
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  have himg : f '' (({0}ᶜ : Set ℂ) ×ˢ (Set.univ : Set ℝ)) = offAxis := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      show p.1.re ≠ 0 ∨ p.1.im ≠ 0
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hp (Complex.ext h.1 h.2)
    · intro hx
      have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := hx
      refine ⟨(⟨x 0, x 1⟩, x 2), ⟨fun h => ?_, Set.mem_univ _⟩, ?_⟩
      · have h2 : (⟨x 0, x 1⟩ : ℂ) = 0 := h
        rcases hx' with h' | h'
        · exact h' (congrArg Complex.re h2)
        · exact h' (congrArg Complex.im h2)
      · ext i
        fin_cases i <;> rfl
  exact himg ▸ h1.image f hf.continuousOn

/-- Space without the vertical axis is a connected space. -/
instance connectedSpace_offAxis : ConnectedSpace offAxis :=
  isConnected_iff_connectedSpace.1 isConnected_offAxis

/-- The unit circle of the horizontal plane about the origin, as a link without arcs in space
without the vertical axis: it goes once around the axis. -/
def roundCircle : Link (𝓡 3) offAxis (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  Link.ofLink (Knot.unknot.restrict offAxis fun i t => by
    show Knot.unknot i t 0 ≠ 0 ∨ Knot.unknot i t 1 ≠ 0
    have e0 : Knot.unknot i t 0 = Real.cos t := rfl
    have e1 : Knot.unknot i t 1 = Real.sin t := rfl
    rw [e0, e1]
    by_contra h
    rw [not_or, not_not, not_not] at h
    have h1 := Real.cos_sq_add_sin_sq t
    rw [h.1, h.2] at h1
    norm_num at h1)

/-- The unit circle of the horizontal plane about the point `(3, 0, 0)`, as a link without arcs
in space without the vertical axis: it does not go around the axis. -/
def sideCircle : Link (𝓡 3) offAxis (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  Link.ofLink ((Knot.unknot.translate (EuclideanSpace.single (0 : Fin 3) 3)).restrict offAxis
    fun i t => by
      show (Knot.unknot i t + EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) 0 ≠ 0 ∨ _
      have e0 : Knot.unknot i t 0 = Real.cos t := rfl
      refine Or.inl ?_
      have h1 := Real.neg_one_le_cos t
      simp only [PiLp.add_apply, e0, PiLp.single_apply, if_true]
      intro h
      linarith)

/-- The points of the circle around the axis. -/
theorem roundCircle_apply (t : ℝ) :
    ((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.cos t, Real.sin t, 0] := by
  show Knot.unknot 0 t = _
  have e0 : Knot.unknot 0 t 0 = Real.cos t := rfl
  have e1 : Knot.unknot 0 t 1 = Real.sin t := rfl
  have e2 : Knot.unknot 0 t 2 = 0 := rfl
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- The points of the circle beside the axis. -/
theorem sideCircle_apply (t : ℝ) :
    ((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
      !₂[3 + Real.cos t, Real.sin t, 0] := by
  show Knot.unknot 0 t + EuclideanSpace.single (0 : Fin 3) (3 : ℝ) = _
  have e0 : Knot.unknot 0 t 0 = Real.cos t := rfl
  have e1 : Knot.unknot 0 t 1 = Real.sin t := rfl
  have e2 : Knot.unknot 0 t 2 = 0 := rfl
  ext i
  fin_cases i <;> simp [e0, e1, e2, add_comm]

/-- The horizontal part of a point of space without the vertical axis, a non-zero complex
number. -/
def axisCoord (x : offAxis) : ℂ :=
  ((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) + ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I

/-- The horizontal part is continuous. -/
theorem continuous_axisCoord : Continuous axisCoord := by
  have h0 : Continuous fun x : offAxis => (x : EuclideanSpace ℝ (Fin 3)) 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  have h1 : Continuous fun x : offAxis => (x : EuclideanSpace ℝ (Fin 3)) 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- The horizontal part of a point off the axis is not zero. -/
theorem axisCoord_ne_zero (x : offAxis) : axisCoord x ≠ 0 := by
  intro h
  have hre : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    simpa [axisCoord] using congrArg Complex.re h
  have him : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    simpa [axisCoord] using congrArg Complex.im h
  rcases x.2 with h0 | h1
  · exact h0 hre
  · exact h1 him

/-- The direction about the vertical axis of a point of space without the axis, as a point of
the circle. -/
def axisAngle (x : offAxis) : Circle :=
  ⟨axisCoord x / ‖axisCoord x‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (axisCoord_ne_zero x))]⟩

/-- The direction about the axis is continuous. -/
theorem continuous_axisAngle : Continuous axisAngle :=
  Continuous.subtype_mk (continuous_axisCoord.div
    (Complex.continuous_ofReal.comp continuous_axisCoord.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (axisCoord_ne_zero x))) _

/-- The circle around the axis turns once about it. -/
theorem axisAngle_roundCircle (t : ℝ) : axisAngle (roundCircle.toFun 0 t) = Circle.exp t := by
  apply Subtype.ext
  show axisCoord (roundCircle.toFun 0 t) / ‖axisCoord (roundCircle.toFun 0 t)‖ = _
  have hz : axisCoord (roundCircle.toFun 0 t) = Complex.exp (t * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    show ((((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
      ((((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I = _
    rw [roundCircle_apply]
    simp
  rw [hz, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Circle.coe_exp]

/-- The direction about the axis of the points of the circle beside the axis is the exponential
of a continuous real function of period `2π`, the argument of the horizontal part. -/
theorem axisAngle_sideCircle (t : ℝ) :
    axisAngle (sideCircle.toFun 0 t) =
      Circle.exp (Complex.arg (((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I)) := by
  apply Subtype.ext
  show axisCoord (sideCircle.toFun 0 t) / ‖axisCoord (sideCircle.toFun 0 t)‖ = _
  have hz : axisCoord (sideCircle.toFun 0 t) =
      ((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    show ((((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
      ((((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I = _
    rw [sideCircle_apply]
    simp
  have hne : axisCoord (sideCircle.toFun 0 t) ≠ 0 := axisCoord_ne_zero _
  rw [hz] at hne ⊢
  rw [Circle.coe_exp]
  have h1 := Complex.norm_mul_exp_arg_mul_I
    (((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I)
  have hn : ((‖((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
  rw [div_eq_iff hn, mul_comm (Complex.exp _)]
  exact h1.symm

/-- In space without the vertical axis, the unit circle around the axis and the unit circle
about the point `(3, 0, 0)` do not wind equally often with respect to the angle about the axis:
the first goes once around the axis, the second does not go around it. -/
theorem not_sameWinding_roundCircle_sideCircle :
    ¬ SameWinding axisAngle (roundCircle.toFun 0) (sideCircle.toFun 0) := by
  intro hs
  have hz : ∀ t : ℝ, ((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I ∈
      Complex.slitPlane := fun t => by
    refine Or.inl ?_
    have h1 := Real.neg_one_le_cos t
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    linarith
  have hb : Continuous fun t : ℝ =>
      Complex.arg (((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hc : Continuous fun t : ℝ =>
        ((3 + Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (continuous_const.add Real.continuous_cos)).add
        ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hz t)) hc.continuousAt
  refine not_sameWinding_of_lift (d := 1) (d' := 0) continuous_id hb axisAngle_roundCircle
    axisAngle_sideCircle (fun t => ?_) (fun t => ?_) one_ne_zero hs
  · show t + 2 * Real.pi = t + ((1 : ℤ) : ℝ) * (2 * Real.pi)
    push_cast
    ring
  · show Complex.arg (((3 + Real.cos (t + 2 * Real.pi) : ℝ) : ℂ) +
      (Real.sin (t + 2 * Real.pi) : ℂ) * Complex.I) = _ + ((0 : ℤ) : ℝ) * (2 * Real.pi)
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    ring

/-- **A circle around a line and a circle beside it.**  In space without the vertical axis, a
connected 3-manifold, the unit circle around the axis and the unit circle about the point
`(3, 0, 0)` are `C_k`-equivalent for no `k` and no orientation: a closed component of two
`C_k`-equivalent links goes equally often around the axis. -/
theorem not_cEquivalent_roundCircle_sideCircle (o : Manifold.Orientation (𝓡 3) offAxis)
    (k : ℕ) : ¬ Link.CEquivalent o k roundCircle sideCircle := fun h =>
  not_sameWinding_roundCircle_sideCircle (h.sameWinding continuous_axisAngle 0)

end Clasper
