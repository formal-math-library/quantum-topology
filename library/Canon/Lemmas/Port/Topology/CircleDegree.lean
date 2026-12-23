import Canon.Lemmas.Port.Topology.CircleWinding
import Mathlib.Analysis.Convex.Contractible

/-!
# The degree of loops of the circle

A loop of the circle with a lift increasing by `2πk` is in the class of the loop that goes round
`k` times, and these classes form the fundamental group.
-/

noncomputable section

open scoped unitInterval

namespace Circle

/-- A loop with a lift that increases by `2πk` is in the class of `powerLoop' k`. -/
theorem mk_eq_powerLoop' {p : Path (1 : Circle) 1} {k : ℤ} (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = p s) (hd : L 1 - L 0 = 2 * Real.pi * k) :
    FundamentalGroup.fromPath (.mk p) = FundamentalGroup.fromPath (.mk (powerLoop' k)) := by
  have h0 : Circle.exp (L 0) = 1 := (hL 0).trans p.source
  let A : Path (L 0) (L 0 + 2 * Real.pi * k) :=
    ⟨L, rfl, show L 1 = _ by linarith⟩
  let B : Path (L 0) (L 0 + 2 * Real.pi * k) :=
    ⟨⟨fun s => L 0 + 2 * Real.pi * k * s, by fun_prop⟩, by simp, by simp⟩
  obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic A B).map Circle.exp
  have e1 : (1 : Circle) = Circle.exp (L 0 + 2 * Real.pi * k) := by
    rw [← hd, add_sub_cancel]; exact ((hL 1).trans p.target).symm
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  have hA : p = (A.map Circle.exp.continuous).cast h0.symm e1 :=
    Path.ext (funext fun s => (hL s).symm)
  have hB : powerLoop' k = (B.map Circle.exp.continuous).cast h0.symm e1 :=
    Path.ext (funext fun s => by
      show Circle.exp (2 * Real.pi * k * s) = Circle.exp (L 0 + 2 * Real.pi * k * s)
      rw [Circle.exp_add, h0, one_mul])
  rw [hA, hB]
  exact ⟨Path.Homotopy.pathCast F h0.symm e1⟩

/-- The classes of the loops `powerLoop' k`, as a homomorphism. -/
def powerLoopHom' : Multiplicative ℤ →* FundamentalGroup Circle 1 where
  toFun k := FundamentalGroup.fromPath (.mk (powerLoop' k.toAdd))
  map_one' := powerLoop_eq_one_iff'.2 rfl
  map_mul' a b := by
    show _ = FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (powerLoop' b.toAdd)).trans
      (Path.Homotopic.Quotient.mk (powerLoop' a.toAdd)))
    rw [← Path.Homotopic.Quotient.mk_trans]
    let A : Path (0 : ℝ) (2 * Real.pi * b.toAdd) :=
      ⟨⟨fun s => 2 * Real.pi * b.toAdd * s, by fun_prop⟩, by simp, by simp⟩
    let B : Path (2 * Real.pi * b.toAdd) (2 * Real.pi * (a * b).toAdd) :=
      ⟨⟨fun s => 2 * Real.pi * b.toAdd + 2 * Real.pi * a.toAdd * s, by fun_prop⟩, by simp,
        by simp; ring⟩
    refine (mk_eq_powerLoop' (A.trans B).toContinuousMap (fun s => ?_) ?_).symm
    · show Circle.exp ((A.trans B) s) = _
      simp only [Path.trans_apply]
      split_ifs
      · rfl
      · show Circle.exp (2 * Real.pi * b.toAdd + _) = Circle.exp _
        rw [Circle.exp_add, show 2 * Real.pi * (b.toAdd : ℝ) = b.toAdd * (2 * Real.pi) by ring,
          Circle.exp_int_mul_two_pi, one_mul]
    · show (A.trans B) 1 - (A.trans B) 0 = _
      simp

theorem bijective_powerLoopHom' : Function.Bijective powerLoopHom' := by
  refine ⟨(injective_iff_map_eq_one _).2 fun k h =>
    Multiplicative.toAdd.injective (powerLoop_eq_one_iff'.1 h), fun γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
  let L : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath p.toContinuousMap 0 (by simp)
  have hL : ∀ s, Circle.exp (L s) = p s := fun s =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts p.toContinuousMap 0 (by simp)) s
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 ((hL 1).trans p.target)
  refine ⟨Multiplicative.ofAdd k, (mk_eq_powerLoop' L hL ?_).symm⟩
  rw [hk, show L 0 = 0 from Circle.isCoveringMap_exp.liftPath_zero _ _ _, sub_zero, toAdd_ofAdd]
  ring

/-- The fundamental group of the circle as the integers, anticlockwise. -/
def degreeEquiv' : FundamentalGroup Circle 1 ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective powerLoopHom' bijective_powerLoopHom').symm

theorem degreeEquiv_of_lift' {p : Path (1 : Circle) 1} {k : ℤ} (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = p s) (hd : L 1 - L 0 = 2 * Real.pi * k) :
    degreeEquiv' (FundamentalGroup.fromPath (.mk p)) = Multiplicative.ofAdd k := by
  rw [mk_eq_powerLoop' L hL hd, degreeEquiv', MulEquiv.symm_apply_eq]
  rfl

end Circle

end
