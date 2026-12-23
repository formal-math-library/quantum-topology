import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlockPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow

/-!
# The blackboard coordinates

Along a curve with immersed shadow the blackboard field and the vertical give linear coordinates.
The plane moved along with a closed braid has the models of these, and a frame map whose field
turns `k` times against the blackboard field turns the circle pattern by `k q`.

## Main definitions

* `Canon.blackboardFrame`: the blackboard coordinates.

## Main results

* `Canon.StrandSystem.isPatternModel_frameAlong_iff`: the moved plane is the blackboard frame.
* `Canon.isPatternModel_circlePattern_iff`: the turns of the field turn the pattern.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Real Topology
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Fields that make positive frames with one third field are homotopic framings. -/
theorem areFramingsHomotopic_of_triple_pos {c A A' B : ℝ → E} (hA : ContDiff ℝ ∞ A)
    (hAp : Periodic A 1) (hA' : ContDiff ℝ ∞ A') (hAp' : Periodic A' 1)
    (h : ∀ x, 0 < triple (deriv c x) (A x) (B x))
    (h' : ∀ x, 0 < triple (deriv c x) (A' x) (B x)) : AreFramingsHomotopic c A A' := by
  have hS : ∀ u, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u x => (1 - Real.smoothTransition u) • A x + Real.smoothTransition u • A' x,
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hA.comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hA'.comp contDiff_snd)),
    fun u => ⟨(hA.const_smul _).add (hA'.const_smul _), fun x => by simp only [hAp x, hAp' x],
      fun x r e => ?_⟩, by simp, by simp⟩
  have h0 : triple (deriv c x) (r • deriv c x) (B x) = 0 := by simp [triple_def]; ring
  rw [← e] at h0
  have hsum : (1 - Real.smoothTransition u) * triple (deriv c x) (A x) (B x) +
      Real.smoothTransition u * triple (deriv c x) (A' x) (B x) = 0 := by
    rw [← h0]; simp [triple_def]; ring
  rcases (hS u).1.eq_or_lt with h1 | h1
  · rw [← h1] at hsum
    linarith [h x]
  · linarith [mul_nonneg (sub_nonneg.2 (hS u).2) (h x).le, mul_pos h1 (h' x)]

/-- The blackboard coordinates along a curve. -/
def blackboardFrame (γ : ℝ → E) : ℝ → ℂ → E :=
  linFrame γ (blackboardField γ) fun _ => !₂[0, 0, 1]

/-- The blackboard coordinates twisted `k` times. -/
private lemma blackboardFrame_mul_circle (γ : ℝ → E) (k : ℤ) (x : ℝ) (ζ : ℂ) :
    blackboardFrame γ x (circlePattern k x * ζ) =
      linFrame γ (turnedField γ fun t => k * (2 * π) * t)
        (normalField γ (fun t => -Real.sin (k * (2 * π) * t))
          fun t => Real.cos (k * (2 * π) * t)) x ζ := by
  simp only [blackboardFrame, linFrame, circlePattern,
    show 2 * (π : ℂ) * ((k : ℂ) * x) = (((k * (2 * π) * x : ℝ)) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    turnedField, normalField]
  module

variable {γ : ℝ → E} (hγ : IsShadowImmersed γ)

lemma triple_blackboard (x : ℝ) : triple (deriv γ x) (blackboardField γ x) !₂[0, 0, 1] =
    deriv γ x 0 ^ 2 + deriv γ x 1 ^ 2 := by
  simp [triple_def, blackboardField]; ring

include hγ

lemma periodic_blackboardField : Periodic (blackboardField γ) 1 := fun x => by
  have : deriv γ (x + 1) = deriv γ x := by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · x) (funext hγ.periodic)
  simp [blackboardField, this]

lemma contDiff_blackboardField : ContDiff ℝ ∞ (blackboardField γ) := by
  have h := contDiff_euclidean.1 hγ.contDiff_deriv
  have h0 := h 0
  have h1 := h 1
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [blackboardField] <;>
    first | exact h1.neg | exact h0 | exact contDiff_const

lemma deriv_ne_zero_of_isShadowImmersed (x : ℝ) : deriv γ x ≠ 0 := fun h => by
  simpa [h] using hγ.sq_pos x

variable (hinj : ∀ x x', γ x = γ x' → ∃ k : ℤ, x' = x + k)

include hinj

/-- The blackboard coordinates of an embedded curve are a frame map. -/
theorem isFrameMap_blackboardFrame : IsFrameMap (blackboardFrame γ) :=
  isFrameMap_linFrame hγ.smooth (contDiff_blackboardField hγ) contDiff_const hγ.periodic
    (periodic_blackboardField hγ) (fun _ => rfl) hinj fun x => by
      rw [triple_blackboard]; exact hγ.sq_pos x

/-- A frame map whose field turns `k` times against the blackboard field turns circle patterns
by `k q` turns. -/
theorem isPatternModel_circlePattern_iff {G : ℝ → ℂ → E} (hG : IsFrameMap G)
    (hax : (fun x => G x 0) = γ) {k : ℤ}
    (hk : AreFramingsHomotopic γ (frameField G) (turnedField γ fun t => k * (2 * π) * t))
    {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : IsCoprime p q) {M : Link} :
    IsPatternModel G q (circlePattern p) M ↔
      IsPatternModel (blackboardFrame γ) q (circlePattern (p + k * q)) M := by
  have hs := isSeparatedPattern_circlePattern hq hp
  have hper : ∀ f : ℝ → ℝ, Periodic f (2 * π) →
      Periodic (fun t => f (k * (2 * π) * t)) 1 := fun f hf t => by
    have := hf.int_mul k (k * (2 * π) * t)
    show f _ = f _
    rw [← this]
    ring_nf
  have hBs : ContDiff ℝ ∞ (normalField γ (fun t => -Real.sin (k * (2 * π) * t))
      fun t => Real.cos (k * (2 * π) * t)) :=
    ((contDiff_const.mul contDiff_id).sin.neg.smul (contDiff_blackboardField hγ)).add
      ((contDiff_const.mul contDiff_id).cos.smul contDiff_const)
  have hBp : Periodic (normalField γ (fun t => -Real.sin (k * (2 * π) * t))
      fun t => Real.cos (k * (2 * π) * t)) 1 := fun t => by
    simp only [normalField, periodic_blackboardField hγ t, hper _ Real.sin_periodic t,
      hper _ Real.cos_periodic t]
  rw [hG.isPatternModel_iff hq (contDiff_circlePattern p) hs, hax,
    isPatternModel_linFrame_iff hq (contDiff_circlePattern p) hs hγ.smooth hγ.periodic
      (deriv_ne_zero_of_isShadowImmersed hγ) hinj (hG.contDiff_fderiv_apply _)
      (hG.periodic_fderiv_apply _) hBs hBp
      (fun x => by rw [← hax, hG.deriv_axis]; exact hG.triple_pos x) (fun x => ?_) hk]
  · refine eventually_congr (Eventually.of_forall fun ε => forall_congr' fun L => imp_congr_left ?_)
    refine exists_congr fun e => Eq.congr_right (funext fun t => ?_)
    rw [← blackboardFrame_mul_circle, mul_smul_comm]
    congr 2
    simp only [circlePattern, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h : triple (deriv γ x) (turnedField γ (fun t => k * (2 * π) * t) x)
        (normalField γ (fun t => -Real.sin (k * (2 * π) * t))
          (fun t => Real.cos (k * (2 * π) * t)) x) = deriv γ x 0 ^ 2 + deriv γ x 1 ^ 2 := by
      simp [triple_def, turnedField, normalField, blackboardField]
      linear_combination (deriv γ x 0 ^ 2 + deriv γ x 1 ^ 2) *
        Real.sin_sq_add_cos_sq (k * (2 * π) * x)
    rw [h]
    exact hγ.sq_pos x

omit hγ hinj in
/-- The plane moved along with a point of a single cycle has the models of the blackboard
coordinates of its axis. -/
theorem StrandSystem.isPatternModel_frameAlong_iff {n : ℕ} (P : StrandSystem n) {i : Fin n}
    (hi : minimalPeriod P.perm i = n) (hγ : IsShadowImmersed fun x => P.frameAlong i x 0)
    {q : ℕ} {w : ℝ → ℂ} (hq : 0 < q) (hw : ContDiff ℝ ∞ w) (hws : IsSeparatedPattern q w)
    {M : Link} :
    IsPatternModel (P.frameAlong i) q w M ↔
      IsPatternModel (blackboardFrame fun x => P.frameAlong i x 0) q w M := by
  have hG := P.isFrameMap_frameAlong hi
  have hB : (fun x => fderiv ℝ (uncurry (P.frameAlong i)) (x, 0) (0, Complex.I)) =
      fun _ => (!₂[0, 0, 1] : E) := funext (P.fderiv_frameAlong_imaginary i)
  have hpos : ∀ x, 0 < triple (deriv (fun x => P.frameAlong i x 0) x)
      (frameField (P.frameAlong i) x) !₂[0, 0, 1] := fun x => by
    rw [hG.deriv_axis, ← P.fderiv_frameAlong_imaginary i x]
    exact hG.triple_pos x
  have hbb : ∀ x, 0 < triple (deriv (fun x => P.frameAlong i x 0) x)
      (blackboardField (fun x => P.frameAlong i x 0) x) !₂[0, 0, 1] := fun x => by
    rw [triple_blackboard]; exact hγ.sq_pos x
  rw [hG.isPatternModel_iff hq hw hws, hB, blackboardFrame]
  exact isPatternModel_linFrame_iff hq hw hws hγ.smooth hγ.periodic
    (deriv_ne_zero_of_isShadowImmersed hγ) hG.injective_axis contDiff_const (fun _ => rfl)
    contDiff_const (fun _ => rfl) hpos hbb
    (areFramingsHomotopic_of_triple_pos (B := fun _ => !₂[0, 0, 1]) (hG.contDiff_fderiv_apply _)
      (hG.periodic_fderiv_apply _) (contDiff_blackboardField hγ) (periodic_blackboardField hγ)
      hpos hbb)

end Canon
