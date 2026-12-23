/-
The coupon in the ball, in the source and in the proofs.
-/
import Canon.Bridge.Proofs.CGP.State.ReadingInvariance
import Canon.Lemmas.Links5.Proofs.CouponBall.Strands
import Canon.Published5.CouponBall

/-!
# The coupon in the ball

After the straightening of the ball the coupon of the source is the coupon of the proofs, with
another height.

## Main results

* `Links5.isBaseChange_height`: the change of the height keeps the bases.
* `Links5.apply_coupon`: the image of the coupon of the source.
-/

open scoped Manifold ContDiff Topology
open Set Function CGP CGP.DecoratedSurface QuantumGroup.UnrolledSl2
open RibbonGraphB (unitSquare)
open Canon (unitBallDomain)
open Canon.CouponBall (couponSquare)
open Canon.SpherePlane (embedding)
open Skein (ofCoords3)
open CategoryTheory MonoidalCategory

noncomputable section

namespace Links5

/-- A change of the height keeps the bases of the square. -/
theorem isBaseChange_height {ρ : ℝ → ℝ} (h : ContDiff ℝ ∞ ρ) (hm : StrictMonoOn ρ (Icc 0 1))
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 1) : IsBaseChange fun q => (q.1, ρ q.2) := by
  have hb : BijOn ρ (Icc 0 1) (Icc 0 1) := by
    refine ⟨fun x hx => ?_, hm.injOn, ?_⟩
    · rw [← h0, ← h1]
      exact ⟨hm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1,
        hm.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
    · have := intermediate_value_Icc zero_le_one h.continuous.continuousOn
      rwa [h0, h1] at this
  have hlevel : ∀ x, x = 0 ∨ x = 1 → ρ x = x := by
    rintro _ (rfl | rfl)
    exacts [h0, h1]
  refine ⟨contDiff_fst.prodMk (h.comp contDiff_snd), ?_, fun q _ hq => hlevel _ hq,
    fun q _ hq => Prod.ext rfl (hlevel _ hq), fun q _ _ => ?_⟩
  · have h2 : Icc (0 : ℝ × ℝ) 1 = Icc 0 1 ×ˢ Icc 0 1 := Icc_prod_eq _ _
    rw [h2]
    exact (bijOn_id _).prodMap hb
  · have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, ρ q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((fderiv ℝ ρ q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
      hasFDerivAt_fst.prodMk (((h.differentiable (by simp) _).hasFDerivAt).comp q hasFDerivAt_snd)
    rw [h2.fderiv]
    exact one_pos

/-- The point of the sphere of the source given by a real number, on the great circle. -/
theorem coe_realPoint (n : ℕ) (t : ℝ) :
    (Published5.realPoint n t).1 = embedding !₂[realAxis n t, 0] := by
  refine (IsStandardSphere.planeVector_eq _ _).trans ?_
  ext i
  fin_cases i <;> simp [stereoVector, embedding, realAxis, div_eq_inv_mul]

variable {r : ℕ} [NeZero r]

/-- **The coupon of the source in the ball of the proofs** is the coupon there, with another
height. -/
theorem apply_coupon {U : List (WeightModuleB r × Bool)}
    {f : 𝟙_ (WeightModuleB r) ⟶ Published5.signedProduct U} {S S' : DecoratedSurface r}
    {W : BordismB S.surface S'.surface} {T : CobordismGraph (S := S) (S' := S') W}
    {ι : W.carrier → ℝ × ℝ × ℝ} (hfig : T.figure.image ι = Published5.couponFigure f)
    {n : ℕ} (hn : n = U.length) {η : Fin n → ℝ}
    {Ψ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → ℝ}
    (h : IsStraightening n η Ψ Φ ρ) {φ : W.carrier → unitBallDomain.Space}
    (hφ : ∀ x, unitBallDomain.val (φ x) = Φ (ofCoords3 (ι x)))
    {w : (unitSquare → W.carrier) × Arrow (WeightModuleB r)} (hw : w ∈ T.figure.2) :
    w.2 = Arrow.mk f ∧ ∀ q : unitSquare, φ (w.1 q) = couponSquare (q.1.1, ρ q.1.2) := by
  have h1 : (ι ∘ w.1, w.2) ∈ (T.figure.image ι).2 := ⟨w, hw, rfl⟩
  rw [hfig] at h1
  have h2 := mem_singleton_iff.1 h1
  refine ⟨congrArg Prod.snd h2, fun q => unitBallDomain.val_injective ?_⟩
  have h3 : ι (w.1 q) = spherePoint 0 ((1 + q.1.2) / 4)
      (Published5.realPoint U.length ((U.length + 1) * q.1.1)) := congrFun (congrArg Prod.fst h2) q
  rw [Canon.CouponBall.val_couponSquare, hφ, h3, ofCoords3_spherePoint, coe_realPoint, ← hn]
  exact h.coupon q.1 ⟨⟨q.2.1.1, q.2.2.1⟩, q.2.1.2, q.2.2.2⟩

end Links5

end
