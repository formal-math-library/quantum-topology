/-
Oriented surgery on the unknot along any zero-framed tube.
-/
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Unoriented
import Canon.Lemmas.Manifold3.TorusKnotSurgery.ZeroFramedSphere
import Canon.Lemmas.Surgery.UnknotTwistedTube

/-!
# The lens space summands

The oriented surgeries on a link of the 3-sphere along any two zero-framed tubes agree. So the
surgery with coefficient `r / s` on the unknot is the filling of the standard solid torus, which is
homeomorphic to the lens space `L(|r|, s)` and has fundamental group of order `|r|`.

## Main result

* `Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Manifold3

namespace TorusKnotSurgery

open Knot.SphereTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **A lens space summand.** The result of oriented surgery with coefficient `r / s`, `r ≠ 0`, on
the unknot along a zero-framed tube is homeomorphic to the lens space `L(|r|, s)`, and its
fundamental group has order `|r|`. -/
theorem nonempty_homeomorph_lensSpace_and_card_of_unknot {U : Knot.Tube Knot.unknot.toSphere}
    {r s : ℤ} (hr : r ≠ 0)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![r] ![s] oM)
    (hU : U.IsZeroFramed) :
    Nonempty (M ≃ₜ LensSpace r.natAbs s) ∧
      ∀ x : M, Nat.card (FundamentalGroup M x) = r.natAbs := by
  have hd : IsDehnSurgery (tube 0) (fun _ => r) (fun _ => s) M := by
    rw [show (![r] : Fin 1 → ℤ) = fun _ => r from funext fun i => Matrix.cons_val_fin_one r ![] i,
      show (![s] : Fin 1 → ℤ) = fun _ => s from funext fun i => Matrix.cons_val_fin_one s ![] i] at h
    revert U
    rw [← greatCircle_eq_unknot_toSphere]
    intro U h hU
    exact isDehnSurgery_of_isOrientedDehnSurgery
      (h.of_isZeroFramed_sphere hU ((tube_isZeroFramed_iff 0).2 rfl) (preservesOrientation_tube 0))
  refine ⟨?_, fun x => ?_⟩
  · have hrs : IsCoprime r s := hd.isCoprime 0
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg r
    · have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 _ s).1 hd
      rw [zero_mul, add_zero] at h1
      obtain ⟨f⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff n
        (Nat.pos_of_ne_zero (by simpa using hr)) s hrs).1 h1
      exact ⟨f.symm⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hr)
      have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 (n : ℤ) (-s)).1
        (hd.of_neg fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩)
      rw [zero_mul, add_zero] at h1
      obtain ⟨f⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff n hn (-s)
        (IsCoprime.neg_neg_iff _ _ |>.1 (by simpa using hrs))).1 h1
      obtain ⟨f', -⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg
        (f := LensSpace.mk n (-s)) (g := LensSpace.mk n s)
        isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self _)
        (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq) (m := -s) (m' := s) (by rw [neg_neg])
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨f.symm.trans f'⟩
  · obtain ⟨f⟩ := Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube hd x
    rw [Nat.card_congr f.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    simp

end TorusKnotSurgery

end Manifold3
