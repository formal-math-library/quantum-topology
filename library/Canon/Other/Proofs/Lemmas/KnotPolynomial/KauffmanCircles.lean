import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle
import Canon.Other.Proofs.Lemmas.Knot.KinkSmoothing
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.Knot.SplitCurl
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanInvariance
import Mathlib.Tactic.LinearCombination

/-!
# Kauffman's invariant on trivial diagrams

A curl on one of several circles shows that each further circle has the factor `(a + a⁻¹) / z - 1`.
By the Reidemeister theorem every diagram of a trivial link has then the value `a^w` times that of
as many circles, and an added circle has the same factor on such diagrams.
-/

noncomputable section

namespace Canon

open UnorientedDiagram (circles)

namespace UnorientedDiagram

/-- A curl on one of `n + 1` circles is a planar code with a kink that erases to the circles. -/
theorem exists_isKink_circles (n : ℕ) :
    ∃ (U : UnorientedDiagram) (c : Fin U.numCrossings) (s : Fin 4)
      (e : Fin (circles (n + 1)).numCrossings → Fin U.numCrossings),
      U.IsPlanar ∧ U.IsKink c s ∧ U.IsErasure {c} (circles (n + 1)) e := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 4, LinkDiagram.curl.mirror.edge (⟨0, Nat.one_pos⟩, s) =
      (⟨0, Nat.one_pos⟩, s + 1) := by decide
  refine ⟨(KnotExample.curlBesideCircles n).toUnorientedDiagram, ⟨0, Nat.one_pos⟩, s,
    fun i => i.elim0, (KnotExample.curlBesideCircles_isProjectionOf n).isPlanar, hs,
    fun i => i.elim0, fun d => ?_, fun x => x.1.elim0, ?_⟩
  · refine ⟨fun ⟨i, _⟩ => i.elim0, fun h => absurd ?_ h⟩
    exact Finset.mem_singleton.2 (Fin.ext (Nat.lt_one_iff.1 d.2))
  · rw [(KnotExample.curlBesideCircles_isProjectionOf n).numComponents_eq]
    exact (KnotExample.circles_numComponents (n + 1)).trans rfl

end UnorientedDiagram

namespace IsKauffmanLambda

section

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Φ : UnorientedDiagram → R}

/-- A curl relates the value without it to that with one circle more. -/
theorem add_inv_mul_apply_of_isKink (hΦ : IsKauffmanLambda a z Φ) {U D : UnorientedDiagram}
    {c : Fin U.numCrossings} {s : Fin 4} {e : Fin D.numCrossings → Fin U.numCrossings}
    (hU : U.IsPlanar) (hD : D.IsPlanar) (hk : U.IsKink c s) (he : U.IsErasure {c} D e) :
    ((a : R) + ↑a⁻¹) * Φ D = z * (Φ D + Φ D.addCircle) := by
  have hs : (U.switchCrossing c).IsPlanar := hU.rotate _
  have h := hΦ.skein U hU c
  have key : ∀ b, Φ (U.smooth c b) =
      if b = decide ((s : ℕ) % 2 = 0) then Φ D else Φ D.addCircle := fun b => by
    rw [hΦ.eq_of_isIso (hk.smooth_isIso he b)]
    split_ifs <;> rfl
  have hpar : ((s + 3 : Fin 4) : ℕ) % 2 = 1 - (s : ℕ) % 2 := by
    clear hk key
    revert s; decide
  rw [hΦ.curl _ _ c s e hU hD hk he,
    hΦ.curl (U.switchCrossing c) _ c (s + 3) e hs hD hk.switchCrossing he.switchCrossing, key,
    key] at h
  by_cases hev : (s : ℕ) % 2 = 0
  · rw [if_pos (Nat.even_iff.2 hev), if_neg (mt Nat.even_iff.1 (by omega))] at h
    simp only [hev, decide_true, Bool.false_eq_true, if_false, if_true] at h
    linear_combination h
  · rw [if_neg (mt Nat.even_iff.1 hev), if_pos (Nat.even_iff.2 (by omega))] at h
    simp only [hev, decide_false, Bool.true_eq_false, if_false, if_true] at h
    linear_combination h

/-- A curl on one of some circles relates their value to that of one circle more. -/
theorem add_inv_mul_apply_circles (hΦ : IsKauffmanLambda a z Φ) (n : ℕ) :
    ((a : R) + ↑a⁻¹) * Φ (circles (n + 1)) =
      z * (Φ (circles (n + 1)) + Φ (circles (n + 2))) := by
  obtain ⟨U, c, s, e, hU, hk, he⟩ := UnorientedDiagram.exists_isKink_circles n
  exact hΦ.add_inv_mul_apply_of_isKink hU
    (KnotExample.circles_isProjectionOf_unlink (n + 1)).isPlanar hk he

end

variable {R : Type*} [CommRing R] {a z : Rˣ} {Φ : UnorientedDiagram → R}

/-- A further circle beside circles has the factor `(a + a⁻¹) / z - 1`. -/
theorem apply_circles_succ (hΦ : IsKauffmanLambda a (z : R) Φ) (n : ℕ) :
    Φ (circles (n + 2)) = ((↑z⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ (circles (n + 1)) := by
  have hsum := hΦ.add_inv_mul_apply_circles n
  have hz : (↑z⁻¹ : R) * z = 1 := z.inv_mul
  linear_combination -(↑z⁻¹ : R) * hsum - (Φ (circles (n + 1)) + Φ (circles (n + 2))) * hz

/-- Kauffman's invariant of `n + 1` circles. -/
theorem apply_circles (hΦ : IsKauffmanLambda a (z : R) Φ) (n : ℕ) :
    Φ (circles (n + 1)) = ((↑z⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) ^ n := by
  induction n with
  | zero => simp [hΦ.circle]
  | succ n ih => rw [hΦ.apply_circles_succ, ih, pow_succ']

/-- On the diagrams of a trivial link, an added circle has the factor `(a + a⁻¹) / z - 1`. -/
theorem apply_addCircle_of_represents_unlink (hΦ : IsKauffmanLambda a (z : R) Φ)
    {E : LinkDiagram} {n : ℕ} (hE : E.Represents (Link.unlink (n + 1))) :
    Φ E.toUnorientedDiagram.addCircle =
      ((↑z⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ E.toUnorientedDiagram := by
  have hR := hE.reidemeisterEquiv (KnotExample.circles_isProjectionOf_unlink (n + 1)).represents
    (Link.isIsotopic_refl _)
  have h₁ := hΦ.zpow_neg_writhe_mul_eq hR
  have h₂ := hΦ.zpow_neg_writhe_mul_eq hR.addCircle
  have hw : E.addCircle.writhe = E.writhe := rfl
  have hw₁ : (LinkDiagram.circles (n + 1)).writhe = 0 := rfl
  have hw₂ : (LinkDiagram.circles (n + 1)).addCircle.writhe = 0 := rfl
  have hc : Φ (LinkDiagram.circles (n + 1)).addCircle.toUnorientedDiagram = Φ (circles (n + 2)) :=
    rfl
  have hc₁ : Φ (LinkDiagram.circles (n + 1)).toUnorientedDiagram = Φ (circles (n + 1)) := rfl
  simp only [hw, hw₁, hw₂, hc, hc₁, neg_zero, zpow_zero, Units.val_one, one_mul,
    hΦ.apply_circles_succ] at h₁ h₂
  rw [← h₁] at h₂
  have e : E.toUnorientedDiagram.addCircle = E.addCircle.toUnorientedDiagram := rfl
  rw [e]
  have hu := (a ^ (-E.writhe)).isUnit
  refine hu.mul_left_cancel ?_
  linear_combination h₂

end IsKauffmanLambda

end Canon

end
