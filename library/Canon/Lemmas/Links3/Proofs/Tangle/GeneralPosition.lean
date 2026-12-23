import Canon.Lemmas.SharedLemmasB.GenericTangle
import Canon.Topology.Knot.Kontsevich.QTangle

/-!
# General position of a tangle in two forms

The library says twice that the projection of a tangle to the `(x, z)`-plane has no cusps, no
tangencies and no triple points: `Tangle.IsGeneric` speaks about the coordinates of the velocity,
`Tangle.IsInGeneralPosition` about multiples of the direction `(0, 1, 0)` and about the strands in
front.  The two are the same condition.
-/

open Set
open scoped ContDiff

namespace Published3.Links

variable {X : TangleSkeleton}

/-- Two points of a tangle over one point of the plane are one in front of the other. -/
theorem passesOver_or_passesOver (T : Tangle X) {p q : X.Point} (hpq : p ≠ q)
    (h : T.projection p = T.projection q) : T.PassesOver p q ∨ T.PassesOver q p := by
  rcases lt_trichotomy (T.toFun p 1) (T.toFun q 1) with h1 | h1 | h1
  · exact .inl ⟨h, h1⟩
  · refine absurd (T.injective ?_) hpq
    obtain ⟨h0, h2⟩ := Prod.mk.inj h
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  · exact .inr ⟨h.symm, h1⟩

/-- A vector of space is a multiple of the direction `(0, 1, 0)` exactly when its other two
coordinates vanish. -/
private theorem exists_smul_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    (∀ c : ℝ, !₂[0, 1, 0] ≠ c • v) ↔ (v 0, v 2) ≠ 0 := by
  rw [← not_iff_not, not_forall, not_not]
  constructor
  · rintro ⟨c, hc⟩
    rw [not_not] at hc
    have h0 : 0 = c * v 0 := congrArg (· 0) hc
    have h1 : 1 = c * v 1 := congrArg (· 1) hc
    have h2 : 0 = c * v 2 := congrArg (· 2) hc
    have hc0 : c ≠ 0 := fun h => by simp [h] at h1
    exact Prod.ext ((mul_eq_zero.1 h0.symm).resolve_left hc0)
      ((mul_eq_zero.1 h2.symm).resolve_left hc0)
  · intro h
    obtain ⟨h0, h2⟩ := Prod.mk.inj h
    have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i; exacts [h0, h1, h2])
    refine ⟨(v 1)⁻¹, not_not.2 ?_⟩
    ext i
    fin_cases i
    · show 0 = (v 1)⁻¹ * v 0
      rw [h0, mul_zero]
    · exact (inv_mul_cancel₀ h1).symm
    · show 0 = (v 1)⁻¹ * v 2
      rw [h2, mul_zero]

/-- **General position.** A tangle is in general position in the sense of Le and Murakami exactly
when its projection is generic. -/
theorem isInGeneralPosition_iff_isGeneric (T : Tangle X) :
    T.IsInGeneralPosition ↔ T.IsGeneric := by
  constructor
  · intro h
    have hne : ∀ p, (T.velocity p 0, T.velocity p 2) ≠ 0 := by
      rintro (⟨i, z⟩ | ⟨j, s⟩)
      · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨Complex.arg z, Circle.exp_arg z⟩
        rw [SharedLemmasB.GenericTangle.velocity_exp]
        exact (exists_smul_iff (T.circ_deriv_ne_zero i t)).1 (h.circ_regular i t)
      · exact (exists_smul_iff (T.arc_deriv_ne_zero j s s.2)).1 (h.arc_regular j s s.2)
    refine ⟨hne, fun p q r hpq hpr => ?_, fun p q hpq hp => ?_⟩
    · by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      rcases passesOver_or_passesOver T h1 hpq with a | a <;>
        rcases passesOver_or_passesOver T h2 hpr with b | b <;>
        rcases passesOver_or_passesOver T h3 (hpq.symm.trans hpr) with c | c
      exacts [h.no_triple _ _ _ a c, h.no_triple _ _ _ b c, h.no_triple _ _ _ b a,
        h.no_triple _ _ _ b a, h.no_triple _ _ _ a b, h.no_triple _ _ _ a b,
        h.no_triple _ _ _ c b, h.no_triple _ _ _ c a]
    · rcases passesOver_or_passesOver T hpq hp with a | a
      · exact sub_ne_zero.2 (h.transverse _ _ a)
      · have := h.transverse _ _ a
        intro e
        exact this (by linarith)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i t => ?_, fun j s hs => ?_, fun p q h => ?_, fun p q r h h' => ?_⟩
    · refine (exists_smul_iff (T.circ_deriv_ne_zero i t)).2 ?_
      rw [← SharedLemmasB.GenericTangle.velocity_exp]
      exact h1 _
    · exact (exists_smul_iff (T.arc_deriv_ne_zero j s hs)).2 (h1 (.inr (j, ⟨s, hs⟩)))
    · exact sub_ne_zero.1 (h3 p q (fun e => (h.2.ne (e ▸ rfl))) h.1)
    · rcases h2 p q r h.1 (h.1.trans h'.1) with e | e | e
      · exact h.2.ne (e ▸ rfl)
      · exact (h.2.trans h'.2).ne (e ▸ rfl)
      · exact h'.2.ne (e ▸ rfl)

end Published3.Links
