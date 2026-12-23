/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Flip
import Canon.Lemmas.NormalSurfaces.Confluence.GapBand
import Canon.Lemmas.NormalSurfaces.Confluence.MoveLinked
import Canon.Lemmas.NormalSurfaces.Pattern.BandDual
import Canon.Lemmas.NormalSurfaces.Pattern.PillowFlags

/-!
# Good bands are flips and steps are reductions

A good band from a spherical state is a flip, and so is one of the other side, as a band is a
band backwards there.  A step fills a short gap: a good band makes it a bigon, so the step is a
reduction.  Hence what flips, reductions and end moves keep is equal on linked states.

* `NormalSurfaces.State.IsGoodBand.flip`, `Flip.dual`: flips.
* `NormalSurfaces.State.Step.reduction`: steps are reductions.
* `NormalSurfaces.State.IsMoveLinked.apply_eq_of_flip`: invariants.
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- **A flip is a flip on the other side.** -/
theorem Flip.dual (h : Flip Q R) : Flip Q.dual R.dual := by
  obtain ⟨f, p, r, hb, hh⟩ := h.exists_band
  refine ⟨Q.isSpherical_dual_iff.2 h.left, R.isSpherical_dual_iff.2 h.right, ?_⟩
  rcases hb with hb | hb
  · obtain ⟨u, v, hd⟩ := hb.exists_dual
    exact ⟨f, u, v, .inr hd, hh.dual⟩
  · obtain ⟨u, v, hd⟩ := hb.exists_dual
    exact ⟨f, u, v, .inl hd, hh.dual⟩

variable [Finite τ]

/-- **A good band from a spherical state is a flip.** -/
theorem IsGoodBand.flip (h : Q.IsGoodBand R) (hQ : Q.IsSpherical) : Flip Q R := by
  obtain ⟨φ, ψ, hb, hj⟩ := id h
  exact ⟨hQ, h.isSpherical hQ, _, φ.near, ψ.near, .inl hb.band,
    hb.band.isHalfSpherical rfl hb.faceSlot_eq hb.band.rel_left hb.band.rel_right hb.facing hQ hj⟩

/-- A good band of the other side is a flip. -/
theorem IsGoodBand.flip_of_dual (h : Q.dual.IsGoodBand R.dual) (hQ : Q.IsSpherical) : Flip Q R := by
  simpa using (h.flip (Q.isSpherical_dual_iff.2 hQ)).dual

/-- Filling a short gap is filling a bigon after at most one flip. -/
theorem ShortFill.exists_flip (h : Q.ShortFill R) (hQ : Q.IsSpherical) :
    ∃ Q' f p r, (Q' = Q ∨ Flip Q Q') ∧ Q'.IsBigon f p r ∧ R = Q'.fillGap f.1 p r := by
  obtain ⟨t, p, r, hs, rfl⟩ := h
  obtain ⟨q, hq⟩ := hs.1.exists_between
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hq
  have key : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨s, hsa, hsb⟩ := key a b
  by_cases hrel : Q.rel (t, s) p r
  · exact ⟨Q, (t, s), p, r, .inl rfl, ⟨hs.1, hrel⟩, rfl⟩
  obtain ⟨φ, ψ, he, rfl⟩ := hs.1.exists_gapEnds (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
  obtain ⟨B, -, -, hgood, hbigon, heq⟩ := he.exists_band hs hrel
  exact ⟨B, (t, φ.face), p, r, .inr (hgood.flip hQ), hbigon, heq.symm⟩

/-- **A step is a reduction.** -/
theorem Step.reduction (h : Q.Step R) (hQ : Q.IsSpherical) : Reduction Q R := by
  rcases h with h | h
  · obtain ⟨Q', f, p, r, hQ', hb, hR⟩ := h.exists_flip hQ
    exact ⟨Q', hQ', .inl ⟨f, p, r, hb, hR⟩⟩
  · obtain ⟨Q', f, p, r, hQ', hb, hR⟩ := h.exists_flip (Q.isSpherical_dual_iff.2 hQ)
    refine ⟨Q'.dual, hQ'.imp (fun e => by rw [e, dual_dual])
      (fun e => by simpa using e.dual), .inr ⟨f, p, r, ?_, ?_⟩⟩
    · rwa [dual_dual]
    · rw [hR, dual_dual]

/-- **An invariant of flips, reductions and end moves is equal on linked states.** -/
theorem IsMoveLinked.apply_eq_of_flip {C : Type*} {ν : State g N → C}
    (hflip : ∀ x y : State g N, Flip x y → ν x = ν y)
    (hred : ∀ x y : State g N, x.IsSpherical → y.IsSpherical → Reduction x y → ν x = ν y)
    (hend : ∀ (x : State g N) (P : τ → Set (Point N)) (h : x.IsEndMove P),
      x.IsSpherical → ν x = ν (x.fill P h.1))
    (h : IsMoveLinked Q R) : ν Q = ν R :=
  h.apply_eq fun x y hx hy e => by
    rcases e with e | e | e | ⟨P, hP, rfl⟩
    exacts [hred x y hx hy (e.reduction hx), hflip x y (e.flip hx), hflip x y (e.flip_of_dual hx),
      hend x P hP hx]

end NormalSurfaces.State
