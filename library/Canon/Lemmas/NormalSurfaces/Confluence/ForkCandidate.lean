/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bigons
import Canon.Lemmas.NormalSurfaces.Confluence.Exchange
import Canon.Lemmas.NormalSurfaces.Confluence.GapBand
import Canon.Lemmas.NormalSurfaces.Confluence.MoveInvariant
import Canon.Lemmas.NormalSurfaces.Confluence.Modulo

/-!
# Reductions of a state without bigons

In a state without bigons a reduction bands the two crossings at the ends of a gap of either side,
which can be joined, and fills the bigon so made.  Conversely, each such pair gives a reduction,
and half way its band exchanges the ends of the two crossings.

* `NormalSurfaces.State.IsGapPair`: the crossings at the ends of a gap of either side.
* `NormalSurfaces.State.IsGapPair.exists_flip`: a pair that can be joined gives a reduction.
* `NormalSurfaces.State.Reduction.exists_isGapPair`: every reduction is of this form.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R A B : State g N}

/-- The crossings at the ends of a gap of one of the two sides in one face, with the state in
which the gap is filled. -/
def IsGapPair (Q : State g N) (φ ψ : Q.Crossing) (A : State g N) : Prop :=
  ∃ t p r, (Q.IsGap t p r ∧ Q.IsGapEnds t p r φ ψ ∧ A = Q.fillGap t p r) ∨
    (Q.dual.IsGap t p r ∧
      Q.dual.IsGapEnds t p r (Q.crossingDualEquiv φ) (Q.crossingDualEquiv ψ) ∧
      A.dual = Q.dual.fillGap t p r)

namespace IsGapPair

variable {φ ψ : Q.Crossing} (h : Q.IsGapPair φ ψ A)
include h

/-- The two crossings lie in one face. -/
theorem faceSlot_eq : ψ.faceSlot = φ.faceSlot := by
  rcases h with ⟨t, p, r, ⟨-, he, -⟩ | ⟨-, he, -⟩⟩
  · exact he.faceSlot_eq
  · exact he.faceSlot_eq

/-- They are two crossings. -/
theorem ne : φ ≠ ψ := by
  rcases h with ⟨t, p, r, ⟨hg, he, -⟩ | ⟨hg, he, -⟩⟩
  · exact he.ne hg
  · exact fun e => he.ne hg (congrArg _ e)

/-- The pair read from its other end. -/
theorem symm : Q.IsGapPair ψ φ A := by
  rcases h with ⟨t, p, r, ⟨hg, he, e⟩ | ⟨hg, he, e⟩⟩
  · exact ⟨t, r, p, .inl ⟨hg.symm, he.symm, e.trans (fillGap_symm t p r).symm⟩⟩
  · exact ⟨t, r, p, .inr ⟨hg.symm, he.symm, e.trans (fillGap_symm t p r).symm⟩⟩

/-- The pair in the other face at the edge. -/
theorem sideFlip : Q.IsGapPair φ.sideFlip ψ.sideFlip A := by
  have hs : ∀ χ : Q.Crossing,
      Q.crossingDualEquiv χ.sideFlip = (Q.crossingDualEquiv χ).sideFlip := Q.swap_sidePerm
  rcases h with ⟨t, p, r, ⟨hg, he, e⟩ | ⟨hg, he, e⟩⟩
  · exact ⟨t, p, r, .inl ⟨hg, he.sideFlip, e⟩⟩
  · exact ⟨t, p, r, .inr ⟨hg, by rw [hs, hs]; exact he.sideFlip, e⟩⟩

/-- Filling the gap loses weight. -/
theorem weight_lt [Finite τ] : A.weight < Q.weight := by
  rcases h with ⟨t, p, r, ⟨hg, -, rfl⟩ | ⟨hg, -, e⟩⟩
  · exact weight_fillGap_lt hg
  · rw [← weight_dual A, e, ← weight_dual Q]
    exact weight_fillGap_lt hg

open Classical in
/-- **A pair that can be joined gives a reduction**: the gap is a bigon, or a flip makes it one
and changes, half way, just the ends of the two arcs at the pair. -/
theorem exists_flip [Finite τ] (hQ : Q.IsSpherical) (hj : Joinable φ ψ) :
    Q.BigonFill A ∨ ∃ R f p r, Flip Q R ∧ R.BigonFill A ∧
      (IsBandAt Q R f p r ∨ IsBandAt R Q f p r) ∧ IsHalfSpherical Q R f ∧
      ∃ hpts : R.pts = Q.pts, halfEnd hpts f = FlagMove.repair Q.endPerm φ ψ := by
  -- the gap of one side
  have key : ∀ {Q : State g N} {t : τ} {p r : Point N} {φ ψ : Q.Crossing}, Q.IsSpherical →
      Q.IsGap t p r → Q.IsGapEnds t p r φ ψ → Joinable φ ψ → ¬ Q.rel (t, φ.face) p r →
      ∃ R, IsBandBy Q R φ ψ ∧ IsBandAt Q R (t, φ.face) p r ∧ Flip Q R ∧
        R.IsBigon (t, φ.face) p r ∧ R.fillGap t p r = Q.fillGap t p r ∧
        IsHalfSpherical Q R (t, φ.face) ∧
        ∃ hpts : R.pts = Q.pts, halfEnd hpts (t, φ.face) = FlagMove.repair Q.endPerm φ ψ := by
    intro Q t p r φ ψ hQ hg he hj hne
    obtain ⟨R, hR⟩ := exists_isBandBy φ ψ (he.tetrahedron_right.trans he.tetrahedron_left.symm)
      he.face_eq (he.facing hg)
      (by rw [he.tetrahedron_left, he.near_left, he.near_right]; exact hne)
    have hb : IsBandAt Q R (t, φ.face) p r := by
      have := hR.band
      rwa [he.tetrahedron_left, he.near_left, he.near_right] at this
    have hslot : φ.faceSlot = (t, φ.face) := Prod.ext he.tetrahedron_left rfl
    have hslot' : ψ.faceSlot = (t, φ.face) := he.faceSlot_eq.trans hslot
    have hp : Q.rel (t, φ.face) p φ.near := he.near_left.symm ▸ hb.rel_left
    have hr : Q.rel (t, φ.face) r ψ.near := he.near_right.symm ▸ hb.rel_right
    have hfac : Q.dualRel (t, φ.face) φ.far ψ.far := by
      have := he.facing hg
      rwa [he.tetrahedron_left] at this
    obtain ⟨ψ', ρ, -, -, hab, -, hρ₀, hρ₂, hρ, hband⟩ :=
      hb.exists_endPermOf_eq hslot hslot' hp hr hfac
    have hψ : ψ' = ψ := by
      have := he.endPermOf_eq hg hR
      rwa [hband, (FlagMove.band_apply Q.isFlagSurface hab hρ₀ hρ₂ hρ rfl).1,
        (FlagMove.repair_apply Q.isFlagSurface.invol₀ Q.isFlagSurface.ne₀ hab).1] at this
    rw [hψ] at hband
    exact ⟨R, hR, hb, IsGoodBand.flip ⟨φ, ψ, hR, hj⟩ hQ, ⟨hg.congr hb.pts_eq,
      (hb.rel_iff p r).2 (.inr (.inl ⟨hb.rel_left, hb.rel_right⟩))⟩, hb.fillGap_eq hg,
      hb.isHalfSpherical hslot hslot' hp hr hfac hQ hj, hb.pts_eq,
      halfEnd_eq_repair hb.pts_eq hslot hslot' hband⟩
  rcases h with ⟨t, p, r, ⟨hg, he, rfl⟩ | ⟨hg, he, hA⟩⟩
  · by_cases hrel : Q.rel (t, φ.face) p r
    · exact .inl (IsBigon.bigonFill (f := (t, φ.face)) ⟨hg, hrel⟩)
    obtain ⟨R, -, hb, hflip, hbig, hfill, hhalf, hends⟩ := key hQ hg he hj hrel
    exact .inr ⟨R, _, p, r, hflip, hfill ▸ hbig.bigonFill, .inl hb, hhalf, hends⟩
  -- the gap of the other side
  by_cases hrel : Q.dual.rel (t, (Q.crossingDualEquiv φ).face) p r
  · exact .inl (.inr ⟨_, p, r, ⟨hg, hrel⟩, hA⟩)
  obtain ⟨R, -, hb, hflip, hbig, hfill, hhalf, hpts, hhe⟩ :=
    key (Q.isSpherical_dual_iff.2 hQ) hg he (joinable_swap_iff.2 hj) hrel
  obtain ⟨u, v, hd⟩ := hb.exists_dual
  rw [dual_dual] at hd
  have hpts' : R.dual.pts = Q.pts := hd.pts_eq.symm
  refine .inr ⟨R.dual, (t, (Q.crossingDualEquiv φ).face), u, v, by simpa using hflip.dual,
    .inr ⟨(t, (Q.crossingDualEquiv φ).face), p, r, ?_, ?_⟩, .inr hd,
    by simpa using hhalf.dual, hpts', Equiv.ext fun χ => ?_⟩
  · rwa [dual_dual]
  · rw [dual_dual, hA, hfill]
  -- half way the other sides change alike
  set e := Q.crossingDualEquiv
  apply e.injective
  have hrep : FlagMove.repair Q.dual.endPerm (e φ) (e ψ) (e χ) =
      e (FlagMove.repair Q.endPerm φ ψ χ) := by
    have hs : ∀ y, Q.dual.endPerm (e y) = e (Q.endPerm y) := fun y => (Q.swap_endPerm y).symm
    simp only [FlagMove.repair, Perm.mul_apply, hs, ← e.injective.map_swap]
  have hirr : ∀ S, S = R → ∀ h : S.pts = Q.dual.pts,
      halfEnd h (t, (e φ).face) = halfEnd hpts (t, (e φ).face) := by
    rintro S rfl h
    rfl
  rw [← hrep, ← hhe, ← hirr R.dual.dual R.dual_dual ((congrArg pts R.dual_dual).trans hpts)]
  exact halfEnd_dual hpts' _ χ

end IsGapPair

/-- **A reduction of a state without bigons** bands the ends of a gap that can be joined and
fills the gap. -/
theorem Reduction.exists_isGapPair [Finite τ] (hn : ∀ A, ¬ BigonFill Q A) (h : Reduction Q A) :
    ∃ φ ψ, Q.IsGapPair φ ψ A ∧ Joinable φ ψ := by
  obtain ⟨Q', rfl | hflip, hfill⟩ := h
  · exact absurd hfill (hn A)
  have key : ∀ {Q Q' : State g N} {f : τ × Fin 4} {p r : Point N}, (∀ A, ¬ BigonFill Q A) →
      Flip Q Q' → Q'.IsBigon f p r → ∃ t p' r', ∃ φ ψ : Q.Crossing, Q.IsGap t p' r' ∧
        Q.IsGapEnds t p' r' φ ψ ∧ Joinable φ ψ ∧ Q'.fillGap f.1 p r = Q.fillGap t p' r' := by
    intro Q Q' f p r hn hflip hb
    have hg : Q.IsGap f.1 p r := hb.1.congr hflip.pts_eq.symm
    have hne : ¬ Q.rel f p r := fun e => hn _ (IsBigon.bigonFill ⟨hg, e⟩)
    obtain ⟨k, u, v, hband, hh⟩ := hflip.exists_band
    rcases hband with hband | hband
    swap
    · exact absurd (hband.le.2 f _ _ hb.2) hne
    have hf : f = k ∨ f = g.partner k := by
      by_contra e
      push Not at e
      exact hne (hband.rel_eq f e.1 e.2 ▸ hb.2)
    -- the gap in the face of the band
    obtain ⟨p', r', hg', hrel, hne', hfill⟩ : ∃ p' r', Q.IsGap k.1 p' r' ∧ Q'.rel k p' r' ∧
        ¬ Q.rel k p' r' ∧ Q'.fillGap f.1 p r = Q'.fillGap k.1 p' r' := by
      rcases hf with rfl | rfl
      · exact ⟨p, r, hg, hb.2, hne, rfl⟩
      obtain ⟨hpf, hrf, -⟩ := Q'.rel_mem' hb.2
      obtain ⟨hb', e⟩ := hb.partner
      simp only [g.partner_partner] at hb' e
      refine ⟨_, _, hb'.isGap.congr hflip.pts_eq.symm, hb'.rel, fun e' => hne ?_, e.symm⟩
      have := Q.rel_map _ _ _ e'
      simpa [g.vertexMap_partner, ← Point.map_mul] using this
    obtain ⟨hp, hr, -⟩ := Q'.rel_mem' hrel
    obtain ⟨φ, ψ, he, hface⟩ := hg'.exists_gapEnds hp hr
    refine ⟨k.1, p', r', φ, ψ, hg', he, ?_, hfill.trans ?_⟩
    · have hslot : φ.faceSlot = k := Prod.ext he.tetrahedron_left hface
      have ho : (crossingCongr hband.pts_eq φ).IsOtherEnd (crossingCongr hband.pts_eq ψ) := by
        refine ⟨fun e => he.ne hg' ((crossingCongr hband.pts_eq).injective e).symm,
          he.tetrahedron_right.trans he.tetrahedron_left.symm, he.face_eq, ?_,
          (he.congr hband.pts_eq).facing (hg'.congr hband.pts_eq)⟩
        show Q'.rel φ.faceSlot φ.near ψ.near
        rw [hslot, he.near_left, he.near_right]
        exact hrel
      have := hh.joinable_endPermOf (h := hband.pts_eq) hflip.left (.inl hband) hslot
      rwa [(crossingCongr hband.pts_eq).injective
        ((crossingCongr_endPermOf hband.pts_eq φ).trans ho.endFlip_eq)] at this
    · exact (hband.congr_of_rel hne' hrel).fillGap_eq hg'
  rcases hfill with ⟨f, p, r, hb, rfl⟩ | ⟨f, p, r, hb, hA⟩
  · obtain ⟨t, p', r', φ, ψ, hg, he, hj, e⟩ := key hn hflip hb
    exact ⟨φ, ψ, ⟨t, p', r', .inl ⟨hg, he, e⟩⟩, hj⟩
  · obtain ⟨t, p', r', φ, ψ, hg, he, hj, e⟩ :=
      key (fun B hB => hn B.dual (Q.dual_dual ▸ hB.dual)) hflip.dual hb
    obtain ⟨φ, rfl⟩ := Q.crossingDualEquiv.surjective φ
    obtain ⟨ψ, rfl⟩ := Q.crossingDualEquiv.surjective ψ
    exact ⟨φ, ψ, ⟨t, p', r', .inr ⟨hg, he, hA.trans e⟩⟩, joinable_swap_iff.1 hj⟩

end NormalSurfaces.State
