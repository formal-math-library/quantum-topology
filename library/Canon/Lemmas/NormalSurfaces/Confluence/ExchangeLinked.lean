/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.EndFlip
import Canon.Lemmas.NormalSurfaces.Confluence.FlipFill
import Canon.Lemmas.NormalSurfaces.Confluence.Fold

/-!
# Bigons on the two sides of a flip

Let fills of two bigons of one state be linked below it.  Then so are fills of bigons of the two
states of a flip.  A bigon that both states have gives this at once.  Otherwise the flip makes one
bigon and kills the other; the new bigon is also made in the next face, and if that kills the old
one too, the edge is folded.

* `NormalSurfaces.State.linkedBelow_of_flip_bigonFill`: the fills are linked below.
-/

open Relation

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R A B : State g N}

/-- A band changes the regions of the other side only in the face and in the glued one. -/
theorem IsBandAt.eq_or_eq_of_kill {f k : τ × Fin 4} {x y u v : Point N}
    (h : IsBandAt Q R f x y) (hQ : Q.dual.rel k u v) (hR : ¬ R.dual.rel k u v) :
    k = f ∨ k = g.partner f := by
  by_contra hno
  rw [not_or] at hno
  exact hR (by simpa only [dual_rel, dualRel, h.rel_eq k hno.1 hno.2, h.pts_eq] using hQ)

/-- States with the same points have other sides with the same points. -/
theorem dual_pts_eq (h : R.pts = Q.pts) : R.dual.pts = Q.dual.pts :=
  funext fun t => congrArg compl (congrFun h t)

variable [Finite τ]

/-- Fills of bigons are linked below across a flip when both states have one bigon. -/
theorem linkedBelow_of_common_bigon
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hrev : g.HasNoReversedEdge) (hf : Flip Q R) (hA : BigonFill Q A) (hB : BigonFill R B)
    {k : τ × Fin 4} {u v : Point N} (hb : Q.IsBigon k u v) (hb' : R.IsBigon k u v) :
    LinkedBelow Q.weight A B := by
  refine EqvGen.trans _ _ _ (hone hf.left hA hb.bigonFill)
    (EqvGen.trans _ (R.fillGap k.1 u v) _ ?_ (hf.weight_eq ▸ hone hf.right hb'.bigonFill hB))
  rcases hf.fillGap_eq_or_flip hrev (Or.inl hb) with e | h
  · rw [e]
    exact EqvGen.refl _
  · exact linkedBelow_of_flip h (weight_lt_of_step hb.bigonFill.step)

/-- Fills of bigons are linked below across a flip when the other sides have one bigon. -/
theorem linkedBelow_of_common_dual_bigon
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hrev : g.HasNoReversedEdge) (hf : Flip Q R) (hA : BigonFill Q A) (hB : BigonFill R B)
    {k : τ × Fin 4} {u v : Point N} (hb : Q.dual.IsBigon k u v) (hb' : R.dual.IsBigon k u v) :
    LinkedBelow Q.weight A B := by
  simpa [weight_dual] using
    (linkedBelow_of_common_bigon hone hrev hf.dual hA.dual hB.dual hb hb').dual

/-- **A band that makes one bigon and kills another**: their fills are linked below. -/
theorem linkedBelow_of_band_bigons
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hrev : g.HasNoReversedEdge) (hf : Flip Q R) {t : τ} {c : Fin 4} {p r u v : Point N}
    {k : τ × Fin 4} (hband : IsBandAt Q R (t, c) p r) (hh : IsHalfSpherical Q R (t, c))
    (hb : R.IsBigon (t, c) p r) (ha : Q.dual.IsBigon k u v)
    (hkill : ¬ R.dual.rel k u v) :
    LinkedBelow Q.weight (Q.dual.fillGap k.1 u v).dual (Q.fillGap t p r) := by
  have hA : BigonFill Q (Q.dual.fillGap k.1 u v).dual := Or.inr ⟨k, u, v, ha, dual_dual _⟩
  obtain ⟨c', hne, hpc, hrc, hbQ | ⟨Q', hf', hband', hbQ', eQ⟩⟩ :=
    exists_flip_of_bigon_band hf.left hband hh hb
  · exact hone hf.left hA hbQ.bigonFill
  have hB' : BigonFill Q' (Q.fillGap t p r) := eQ ▸ hbQ'.bigonFill
  by_cases hkill' : Q'.dual.rel k u v
  · exact linkedBelow_of_common_dual_bigon hone hrev hf' hA hB' ha
      ⟨ha.isGap.congr (dual_pts_eq hf'.pts_eq), hkill'⟩
  -- both bands kill the bigon, so their faces are glued
  have hne' : ((t, c) : τ × Fin 4) ≠ (t, c') := fun e => hne (congrArg Prod.snd e).symm
  have hk := hband.eq_or_eq_of_kill ha.rel hkill
  have hpart : g.partner (t, c) = (t, c') := by
    rcases hk with e | e <;> rcases hband'.eq_or_eq_of_kill ha.rel hkill' with e' | e' <;>
      rw [e] at e'
    · exact absurd e' hne'
    · rw [e', g.partner_partner]
    · exact e'
    · have := congrArg g.partner e'
      rw [g.partner_partner, g.partner_partner] at this
      exact absurd this hne'
  have hpart' : g.partner (t, c') = (t, c) := by rw [← hpart, g.partner_partner]
  obtain ⟨u', v', ha', efill, hk₁, hk₂⟩ : ∃ u' v', Q.dual.IsBigon (t, c) u' v' ∧
      Q.dual.fillGap t u' v' = Q.dual.fillGap k.1 u v ∧
        ¬ R.dual.rel (t, c) u' v' ∧ ¬ Q'.dual.rel (t, c) u' v' := by
    rcases hk with rfl | rfl
    · exact ⟨u, v, ha, rfl, hkill, hkill'⟩
    · have hback : ∀ S : State g N,
          S.rel (g.partner (g.partner (t, c))) (u.map (g.vertexMap (g.partner (t, c))))
            (v.map (g.vertexMap (g.partner (t, c)))) → S.rel (g.partner (t, c)) u v := fun S e => by
        have := S.rel_map _ _ _ e
        simpa [g.partner_partner, g.vertexMap_partner, ← Point.map_mul] using this
      obtain ⟨h₁, h₂⟩ := ha.partner
      have h₃ := fun e => hkill (hback R.dual e)
      have h₄ := fun e => hkill' (hback Q'.dual e)
      rw [g.partner_partner] at h₁ h₂ h₃ h₄
      exact ⟨_, _, h₁, h₂, h₃, h₄⟩
  rw [← efill]
  have h₁ := ha'.strictBetween_of_band hband hk₁
  have hband'' := hband'.partner
  rw [hpart'] at hband''
  obtain ⟨a, b, hab, hc', hp0, hr0, hσa, hσb⟩ := exists_fixed_of_kills hrev hpart' hpc hrc
    hb.isGap.exists_between h₁ (ha'.strictBetween_of_band hband'' hk₂)
  have hc : c ≠ a ∧ c ≠ b := by
    obtain ⟨q, hq⟩ := hb.isGap.exists_between
    obtain ⟨-, hqa, hqb⟩ := hq.inner_of_edge hp0 hr0
    obtain ⟨hpF, hrF, -, -⟩ := R.rel_mem' hb.rel
    have hqc : q.1 c = 0 := hq.onFace_mid hpF hrF
    exact ⟨fun e => hqa (e ▸ hqc), fun e => hqb (e ▸ hqc)⟩
  have hσ : ∀ i, g.vertexMap (t, c') i = i → g.vertexMap (t, c) i = i := fun i e => by
    rw [← hpart', g.vertexMap_partner]
    exact Equiv.Perm.inv_eq_iff_eq.2 e.symm
  have hgap : Q.IsGap t p r := hb.isGap.congr hband.pts_eq.symm
  rcases h₁ with h | h
  · exact linkedBelow_of_fold hrev hf.left hab hc hc' hne hpart (hσ a hσa) (hσ b hσb) hp0 hr0
      hgap ha' h
  · rw [show Q.fillGap t p r = Q.fillGap t r p by simp only [fillGap, gapPoints_symm t p r]]
    exact linkedBelow_of_fold hrev hf.left hab hc hc' hne hpart (hσ a hσa) (hσ b hσb) hr0 hp0
      hgap.symm ha' h

/-- **Fills of bigons on the two sides of a band are linked below.** -/
theorem linkedBelow_of_band
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hrev : g.HasNoReversedEdge) (hf : Flip Q R) {f : τ × Fin 4} {x y : Point N}
    (hband : IsBandAt Q R f x y) (hh : IsHalfSpherical Q R f) (hA : BigonFill Q A)
    (hB : BigonFill R B) : LinkedBelow Q.weight A B := by
  rcases id hA with ⟨k, u, v, ha, -⟩ | ⟨k, u, v, ha, eA⟩
  · exact linkedBelow_of_common_bigon hone hrev hf hA hB ha (ha.of_le hband.pts_eq hband.le)
  rcases id hB with ⟨j, p, r, hb, rfl⟩ | ⟨j, p, r, hb, -⟩
  swap
  · exact linkedBelow_of_common_dual_bigon hone hrev hf hA hB
      (hb.of_le (dual_pts_eq hband.pts_eq.symm) (dual_anti hband.le)) hb
  by_cases hkill : R.dual.rel k u v
  · exact linkedBelow_of_common_dual_bigon hone hrev hf hA hB ha
      ⟨ha.isGap.congr (dual_pts_eq hband.pts_eq), hkill⟩
  by_cases hrel : Q.rel j p r
  · exact linkedBelow_of_common_bigon hone hrev hf hA hB
      ⟨hb.isGap.congr hband.pts_eq.symm, hrel⟩ hb
  obtain ⟨t, c⟩ := f
  obtain ⟨p', r', hb', e, hrel'⟩ : ∃ p' r', R.IsBigon (t, c) p' r' ∧
      R.fillGap t p' r' = R.fillGap j.1 p r ∧ ¬ Q.rel (t, c) p' r' := by
    obtain rfl | rfl : j = (t, c) ∨ j = g.partner (t, c) := by
      by_contra hno
      rw [not_or] at hno
      exact hrel (hband.rel_eq j hno.1 hno.2 ▸ hb.rel)
    · exact ⟨p, r, hb, rfl, hrel⟩
    · obtain ⟨h₁, h₂⟩ := hb.partner
      have h₃ : ¬ Q.rel (g.partner (g.partner (t, c)))
          (p.map (g.vertexMap (g.partner (t, c)))) (r.map (g.vertexMap (g.partner (t, c)))) :=
        fun e => hrel (by
          have := Q.rel_map _ _ _ e
          simpa [g.partner_partner, g.vertexMap_partner, ← Point.map_mul] using this)
      rw [g.partner_partner] at h₁ h₂ h₃
      exact ⟨_, _, h₁, h₂, h₃⟩
  have hband' := hband.congr_of_rel hrel' hb'.rel
  rw [← e, hband'.fillGap_eq (f := (t, c)) (hb'.isGap.congr hband.pts_eq.symm)]
  have := linkedBelow_of_band_bigons hone hrev hf hband' hh hb' ha hkill
  rwa [← eA, dual_dual] at this

/-- **Fills of bigons on the two sides of a flip are linked below**, when two fills of bigons of
one state are. -/
theorem linkedBelow_of_flip_bigonFill
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hrev : g.HasNoReversedEdge) (hf : Flip Q R) (hA : BigonFill Q A) (hB : BigonFill R B) :
    LinkedBelow Q.weight A B := by
  obtain ⟨f, x, y, hband | hband, hh⟩ := hf.exists_band
  · exact linkedBelow_of_band hone hrev hf hband hh hA hB
  · have hoff : ∀ k, k ≠ f → k ≠ g.partner f → R.rel k = Q.rel k := fun k e e' =>
      (hband.rel_eq k e e').symm
    exact EqvGen.symm _ _ (hf.weight_eq ▸
      linkedBelow_of_band hone hrev hf.symm hband.partner (hh.swap hoff) hB hA)

end State

end NormalSurfaces
