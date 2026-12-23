/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.BandEnds
import Canon.Lemmas.NormalSurfaces.Pattern.FillRel

/-!
# A band seen from the other side

A band joins two coloured regions of a face across one uncoloured region, which it cuts in two.
So on the other side it is a band in the opposite direction.

* `NormalSurfaces.State.IsBandAt.exists_dual`: the band on the other side.
-/

namespace NormalSurfaces

/-- Two changes of side lead back to the first side. -/
private theorem sameSide_of_not_not {k l a b c : ℕ} (e : ¬SameSide k l a b)
    (e' : ¬SameSide k l b c) : SameSide k l a c := by
  unfold SameSide at *
  omega

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- The chord between the facing points of a band: the uncoloured points of one region that it
does not separate stay in one region, and those it separates lie in the region it crosses. -/
private theorem IsBandAt.exists_chord {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q R f p r) :
    ∃ k l : ℕ, ∃ x : Point N,
      (∀ z w, Q.dualRel f z w → SameSide k l (z.key f.2) (w.key f.2) → R.dualRel f z w) ∧
        ∀ z w, Q.dualRel f z w → ¬SameSide k l (z.key f.2) (w.key f.2) → Q.dualRel f z x := by
  obtain ⟨φ, ψ, hφ, hφ', -, hpφ, hrψ, hb⟩ := h.exists_isBandBy
  have hfac := hb.facing
  rw [show (φ.tetrahedron, φ.face) = f from Prod.ext hφ hφ'] at hfac
  have hband := h.congr hpφ hrψ
  obtain ⟨hxf, hyf, hxX, hyX, hxy⟩ := id hfac
  obtain ⟨hpf, -, hpY, -⟩ := Q.rel_mem' hband.rel_left
  obtain ⟨hrf, -, hrY, -⟩ := Q.rel_mem' hband.rel_right
  refine ⟨φ.near.key f.2, ψ.near.key f.2, φ.far, fun z w hzw hs => ?_, fun z w hzw hns => ?_⟩
  · -- a chord of the band is made of chords of the regions and the chord between the facing points
    obtain ⟨hz, hw, hzX, hwX, hsep⟩ := hzw
    refine ⟨hz, hw, h.pts_eq ▸ hzX, h.pts_eq ▸ hwX, fun a b hab => ?_⟩
    rcases (hband.rel_iff a b).1 hab with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact hsep a b e
    · exact (hsep _ _ e).concat (hs.concat (hsep _ _ e'))
    · exact (hsep _ _ e).concat (hs.swap.concat (hsep _ _ e'))
  · -- a chord away from the facing points leaves the other chord on one side
    obtain ⟨hz, hw, hzX, hwX, hsep⟩ := id hzw
    refine ⟨hz, hxf, hzX, hxX, fun a b hab => ?_⟩
    obtain ⟨ha, hb', haY, hbY⟩ := Q.rel_mem' hab
    have near : ∀ {u v : Point N}, u.OnFace f.2 → v.OnFace f.2 → u.Adj v →
        u ∈ Q.pts f.1 → v ∉ Q.pts f.1 → a.key f.2 = u.key f.2 ∨ b.key f.2 = u.key f.2 ∨
          SameSide (a.key f.2) (b.key f.2) (u.key f.2) (v.key f.2) := by
      intro u v hu hv huv huY hvX
      by_cases hau : a = u
      · exact .inl (by rw [hau])
      by_cases hbu : b = u
      · exact .inr (.inl (by rw [hbu]))
      exact .inr (.inr (Point.sameSide_of_adj ha hb' hu hv huv hau (fun e => hvX (e ▸ haY)) hbu
        (fun e => hvX (e ▸ hbY))))
    have hp := near hpf hxf φ.adj hpY hxX
    have hψa : ψ.near.Adj ψ.far := ψ.adj
    have hr := near hrf hyf hψa hrY hyX
    have e1 := hxy a b hab
    have e2 := hsep a b hab
    have n1 := Q.key_ne hpf hz hpY hzX
    have n2 := Q.key_ne hpf hw hpY hwX
    have n3 := Q.key_ne hrf hz hrY hzX
    have n4 := Q.key_ne hrf hw hrY hwX
    have n5 := Q.key_ne ha hz haY hzX
    have n6 := Q.key_ne hb' hz hbY hzX
    have n7 := Q.key_ne ha hw haY hwX
    have n8 := Q.key_ne hb' hw hbY hwX
    have n9 := Q.key_ne ha hxf haY hxX
    have n10 := Q.key_ne hb' hxf hbY hxX
    unfold SameSide at *
    omega

/-- **A band is a band backwards on the other side.** -/
theorem IsBandAt.exists_dual {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q R f p r) :
    ∃ u v, IsBandAt R.dual Q.dual f u v := by
  obtain ⟨k, l, x, hstay, hcut⟩ := h.exists_chord
  have hle : R.dual ≤ Q.dual := dual_anti h.le
  obtain ⟨u, v, huv, hne⟩ : ∃ u v, Q.dualRel f u v ∧ ¬R.dualRel f u v := by
    by_contra e
    push Not at e
    have hR : R.rel f p r := (h.rel_iff p r).2 (.inr (.inl ⟨h.rel_left, h.rel_right⟩))
    rw [← R.dual_dual] at hR
    obtain ⟨hp, hr, hpY, hrY, hsep⟩ := hR
    refine h.not_rel ?_
    rw [← Q.dual_dual]
    exact ⟨hp, hr, fun e' => e' (Q.rel_mem' h.rel_left).2.2.1,
      fun e' => e' (Q.rel_mem' h.rel_right).2.2.1, fun a b hab => hsep a b (e a b hab)⟩
  have huv' : ¬SameSide k l (u.key f.2) (v.key f.2) := fun e => hne (hstay u v huv e)
  have hux := hcut u v huv huv'
  have down : ∀ {a b}, R.dualRel f a b → Q.dualRel f a b := fun e => hle.2 f _ _ e
  have t : ∀ {a b c}, Q.dualRel f a b → Q.dualRel f b c → Q.dualRel f a c :=
    Q.dual.rel_trans f _ _ _
  have s : ∀ {a b}, Q.dualRel f a b → Q.dualRel f b a := Q.dual.rel_symm f _ _
  have loop : ∀ {a b}, Q.dualRel f a b → R.dual.rel f a a := fun e =>
    R.dual.rel_refl f _ e.1 fun e' => e.2.2.1 (h.pts_eq ▸ e' :)
  have flip : ∀ {a b c}, ¬SameSide k l a b → ¬SameSide k l b c → SameSide k l a c :=
    fun e e' => sameSide_of_not_not e e'
  refine ⟨u, v, loop huv, loop (s huv), hne, funext fun t => ?_, fun k hk hk' => ?_, fun z w => ?_⟩
  · show (Q.pts t)ᶜ = (R.pts t)ᶜ
    rw [h.pts_eq]
  · show Q.dualRel k = R.dualRel k
    funext z w
    simp only [dualRel, h.pts_eq, h.rel_eq k hk hk']
  · show Q.dualRel f z w ↔ R.dualRel f z w ∨ R.dualRel f z u ∧ R.dualRel f v w ∨
      R.dualRel f z v ∧ R.dualRel f u w
    refine ⟨fun hzw => ?_, ?_⟩
    swap
    · rintro (e | ⟨e, e'⟩ | ⟨e, e'⟩)
      exacts [down e, t (down e) (t huv (down e')), t (down e) (t (s huv) (down e'))]
    by_cases hs : SameSide k l (z.key f.2) (w.key f.2)
    · exact .inl (hstay z w hzw hs)
    have hzu : Q.dualRel f z u := t (hcut z w hzw hs) (s hux)
    by_cases hs' : SameSide k l (z.key f.2) (u.key f.2)
    · exact .inr (.inl ⟨hstay z u hzu hs', hstay v w (t (s huv) (t (s hzu) hzw))
        (flip (fun e => huv' e.symm) fun e => hs (hs'.trans e))⟩)
    · exact .inr (.inr ⟨hstay z v (t hzu huv) (flip hs' huv'),
        hstay u w (t (s hzu) hzw) (flip (fun e => hs' e.symm) hs)⟩)

end State

end NormalSurfaces
