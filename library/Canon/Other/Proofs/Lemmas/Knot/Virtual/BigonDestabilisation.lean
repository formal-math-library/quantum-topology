import Canon.Other.Proofs.Lemmas.Knot.Virtual.BigonRetraction
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Destabilisation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isomorphism
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Placing
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Ends

/-!
# A bigon whose far corners share a face destabilises

When the two faces at the far corners of a bigon in the diagram of a cellular pair are one, the
pair is isomorphic to one that destabilises: the bigon is retracted, and the region through the
strip that is left is no disc.

## Main result

* `Canon.LinkInThickenedSurface.exists_isDestabilisation_of_bigon_sameFace`.
-/

noncomputable section

open Set Function

namespace Canon

namespace PairedPoints

variable {P : Type*} [DecidableEq P] {A B : PairedPoints P} {τ : Equiv.Perm P} {t : P}
  {X Y : P × Bool}

/-- Of the two corner visits of a bigon that a second move erases one is upper and one lower. -/
theorem IsBigonFace.over_ne (hXY : A.IsBigonFace τ X Y) (h : A.BigonData B τ t)
    (hB : B = A.eraseBigon X Y) : A.over Y.1 ≠ A.over X.1 := by
  have hfour : ∀ {q}, A.IsBigonPoint X Y q →
      q = t ∨ q = τ t ∨ q = A.mate t ∨ q = A.mate (τ t) := fun {q} hq => by
    have hm : B.mate q = q := by simp [hB, eraseBigon, hq]
    rw [h.erases.mate_eq] at hm
    by_cases hmem : q ∈ ({t, τ t, A.mate t, A.mate (τ t)} : Finset P)
    · simpa using hmem
    · rw [if_neg hmem] at hm
      exact absurd hm (hXY.mate_ne_of_point hq)
  have hclass : ∀ {q}, A.IsBigonPoint X Y q → ∃ s, (s = t ∨ s = τ t) ∧ (q = s ∨ q = A.mate s) :=
    fun {q} hq => by
      rcases hfour hq with e | e | e | e
      exacts [⟨t, .inl rfl, .inl e⟩, ⟨τ t, .inr rfl, .inl e⟩, ⟨t, .inl rfl, .inr e⟩,
        ⟨τ t, .inr rfl, .inr e⟩]
  obtain ⟨s, hs, hsX⟩ := hclass (q := X.1) (.inl rfl)
  obtain ⟨s', hs', hsY⟩ := hclass (q := Y.1) (.inr (.inr (.inl rfl)))
  have hne : s' ≠ s := by
    intro es
    rw [es] at hsY
    rcases hsX with e | e <;> rcases hsY with e' | e'
    exacts [hXY.ne_left (e'.trans e.symm), hXY.ne_right (e'.trans (congrArg A.mate e).symm),
      hXY.ne_right (e'.trans (((congrArg A.mate e).trans (A.mate_mate s)).symm)),
      hXY.ne_left (e'.trans e.symm)]
  have hpos : A.positive Y.1 ≠ A.positive X.1 := by
    have e : A.positive X.1 = A.positive s := by
      rcases hsX with e | e <;> simp [e, A.positive_mate]
    have e' : A.positive Y.1 = A.positive s' := by
      rcases hsY with e | e <;> simp [e, A.positive_mate]
    rw [e, e']
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    exacts [(hne rfl).elim, h.positive_ne, h.positive_ne.symm, (hne rfl).elim]
  intro e
  have hfl := hXY.flips_eq
  rw [flips, flips, e] at hfl
  revert hpos hfl
  cases A.positive X.1 <;> cases A.positive Y.1 <;> cases A.over X.1 <;> simp

end PairedPoints

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S} {P : Type*} {A : PairedPoints P}
  {τ : Equiv.Perm P} {v : P → Fin L.numComponents × ℝ}

/-- An upper edge whose two crossings have the lower visits next to each other, the signs
opposite, is the upper side of a bigon; the regions beyond the lower one are the ones of the ends
there. -/
theorem IsPlacing.exists_isTopBigon (hv : L.IsPlacing A τ v) (hL : L.IsGeneric)
    (hsep : ∀ p q, SameParam (v p) (v q) → p = q) {x : P} (hx : A.mate x ≠ x)
    (hx' : A.mate (τ x) ≠ τ x) (hflips : A.flips (τ x) = !A.flips x)
    (habove : ∀ q, q = x ∨ q = τ x →
      L.height (v (A.mate q)).1 (v (A.mate q)).2 < L.height (v q).1 (v q).2)
    {ob : Bool} (hlow : PairedPoints.edgeEnd τ (A.mate x, ob) = (A.mate (τ x), !ob))
    (hne : τ x ≠ A.mate x) (hne' : τ x ≠ x)
    (hfar : L.edgeRegion (v (A.mate x)).1 (v (A.mate x)).2 (!ob) (!A.flips x) =
      L.edgeRegion (v (A.mate (τ x))).1 (v (A.mate (τ x))).2 ob (!A.flips x)) :
    ∃ la δ lb, L.IsTopBigon (v x).1 (v x).2 la (v (A.mate x)) δ lb ∧
      L.edgeRegion (v (A.mate x)).1 (v (A.mate x)).2 (decide (δ < 0)) (!A.flips x) =
        L.edgeRegion (v (A.mate x)).1 ((v (A.mate x)).2 + δ * lb) (decide (0 < δ))
          (!A.flips x) := by
  set p := A.mate x with hp
  set y := A.mate (τ x) with hy
  obtain ⟨hc, la, hla, ⟨k, hk⟩, hfree⟩ := hv.next x
  have hx₁ : SameParam (v (τ x)) ((v x).1, (v x).2 + la) := ⟨hc, k, by simpa using hk⟩
  obtain ⟨δ, lb, hδ, hlb, hy₁, hfree', hob⟩ : ∃ δ lb : ℝ, (δ = 1 ∨ δ = -1) ∧ 0 < lb ∧
      SameParam (v y) ((v p).1, (v p).2 + δ * lb) ∧
      (∀ u ∈ Ioo 0 lb, ¬L.IsDoublePoint ((v p).1, (v p).2 + δ * u)) ∧
      decide (0 < δ) = ob ∧ decide (δ < 0) = !ob := by
    cases ob
    · obtain ⟨hc', lb, hlb, ⟨m, hm⟩, hfree'⟩ := hv.next y
      have e : τ y = p := by
        simp only [PairedPoints.edgeEnd_false, Prod.mk.injEq, Bool.not_false] at hlow
        rw [← hlow.1, Equiv.apply_symm_apply]
      rw [e] at hc' hm
      refine ⟨-1, lb, .inr rfl, hlb, ⟨hc'.symm, -m, ?_⟩, fun u hu hd => ?_, by norm_num⟩
      · push_cast
        linarith
      · refine hfree' ((v y).2 + (lb - u)) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          (L.isDoublePoint_congr ?_ hd)
        exact ⟨hc', m, by simp only; linarith⟩
    · obtain ⟨hc', lb, hlb, ⟨m, hm⟩, hfree'⟩ := hv.next p
      have e : τ p = y := by
        simp only [PairedPoints.edgeEnd_true, Prod.mk.injEq] at hlow
        exact hlow.1
      rw [e] at hc' hm
      refine ⟨1, lb, .inl rfl, hlb, ⟨hc', m, by simpa using hm⟩, fun u hu => ?_, by norm_num⟩
      rw [one_mul]
      exact hfree' _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hpp : A.mate p = x := A.mate_mate x
  have hyy : A.mate y = τ x := A.mate_mate _
  have hp' : A.mate p ≠ p := by rw [hpp]; exact hx.symm
  have hy' : A.mate y ≠ y := by rw [hyy]; exact hx'.symm
  have hposp := hv.positive_iff p hp'
  have hposy := hv.positive_iff y hy'
  rw [hpp] at hposp
  rw [hyy, L.shadow_eq_of_sameParam hy₁, L.shadowVelocity_eq_of_sameParam hy₁,
    L.shadowVelocity_eq_of_sameParam hx₁] at hposy
  have hh : ∀ {a b : Fin L.numComponents × ℝ}, SameParam a b →
      L.height a.1 a.2 = L.height b.1 b.2 := fun {a b} ⟨hi, m, hm⟩ => by
    rw [hm, ← hi, L.height_add_int]
  refine ⟨la, δ, lb, ⟨hla, hlb, hδ, hv.shadow_mate x hx, ?_, habove x (.inl rfl), ?_, ?_, ?_,
    hfree', ?_⟩, ?_⟩
  · exact (L.shadow_eq_of_sameParam hy₁).symm.trans
      ((hv.shadow_mate _ hx').trans (L.shadow_eq_of_sameParam hx₁))
  · rw [← hh hy₁, ← hh hx₁]
    exact habove _ (.inr rfl)
  · intro e
    rcases hL.sameParam_or_of_shadow_eq (hv.shadow_mate x hx)
      (fun h => hx (hsep _ _ h)) (x := v (τ x))
      ((L.shadow_eq_of_sameParam hx₁).trans (e.symm.trans (hv.shadow_mate x hx).symm)) with h | h
    exacts [hne (hsep _ _ h), hne' (hsep _ _ h)]
  · exact fun w hw => hfree _ ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · rw [hposp, hposy, A.flips_mate hx', hflips, A.flips_mate hx]
    cases A.flips x <;> simp
  · rw [hob.2, hob.1, hfar, L.edgeRegion_eq_of_sameParam hy₁]

end SurfaceLink

open PairedPoints in
/-- A cellular pair whose diagram has a bigon with one face at both far corners is isomorphic to
one that destabilises. -/
theorem LinkInThickenedSurface.exists_isDestabilisation_of_bigon_sameFace
    {L : LinkInThickenedSurface} {G : GaussDiagram} {P : Type} [Finite P] [DecidableEq P]
    {τ : Equiv.Perm P} {A B : PairedPoints P} {f} {t : P} {X Y : P × Bool}
    (hG : G.IsGaussDiagramOf L.link) (hc : L.link.IsCellular) (hA : A.Realises τ G f)
    (hdata : A.BigonData B τ t) (hXY : A.IsBigonFace τ X Y) (hB : B = A.eraseBigon X Y)
    (hsame : (A.face τ).SameCycle (A.turn (X.1, !X.2)) (A.turn (Y.1, !Y.2))) :
    ∃ L₁ L₂, L.IsIsomorphic L₁ ∧ L₁.IsDestabilisation L₂ := by
  wlog hover : A.over X.1 = true generalizing X Y
  · refine this hXY.symm (hB.trans (A.eraseBigon_comm X Y)) hsame.symm ?_
    have := hXY.over_ne hdata hB
    cases hY : A.over Y.1 <;> simp_all
  have hoverY : A.over Y.1 = false := by
    have := hXY.over_ne hdata hB
    simpa [hover] using this
  have hL : L.link.IsGeneric := hG.1
  obtain ⟨v, hvc, hv, -, hheight⟩ := SurfaceLink.exists_isPlacing hG hA
  obtain ⟨x, o⟩ := X
  obtain ⟨y, oy⟩ := Y
  simp only at hover hoverY hsame
  set p := A.mate x
  set x' := A.mate y
  have hmx : A.mate x ≠ x := hXY.mate_left
  have hmy : A.mate y ≠ y := hXY.mate_right
  have hmx' : A.mate x' ≠ x' := A.mate_ne_iff.2 hmy
  have hmx'y : A.mate x' = y := A.mate_mate y
  have hover' : A.over x' = true := by rw [A.over_mate y hmy, hoverY]; rfl
  have habove : ∀ q, A.over q = true → A.mate q ≠ q →
      L.link.height (v (A.mate q)).1 (v (A.mate q)).2 < L.link.height (v q).1 (v q).2 := by
    intro q hq hm
    obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range q hm
    obtain rfl : b = true := (hA.over_apply a b).symm.trans hq
    rw [hA.mate_apply]
    exact hheight a
  -- the lower and the upper edge of the bigon
  have hlow : PairedPoints.edgeEnd τ (p, xor o (A.flips x)) = (y, oy) := by
    have := hXY.edge_left
    rwa [PairedPoints.turn, if_neg hmx] at this
  have hoy : oy = !xor o (A.flips x) := by
    have := congrArg Prod.snd hlow
    rw [PairedPoints.edgeEnd_snd] at this
    exact this.symm
  subst hoy
  have hfl : A.flips y = A.flips x := hXY.flips_eq
  have htop : PairedPoints.edgeEnd τ (x, o) = (x', !o) := by
    have h := congrArg (PairedPoints.edgeEnd τ) hXY.edge_right
    rw [PairedPoints.edgeEnd_edgeEnd, PairedPoints.turn, if_neg hmy] at h
    rw [← h, hfl]
    cases o <;> cases A.flips x <;> rfl
  have hfar : L.link.edgeRegion (v p).1 (v p).2 (!xor o (A.flips x)) (xor o (A.flips x)) =
      L.link.edgeRegion (v y).1 (v y).2 (xor o (A.flips x)) (xor o (A.flips x)) := by
    have h := SurfaceLink.IsPlacing.endRegion_eq_of_sameCycle hL hv hsame
    rw [SurfaceLink.IsPlacing.endRegion_turn hL hv (y, !!xor o (A.flips x)),
      PairedPoints.turn, if_neg hmx] at h
    simp only [SurfaceLink.endRegion, Bool.not_not] at h
    rw [show ∀ a b : Bool, xor (!a) b = !xor a b by decide, Bool.not_not] at h
    exact h
  have hpx' : x' ≠ p := fun e =>
    hXY.ne_left (hmx'y.symm.trans ((congrArg A.mate e).trans (A.mate_mate x)))
  have hxy' : x' ≠ x := fun e => hXY.ne_right (by rw [← e, hmx'y])
  obtain ⟨M, hM, hnot⟩ : ∃ M, L.link.IsIsotopic M ∧ ¬M.IsCellular := by
    cases o
    · -- the upper edge runs towards `x`
      have e : τ x' = x := by
        simp only [PairedPoints.edgeEnd_false, Prod.mk.injEq] at htop
        rw [← htop.1, Equiv.apply_symm_apply]
      obtain ⟨la, δ, lb, hb, hfar'⟩ := hv.exists_isTopBigon hL hvc.eq_of_sameParam (x := x') hmx'
        (by rwa [e]) (by rw [e, A.flips_mate hmy, hfl, Bool.not_not])
        (fun q hq => by
          rcases hq with rfl | rfl
          exacts [habove _ hover' hmx', habove _ (by rwa [e]) (by rwa [e])])
        (ob := !A.flips x)
        (by
          have := congrArg (PairedPoints.edgeEnd τ) hlow
          rw [PairedPoints.edgeEnd_edgeEnd] at this
          rw [e, hmx'y]
          simpa using this.symm)
        (by rw [e, hmx'y]; exact fun h => hXY.ne_left h.symm) (by rw [e]; exact hxy'.symm)
        (by
          rw [e, hmx'y, A.flips_mate hmy, hfl, Bool.not_not]
          simpa using hfar.symm)
      refine hb.exists_isIsotopic_not_isCellular hL hc (left := !A.flips x') ?_ hfar'
      have h := hv.positive_iff (A.mate x') (A.mate_ne_iff.2 hmx')
      rw [A.mate_mate x'] at h
      rw [h, A.flips_mate hmx']
      cases A.flips x' <;> simp
    · have e : τ x = x' := by
        simp only [PairedPoints.edgeEnd_true, Prod.mk.injEq] at htop
        exact htop.1
      obtain ⟨la, δ, lb, hb, hfar'⟩ := hv.exists_isTopBigon hL hvc.eq_of_sameParam (x := x) hmx
        (by rwa [e]) (by rw [e, A.flips_mate hmy, hfl])
        (fun q hq => by
          rcases hq with rfl | rfl
          exacts [habove _ hover hmx, habove _ (by rwa [e]) (by rwa [e])])
        (ob := !A.flips x) (by rw [e, hmx'y]; simpa using hlow)
        (by rw [e]; exact hpx') (by rw [e]; exact hxy')
        (by rw [e, hmx'y]; simpa using hfar)
      refine hb.exists_isIsotopic_not_isCellular hL hc (left := !A.flips x) ?_ hfar'
      have h := hv.positive_iff (A.mate x) (A.mate_ne_iff.2 hmx)
      rw [A.mate_mate x] at h
      rw [h, A.flips_mate hmx]
      cases A.flips x <;> simp
  obtain ⟨L', hL', -⟩ :=
    LinkInThickenedSurface.exists_isDestabilisation_forall (L.replaceLink M hM) hnot
  exact ⟨_, L', L.isIsomorphic_replaceLink hM, hL'⟩

end Canon
