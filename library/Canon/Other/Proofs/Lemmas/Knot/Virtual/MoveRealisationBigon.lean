import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerDiagram
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerStrips
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Placing
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Bigon
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Moves

/-!
# A second move that adds a bigon, made by an isotopy

When two free edges of the paired points of a regular projection border one face, a finger of the
one stretch reaches the other inside the region of that face. So paired points with one bigon more
at these edges give the diagram of an isotopic link.

## Main result

* `Canon.SurfaceLink.exists_isotopic_of_addBigon`.
-/

noncomputable section

open Set Function

namespace Canon

namespace PairedPoints

variable {P : Type} {τ : Equiv.Perm P} {A B : PairedPoints P} {t : P}
  {X Y : P × Bool}

/-- The two crossings of a bigon that a second move erases have opposite signs. -/
theorem BigonData.positive_ne_of_isBigonFace [DecidableEq P] (hd : B.BigonData A τ t)
    (hXY : B.IsBigonFace τ X Y) (he : A = B.eraseBigon X Y) :
    B.positive Y.1 ≠ B.positive X.1 := by
  have hmem : ∀ q, B.IsBigonPoint X Y q →
      (q = t ∨ q = B.mate t) ∨ (q = τ t ∨ q = B.mate (τ t)) := fun q hq => by
    have h₁ : A.mate q = q := by
      rw [he]
      simp [eraseBigon, keep, hq]
    rw [hd.erases.mate_eq] at h₁
    by_cases hS : q ∈ ({t, τ t, B.mate t, B.mate (τ t)} : Finset P)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      tauto
    · rw [if_neg hS] at h₁
      exact absurd h₁ (hXY.mate_ne_of_point hq)
  have hpos : ∀ {a q}, q = a ∨ q = B.mate a → B.positive q = B.positive a := by
    rintro a q (rfl | rfl)
    exacts [rfl, B.positive_mate a]
  have hsame : ∀ {a}, (X.1 = a ∨ X.1 = B.mate a) → (Y.1 = a ∨ Y.1 = B.mate a) → False := by
    intro a hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    exacts [hXY.ne_left (hy.trans hx.symm), hXY.ne_right (by rw [hy, hx]),
      hXY.ne_right (by rw [hy, hx, B.mate_mate]), hXY.ne_left (hy.trans hx.symm)]
  rcases hmem X.1 (Or.inl rfl) with hx | hx <;>
    rcases hmem Y.1 (Or.inr (Or.inr (Or.inl rfl))) with hy | hy
  · exact (hsame hx hy).elim
  · rw [hpos hx, hpos hy]
    exact hd.positive_ne
  · rw [hpos hx, hpos hy]
    exact hd.positive_ne.symm
  · exact (hsame hx hy).elim

/-- The first of the two neighbours at a corner of a bigon, and the second one. -/
theorem IsBigonFace.next_pair (hXY : B.IsBigonFace τ X Y) :
    τ (if X.2 then X.1 else B.mate Y.1) = if X.2 then B.mate Y.1 else X.1 := by
  have h := congrArg Prod.fst hXY.symm.edge_left'
  rw [turn_fst] at h
  obtain ⟨x, o⟩ := X
  cases o
  · simp only [edgeEnd_false, Bool.false_eq_true, if_false] at h ⊢
    rw [← h, Equiv.apply_symm_apply]
  · simpa using h

end PairedPoints

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S} {P : Type}

/-- The sides do not change from a point on no crossing to a next one on no crossing. -/
theorem IsPlacing.sideRegion_next (hL : L.IsGeneric) {A : PairedPoints P} {τ : Equiv.Perm P}
    {v : P → Fin L.numComponents × ℝ} (hv : L.IsPlacing A τ v) {p : P}
    (h₁ : ¬ L.IsDoublePoint (v p)) (h₂ : ¬ L.IsDoublePoint (v (τ p))) (left : Bool) :
    L.sideRegion (v (τ p)).1 (v (τ p)).2 left = L.sideRegion (v p).1 (v p).2 left :=
  (edgeRegion_eq_sideRegion hL h₂ false left).symm.trans
    ((edgeRegion_next hL hv p left).trans (edgeRegion_eq_sideRegion hL h₁ true left))

/-- Paired points with one bigon more, between two free edges on one face of those of a link, are
the diagram of an isotopic link. -/
theorem exists_isotopic_of_addBigon {M : SurfaceLink S} {G H : GaussDiagram} [Finite P]
    [DecidableEq P] {τ : Equiv.Perm P} {A B : PairedPoints P}
    {f : Fin G.numArrows × Bool → P} {f' : Fin H.numArrows × Bool → P} {t : P} {X Y : P × Bool}
    (hG : G.IsGaussDiagramOf M) (hA : A.Realises τ G f) (hB : B.Realises τ H f')
    (hd : B.BigonData A τ t) (hXY : B.IsBigonFace τ X Y) (he : A = B.eraseBigon X Y)
    (hshare : (A.face τ).SameCycle X Y) :
    ∃ M', M.IsIsotopic M' ∧ H.IsGaussDiagramOf M' := by
  obtain ⟨hL, -⟩ := GaussDiagram.isGaussDiagramOf_iff_followsParameters.1 hG
  obtain ⟨v, hv, hvA, hdouble, hheight⟩ := exists_isPlacing hG hA
  -- the free points
  have hmate : ∀ q, A.mate q = open Classical in if B.IsBigonPoint X Y q then q else B.mate q := by
    intro q
    by_cases h : B.IsBigonPoint X Y q <;> simp [he, PairedPoints.eraseBigon, PairedPoints.keep, h]
  have hfree : ∀ q, B.IsBigonPoint X Y q → ¬ M.IsDoublePoint (v q) := fun q hq =>
    hvA.not_isDoublePoint q (by rw [hmate, if_pos hq])
  have hover : A.over = B.over := by rw [he]; rfl
  have hpositive : A.positive = B.positive := by rw [he]; rfl
  set p₁ := if X.2 then X.1 else B.mate Y.1 with hp₁
  set p₂ := if Y.2 then Y.1 else B.mate X.1 with hp₂
  have hs₁ : τ p₁ = if X.2 then B.mate Y.1 else X.1 := hXY.next_pair
  have hs₂ : τ p₂ = if Y.2 then B.mate X.1 else Y.1 := hXY.symm.next_pair
  have hp : B.IsBigonPoint X Y p₁ ∧ B.IsBigonPoint X Y (τ p₁) ∧
      B.IsBigonPoint X Y p₂ ∧ B.IsBigonPoint X Y (τ p₂) := by
    rw [hs₁, hs₂, hp₁, hp₂]
    cases X.2 <;> cases Y.2 <;> simp [PairedPoints.IsBigonPoint]
  have hnodup : [p₁, τ p₁, p₂, τ p₂].Nodup := by
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := hXY.points
    rw [hs₁, hs₂, hp₁, hp₂]
    cases X.2 <;> cases Y.2 <;>
      simp [e₁, e₂, e₃, e₄, Ne.symm e₃, Ne.symm e₄, Ne.symm e₅, Ne.symm e₆]
  obtain ⟨ε, hε, hmove⟩ := hv.exists_moved_pairs hnodup
  -- one region beside both edges
  have hsameR : M.sideRegion (v (τ p₁)).1 (v (τ p₁)).2 (!X.2) =
      M.sideRegion (v (τ p₂)).1 (v (τ p₂)).2 (!Y.2) := by
    have hX : ∀ left, M.sideRegion (v (τ p₁)).1 (v (τ p₁)).2 left =
        M.sideRegion (v X.1).1 (v X.1).2 left := fun left => by
      cases hx : X.2 <;> simp only [hp₁, hx, if_true, Bool.false_eq_true, if_false] at hs₁ hp ⊢
      · rw [hs₁]
      · rw [hvA.sideRegion_next hL (hfree _ (Or.inl rfl)) (hfree _ hp.2.1)]
    have hY : ∀ left, M.sideRegion (v (τ p₂)).1 (v (τ p₂)).2 left =
        M.sideRegion (v Y.1).1 (v Y.1).2 left := fun left => by
      cases hy : Y.2 <;> simp only [hp₂, hy, if_true, Bool.false_eq_true, if_false] at hs₂ hp ⊢
      · rw [hs₂]
      · rw [hvA.sideRegion_next hL (hfree _ (Or.inr (Or.inr (Or.inl rfl)))) (hfree _ hp.2.2.2)]
    rw [hX, hY, ← endRegion_eq_sideRegion hL (hfree X.1 (Or.inl rfl)),
      ← endRegion_eq_sideRegion hL (hfree Y.1 (Or.inr (Or.inr (Or.inl rfl))))]
    exact hvA.endRegion_eq_of_sameCycle hL hshare
  have hτne : τ p₁ ≠ τ p₂ := by
    intro h
    simp [h] at hnodup
  obtain ⟨F, hFA, hFB, hrA, hrB, hεA, hεB⟩ := hL.exists_fingerStrip (hfree _ hp.2.1)
    (hfree _ hp.2.2.2) (fun h => hτne (hv.eq_of_sameParam _ _ h)) hsameR hε
  -- the places of the four points on the finger
  have hclose : ∀ {c r u : ℝ} (k : Bool), |c - u| + |r| < ε →
      |c + r * FingerStrip.edge k - u| < ε := fun {c r u} k h => by
    have := abs_add_le (c - u) (r * FingerStrip.edge k)
    rw [abs_mul] at this
    rw [show c + r * FingerStrip.edge k - u = c - u + r * FingerStrip.edge k by ring]
    nlinarith [abs_nonneg r, FingerStrip.abs_edge_lt_one k, abs_nonneg (FingerStrip.edge k)]
  have hlt : ∀ {c r : ℝ} {o : Bool}, r ≠ 0 → (0 < r ↔ o = true) →
      c + r * FingerStrip.edge (!o) < c + r * FingerStrip.edge o := fun {c r o} hr h => by
    have he : 0 < fingerEdge := fingerEdge_pos
    cases o <;> simp only [FingerStrip.edge, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, iff_true, iff_false, not_lt] at h ⊢
    · nlinarith [h.lt_of_ne hr]
    · nlinarith
  obtain ⟨v', hv', hv₁, hv₂, hv₃, hv₄, hv₀⟩ := hmove
    (F.paramA + F.rateA * FingerStrip.edge (!X.2)) (F.paramA + F.rateA * FingerStrip.edge X.2)
    (F.paramB + F.rateB * FingerStrip.edge Y.2) (F.paramB + F.rateB * FingerStrip.edge (!Y.2))
    (hclose _ hεA) (hclose _ hεA) (hlt F.rateA_ne (by simpa using hrA))
    (hclose _ hεB) (hclose _ hεB)
    (by simpa using hlt (c := F.paramB) (o := !Y.2) F.rateB_ne hrB)
  -- the new crossings are the edges of the finger
  set pA : Bool → P := fun k => if k then B.mate Y.1 else X.1 with hpA
  have hA' : ∀ k, SameParam (v' (pA k)) (F.placeA (FingerStrip.edge k)) := by
    simp only [FingerStrip.placeA, hFA]
    intro k
    rw [hs₁] at hv₁ hv₂ ⊢
    cases hx : X.2 <;> simp only [hp₁, hx, if_true, Bool.false_eq_true, if_false,
      Bool.not_false, Bool.not_true] at hv₁ hv₂ ⊢ <;> cases k <;> simpa [hpA] using by assumption
  have hB' : ∀ k, SameParam (v' (B.mate (pA k))) (F.placeB (FingerStrip.edge k)) := by
    simp only [FingerStrip.placeB, hFB]
    intro k
    rw [hs₂] at hv₃ hv₄ ⊢
    cases hy : Y.2 <;> simp only [hp₂, hy, if_true, Bool.false_eq_true, if_false,
      Bool.not_false, Bool.not_true] at hv₃ hv₄ ⊢ <;> cases k <;>
      simpa [hpA, B.mate_mate] using by assumption
  have hflips := hXY.flips_eq
  have hsigns := hd.positive_ne_of_isBigonFace hXY he
  have hpAover : ∀ k, B.over (pA k) = B.over X.1 := fun k => by
    cases k
    · rfl
    · show B.over (B.mate Y.1) = _
      rw [B.over_mate _ hXY.mate_right]
      revert hflips hsigns
      simp only [PairedPoints.flips]
      cases B.positive Y.1 <;> cases B.positive X.1 <;> cases B.over X.1 <;>
        cases B.over Y.1 <;> simp
  set above := B.over X.1
  set pt : (Fin G.numArrows ⊕ Bool) × Bool → P := fun c =>
    Sum.elim (fun a => f (a, c.2)) (fun k => if c.2 = above then pA k else B.mate (pA k)) c.1
    with hpt
  have hpAne : ∀ k, B.mate (pA k) ≠ pA k := by
    rintro (_ | _)
    exacts [hXY.mate_left, B.mate_ne_iff.2 hXY.mate_right]
  have hpA_point : ∀ k β, B.IsBigonPoint X Y (pt (.inr k, β)) := by
    intro k β
    cases k <;> simp only [hpt, hpA, Sum.elim_inr] <;> split_ifs <;>
      simp [PairedPoints.IsBigonPoint, B.mate_mate]
  have hold : ∀ a β, ¬ B.IsBigonPoint X Y (pt (.inl a, β)) := fun a β h =>
    hA.mate_apply_ne (a, β) (by rw [hmate]; exact if_pos h)
  have hptB : ∀ c β, B.over (pt (c, β)) = β ∧ B.mate (pt (c, β)) = pt (c, !β) ∧
      B.positive (pt (c, β)) = F.signs above G.isPositive c := by
    rintro (a | k) β
    · refine ⟨?_, ?_, ?_⟩
      · rw [← hover]; exact hA.over_apply a β
      · have h := hmate (pt (.inl a, β))
        rw [if_neg (hold a β)] at h
        exact h.symm.trans (hA.mate_apply a β)
      · rw [← hpositive]; exact hA.positive_apply a β
    · have hrate : decide (0 < F.rateA * F.rateB) = (B.positive X.1 == B.over X.1) := by
        have hxy : (0 < F.rateA * F.rateB) ↔ (X.2 = !Y.2) := by
          have h₁ : (0 < F.rateA ↔ X.2 = true) := by simpa using hrA
          have h₂ : (0 < F.rateB ↔ Y.2 = false) := by simpa using hrB
          rw [mul_pos_iff]
          have n₁ : F.rateA < 0 ↔ ¬ 0 < F.rateA :=
            ⟨lt_asymm, fun h => (not_lt.1 h).lt_of_ne F.rateA_ne⟩
          have n₂ : F.rateB < 0 ↔ ¬ 0 < F.rateB :=
            ⟨lt_asymm, fun h => (not_lt.1 h).lt_of_ne F.rateB_ne⟩
          rw [n₁, n₂, h₁, h₂]
          cases X.2 <;> cases Y.2 <;> simp
        have hedge := congrArg Prod.snd hXY.edge_left
        simp only [PairedPoints.edgeEnd_snd, PairedPoints.turn, hXY.mate_left, if_false] at hedge
        simp only [hxy, ← hedge, PairedPoints.flips]
        cases X.2 <;> cases B.positive X.1 <;> cases B.over X.1 <;> simp
      refine ⟨?_, ?_, ?_⟩
      · simp only [hpt, Sum.elim_inr]
        split_ifs with h
        · rw [h]; exact hpAover k
        · rw [B.over_mate _ (hpAne k), hpAover k]
          revert h; cases β <;> cases above <;> simp
      · simp only [hpt, Sum.elim_inr]
        by_cases h : β = above
        · rw [if_pos h, if_neg (by rw [h]; exact Bool.not_ne_self _)]
        · have h' : (!β) = above := by revert h; cases β <;> cases above <;> simp
          rw [if_neg h, if_pos h', B.mate_mate]
      · have hpp : B.positive (pt (.inr k, β)) = B.positive (pA k) := by
          simp only [hpt, Sum.elim_inr]
          split_ifs
          exacts [rfl, B.positive_mate _]
        rw [hpp]
        simp only [FingerStrip.signs, Sum.elim_inr, FingerStrip.newSign, hrate]
        cases k
        · simp only [hpA, Bool.false_eq_true, if_false, above]
          cases B.positive X.1 <;> cases B.over X.1 <;> rfl
        · simp only [hpA, if_true, B.positive_mate, above]
          revert hsigns
          cases B.positive Y.1 <;> cases B.positive X.1 <;> cases B.over X.1 <;> simp
  have hptinj : ∀ c c', pt (c, true) = pt (c', true) → c = c' := by
    rintro (a | k) (a' | k') h
    · have := congrArg Prod.fst (hA.follows.injective h)
      exact congrArg Sum.inl this
    · exact absurd (h ▸ hpA_point k' true) (hold a true)
    · exact absurd (h.symm ▸ hpA_point k true) (hold a' true)
    · refine congrArg Sum.inr ?_
      obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := hXY.points
      simp only [hpt, hpA, Sum.elim_inr] at h
      cases k <;> cases k' <;> first
        | rfl
        | (cases ha : above <;> simp [ha, e₃, e₄, Ne.symm e₃, Ne.symm e₄, B.mate_mate] at h)
  -- the crossings of the bigger diagram
  have hnum : ∀ c, ∃ a, f' (a, true) = pt (c, true) := fun c => by
    obtain ⟨⟨a, b⟩, hab⟩ := hB.mem_range (pt (c, true)) (by
      obtain ⟨ho, hm, -⟩ := hptB c true
      intro h
      have := (hptB c false).1
      rw [Bool.not_true] at hm
      rw [← hm, h, ho] at this
      exact Bool.noConfusion this)
    have hb : b = true := by rw [← hB.over_apply a b, hab, (hptB c true).1]
    exact ⟨a, by rw [← hb, hab]; subst hb; rfl⟩
  choose num hnum using hnum
  have hbij : Bijective num := by
    refine ⟨fun c c' h => hptinj c c' (by rw [← hnum, ← hnum, h]), fun a => ?_⟩
    suffices h : ∃ c, pt (c, true) = f' (a, true) by
      obtain ⟨c, hc⟩ := h
      exact ⟨c, congrArg Prod.fst (hB.follows.injective ((hnum c).trans hc))⟩
    have ho := hB.over_apply a true
    by_cases hq : B.IsBigonPoint X Y (f' (a, true))
    · have hk : ∃ k, f' (a, true) = pA k ∨ f' (a, true) = B.mate (pA k) := by
        rcases hq with h | h | h | h
        exacts [⟨false, .inl h⟩, ⟨false, .inr h⟩,
          ⟨true, .inr (by simpa [hpA, B.mate_mate] using h)⟩, ⟨true, .inl h⟩]
      obtain ⟨k, hk⟩ := hk
      refine ⟨.inr k, ?_⟩
      rcases hk with hk | hk
      · rw [hk, hpAover k] at ho
        simp [hpt, ho, hk]
      · rw [hk, B.over_mate _ (hpAne k), hpAover k] at ho
        have ha : above = false := by simpa using ho
        simp [hpt, ha, hk]
    · obtain ⟨⟨c, b⟩, hc⟩ := hA.mem_range (f' (a, true)) (by
        rw [hmate, if_neg hq]; exact hB.mate_apply_ne _)
      have hb : b = true := by rw [← hA.over_apply c b, hc, hover, ho]
      exact ⟨.inl c, by rw [← hc, hb]; rfl⟩
  set e := (Equiv.ofBijective num hbij).symm
  have he' : ∀ x, pt (Prod.map e id x) = f' x := by
    rintro ⟨a, b⟩
    have ha : num (e a) = a := (Equiv.ofBijective num hbij).apply_symm_apply a
    have ht : pt (e a, true) = f' (a, true) := by rw [← hnum, ha]
    cases b
    · rw [Prod.map_apply, id, ← Bool.not_true, ← (hptB _ true).2.1, ht, hB.mate_apply]
    · exact ht
  have hread : H.IsReadFrom (v' ∘ pt) (F.signs above G.isPositive) := by
    refine ⟨e, fun a => ?_, ?_⟩
    · rw [← (hptB (e a) true).2.2, ← hB.positive_apply a true]
      exact congrArg B.positive (he' (a, true)).symm
    · rw [comp_assoc, show pt ∘ Prod.map e id = f' from funext he']
      exact hv'.followsParameters hB.follows hB.numCircles_eq
  refine ⟨F.link above, F.isIsotopic_link above, F.isGaussDiagramOf_link above hL
    (v := v ∘ f) hdouble (fun a => ?_) (hread.congr fun c => ?_)⟩
  · have hne := hA.mate_apply_ne (a, true)
    refine ⟨?_, hheight a, ?_⟩
    · have h := hvA.shadow_mate (f (a, true)) hne
      rw [hA.mate_apply] at h
      exact h.symm
    · have h := hvA.positive_iff (f (a, true)) hne
      rw [hA.mate_apply] at h
      simp only [PairedPoints.flips, hA.positive_apply, hA.over_apply] at h
      refine Iff.trans ?_ h.symm
      simp
  · obtain ⟨a | k, β⟩ := c
    · refine ⟨?_, 0, ?_⟩ <;>
        · show _ = _
          simp only [comp_apply, FingerStrip.places, Sum.elim_inl]
          rw [hv₀ _ fun h => hold a β ?_]
          · first | rfl | simp [hpt]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h <;> rw [h]
            exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    · simp only [comp_apply, hpt, FingerStrip.places, Sum.elim_inr, FingerStrip.newPlace]
      split_ifs
      exacts [hA' k, hB' k]

end SurfaceLink

end Canon
