import Canon.Other.Proofs.Lemmas.Knot.Drawing.Components
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Pieces
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Side
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TangencyEvent
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Bigon
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# A second move between two drawn links

Two links with lists of crossings of which one has two more crossings of opposite signs, joined by
segments over a set on both strands, the others lying off the set in the same places, have
drawings that differ by a second Reidemeister move over the set.

## Main results

* `LinkDiagram.isBigon_of_isSide`;
* `UnorientedDiagram.IsBigon.markedCircle_of_components`;
* `CurveFamily.exists_two_isDrawnOver`.
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram}

/-- Two sides between two crossings of opposite signs, one on the lower and one on the upper
strands, bound a bigon in the sense from `a`, if the sign there fits their directions. -/
theorem isBigon_of_isSide {a b : Fin D.numCrossings} (hab : a ≠ b)
    (hsigns : D.isPositive a ≠ D.isPositive b) {o o' : Bool}
    (hu : D.IsSide (a, false) (b, false) o) (ho : D.IsSide (a, true) (b, true) o')
    (hp : D.isPositive a = (o == o')) :
    D.IsBigon a b (D.sideSlot (a, false) o) (D.sideSlot (b, false) (!o)) ∧
      (D.sideSlot (a, false) o : ℕ) % 2 = 0 ∧
      D.sideSlot (a, false) o + 3 = D.sideSlot (a, true) o' ∧
      D.sideSlot (b, false) (!o) + 1 = D.sideSlot (b, true) (!o') := by
  have h : (D.sideSlot (a, false) o : ℕ) % 2 = 0 ∧ (D.sideSlot (b, false) (!o) : ℕ) % 2 = 0 ∧
      D.sideSlot (a, false) o + 3 = D.sideSlot (a, true) o' ∧
      D.sideSlot (b, false) (!o) + 1 = D.sideSlot (b, true) (!o') := by
    revert hp hsigns
    simp only [sideSlot, inSlot, outSlot]
    cases D.isPositive a <;> cases D.isPositive b <;> cases o <;> cases o' <;> decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨⟨hab, hu, by rw [h₃, h₄]; exact ho, h₁.trans h₂.symm⟩, h₁, h₃, h₄⟩

variable {L : Link} (V : D.Drawing L)

/-- The component through a slot is that of the strand at it. -/
theorem Drawing.componentEquiv_componentOf (x : Fin D.numCrossings × Fin 4) :
    V.componentEquiv (D.componentOf x) = (V.strand (D.visitOfSlot x)).1 := by
  rw [← V.componentEquiv_componentAt, componentAt]
  refine congrArg _ ?_
  cases h : D.isOutgoing x
  · rw [D.inSlot_visitOfSlot h]
  · conv_lhs => rw [← D.outSlot_visitOfSlot h, ← D.componentOf_opposite]
    refine congrArg _ ?_
    generalize D.visitOfSlot x = v
    obtain ⟨c, b⟩ := v
    cases b <;> cases hp : D.isPositive c <;>
      simp [UnorientedDiagram.opposite, inSlot, outSlot, hp]

/-- A parameter without a crossing lies on an edge or a free circle of its component. -/
theorem Drawing.exists_liesOn_of_not_isDoublePoint {i : Fin L.numComponents} {u : ℝ}
    (h : ¬ L.IsDoublePoint (i, u)) : ∃ q, V.LiesOn q (i, u) ∧
      ∀ x, q = .inl x → V.componentEquiv (D.componentOf x) = i := by
  rcases V.exists_piece h with ⟨z, z', s, t, hE, hu⟩ | ⟨k, hk⟩
  · refine ⟨_, hE.liesOn hu, ?_⟩
    rintro _ ⟨rfl⟩
    rw [V.componentEquiv_componentOf,
      show D.visitOfSlot (z.1, D.outSlot z.1 z.2) = z from D.visitOfSlot_outSlot z.1 z.2]
    exact (L.eq_imp _ _ _ _ hE.start).1.symm
  · exact ⟨.inr k, hk.symm, fun x hx => absurd hx (by simp)⟩

end LinkDiagram

namespace UnorientedDiagram

open LinkHomology

variable {D D₀ : UnorientedDiagram} {a b : Fin D.numCrossings} {s t : Fin 4}
  {e : Fin D₀.numCrossings → Fin D.numCrossings}

/-- Points outside a bigon, as many as the free circles left by erasing it and on different
components without other crossings, name exactly the circles of the mixed state that meet no
other crossing. -/
theorem IsBigon.markedCircle_of_components (h : D.IsBigon a b s t) (hs : (s : ℕ) % 2 = 0)
    (he : D.IsErasure {a, b} D₀ e) {f : Fin D₀.numFreeCircles → MarkedPoint D}
    (hout : ∀ k x, f k = .inl x → x ≠ (a, s) ∧ x ≠ (a, s + 3) ∧ x ≠ (b, t) ∧ x ≠ (b, t + 1))
    (hfree : ∀ k x, f k = .inl x → ∀ c u, D.componentOf x ≠ D.componentOf (e c, u))
    (hinj : Injective fun k => Sum.elim D.componentOf .inr (f k)) :
    Injective (fun k => markedCircle (f k) {b}) ∧
      ∀ C : D.Circle {b}, (∃ k, markedCircle (f k) {b} = C) ↔
        ∀ c u, D.circleThrough {b} (e c, u) ≠ C := by
  have H := isStopAt_bigonStep h.1 he (B := {b}) (by simp [h.1]) (Finset.mem_singleton_self b)
  have hfix : ∀ k x, f k = .inl x → D.bigonSwap a b s t x = x := fun k x hk => by
    obtain ⟨c, u⟩ := x
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hout k _ hk
    by_cases ha : c = a
    · subst ha
      rw [bigonSwap_left h.1,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h₁) (by simpa using h₂)]
    by_cases hb : c = b
    · subst hb
      rw [bigonSwap_right h.1,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h₃) (by simpa using h₄)]
    exact bigonSwap_of_ne (x := (c, u)) ha hb
  have hcomp : ∀ x y, generatedSetoid D.edge (D.bigonStep a b) x y →
      D.componentOf (D.bigonSwap a b s t x) = D.componentOf (D.bigonSwap a b s t y) :=
    fun x y hxy => D.componentOf_eq_iff.2 (he.isStopAt.le ((h.bigonStep_rel_iff hs x y).1 hxy))
  have hlost : ∀ k x, f k = .inl x →
      ∀ z, ¬ generatedSetoid D.edge (D.bigonStep a b) x (Prod.map e id z) := fun k x hk z hz => by
    have := hcomp _ _ hz
    rw [hfix k x hk, bigonSwap_map he] at this
    exact hfree k x hk _ _ this
  have hinj' : Injective fun k => markedCircle (f k) {b} := fun k k' hkk => by
    refine hinj ?_
    show Sum.elim D.componentOf Sum.inr (f k) = Sum.elim D.componentOf Sum.inr (f k')
    rcases hk : f k with x | i <;> rcases hk' : f k' with x' | i' <;> simp only [hk, hk'] at hkk
    · simp only [Sum.elim_inl]
      have := hcomp _ _ (H.rel_of_lost (hlost k x hk) ((markedCircle_inl_eq_iff _).1 hkk))
      rwa [hfix k x hk, hfix k' x' hk'] at this
    · exact absurd hkk.symm (markedCircle_inr_ne_inl _ _ _)
    · exact absurd hkk (markedCircle_inr_ne_inl _ _ _)
    · rw [Sum.inr.inj ((markedCircle_inr_eq_iff _).1 hkk).symm]
  have havoid : ∀ k c u, D.circleThrough {b} (e c, u) ≠ markedCircle (f k) {b} := fun k c u hcu => by
    rcases hk : f k with x | i <;> rw [hk] at hcu
    · exact hlost k x hk (c, u) (H.rel_of_lost (hlost k x hk)
        ((markedCircle_inl_eq_iff (D := D) _).1 (Eq.symm hcu)))
    · exact markedCircle_inr_ne_inl _ _ _ hcu.symm
  refine ⟨hinj', fun C => ⟨?_, fun hC => ?_⟩⟩
  · rintro ⟨k, rfl⟩
    exact havoid k
  · let F : Fin D₀.numFreeCircles → {C : D.Circle {b} // ∀ c u, D.circleThrough {b} (e c, u) ≠ C} :=
      fun k => ⟨_, havoid k⟩
    have hF : Bijective F := Injective.bijective_of_nat_card_le
      (fun k k' hkk => hinj' (congrArg Subtype.val hkk))
      ((h.card_circle_avoiding hs he).trans (Nat.card_fin _).symm).le
    obtain ⟨k, hk⟩ := hF.2 ⟨C, hC⟩
    exact ⟨k, congrArg Subtype.val hk⟩

end UnorientedDiagram

namespace CurveFamily

open LinkHomology

variable {F : CurveFamily}

/-- Two times of a moving link, one with two crossings more over `U` that bound a bigon there and
from which the strands leave the closure of `U` on the far sides, everything else at rest outside
`U`, have drawings that differ by a second move over `U`. -/
theorem exists_two_isDrawnOver {C : Type} [Fintype C] {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hgσ : (F.link hσ).IsGeneric) (hgτ : (F.link hτ).IsGeneric)
    {U : Set (ℝ × ℝ)} {P : C × Bool → Fin F.numComponents × ℝ}
    {Q : (C ⊕ Bool) × Bool → Fin F.numComponents × ℝ} (hP : (F.link hσ).IsCrossingList P)
    (hQ : (F.link hτ).IsCrossingList Q) (hcomp : ∀ y, (Q (Prod.map .inl id y)).1 = (P y).1)
    (hfloor : ∀ y z, (P y).1 = (P z).1 → y ≠ z → ⌊(P z).2 - (P y).2⌋ =
      ⌊(Q (Prod.map .inl id z)).2 - (Q (Prod.map .inl id y)).2⌋)
    (hsign : ∀ c, 0 < F.cross σ (P (c, true)) (P (c, false)) ↔
      0 < F.cross τ (Q (.inl c, true)) (Q (.inl c, false)))
    (hplace : ∀ c, F.plane (Q (.inl c, true)).1 (τ, (Q (.inl c, true)).2) =
        F.plane (P (c, true)).1 (σ, (P (c, true)).2) ∧
      F.plane (P (c, true)).1 (σ, (P (c, true)).2) ∉ closure U)
    (hsame : ∀ β, (Q (.inr true, β)).1 = (Q (.inr false, β)).1)
    {β : Bool} (hlt : (Q (.inr false, β)).2 < (Q (.inr true, β)).2)
    (hopp : ¬ (0 < F.cross τ (Q (.inr false, true)) (Q (.inr false, false)) ↔
      0 < F.cross τ (Q (.inr true, true)) (Q (.inr true, false))))
    (hnext : ∀ k β', (Q (.inr k, β')).2 < (Q (.inr (!k), β')).2 → ∀ y,
      (Q y).1 = (Q (.inr k, β')).1 → y ≠ (.inr (!k), β') →
        circleGap (Q (.inr k, β')).2 (Q (.inr (!k), β')).2 <
          circleGap (Q (.inr k, β')).2 (Q y).2)
    (hseg : ∀ β', ∀ t ∈ uIcc (Q (.inr false, β')).2 (Q (.inr true, β')).2,
      F.plane (Q (.inr false, β')).1 (τ, t) ∈ U)
    (hleave : ∀ k β', ∃ w, (Q (.inr k, β')).2 ≠ w ∧
      ((Q (.inr k, β')).2 < w ↔ (Q (.inr (!k), β')).2 < (Q (.inr k, β')).2) ∧
      F.plane (Q (.inr k, β')).1 (τ, w) ∉ closure U ∧
      ∀ u ∈ uIoo (Q (.inr k, β')).2 w, ∀ y, SameParam (Q y) ((Q (.inr k, β')).1, u) →
        F.plane (Q (.inr k, β')).1 (τ, u) ∉ closure U)
    (himg : (F.link hσ).image \ cylinderOver U = (F.link hτ).image \ cylinderOver U)
    (hout : ∀ i, ∃ t t', (F.link hσ).shadow i t ∉ U ∧ (F.link hτ).shadow i t' ∉ U ∧
      (F.link hσ).curve i t = (F.link hτ).curve i t') :
    ∃ (D D' : LinkDiagram) (V : D.Drawing (F.link hσ)) (V' : D'.Drawing (F.link hτ))
      (M : ReidemeisterTwoData D D'), (ReidemeisterMove.two M).IsDrawnOver V V' U := by
  classical
  have hne : ∀ k β', (Q (.inr k, β')).2 ≠ (Q (.inr (!k), β')).2 := fun k β' heq => by
    have h1 : (Q (.inr k, β')).1 = (Q (.inr (!k), β')).1 := by
      cases k
      exacts [(hsame β').symm, hsame β']
    simpa using hQ.eq_of_sameParam _ _ ⟨h1, 0, by simp [heq]⟩
  -- the corner at which the side on the lower strands starts in the sense of the move
  let o : Bool → Bool → Bool := fun k β' =>
    decide ((Q (.inr k, β')).2 < (Q (.inr (!k), β')).2)
  have ho : ∀ k β', o (!k) β' = !o k β' := fun k β' => by
    simp only [o, Bool.not_not]
    rcases lt_or_gt_of_ne (hne k β') with h | h <;> simp [h, h.not_gt]
  let p : Bool → Bool := fun k => decide (0 < F.cross τ (Q (.inr k, true)) (Q (.inr k, false)))
  have hp : p true = !p false := by
    simp only [p]
    by_cases h : 0 < F.cross τ (Q (.inr false, true)) (Q (.inr false, false)) <;>
      simp [h] at hopp ⊢ <;> simpa using hopp
  obtain ⟨k₁, hk₁⟩ : ∃ k, p k = (o k false == o k true) := by
    by_cases h : p false = (o false false == o false true)
    · exact ⟨_, h⟩
    · refine ⟨true, ?_⟩
      rw [hp, show o true false = !o false false from ho false false,
        show o true true = !o false true from ho false true]
      revert h
      cases p false <;> cases o false false <;> cases o false true <;> decide
  -- the numbering
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ C) := ⟨_, ⟨(Fintype.equivFin C).symm⟩⟩
  obtain ⟨m, ⟨g⟩⟩ : ∃ m, Nonempty (Fin m ≃
      {i : Fin (F.link hσ).numComponents // ∀ y, (P y).1 ≠ i}) := ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨m', ⟨g'⟩⟩ : ∃ m', Nonempty (Fin m' ≃
      {i : Fin (F.link hτ).numComponents // ∀ y, (Q y).1 ≠ i}) := ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨D, V, hn, hm, hV, hVg⟩ := LinkDiagram.exists_numberedDrawing hgσ hP e g
  subst hn hm
  obtain ⟨D', V', hn', -, hV', -⟩ := LinkDiagram.exists_numberedDrawing hgτ hQ
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e (finTwoEquiv.trans (Equiv.swap false k₁)))) g'
  let f : Fin D'.numCrossings ≃ C ⊕ Bool := (finCongr hn').trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e (finTwoEquiv.trans (Equiv.swap false k₁))))
  set a := newCrossing hn'.symm 0
  set b := newCrossing hn'.symm 1
  have hfa : f a = .inr k₁ := by simp [f, a, newCrossing, finTwoEquiv]
  have hfb : f b = .inr (!k₁) := by cases k₁ <;> simp [f, b, newCrossing, finTwoEquiv]
  have hold : ∀ c, f (oldCrossing hn'.symm c) = .inl (e c) := fun c => by simp [f, oldCrossing]
  have hv' := V'.followsOrder_numbered hQ f hV'
  have hv := V.followsOrder_numbered hP (fun c => e c) hV
  have hpos' : ∀ c, D'.isPositive c = decide (0 < F.cross τ (Q (f c, true)) (Q (f c, false))) :=
    fun c => by
      rw [Bool.eq_iff_iff, V'.positive, decide_eq_true_iff, ← planeCross_link hτ,
        (F.link hτ).deriv_shadow_eq_of_sameParam (hV' (c, true)).symm,
        (F.link hτ).deriv_shadow_eq_of_sameParam (hV' (c, false)).symm]
      rfl
  have hpos : ∀ c, D.isPositive c = decide (0 < F.cross σ (P (e c, true)) (P (e c, false))) :=
    fun c => by
      rw [Bool.eq_iff_iff, V.positive, decide_eq_true_iff, ← planeCross_link hσ,
        (F.link hσ).deriv_shadow_eq_of_sameParam (hV (c, true)).symm,
        (F.link hσ).deriv_shadow_eq_of_sameParam (hV (c, false)).symm]
      rfl
  -- the sides
  have hsameK : ∀ k β', (Q (.inr (!k), β')).1 = (Q (.inr k, β')).1 := fun k β' => by
    cases k
    exacts [hsame β', (hsame β').symm]
  have hside : ∀ c d k, f c = .inr k → f d = .inr (!k) → ∀ β',
      D'.IsSide (c, β') (d, β') (o k β') ∧
        V'.EdgeInside (c, D'.sideSlot (c, β') (o k β')) U := fun c d k hc hd β' => by
    constructor
    · have hz : ∀ (z : Fin D'.numCrossings × Bool) c', z ≠ (c', β') →
          (f z.1, z.2) ≠ (f c', β') := fun z c' hz h =>
        hz (Prod.ext (f.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :))
      have := hv'.isSide_of_next (x := (c, β')) (y := (d, β'))
        (by simp only [hc, hd]; exact hsameK k β')
        (fun h => by
          obtain rfl : c = d := congrArg Prod.fst h
          rw [hd] at hc
          simp at hc)
        (fun hlt' z hz₁ hz₂ => by
          simp only [hc, hd] at hlt' hz₁ ⊢
          exact hnext k β' hlt' _ hz₁ (hd ▸ hz z d hz₂))
        (fun hlt' z hz₁ hz₂ => by
          simp only [hc, hd] at hlt' hz₁ ⊢
          have := hnext (!k) β' (by rwa [Bool.not_not]) (f z.1, z.2) hz₁
            (by rw [Bool.not_not]; exact hc ▸ hz z c hz₂)
          rwa [Bool.not_not] at this)
      simpa only [hc, hd] using this
    · refine V'.edgeInside_sideSlot (c, β') (i := (Q (.inr k, β')).1)
        (s := (Q (.inr k, β')).2) (t := (Q (.inr (!k), β')).2) ?_ (hne k β') ?_ fun u hu => ?_
      · exact hc ▸ hV' (c, β')
      · rw [← hsameK k β']
        exact V'.isDoublePoint_of_sameParam (hd ▸ hV' (d, β'))
      · rw [congrFun (link_shadow hτ _) u]
        cases k
        · exact hseg β' u (Ioo_subset_Icc_self hu)
        · rw [Bool.not_true, uIoo_comm] at hu
          rw [hsame β']
          exact hseg β' u (Ioo_subset_Icc_self hu)
  have hab : a ≠ b := fun h => by
    rw [h, hfb] at hfa
    simp at hfa
  obtain ⟨hbigon, heven, hover, hover'⟩ := LinkDiagram.isBigon_of_isSide hab
    (by
      rw [hpos', hpos', hfa, hfb]
      show p k₁ ≠ p (!k₁)
      cases k₁ <;> simp [hp])
    (hside a b k₁ hfa hfb false).1 (hside a b k₁ hfa hfb true).1 (by rw [hpos', hfa]; exact hk₁)
  set s := D'.sideSlot (a, false) (o k₁ false)
  set t := D'.sideSlot (b, false) (!o k₁ false)
  -- the four ends of the sides are drawn over `U`
  have hback : f a = .inr (!!k₁) := by rw [Bool.not_not]; exact hfa
  have hin : ∀ x, x = (a, s) ∨ x = (a, s + 3) ∨ x = (b, t) ∨ x = (b, t + 1) →
      V'.EdgeInside x U := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact (hside a b k₁ hfa hfb false).2
    · rw [hover]
      exact (hside a b k₁ hfa hfb true).2
    · have := (hside b a (!k₁) hfb hback false).2
      rwa [ho] at this
    · rw [hover']
      have := (hside b a (!k₁) hfb hback true).2
      rwa [ho] at this
  -- erasing the bigon
  obtain ⟨k, hk⟩ : ∃ k : Bool, (Q (.inr k, !β)).2 < (Q (.inr (!k), !β)).2 :=
    (lt_or_gt_of_ne (hne false (!β))).elim (⟨false, ·⟩) (⟨true, ·⟩)
  have hposP : ∀ c, D.isPositive c = D'.isPositive (f.symm (.inl (e c))) := fun c => by
    rw [hpos, hpos', f.apply_symm_apply]
    exact decide_eq_decide.2 (hsign (e c))
  obtain ⟨-, -, -, herase⟩ := LinkDiagram.exists_isBigon_of_adjacent (Q := Q) (P := P) (e := f)
    (e' := e) hv' hv (fun y z => by rw [hcomp, hcomp]) hfloor hposP
    (by rw [V'.isProjectionOf.numComponents_eq, V.isProjectionOf.numComponents_eq]; rfl)
    (by
      rw [hpos', hpos', f.apply_symm_apply, f.apply_symm_apply]
      show p false ≠ p true
      simp [hp])
    (hsame β) (hnext false β hlt) (hsameK k (!β)) (hnext k (!β) hk)
  have hsymm : ∀ c, f.symm (.inl (e c)) = oldCrossing hn'.symm c := fun c =>
    f.symm_apply_eq.2 (hold c).symm
  have hpair : ({f.symm (.inr false), f.symm (.inr true)} : Finset _) = {a, b} := by
    rw [f.symm_apply_eq.2 hfa.symm |>.symm, f.symm_apply_eq.2 hfb.symm |>.symm]
    cases k₁
    · rfl
    · exact Finset.pair_comm _ _
  rw [hpair, funext hsymm] at herase
  -- where the crossings are drawn
  have hcQ : ∀ c, V'.crossingPoint c = F.plane (Q (f c, true)).1 (τ, (Q (f c, true)).2) :=
    fun c => ((F.link hτ).shadow_eq_of_sameParam (hV' (c, true)).symm).trans
      (congrFun (link_shadow hτ _) _)
  have hcP : ∀ c, V.crossingPoint c = F.plane (P (e c, true)).1 (σ, (P (e c, true)).2) :=
    fun c => ((F.link hσ).shadow_eq_of_sameParam (hV (c, true)).symm).trans
      (congrFun (link_shadow hσ _) _)
  have hnew : ∀ k β', F.plane (Q (.inr k, β')).1 (τ, (Q (.inr k, β')).2) ∈ U := fun k β' => by
    cases k
    · exact hseg β' _ left_mem_uIcc
    · rw [hsame β']
      exact hseg β' _ right_mem_uIcc
  -- a point on what each free circle becomes
  have hpoint : ∀ k : Fin D.numFreeCircles, ∃ q, ∃ t t', V'.LiesOn q ((g k).1, t') ∧
      (F.link hσ).shadow (g k).1 t ∉ U ∧ (F.link hτ).shadow (g k).1 t' ∉ U ∧
      (F.link hσ).curve (g k).1 t = (F.link hτ).curve (g k).1 t' ∧
      ∀ x, q = .inl x → V'.componentEquiv (D'.componentOf x) = (g k).1 := fun k => by
    obtain ⟨t, t', ht, ht', htt⟩ := hout (g k).1
    obtain ⟨q, hq, hqx⟩ := V'.exists_liesOn_of_not_isDoublePoint (i := (g k).1) (u := t')
      fun hd => by
        obtain ⟨⟨c, β'⟩, hy⟩ := V'.exists_sameParam_strand hd
        have hy' := (hV' (c, β')).symm.trans hy
        rcases hc : f c with d | j
        · exact (g k).2 (d, β') ((hcomp (d, β')).symm.trans
            ((congrArg (fun z => (Q (z, β')).1) hc).symm.trans hy'.1))
        · refine ht' ?_
          have hpl := plane_eq_of_sameParam hy'.symm τ
          change F.plane (Q (f c, β')).1 (τ, (Q (f c, β')).2) = _ at hpl
          rw [hc] at hpl
          exact (congrFun (link_shadow hτ _) t').symm ▸ hpl ▸ hnew j β'
    exact ⟨q, t, t', hq, ht, ht', htt, hqx⟩
  choose q u u' hq hu hu' huu hqx using hpoint
  obtain ⟨hqinj, hqrange⟩ := hbigon.markedCircle_of_components heven herase (f := q)
    (fun k x hk => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hx <;> refine hu' k (hin x ?_ _ (hk ▸ hq k)) <;>
        simp [hx])
    (fun k x hk c w h => by
      have := congrArg V'.componentEquiv h
      rw [hqx k x hk, V'.componentEquiv_componentOf] at this
      refine (g k).2 (e c, (D'.visitOfSlot (oldCrossing hn'.symm c, w)).2) ?_
      rw [this, ← hcomp]
      exact (hold c ▸ hV' (oldCrossing hn'.symm c, _)).1.symm)
    (fun k k' hkk => by
      refine g.injective (Subtype.ext ?_)
      simp only at hkk
      rcases hk : q k with x | i <;> rcases hk' : q k' with x' | i' <;>
        simp only [hk, hk', Sum.elim_inl, Sum.elim_inr] at hkk
      · rw [← hqx k x hk, ← hqx k' x' hk', hkk]
      · exact absurd hkk Sum.inl_ne_inr
      · exact absurd hkk Sum.inr_ne_inl
      · obtain rfl := Sum.inr.inj hkk
        have h₁ : (g k).1 = (V'.freeCircle i).1 := by
          have := hq k
          rwa [hk] at this
        have h₂ : (g k').1 = (V'.freeCircle i).1 := by
          have := hq k'
          rwa [hk'] at this
        exact h₁.trans h₂.symm)
  let M : ReidemeisterTwoData D D' :=
    { numCrossings_eq := hn'.symm, s := s, t := t, s_even := heven, isBigon := hbigon,
      isErasure := herase, isPositive_eq := fun c => (hposP c).trans (by rw [hsymm c]),
      freeCircle := q, freeCircle_injective := hqinj, freeCircle_range := hqrange }
  refine ⟨D, D', V, V', M, ⟨fun c _ => ⟨?_, hcP c ▸ (hplace (e c)).2, ?_⟩,
    fun c hc => absurd hc (Finset.notMem_empty c), fun c hc => ?_, fun k => ?_, himg⟩,
    fun x hx => absurd hx List.not_mem_nil, fun x hx => ?_,
    fun x hx _ => absurd (subset_closure hx) (hcP x.1 ▸ (hplace (e x.1)).2),
    fun x hxU hxin => ?_⟩
  · exact fun h => herase.apply_not_mem c h
  · rw [hcP, hcQ, show M.old c = oldCrossing hn'.symm c from rfl, hold]
    exact (hplace (e c)).1
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · rw [hcQ, show f M.crossingA = .inr k₁ from hfa]
      exact hnew _ _
    · rw [Finset.mem_singleton.1 hc, hcQ, show f M.crossingB = .inr (!k₁) from hfb]
      exact hnew _ _
  · exact ⟨((g k).1, u k), ((g k).1, u' k), (hVg k).symm, hq k, hu k, huu k⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hin _ (.inl rfl)
    · rw [List.mem_singleton.1 hx]
      exact hin _ (.inr (.inl rfl))
  · -- a slot at a new crossing is a side of the bigon or runs out of the closure
    obtain ⟨k, hc⟩ : ∃ k, f x.1 = .inr k := by
      rcases h : f x.1 with d | k
      · rw [hcQ, h] at hxU
        exact absurd (subset_closure hxU) (by rw [(hplace d).1]; exact (hplace d).2)
      · exact ⟨k, rfl⟩
    obtain ⟨β', o', hxs⟩ : ∃ β' o', x.2 = D'.sideSlot (x.1, β') o' := by
      obtain ⟨c, i⟩ := x
      cases hd : D'.isOutgoing (c, i)
      exacts [⟨_, false, (congrArg Prod.snd (D'.inSlot_visitOfSlot hd)).symm⟩,
        ⟨_, true, (congrArg Prod.snd (D'.outSlot_visitOfSlot hd)).symm⟩]
    by_cases hsame' : o' = o k β'
    · subst hsame'
      simp only [ReidemeisterMove.newSides, List.mem_cons, List.not_mem_nil, or_false]
      rcases Bool.eq_or_eq_not k k₁ with rfl | rfl
      · obtain rfl : x = (a, D'.sideSlot (a, β') (o k β')) := by
          obtain ⟨c, i⟩ := x
          obtain rfl : c = a := f.injective (hc.trans hfa.symm)
          exact congrArg _ hxs
        cases β'
        exacts [.inl (.inl rfl), .inl (.inr (congrArg _ hover.symm))]
      · obtain rfl : x = (b, D'.sideSlot (b, β') (o (!k₁) β')) := by
          obtain ⟨c, i⟩ := x
          obtain rfl : c = b := f.injective (hc.trans hfb.symm)
          exact congrArg _ hxs
        rw [ho k₁ β']
        cases β'
        exacts [.inr (.inl ((congrArg D'.edge hbigon.2.1).symm.trans (D'.edge_edge _))),
          .inr (.inr ((congrArg D'.edge (congrArg _ hover'.symm |>.trans hbigon.2.2.1.symm)).trans
            (D'.edge_edge _)))]
    · obtain ⟨w, hw, hdir, hwU, hfree⟩ := hleave k β'
      have ho' : o' = decide ((Q (.inr k, β')).2 < w) := by
        rw [decide_eq_decide.2 hdir, show decide ((Q (.inr (!k), β')).2 < (Q (.inr k, β')).2) =
          !o k β' by rcases lt_or_gt_of_ne (hne k β') with h | h <;> simp [o, h, h.not_gt]]
        exact Bool.eq_not.2 hsame'
      refine absurd hxin ?_
      rw [show x = (x.1, D'.sideSlot (x.1, β') o') from Prod.ext rfl hxs, ho']
      refine V'.not_edgeInside_sideSlot (x.1, β') (hc ▸ hV' (x.1, β')) hw isClosed_closure
        ((congrFun (link_shadow hτ _) w).symm ▸ hwU) fun u hu hd => ?_
      obtain ⟨y, hy⟩ := V'.exists_sameParam_strand hd
      exact (congrFun (link_shadow hτ _) u).symm ▸
        hfree u hu (f y.1, y.2) ((hV' y).symm.trans hy)

end CurveFamily

end Canon
