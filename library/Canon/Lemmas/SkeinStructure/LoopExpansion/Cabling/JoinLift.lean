import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Lift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse

/-!
# Joining and reversing lifted diagrams

When every piece over a joined site is joined in the same order, lifting passes the joining.
Lifting passes reversal when a site is reversed exactly if the site below it is.

## Main results

* `SkeinStructure.LoopExpansion.join_liftSites`: joining a lift.
* `SkeinStructure.LoopExpansion.reverseSites_liftSites`: reversing a lift.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

/-- Two members with the same value, when no value is listed twice, are equal. -/
theorem eq_of_nodup_filterMap {α β : Type*} {f : α → Option β} :
    ∀ {l : List α}, (l.filterMap f).Nodup → ∀ {a b : α} {c : β}, a ∈ l → b ∈ l →
      f a = some c → f b = some c → a = b
  | [], _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, hl, a, b, c, ha, hb, hfa, hfb => by
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'
      rw [List.filterMap_cons_some hfa, List.nodup_cons] at hl
      exact absurd (List.mem_filterMap.2 ⟨b, hb', hfb⟩) hl.1
    · subst hb'
      rw [List.filterMap_cons_some hfb, List.nodup_cons] at hl
      exact absurd (List.mem_filterMap.2 ⟨a, ha', hfa⟩) hl.1
    · refine eq_of_nodup_filterMap ?_ ha' hb' hfa hfb
      cases h : f x
      · rwa [List.filterMap_cons_none h] at hl
      · rw [List.filterMap_cons_some h, List.nodup_cons] at hl
        exact hl.2

/-- The lists of the values, one after another. -/
theorem flatMap_filterMap_eq {α β γ : Type*} (f : α → Option β) (g : β → List γ) :
    ∀ l : List α, (l.filterMap f).flatMap g = l.flatMap fun a => (f a).elim [] g
  | [] => rfl
  | x :: l => by
    cases h : f x with
    | none => simp [h, flatMap_filterMap_eq f g l]
    | some c => simp [h, flatMap_filterMap_eq f g l]

variable (k : Type*) [CommRing k] {S T U V : Type}

section join

variable [DecidableEq S] [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
  {f : T → Option S} {g : V → Option U} {cT : V → List T} {cS : U → List S}

omit [Fintype T] [Fintype V] [DecidableEq S] [DecidableEq U] in
/-- One lift: joining it gives the lift of the joined diagram. -/
theorem of_liftDiagram_join
    (hT : IsJoining (fun _ : T => SiteKind.interval) (fun _ : V => SiteKind.interval) cT)
    (hS : IsJoining (fun _ : S => SiteKind.interval) (fun _ : U => SiteKind.interval) cS)
    (hc : ∀ v, (cT v).filterMap f = (g v).elim [] cS) {D : TangleDiagram S} {G : D.L → T}
    (hG : IsSiteLift f D G) {H : D.L → V} (hH : IsSiteLift g (D.join cS hS.toIsCutting) H)
    (hGH : ∀ a, G a ∈ cT (H a)) :
    of k (fun _ : V => SiteKind.interval) (liftDiagram g (D.join cS hS.toIsCutting) H hH) =
      of k (fun _ : V => SiteKind.interval) ((liftDiagram f D G hG).join cT hT.toIsCutting) := by
  refine congrArg (of k _) (mk_legs_congr _ (funext fun v => ?_) ..)
  show ((g v).elim [] fun u => (cS u).flatMap D.legs).filter (fun a => decide (H a = v)) =
    (cT v).flatMap (liftedLegs f D G)
  have e : ((g v).elim [] fun u => (cS u).flatMap D.legs) =
      ((g v).elim [] cS).flatMap D.legs := by
    cases g v <;> rfl
  rw [e, ← hc, flatMap_filterMap_eq, List.filter_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  refine List.filter_congr fun a ha => decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
  · rcases hft : f t with _ | s
    · rw [hft] at ha
      exact absurd ha List.not_mem_nil
    · rw [hft] at ha
      have hnd : ((cT v).filterMap f).Nodup := by
        rw [hc]
        cases g v with
        | none => exact List.nodup_nil
        | some u => exact hS.toIsCutting.nodup u
      exact eq_of_nodup_filterMap hnd (h ▸ hGH a) ht (hG s a ha) hft
  · by_contra hne
    exact hT.toIsCutting.disjoint _ _ hne (h ▸ hGH a) ht

/-- **Joining a lift**: if over each new site the pieces are those of the site below, in their
order, joining the lift is lifting the joined diagram. -/
theorem join_liftSites
    (hT : IsJoining (fun _ : T => SiteKind.interval) (fun _ : V => SiteKind.interval) cT)
    (hS : IsJoining (fun _ : S => SiteKind.interval) (fun _ : U => SiteKind.interval) cS)
    (hc : ∀ v, (cT v).filterMap f = (g v).elim [] cS)
    (x : TangleSpace k fun _ : S => SiteKind.interval) :
    TangleSpace.join k _ _ cT hT (liftSites k _ (fun _ : T => SiteKind.interval) f
        (fun _ => Or.inl rfl) (fun _ _ _ => rfl) x) =
      liftSites k (fun _ : U => SiteKind.interval) (fun _ : V => SiteKind.interval) g
        (fun _ => Or.inl rfl) (fun _ _ _ => rfl) (TangleSpace.join k _ _ cS hS x) := by
  classical
  choose q hq using hT.toIsCutting.cover
  have hqu : ∀ {t v}, t ∈ cT v → q t = v := fun {t v} h => by
    by_contra hne
    exact hT.toIsCutting.disjoint _ _ hne (hq t) h
  have hnd : ∀ v, ((cT v).filterMap f).Nodup := fun v => by
    rw [hc]
    cases g v with
    | none => exact List.nodup_nil
    | some u => exact hS.toIsCutting.nodup u
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    set J := D.join cS hS.toIsCutting with hJ
    have hmemJ : ∀ u a, a ∈ J.legs u ↔ ∃ s ∈ cS u, a ∈ D.legs s := fun u a => List.mem_flatMap
    have hfwd : ∀ G : D.L → T, IsSiteLift f D G → IsSiteLift g J fun a => q (G a) := by
      intro G hG u a ha
      obtain ⟨s, hs, has⟩ := (hmemJ u a).1 ha
      have hm : s ∈ (cT (q (G a))).filterMap f :=
        List.mem_filterMap.2 ⟨_, hq _, hG s a has⟩
      rw [hc] at hm
      rcases hg : g (q (G a)) with _ | u'
      · rw [hg] at hm
        exact absurd hm List.not_mem_nil
      · rw [hg] at hm
        exact congrArg some (by_contra fun hne => hS.toIsCutting.disjoint u' u hne hm hs)
    have hback : ∀ H : D.L → V, IsSiteLift g J H → ∀ a, ∃ t ∈ cT (H a),
        ∀ s, a ∈ D.legs s → f t = some s := by
      intro H hH a
      obtain ⟨s, hs⟩ := D.legs_cover a
      obtain ⟨u, hu⟩ := hS.toIsCutting.cover s
      have hm : s ∈ (cT (H a)).filterMap f := by
        rw [hc, hH u a ((hmemJ u a).2 ⟨s, hu, hs⟩)]
        exact hu
      obtain ⟨t, ht, hft⟩ := List.mem_filterMap.1 hm
      refine ⟨t, ht, fun s' hs' => hft.trans (congrArg some ?_)⟩
      exact by_contra fun hne => D.legs_disjoint s s' hne hs hs'
    rw [liftSites_of, TangleSpace.join_of, liftSites_of, liftSum, liftSum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun G _ => apply_dite _ _ _ _) ?_
    refine Finset.sum_bij_ne_zero (fun G _ _ => fun a => q (G a)) (fun _ _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro G _ hG G' _ hG' h
      have hl : IsSiteLift f D G := by_contra fun h' => hG (by rw [dif_neg h', map_zero])
      have hl' : IsSiteLift f D G' := by_contra fun h' => hG' (by rw [dif_neg h', map_zero])
      funext a
      obtain ⟨s, hs⟩ := D.legs_cover a
      exact eq_of_nodup_filterMap (hnd _) (hq _) (congrFun h a ▸ hq (G' a)) (hl s a hs)
        (hl' s a hs)
    · intro H _ hH
      have hl : IsSiteLift g J H := by_contra fun h' => hH (dif_neg h')
      choose G hGm hGf using hback H hl
      have hG : IsSiteLift f D G := fun s a ha => hGf a s ha
      refine ⟨G, Finset.mem_univ _, ?_, funext fun a => hqu (hGm a)⟩
      rw [dif_pos hG, TangleSpace.join_of]
      rw [dif_pos hl] at hH
      exact fun h0 => hH ((of_liftDiagram_join k hT hS hc hG hl hGm).trans h0)
    · intro G _ hG
      have hl : IsSiteLift f D G := by_contra fun h' => hG (by rw [dif_neg h', map_zero])
      rw [dif_pos hl, dif_pos (hfwd G hl), TangleSpace.join_of]
      exact (of_liftDiagram_join k hT hS hc hl (hfwd G hl) fun a => hq _).symm

end join

omit [CommRing k] in
/-- The legs at the reversed sites, counted. -/
theorem reversedLegs_eq_card [Fintype S] (r : S → Bool) (D : TangleDiagram S) (σ : D.L → S)
    (hσ : ∀ a, a ∈ D.legs (σ a)) :
    reversedLegs r D = (Finset.univ.filter fun a => r (σ a) = true).card := by
  classical
  have hmem : ∀ s a, a ∈ D.legs s ↔ σ a = s := fun s a =>
    ⟨fun h => by_contra fun hne => D.legs_disjoint _ _ hne (hσ a) h, fun h => h ▸ hσ a⟩
  rw [reversedLegs, Finset.card_eq_sum_card_fiberwise (f := σ) (t := Finset.univ)
    (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : r s = true
  · rw [if_pos hs, ← List.toFinset_card_of_nodup (D.legs_nodup s)]
    refine congrArg Finset.card (Finset.ext fun a => ?_)
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
    exact ⟨fun h => ⟨h ▸ hs, h⟩, fun h => h.2⟩
  · rw [if_neg hs, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha h
    rw [Finset.mem_filter] at ha
    exact hs (h ▸ ha.2)

section reverse

variable [DecidableEq S] [Fintype S] [Fintype T] [DecidableEq T] {κ : S → SiteKind}
  {κ' : T → SiteKind} {f : T → Option S} {r : T → Bool} {r₀ : S → Bool}

/-- **Reversing a lift**, when a site is reversed exactly if the site below it is. -/
theorem reverseSites_liftSites (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, f t = some s → κ' t = κ s)
    (hκ' : ∀ t, κ' t ≠ SiteKind.circledAsterisk)
    (hκ₀ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (hc : ∀ t s, f t = some s → r t = r₀ s)
    (x : TangleSpace k κ) :
    reverseSites k κ' r hκ' (liftSites k κ κ' f hκ hf x) =
      liftSites k κ κ' f hκ hf (reverseSites k κ r₀ hκ₀ x) := by
  classical
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [reverseSites_of, map_smul, liftSites_of, liftSites_of, liftSum, liftSum, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun (G : D.L → T) _ => ?_
    have hiff : IsSiteLift f (reverseDiagram r₀ D) G ↔ IsSiteLift f D G :=
      forall_congr' fun s => forall_congr' fun a => imp_congr_left (by
        show a ∈ (if r₀ s then (D.legs s).reverse else D.legs s) ↔ a ∈ D.legs s
        split
        exacts [List.mem_reverse, Iff.rfl])
    by_cases hG : IsSiteLift f D G
    · rw [dif_pos hG, dif_pos (hiff.2 hG), reverseSites_of]
      have hn : reversedLegs r (liftDiagram f D G hG) = reversedLegs r₀ D := by
        choose σ hσ using D.legs_cover
        rw [reversedLegs_eq_card r₀ D σ hσ, reversedLegs_eq_card r (liftDiagram f D G hG) G
          (fun a => (mem_liftedLegs hG).2 rfl)]
        exact congrArg Finset.card (Finset.filter_congr fun a _ => by
          rw [hc _ _ (hG _ a (hσ a))])
      rw [hn]
      refine congrArg (_ • ·) (congrArg (of k κ') (mk_legs_congr _ (funext fun t => ?_) ..))
      show (if r t then (liftedLegs f D G t).reverse else liftedLegs f D G t) =
        liftedLegs f (reverseDiagram r₀ D) G t
      unfold liftedLegs
      rcases hft : f t with _ | s
      · show (if r t then _ else _) = ([] : List D.L)
        split <;> rfl
      · show _ = (if r₀ s then (D.legs s).reverse else D.legs s).filter _
        rw [hc t s hft]
        split
        · exact (List.filter_reverse ..).symm
        · rfl
    · rw [dif_neg hG, dif_neg fun h => hG (hiff.1 h), map_zero, smul_zero]

end reverse

end SkeinStructure.LoopExpansion
