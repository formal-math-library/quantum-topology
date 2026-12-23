import Canon.Lemmas.Jacobi.Wheeling.DoublingDiffOp
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Kernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Lift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse

/-!
# Gluing at a colour and lifting or reversing the strands

Lifting along a map of sites commutes with the gluing of open diagrams at a colour with a single
copy, and so does the reversal of strands.

## Main statements

* `SkeinStructure.LoopExpansion.liftSites_diffOp`, `liftSites_strutPairing`: lifting.
* `SkeinStructure.LoopExpansion.reverseSites_diffOp`, `reverseSites_strutPairing`: reversing.
* `SkeinStructure.LoopExpansion.strutPairing_liftSites_component_kernel`: the pairing of struts
  with a lifted kernel.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion

/-- A sum of terms that exist under a condition, over the indices that satisfy it. -/
theorem sum_dite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (F : ∀ a, p a → M) :
    (∑ a, if h : p a then F a h else 0) = ∑ a : {a // p a}, F a.1 a.2 := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => dif_pos a.2)
    (Finset.sum_eq_zero fun a _ => dif_neg a.2)) (add_zero _)

section lift

variable {S T : Type} [DecidableEq S] [Fintype T] [DecidableEq T] {f : T → Option S} {x : S}
  {x' : T}

omit [DecidableEq S] [Fintype T] in
/-- At a colour with a single copy every lift keeps the legs. -/
theorem liftedLegs_eq_of_unique (hfx : f x' = some x) (hux : ∀ t, f t = some x → t = x')
    {D : TangleDiagram S} {g : D.L → T} (hg : IsSiteLift f D g) :
    liftedLegs f D g x' = D.legs x := by
  rw [liftedLegs, hfx]
  exact List.filter_eq_self.mpr fun l hl => by simpa using hux (g l) (hg x l hl)

omit [Fintype T] [DecidableEq T] in
/-- The lifts of a glued diagram are the lifts of the diagram. -/
theorem exists_siteLiftEquiv (hfx : f x' = some x) (hux : ∀ t, f t = some x → t = x')
    (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L) (hφ : ∀ l, φ l ∈ D.legs x)
    (h : C.GlueAdmissible D φ) :
    ∃ e : {g : D.L → T // IsSiteLift f D g} ≃
        {g : (C.glueInto D φ h).L → T // IsSiteLift f (C.glueInto D φ h) g},
      ∀ g z, (e g).1 z = g.1 (Sum.elim φ id z.1) := by
  have hfix : ∀ y : D.L, Diagram.matching φ (Sum.inr y) ≠ Sum.inr y → ∃ c, φ c = y := by
    intro y hy
    by_contra hne
    exact hy (Diagram.matching_inr_of_not_exists φ hne)
  refine ⟨{ toFun := fun g => ⟨fun z => g.1 (Sum.elim φ id z.1), ?_⟩
            invFun := fun g => ⟨fun y => if hy : Diagram.matching φ (Sum.inr y) = Sum.inr y then
              g.1 ⟨Sum.inr y, hy⟩ else x', ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun _ _ => rfl⟩
  · intro s l hl
    obtain ⟨y, hy, hyl⟩ := List.mem_filterMap.mp hl
    split_ifs at hyl
    obtain rfl := Option.some.inj hyl
    exact g.2 s y hy
  · intro s y hy
    dsimp only
    split_ifs with hm
    · exact g.2 s ⟨Sum.inr y, hm⟩ (List.mem_filterMap.mpr ⟨y, hy, dif_pos hm⟩)
    · obtain ⟨c, rfl⟩ := hfix y hm
      by_cases hs : s = x
      · rw [hs, hfx]
      · exact absurd hy fun hy => D.legs_disjoint s x hs hy (hφ c)
  · intro g
    refine Subtype.ext (funext fun y => ?_)
    by_cases hm : Diagram.matching φ (Sum.inr y) = Sum.inr y
    · exact dif_pos hm
    · obtain ⟨c, rfl⟩ := hfix y hm
      exact (dif_neg hm).trans (hux _ (g.2 x _ (hφ c))).symm
  · intro g
    refine Subtype.ext (funext fun z => ?_)
    obtain ⟨c | y, hz⟩ := z
    · exact absurd hz (by rw [Diagram.matching_inl]; exact Sum.inr_ne_inl)
    · exact dif_pos hz

omit [DecidableEq S] [Fintype T] in
/-- Gluing into a lift is the lift of the glued diagram. -/
theorem glueInto_liftDiagram (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L)
    (h : C.GlueAdmissible D φ) (g : D.L → T) (hg : IsSiteLift f D g)
    (g' : (C.glueInto D φ h).L → T) (hg' : IsSiteLift f (C.glueInto D φ h) g')
    (e : ∀ z, g' z = g (Sum.elim φ id z.1)) :
    C.glueInto (liftDiagram f D g hg) φ h = liftDiagram f (C.glueInto D φ h) g' hg' := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  change (liftedLegs f D g t).filterMap (fun l =>
      if hl : Diagram.matching φ (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : (C.glueInto D φ h).L) else none) =
    liftedLegs f (C.glueInto D φ h) g' t
  unfold liftedLegs
  cases f t with
  | none => rfl
  | some s =>
    change ((D.legs s).filter fun l => decide (g l = t)).filterMap _ =
      ((D.legs s).filterMap fun l => if hl : Diagram.matching φ (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : (C.glueInto D φ h).L) else none).filter
          fun z => decide (g' z = t)
    refine (List.filterMap_filter ..).trans (Eq.trans ?_ (List.filter_filterMap ..).symm)
    refine List.filterMap_congr fun a _ => ?_
    by_cases ha : Diagram.matching φ (Sum.inr a) = Sum.inr a
    · have ea : g' ⟨Sum.inr a, ha⟩ = g a := e _
      by_cases hj : g a = t <;> simp [ha, hj, ea, Option.filter]
      rfl
    · rw [dif_neg ha]
      exact ite_self none

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {κ' : T → SiteKind}
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
  (hf : ∀ t s, f t = some s → κ' t = κ s)
  (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
  (hx' : κ' x' = SiteKind.asterisk ∨ κ' x' = SiteKind.circledAsterisk)

/-- Lifting commutes with keeping the diagrams without legs at a colour with a single copy. -/
theorem liftSites_legFree (hfx : f x' = some x) (hux : ∀ t, f t = some x → t = x')
    (y : TangleSpace k κ) :
    liftSites k κ κ' f hκ hf (legFree κ x hx y) =
      legFree κ' x' hx' (liftSites k κ κ' f hκ hf y) := by
  classical
  induction y using induction_on with
  | h0 => simp
  | hof D =>
    rw [legFree_of, liftSites_of, liftSum, sum_dite_eq_sum_subtype, map_sum]
    have hn : ∀ g : {g : D.L → T // IsSiteLift f D g},
        legFree κ' x' hx' (of k κ' (liftDiagram f D g.1 g.2)) =
          if D.numLegs x = 0 then of k κ' (liftDiagram f D g.1 g.2) else 0 := fun g => by
      rw [legFree_of]
      exact if_congr (by
        rw [show (liftDiagram f D g.1 g.2).numLegs x' = D.numLegs x from
          congrArg List.length (liftedLegs_eq_of_unique hfx hux g.2)]) rfl rfl
    rw [Finset.sum_congr rfl fun g _ => hn g]
    split_ifs
    · rw [liftSites_of, liftSum, sum_dite_eq_sum_subtype]
    · simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- **Lifting commutes with gluing at a colour with a single copy.** -/
theorem liftSites_diffOp [Invertible (2 : k)] (hfx : f x' = some x)
    (hux : ∀ t, f t = some x → t = x') (c : OpenSpace k) (y : TangleSpace k κ) :
    liftSites k κ κ' f hκ hf (Jacobi.diffOp k x hx c y) =
      Jacobi.diffOp k x' hx' c (liftSites k κ κ' f hκ hf y) := by
  classical
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction y using induction_on with
    | h0 => simp
    | hof D =>
      rw [liftSites_of, liftSum, sum_dite_eq_sum_subtype, map_sum, diffOp_of_of,
        TangleDiagram.map_diffOp]
      have hR : ∀ g : {g : D.L → T // IsSiteLift f D g},
          Jacobi.diffOp k x' hx' (of k _ C) (of k κ' (liftDiagram f D g.1 g.2)) =
            ∑ φ : C.L ↪ D.L,
              if h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ then
                of k κ' (C.glueInto (liftDiagram f D g.1 g.2) φ h.2)
              else 0 := fun g => by
        rw [diffOp_of_of]
        refine Finset.sum_congr rfl fun (φ : C.L ↪ D.L) _ => ?_
        have hl : ∀ l, l ∈ (liftDiagram f D g.1 g.2).legs x' ↔ l ∈ D.legs x := fun l => by
          change l ∈ liftedLegs f D g.1 x' ↔ _
          rw [liftedLegs_eq_of_unique hfx hux g.2]
        by_cases h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ
        · rw [dif_pos h]
          exact dif_pos ⟨fun l => (hl (φ l)).mpr (h.1 l), h.2⟩
        · rw [dif_neg h]
          exact dif_neg fun h' => h ⟨fun l => (hl (φ l)).mp (h'.1 l), h'.2⟩
      rw [Finset.sum_congr rfl fun g _ => hR g, Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ
      · rw [dif_pos h, liftSites_of, liftSum, sum_dite_eq_sum_subtype,
          Finset.sum_congr rfl fun g _ => dif_pos h]
        obtain ⟨e, he⟩ := exists_siteLiftEquiv hfx hux C D φ h.1 h.2
        refine ((Fintype.sum_equiv e _ _ fun g => ?_)).symm
        exact congrArg (of k κ')
          (glueInto_liftDiagram C D φ h.2 g.1 g.2 (e g).1 (e g).2 (he g))
      · rw [dif_neg h]
        exact (Finset.sum_eq_zero fun g _ => dif_neg h).symm
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end lift

section pairing

variable {k : Type*} [Field k] [CharZero k] {S T : Type} [DecidableEq S] [Fintype T]
  [DecidableEq T] {f : T → Option S} {κ : S → SiteKind} {κ' : T → SiteKind}
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
  (hf : ∀ t s, f t = some s → κ' t = κ s) {x : S} {x' : T}

/-- **Lifting commutes with the pairing with struts.** -/
theorem liftSites_strutPairing (hfx : f x' = some x) (hux : ∀ t, f t = some x → t = x')
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (hx' : κ' x' = SiteKind.asterisk ∨ κ' x' = SiteKind.circledAsterisk) (n : ℕ)
    (y : TangleSpace k κ) :
    liftSites k κ κ' f hκ hf (strutPairing κ x hx n y) =
      strutPairing κ' x' hx' n (liftSites k κ κ' f hκ hf y) := by
  rw [strutPairing_apply, strutPairing_apply, liftSites_legFree hκ hf hx hx' hfx hux,
    liftSites_diffOp hκ hf hx hx' hfx hux]

/-- **The pairing of struts with a lifted kernel.** -/
theorem strutPairing_liftSites_component_kernel
    [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (hfx : f x' = some x)
    (hux : ∀ t, f t = some x → t = x') {z : S} (hzx : z ≠ x) (hz : κ z = SiteKind.interval)
    (hx : κ x = SiteKind.asterisk)
    (hx' : κ' x' = SiteKind.asterisk ∨ κ' x' = SiteKind.circledAsterisk) (n d : ℕ) :
    strutPairing κ' x' hx' n
        (liftSites k κ κ' f hκ hf (component (degreePart k κ) d (kernel k κ z x hzx hx))) =
      if d = 2 * n then
        liftSites k κ κ' f hκ hf
          (TangleSpace.placeAt k κ z hz (lineSymmetrization k (of k _ SmallDiagram.strut) ^ n))
      else 0 := by
  rw [← liftSites_strutPairing hκ hf hfx hux (Or.inl hx) hx',
    strutPairing_component_kernel hzx hz hx]
  split_ifs
  · rfl
  · exact map_zero _

end pairing

section reverse

variable {k : Type*} [CommRing k] {S : Type} [Fintype S] {κ : S → SiteKind} {r : S → Bool}
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) {x : S} (hrx : r x = false)
  (hx : κ x = SiteKind.asterisk)

omit [Fintype S] in
/-- The legs at a colour are kept by the reversal. -/
theorem reverseDiagram_legs_colour (D : TangleDiagram S) :
    (reverseDiagram r D).legs x = if r x then (D.legs x).reverse else D.legs x :=
  rfl

/-- Reversing commutes with keeping the diagrams without legs at a colour. -/
theorem reverseSites_legFree (y : TangleSpace k κ) :
    reverseSites k κ r hκ (legFree κ x (Or.inl hx) y) =
      legFree κ x (Or.inl hx) (reverseSites k κ r hκ y) := by
  induction y using induction_on with
  | h0 => simp
  | hof D =>
    have hn : (reverseDiagram r D).numLegs x = D.numLegs x := by
      change (if r x then (D.legs x).reverse else D.legs x).length = _
      split_ifs
      · exact List.length_reverse
      · rfl
    rw [legFree_of, reverseSites_of, map_smul, legFree_of, hn]
    split_ifs
    · exact reverseSites_of k hκ D
    · rw [map_zero, smul_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

include hrx in
/-- **Reversing commutes with gluing at a colour.** -/
theorem reverseSites_diffOp [Invertible (2 : k)] (c : OpenSpace k) (y : TangleSpace k κ) :
    reverseSites k κ r hκ (Jacobi.diffOp k x (Or.inl hx) c y) =
      Jacobi.diffOp k x (Or.inl hx) c (reverseSites k κ r hκ y) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction y using induction_on with
    | h0 => simp
    | hof D =>
      rw [diffOp_of_of, TangleDiagram.map_diffOp, reverseSites_of, map_smul, diffOp_of_of]
      unfold TangleDiagram.diffOp
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun (φ : C.L ↪ D.L) _ => ?_
      have hleg : ∀ l, l ∈ (reverseDiagram r D).legs x ↔ l ∈ D.legs x := fun l => by
        rw [reverseDiagram_legs_colour]
        split_ifs
        · exact List.mem_reverse
        · rfl
      by_cases h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ
      · have hn : reversedLegs r (C.glueInto D φ h.2) = reversedLegs r D := by
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs : r s = true
          · exact congrArg (fun n => if r s then n else 0)
              (numLegs_glueInto_of_ne C D φ (fun e => by simp [← e, hrx] at hs) h.1 h.2)
          · exact (if_neg hs).trans (if_neg hs).symm
        rw [dif_pos h, reverseSites_of, hn]
        have h' : (∀ l, φ l ∈ (reverseDiagram r D).legs x) ∧
            C.GlueAdmissible (reverseDiagram r D) φ :=
          ⟨fun l => (hleg (φ l)).mpr (h.1 l), h.2⟩
        refine congrArg _ (Eq.symm ?_)
        refine (dif_pos h').trans (congrArg (of k κ) (Eq.symm ?_))
        refine mk_legs_congr _ (funext fun s => ?_) ..
        change (if r s then ((D.legs s).filterMap _).reverse else (D.legs s).filterMap _) =
          (if r s then (D.legs s).reverse else D.legs s).filterMap _
        split_ifs
        · exact List.filterMap_reverse.symm
        · rfl
      · rw [dif_neg h]
        refine (smul_eq_zero_of_right _ (dif_neg fun h' => h ⟨?_, h'.2⟩)).symm
        exact fun l => (hleg (φ l)).mp (h'.1 l)
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end reverse

/-- **Reversing commutes with the pairing with struts.** -/
theorem reverseSites_strutPairing {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S]
    {κ : S → SiteKind} {r : S → Bool}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    {x : S} (hrx : r x = false) (hx : κ x = SiteKind.asterisk) (n : ℕ) (y : TangleSpace k κ) :
    reverseSites k κ r hκ (strutPairing κ x (Or.inl hx) n y) =
      strutPairing κ x (Or.inl hx) n (reverseSites k κ r hκ y) := by
  rw [strutPairing_apply, strutPairing_apply, reverseSites_legFree hκ hx,
    reverseSites_diffOp hκ hrx hx]

end SkeinStructure.LoopExpansion

end
