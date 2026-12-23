import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Kernel
import Canon.Lemmas.Jacobi.SymmetrizationAll

/-!
# Symmetrization at one colour and gluing at another

The symmetrization at a colour `s` commutes with the gluing of open diagrams at another colour
`x`, and with the symmetrization at another colour.

## Main statements

* `SkeinStructure.LoopExpansion.symmetrizationAt_strutPairing`: the pairing with struts at `x`
  commutes with the symmetrization at `s`.
* `SkeinStructure.LoopExpansion.symmetrizationAt_comm`: the symmetrizations at two colours
  commute.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]

/-- The kinds at the two ends of a symmetrization at `s`. -/
abbrev PlacesAt (s : S) (κ κ' : S → SiteKind) : Prop :=
  (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
    ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)

variable {s t x : S} {κ κ' : S → SiteKind}

/-- The value of the symmetrization on a diagram. -/
theorem symmetrizationAt_of_eq (hs : PlacesAt s κ κ') (hκ : ∀ u, u ≠ s → κ' u = κ u)
    (D : TangleDiagram S) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) = ((D.numLegs s).factorial : k)⁻¹ •
      ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
  lift_of _ _ _ _ _ _ D

/-- Symmetrization at another colour commutes with keeping the diagrams without legs at a
colour. -/
theorem symmetrizationAt_legFree (hs : PlacesAt s κ κ') (hκ : ∀ u, u ≠ s → κ' u = κ u)
    (hsx : x ≠ s) (hx : κ x = SiteKind.asterisk) (f : TangleSpace k κ) :
    symmetrizationAt k s κ κ' hs hκ (legFree κ x (Or.inl hx) f) =
      legFree κ' x (Or.inl ((hκ x hsx).trans hx)) (symmetrizationAt k s κ κ' hs hκ f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [legFree_of, symmetrizationAt_of_eq, map_smul, map_list_sum, List.map_map]
    have h : ∀ l ∈ (D.legs s).permutations,
        (⇑(legFree κ' x (Or.inl ((hκ x hsx).trans hx))) ∘
          fun l => of k κ' (D.setLegs s l)) l =
          if D.numLegs x = 0 then of k κ' (D.setLegs s l) else 0 := fun l _ => by
      rw [Function.comp_apply, legFree_of, numLegs_setLegs]
    rw [List.map_congr_left h]
    split_ifs
    · exact symmetrizationAt_of_eq hs hκ D
    · simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

omit [DecidableEq S] in
/-- A partial map that keeps all entries of a list commutes with its permutations. -/
theorem map_filterMap_permutations {α β : Type*} (u : α → Option β) (l : List α)
    (hu : ∀ a ∈ l, (u a).isSome) :
    l.permutations.map (List.filterMap u) = (l.filterMap u).permutations := by
  set g : {a // a ∈ l} → β := fun a => (u a.1).get (hu a.1 a.2) with hg
  have h : ∀ p : List {a // a ∈ l}, (p.map Subtype.val).filterMap u = p.map g := fun p => by
    rw [List.filterMap_map]
    refine Eq.trans (List.filterMap_congr fun a _ => ?_)
        (congrFun (List.filterMap_eq_map (f := g)) p)
    exact (Option.some_get (hu a.1 a.2)).symm
  conv_lhs => rw [← l.attach_map_subtype_val, ← List.map_permutations, List.map_map]
  conv_rhs => rw [← l.attach_map_subtype_val, h, ← List.map_permutations]
  exact List.map_congr_left fun p _ => h p

omit [DecidableEq S] in
/-- A sum over a list of sums over a finite set, summed the other way round. -/
theorem list_sum_map_finset_sum {α ι M : Type*} [AddCommMonoid M] [Fintype ι] (L : List α)
    (F : α → ι → M) :
    (L.map fun a => ∑ i, F a i).sum = ∑ i, (L.map fun a => F a i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sum_add_distrib]

omit [DecidableEq S] in
/-- A double sum over two lists, summed the other way round. -/
theorem list_sum_map_comm {α β M : Type*} [AddCommMonoid M] (L : List α) (L' : List β)
    (F : α → β → M) :
    (L.map fun a => (L'.map fun b => F a b).sum).sum =
      (L'.map fun b => (L.map fun a => F a b).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, ← List.sum_map_add]

/-- **Symmetrization commutes with gluing at another colour.** -/
theorem symmetrizationAt_diffOp (hs : PlacesAt s κ κ') (hκ : ∀ u, u ≠ s → κ' u = κ u)
    (hsx : x ≠ s) (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) (f : TangleSpace k κ) :
    symmetrizationAt k s κ κ' hs hκ (Jacobi.diffOp k x (Or.inl hx) c f) =
      Jacobi.diffOp k x (Or.inl ((hκ x hsx).trans hx)) c
        (symmetrizationAt k s κ κ' hs hκ f) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      have hR : ∀ l ∈ (D.legs s).permutations,
          (⇑(Jacobi.diffOp k x (Or.inl ((hκ x hsx).trans hx)) (of k _ C)) ∘
            fun l => of k κ' (D.setLegs s l)) l = ∑ φ : C.L ↪ D.L,
              if h : (∀ a, φ a ∈ D.legs x) ∧ C.GlueAdmissible D φ then
                of k κ' (C.glueInto (D.setLegs s l) φ h.2)
              else 0 := fun l _ => by
        rw [Function.comp_apply, diffOp_of_of]
        refine Finset.sum_congr rfl fun (φ : C.L ↪ D.L) _ => ?_
        by_cases h : (∀ a, φ a ∈ D.legs x) ∧ C.GlueAdmissible D φ
        · rw [dif_pos h]
          exact dif_pos ⟨fun a => (setLegs_legs_of_ne D l hsx).symm ▸ h.1 a, h.2⟩
        · rw [dif_neg h]
          exact dif_neg fun h' => h ⟨fun a => setLegs_legs_of_ne D l hsx ▸ h'.1 a, h'.2⟩
      rw [diffOp_of_of, TangleDiagram.map_diffOp, symmetrizationAt_of_eq, map_smul, map_list_sum,
        List.map_map, List.map_congr_left hR]
      rw [list_sum_map_finset_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun (φ : C.L ↪ D.L) _ => ?_
      by_cases h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ
      · rw [dif_pos h, symmetrizationAt_of_eq, numLegs_glueInto_of_ne C D φ hsx h.1 h.2]
        congr 1
        set u : D.L → Option (C.glueInto D φ h.2).L := fun l =>
          if hl : Diagram.matching φ (Sum.inr l) = Sum.inr l then some ⟨Sum.inr l, hl⟩ else none
          with hu
        have hkeep : ∀ a ∈ D.legs s, (u a).isSome := fun a ha => by
          rw [hu]
          simp only
          rw [dif_pos (Diagram.matching_inr_of_not_exists φ ?_)]
          · rfl
          · rintro ⟨c, rfl⟩
            exact D.legs_disjoint x s hsx (h.1 c) ha
        rw [show (C.glueInto D φ h.2).legs s = (D.legs s).filterMap u from rfl,
          ← map_filterMap_permutations u _ hkeep, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
        have hl' := List.mem_permutations.mp hl
        refine Eq.trans ?_ (dif_pos h).symm
        refine congrArg (of k κ') (mk_legs_congr _ (funext fun r => ?_) ..)
        change ((C.glueInto D φ h.2).setLegs s (l.filterMap u)).legs r =
          ((D.setLegs s l).legs r).filterMap u
        by_cases hr : r = s
        · subst hr
          rw [setLegs_legs_self D hl']
          exact setLegs_legs_self _ (hl'.filterMap u)
        · rw [setLegs_legs_of_ne D l hr]
          exact setLegs_legs_of_ne _ _ hr
      · rw [dif_neg h]
        refine (Eq.trans ?_ (smul_zero ((D.numLegs s).factorial : k)⁻¹)).symm
        congr 1
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
        exact dif_neg h
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- **The pairing with struts commutes with symmetrization at another colour.** -/
theorem symmetrizationAt_strutPairing (hs : PlacesAt s κ κ') (hκ : ∀ u, u ≠ s → κ' u = κ u)
    (hsx : x ≠ s) (hx : κ x = SiteKind.asterisk) (n : ℕ) (f : TangleSpace k κ) :
    symmetrizationAt k s κ κ' hs hκ (strutPairing κ x (Or.inl hx) n f) =
      strutPairing κ' x (Or.inl ((hκ x hsx).trans hx)) n (symmetrizationAt k s κ κ' hs hκ f) := by
  rw [strutPairing_apply, strutPairing_apply, symmetrizationAt_legFree hs hκ hsx hx,
    symmetrizationAt_diffOp hs hκ hsx hx]

/-- **The symmetrizations at two colours commute.** -/
theorem symmetrizationAt_comm {κ₁ κ₂ : S → SiteKind} (hst : s ≠ t) (hs : PlacesAt s κ κ₁)
    (hκ₁ : ∀ u, u ≠ s → κ₁ u = κ u) (ht₁ : PlacesAt t κ₁ κ') (hκ'₁ : ∀ u, u ≠ t → κ' u = κ₁ u)
    (ht : PlacesAt t κ κ₂) (hκ₂ : ∀ u, u ≠ t → κ₂ u = κ u) (hs₂ : PlacesAt s κ₂ κ')
    (hκ'₂ : ∀ u, u ≠ s → κ' u = κ₂ u) (f : TangleSpace k κ) :
    symmetrizationAt k t κ₁ κ' ht₁ hκ'₁ (symmetrizationAt k s κ κ₁ hs hκ₁ f) =
      symmetrizationAt k s κ₂ κ' hs₂ hκ'₂ (symmetrizationAt k t κ κ₂ ht hκ₂ f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have key : ∀ (a b : S) (l : List D.L) (q : List D.L), a ≠ b →
        ((D.setLegs a l).setLegs b q).legs =
          Function.update (Function.update D.legs a (D.reorder a l)) b (D.reorder b q) := by
      intro a b l q hab
      change Function.update (D.setLegs a l).legs b ((D.setLegs a l).reorder b q) = _
      congr 1
      unfold TangleDiagram.reorder
      rw [setLegs_legs_of_ne D l hab.symm]
      rfl
    rw [symmetrizationAt_of_eq, symmetrizationAt_of_eq, map_smul, map_smul, map_list_sum,
      map_list_sum, List.map_map, List.map_map]
    have h₁ : ∀ l ∈ (D.legs s).permutations,
        (⇑(symmetrizationAt k t κ₁ κ' ht₁ hκ'₁) ∘ fun l => of k κ₁ (D.setLegs s l)) l =
          ((D.numLegs t).factorial : k)⁻¹ • ((D.legs t).permutations.map fun q =>
            of k κ' ((D.setLegs s l).setLegs t q)).sum := fun l _ => by
      rw [Function.comp_apply, symmetrizationAt_of_eq, numLegs_setLegs,
        setLegs_legs_of_ne D l hst.symm]
      rfl
    have h₂ : ∀ q ∈ (D.legs t).permutations,
        (⇑(symmetrizationAt k s κ₂ κ' hs₂ hκ'₂) ∘ fun q => of k κ₂ (D.setLegs t q)) q =
          ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map fun l =>
            of k κ' ((D.setLegs t q).setLegs s l)).sum := fun q _ => by
      rw [Function.comp_apply, symmetrizationAt_of_eq, numLegs_setLegs,
        setLegs_legs_of_ne D q hst]
      rfl
    rw [List.map_congr_left h₁, List.map_congr_left h₂]
    have hsum : ∀ (c : k) (f : List D.L → TangleSpace k κ') (L : List (List D.L)),
        (L.map fun q => c • f q).sum = c • (L.map f).sum := fun c f L => by
      rw [List.smul_sum, List.map_map]
      rfl
    rw [hsum, hsum, smul_smul, smul_smul, mul_comm]
    refine congrArg _ ((list_sum_map_comm (α := List D.L) (β := List D.L) _ _
      fun l q => of k κ' ((D.setLegs s l).setLegs t q)).trans ?_)
    refine congrArg List.sum (List.map_congr_left fun q _ =>
      congrArg List.sum (List.map_congr_left fun l _ => ?_))
    refine congrArg (of k κ') (mk_legs_congr _ ?_ ..)
    exact (key s t l q hst).trans ((Function.update_comm hst ..).trans
      (key t s q l hst.symm).symm)
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end SkeinStructure.LoopExpansion

end
