import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.BlockChain
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightPair

/-!
# Small moves of upright pairs

In a small move of families with an upright pair in which the first point of the pair does not jump,
the point above does not jump either, the other points jump as they do without the point above,
and at every stage the pair stays one block of neighbours, so the value of the move is that of
the move of the families without the point above, at the merged labels.

## Main definitions

* `Canon.GluingPattern.uprightJumps`: jumps of the family with the pair.

## Main results

* `Canon.GluingPattern.jumps_upright`: the jumps.
* `Canon.GluingPattern.keyList_landing_upright`: the order of the landings.
* `Canon.GluingPattern.moveValue_upright`: the value of the move.
-/

open CategoryTheory Complex MonoidalCategory

noncomputable section

namespace Canon

variable {r : ℕ}

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The jumps of a family with a pair, neither of which jumps. -/
def uprightJumps (o : Fin (r + 1) → Option (Fin n)) : Fin (r + 2) → Option (Fin n) :=
  Fin.cons none (Fin.cons none fun i => o i.succ)

variable {P}

/-- A point above another is on no cocore. -/
theorem liftPoint_notMem_cocore (x : P.Surface) {ε : ℝ} (hε : 0 < ε) (p : Fin n) :
    P.liftPoint x ε ∉ P.cocore p := fun h => by
  have := (P.position_of_mem_cocore h).1
  rw [P.position_liftPoint x hε.le] at this
  have := P.neg_two_le_im_position x
  simp at *
  linarith

/-- The jumps of a small move of families with upright pairs. -/
theorem jumps_upright {c y : P.PointFamily (r + 1)} {ε ε' : ℝ} (h : P.IsUprightLength c ε)
    (h' : P.IsUprightLength y ε') (hy : y ∈ P.moveNhd c)
    (hup : P.upright y ε' h' ∈ P.moveNhd (P.upright c ε h)) (h0 : P.jumps c y 0 = none) :
    P.jumps (P.upright c ε h) (P.upright y ε' h') = uprightJumps (P.jumps c y) := by
  have hq := (P.isRadius_radius c).le_quarter
  have hq' := (P.isRadius_radius (P.upright c ε h)).le_quarter
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
  · obtain ⟨-, hd⟩ := canLand_jumps hy (0 : Fin (r + 1))
    rw [h0] at hd
    exact jumps_eq hup (o := none) trivial (lt_of_lt_of_le hd (by linarith))
  · obtain ⟨hc, -⟩ := canLand_jumps hup (1 : Fin (r + 2))
    show P.jumps _ _ 1 = none
    rcases e : P.jumps (P.upright c ε h) (P.upright y ε' h') 1 with - | p
    · rfl
    · rw [e] at hc
      exact absurd hc (liftPoint_notMem_cocore _ h.1.1 p)
  · obtain ⟨hc, hd⟩ := canLand_jumps hy i.succ
    have e : ∀ o, P.landing (P.upright c ε h) i.succ.succ o = P.landing c i.succ o := fun o => by
      cases o <;> rfl
    refine jumps_eq hup (o := P.jumps c y i.succ) ?_ ?_
    · revert hc
      generalize P.jumps c y i.succ = o
      cases o <;> exact id
    · rw [e]
      exact lt_of_lt_of_le hd (by linarith)

/-- The order of landings of a family with an upright pair is that of the family with the first
point split. -/
theorem keyList_landing_upright (c : P.PointFamily (r + 1)) {ε : ℝ} (h : P.IsUprightLength c ε)
    (o : Fin (r + 1) → Option (Fin n)) (ho : ∀ i, P.CanLand c i (o i)) (h0 : o 0 = none) :
    keyList (fun j => lexKey (P.landing (P.upright c ε h) j (uprightJumps o j))) =
      (keyList fun i => lexKey (P.landing c i (o i))).flatMap (DiscTuple.mergeBlocks r) := by
  refine keyList_lexKey_doubled (z := fun i => P.landing c i (o i))
    (z' := fun j => P.landing (P.upright c ε h) j (uprightJumps o j)) h.1.1
    (P.injective_landing ho) ?_ ?_ (fun i => ?_) fun i hre him => ?_
  · show P.position (c.point 0) = P.landing c 0 (o 0)
    rw [h0]
    rfl
  · show P.position (P.liftPoint (c.point 0) ε) = P.landing c 0 (o 0) + _
    rw [h0, P.position_liftPoint _ h.1.1.le]
    rfl
  · show P.landing _ i.succ.succ (o i.succ) = _
    cases o i.succ <;> rfl
  · simp only [h0] at hre him ⊢
    rcases e : o i with - | p
    · simp only [e] at hre him ⊢
      exact h.2 i hre him
    · have hl := ho i
      simp only [e] at hre him ⊢
      rw [e] at hl
      have := P.neg_two_le_im_position (c.point 0)
      have := (P.landing_some_bounds hl).1
      simp only [landing] at *
      linarith

theorem jumpList_uprightJumps (o : Fin (r + 1) → Option (Fin n)) (h0 : o 0 = none) :
    ListedMove.jumpList (uprightJumps o) =
      (ListedMove.jumpList o).map fun x => ((1 : Fin (r + 2)).succAbove x.1, x.2) := by
  simp only [ListedMove.jumpList, List.finRange_succ, List.map_cons, List.map_map,
    List.filterMap_cons, List.filterMap_map, h0, uprightJumps]
  simp only [Fin.cons_zero, Option.map_none, Function.comp_def, Fin.cons_succ,
    show Fin.succ (0 : Fin (r + 1)) = 1 from rfl]
  induction List.finRange r with
  | nil => rfl
  | cons x L ih =>
    cases e : o x.succ with
    | none => simpa [e] using ih
    | some p => simpa [e, Fin.one_succAbove_succ] using ih

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} (J : Fin n → (freeModule a ≅ freeModule a))

open ListedMove in
/-- The value of a small move of upright pairs is that of the move without the points above. -/
theorem moveValue_upright {c y : P.PointFamily (r + 1)} {ε ε' : ℝ} (h : P.IsUprightLength c ε)
    (h' : P.IsUprightLength y ε') (hy : y ∈ P.moveNhd c)
    (hup : P.upright y ε' h' ∈ P.moveNhd (P.upright c ε h)) (h0 : P.jumps c y 0 = none)
    (ht : turnCount (c.framing 0) (y.framing 0) = 0) :
    moveValue J (P.upright c ε h) (P.upright y ε' h') ≪≫
        blockValueIso a (DiscTuple.mergeBlockIso A) (P.keyList_upright y h') =
      blockValueIso a (DiscTuple.mergeBlockIso A) (P.keyList_upright c h) ≪≫
        Functor.isoWhiskerLeft (DiscTuple.merge A r) (moveValue J c y) := by
  let Q : List (Fin (r + 1) × Fin n) → (Fin (r + 1) → Option (Fin n)) → Prop := fun l o =>
    (∀ x ∈ l, x.1 ≠ 0 ∧ P.CanLand c x.1 (some x.2)) ∧ (∀ i, P.CanLand c i (o i)) ∧ o 0 = none
  have hQ : Q (jumpList (P.jumps c y)) fun _ => none :=
    ⟨fun x hx => ⟨fun e => by simpa [e, h0] using mem_jumpList.1 hx,
      mem_jumpList.1 hx ▸ (canLand_jumps hy x.1).1⟩, fun _ => trivial, rfl⟩
  have hnext : ∀ b p l o, Q ((b, p) :: l) o → Q l (Function.update o b (some p)) ∧
      uprightJumps (Function.update o b (some p)) =
        Function.update (uprightJumps o) ((1 : Fin (r + 2)).succAbove b) (some p) ∧
        DiscTuple.mergeBlocks r b = [(1 : Fin (r + 2)).succAbove b] ∧
          ∀ d, d ≠ b → (1 : Fin (r + 2)).succAbove b ∉ DiscTuple.mergeBlocks r d := by
    intro b p l o ⟨hl, ho, e0⟩
    obtain ⟨hb, hcan⟩ := hl _ List.mem_cons_self
    refine ⟨⟨fun x hx => hl x (List.mem_cons_of_mem _ hx), fun i => ?_, ?_⟩, ?_⟩
    · by_cases e : i = b
      · subst e; rw [Function.update_self]; exact hcan
      · rw [Function.update_of_ne e]; exact ho i
    · rw [Function.update_of_ne (Ne.symm hb)]; exact e0
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hb
    simp only [Fin.one_succAbove_succ]
    refine ⟨?_, rfl, fun d hd => ?_⟩
    · funext i
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
      · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; rfl
      · rcases eq_or_ne i j with rfl | hne
        · rw [Function.update_self]
          exact Function.update_self i.succ (some p) o
        · rw [Function.update_of_ne (by simpa using hne)]
          exact Function.update_of_ne (by simpa using hne) _ _
    · induction d using Fin.cases with
      | zero => simp [DiscTuple.mergeBlocks, Fin.ext_iff]
      | succ d =>
        simp only [DiscTuple.mergeBlocks, Fin.cases_succ, List.mem_singleton, Fin.succ_inj]
        exact fun e => hd (congrArg Fin.succ e.symm)
  have hkeys : ∀ l o, Q l o → keyList (keysOf (P.landKey (P.upright c ε h)) (uprightJumps o)) =
      (keyList (keysOf (P.landKey c) o)).flatMap (DiscTuple.mergeBlocks r) :=
    fun l o ho => keyList_landing_upright c h o ho.2.1 ho.2.2
  have e₀ : (fun _ => none : Fin (r + 2) → Option (Fin n)) = uprightJumps fun _ => none := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i <;> rfl
  have hchain := chain_blockValueIso (a := a) (DiscTuple.mergeBlockIso A) J (P.landKey c)
    (P.landKey (P.upright c ε h)) _ uprightJumps Q hnext hkeys (P.keyList_upright y h') _ _ hQ _ e₀
  have hm : ∀ (X : Fin (r + 2) → A) b, (DiscTuple.merge A r).map (X := X) (Y := X)
      (fun i => (twistPower (turns (P.upright c ε h) (P.upright y ε' h') i) (X i)).hom) b =
        (twistPower (turns c y b) ((DiscTuple.merge A r).obj X b)).hom := by
    intro X b
    induction b using Fin.cases with
    | zero =>
      show (twistPower (turnCount (c.framing 0) (y.framing 0)) (X 0)).hom ⊗ₘ
        (twistPower (turnCount (c.framing 0) (y.framing 0)) (X 1)).hom =
          (twistPower (turnCount (c.framing 0) (y.framing 0)) (X 0 ⊗ X 1)).hom
      simp [ht]
    | succ i => rfl
  have hturn := turnValue_blockValueIso (a := a) (DiscTuple.mergeBlockIso A) hm
    (P.keyList_upright c h)
  have key : ∀ {U U' : (Fin (r + 2) → A) ⥤ (actionMonad a A).Algebra}
      {V V' : (Fin (r + 1) → A) ⥤ (actionMonad a A).Algebra} {t : U ≅ U} {p : U ≅ U'}
      {t₀ : V ≅ V} {p₀ : V ≅ V'} {b : U ≅ DiscTuple.merge A r ⋙ V}
      {b' : U' ≅ DiscTuple.merge A r ⋙ V'},
      t ≪≫ b = b ≪≫ Functor.isoWhiskerLeft _ t₀ → p ≪≫ b' = b ≪≫ Functor.isoWhiskerLeft _ p₀ →
        (t ≪≫ p) ≪≫ b' = b ≪≫ Functor.isoWhiskerLeft _ (t₀ ≪≫ p₀) := by
    intro U U' V V' t p t₀ p₀ b b' h₁ h₂
    rw [Iso.trans_assoc, h₂, ← Iso.trans_assoc, h₁, Iso.trans_assoc, Functor.isoWhiskerLeft_trans]
  rw [moveValue, moveValue, jumps_upright h h' hy hup h0, jumpList_uprightJumps _ h0]
  exact key hturn hchain

end GluingPattern

end Canon

end
