import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.AppendMove
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue

/-!
# The value of a family with the marked point appended

An object acting from the right on the value of a family of points is the value of the family with
the marked point appended and labelled by the object, naturally in the object, the labels and the
paths of families.

## Main definitions

* `Canon.GluingPattern.appendValueIso`: the identification.

## Main results

* `Canon.GluingPattern.isAppended_moveValue`: small moves commute with appending.
-/

open CategoryTheory MonoidalCategory Function Set Topology

noncomputable section

namespace Canon

universe v u t w

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r : ℕ}

namespace ListedMove

variable {ι : Type w} {K : Type t} [LinearOrder K]

omit [MonoidalCategory A] [BraidedCategory A] [Category.{v} A] [LinearOrder K] in
/-- The jumps when a new first index stays. -/
theorem jumpList_cons_none (f : Fin r → Option ι) :
    jumpList (Fin.cons none f : Fin (r + 1) → Option ι) =
      (jumpList f).map fun x => (x.1.succ, x.2) := by
  simp only [jumpList, List.finRange_succ, List.filterMap_cons, Fin.cons_zero, Option.map_none,
    List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun i _ => by simp [Option.map_map, Function.comp_def]

/-- A chain of jumps of the old indices is appended when at all its states the new index is listed
last. -/
theorem isAppended_chain (J : ι → (freeModule a ≅ freeModule a)) (place : Fin r → Option ι → K)
    (place' : Fin (r + 1) → Option ι → K) (ok : Fin r → Option ι → Prop)
    (hkeys : ∀ o, (∀ i, ok i (o i)) →
      keyList (keysOf place' (Fin.cons none o)) = appendZero (keyList (keysOf place o)))
    {t : Fin r → K} {t' : Fin (r + 1) → K} (ht : keyList t' = appendZero (keyList t)) :
    ∀ (l : List (Fin r × ι)) (o : Fin r → Option ι) (o' : Fin (r + 1) → Option ι)
      (e : o' = Fin.cons none o) (ho : ∀ i, ok i (o i)), (∀ x ∈ l, ok x.1 (some x.2)) →
      IsAppended (e ▸ hkeys o ho) ht (chain J place l o t).hom
        (chain J place' (l.map fun x => (x.1.succ, x.2)) o' t').hom
  | [], _, _, e, ho, _ => isAppended_braid (e ▸ hkeys _ ho) ht
  | (j, p) :: l, o, o', e, ho, hl => by
    have ho₁ : ∀ i, ok i (update o j (some p) i) := fun i => by
      by_cases h : i = j
      · subst h; rw [update_self]; exact hl _ List.mem_cons_self
      · rw [update_of_ne h]; exact ho i
    have e₁ : update o' j.succ (some p) = Fin.cons none (update o j (some p)) := by
      rw [e, Fin.cons_update]
    exact (isAppended_step (e ▸ hkeys o ho) (e₁ ▸ hkeys _ ho₁) (J p) j).comp
      (isAppended_chain J place place' ok hkeys ht l _ _ e₁ ho₁
        fun x hx => hl x (List.mem_cons_of_mem _ hx))

end ListedMove

namespace GluingPattern

open ListedMove

variable [BalancedBraided A] {n : ℕ} {P : GluingPattern n}
  (J : Fin n → (freeModule a ≅ freeModule a))

theorem turns_appendLast_zero (c y : P.PointFamily r) :
    turns (P.appendLast r c) (P.appendLast r y) 0 = 0 :=
  turnCount_self P.markedPoint_framing_ne_zero

/-- The value of a small move is appended to that of the move with the marked point appended. -/
theorem isAppended_moveValue {c y : P.PointFamily r} (hy : y ∈ P.moveNhd c)
    (hy' : P.appendLast r y ∈ P.moveNhd (P.appendLast r c)) :
    IsAppended (P.keyList_key_appendLast c) (P.keyList_key_appendLast y) (moveValue J c y).hom
      (moveValue J (P.appendLast r c) (P.appendLast r y)).hom := by
  refine IsAppended.comp (isAppended_map (P.keyList_key_appendLast c)
    (fun X i => (twistPower (turns c y i) (X i)).hom)
    (fun Y i => (twistPower (turns (P.appendLast r c) (P.appendLast r y) i) (Y i)).hom)
    (fun Y => by
      rw [turns_appendLast_zero, twistPower_zero]
      rfl)
    (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl) ?_
  rw [jumps_appendLast hy hy', jumpList_cons_none]
  exact isAppended_chain J (P.landKey c) (P.landKey (P.appendLast r c))
    (fun i o => P.CanLand c i o) (fun o ho => P.keyList_landing_appendLast ho)
    (P.keyList_key_appendLast y) _ (fun _ => none) _ (funext (Fin.cases rfl fun _ => rfl))
    (fun _ => trivial) fun x hx => mem_jumpList.1 hx ▸ (canLand_jumps hy x.1).1

variable (hJ : P.JumpsExchange J)

/-- An object acting on the values of families, as the values with the marked point appended,
labelled by it. -/
def appendValueAt (c : A) :
    patternValue J hJ r ⋙ (Functor.whiskeringRight (Fin r → A) _ _).obj
        ((moduleRightAction a).obj c) ≅
      (FundamentalGroupoid.map (P.appendLast r) ⋙ patternValue J hJ (r + 1)) ⋙
        (Functor.whiskeringLeft _ _ _).obj ((DiscTuple.prepend A r).obj c) :=
  natIsoOfShortPaths
    (fun x => interior (P.moveNhd x) ∩
      P.appendLast r ⁻¹' interior (P.moveNhd (P.appendLast r x)))
    (fun x => Filter.inter_mem (interior_mem_nhds.2 (P.moveNhd_mem_nhds x))
      ((P.appendLast r).continuous.continuousAt.preimage_mem_nhds
        (interior_mem_nhds.2 (P.moveNhd_mem_nhds _))))
    (fun x => appendIso a (P.keyList_key_appendLast x) c) fun x y p hp => by
      have h₁ := patternValue_map_short J hJ p fun _ h => (hp h).1
      have h₂ : (patternValue J hJ (r + 1)).map ((FundamentalGroupoid.map (P.appendLast r)).map
          (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p)) =
            (moveValue J (P.appendLast r x) (P.appendLast r y)).hom :=
        patternValue_map_short J hJ (p.map (P.appendLast r).continuous) (by
          rintro _ ⟨t, rfl⟩
          exact (hp ⟨t, rfl⟩).2)
      rw [Functor.comp_map, Functor.whiskeringRight_obj_map, Functor.comp_map, Functor.comp_map,
        Functor.whiskeringLeft_obj_map]
      erw [h₁, h₂]
      ext X : 2
      exact isAppended_moveValue J (interior_subset (hp ⟨1, p.target⟩).1)
        (interior_subset (hp ⟨1, p.target⟩).2) c X

variable (r) in
/-- An object acting on the values of families, as the values with the marked point appended,
labelled by it, naturally in the object. -/
def appendValueIso :
    moduleRightAction a ⋙ Functor.whiskeringRight (Fin r → A) _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (patternValue J hJ r) ≅
      DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map (P.appendLast r) ⋙ patternValue J hJ (r + 1)) :=
  NatIso.ofComponents (appendValueAt J hJ) fun g => by
    ext x X : 4
    exact appendObjIso_naturality_object a (P.keyList_key_appendLast x.as) g X

end GluingPattern

end Canon

end
