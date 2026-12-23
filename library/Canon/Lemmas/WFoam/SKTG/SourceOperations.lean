/-
The operation symbols of signed knotted trivalent graphs that stand for operations of the source.
-/
import Canon.Lemmas.WFoam.TrivialOperations
import Canon.WFoam.SKTGStructure

/-!
# The operation symbols that apply

The signature of signed knotted trivalent graphs has an orientation switch and an unzip for every
name of an edge and every skeleton. Where the skeleton has no such edge, or the edge cannot be
unzipped, the symbol acts as the identity. Leaving these symbols out changes neither the powers of
the augmentation ideal nor the morphisms.

## Main definitions

* `WFoamB.SKTG.Fits₁`: a switch or an unzip applies to a graph.
* `WFoamB.SKTG.appliedOps`: the operation symbols that apply.

## Main results

* `WFoamB.SKTG.isTrivialOp_sKTG`: the other symbols act as the identity.
* `WFoamB.SKTG.augPow_appliedOps_iff`, `WFoamB.SKTG.isHom_appliedOps_iff`: they can be left out.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {σ : Type}

/-- The diagram fits an operation with one input: for a switch it has the edge or the closed
component named; for an unzip the edge named runs between the distinguished legs of two vertices at
which it can be unzipped. -/
def Fits₁ : Op₁ → Diagram σ → Prop
  | Sum.inl (Sum.inl ε), d => (d.strandAt ε).isSome
  | Sum.inl (Sum.inr j), d => j < d.loops.length
  | Sum.inr ε, d => ∃ v v' w, d.strandAt ε = some (End.leg v 0, w, End.leg v' 0) ∧
      Unzippable v v' d

/-- Whether an operation applies does not depend on the crossings. -/
theorem fits₁_skeleton (i : Op₁) (d : Diagram σ) :
    Fits₁ i (d.skeleton : Diagram Unit) ↔ Fits₁ i d := by
  rcases i with (ε | j) | ε
  · simp [Fits₁, skeleton_reword, strandAt_reword]
  · simp [Fits₁, Diagram.skeleton]
  · simp only [Fits₁, unzippable_skeleton]
    rw [skeleton_reword, strandAt_reword]
    constructor
    · rintro ⟨v, v', w, h, hu⟩
      obtain ⟨⟨a, u, b⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, -, rfl⟩ : a = End.leg v 0 ∧ _ ∧ b = End.leg v' 0 := by simpa using h
      exact ⟨v, v', u, hs, hu⟩
    · rintro ⟨v, v', w, hs, hu⟩
      exact ⟨v, v', _, Option.map_eq_some_iff.2 ⟨_, hs, rfl⟩, hu⟩

/-- An unzip that changes a diagram applies to it. -/
theorem fits₁_of_unzipFrom_ne {d : Diagram Bool} (hd : d.Valid) {v : ℕ} {ε : End}
    (hε : ∀ s ∈ d.strands, s.1 = End.leg v 0 → s.1 = ε ∨ s.2.2 = ε) (h : unzipFrom v d ≠ d) :
    Fits₁ (Sum.inr ε) d := by
  unfold unzipFrom at h
  split at h
  · rename_i a w v' l hs
    obtain ⟨hm, rfl⟩ := ArrowFlow.strandFrom_some hs
    obtain ⟨rfl, hu⟩ : l = 0 ∧ Unzippable v v' d := by
      by_contra hn
      exact h (if_neg hn)
    exact ⟨v, v', w, ArrowFlow.strandAt_eq_some hd hm (hε _ hm rfl), hu⟩
  · exact absurd rfl h

/-- An operation that changes a diagram applies to it. -/
theorem fits₁_of_gaussUnary_ne {d : Diagram Bool} (hd : d.Valid) {i : Op₁}
    (h : gaussUnary i d ≠ d) : Fits₁ i d := by
  rcases i with (ε | j) | ε
  · refine Option.isSome_iff_ne_none.2 fun hn => h ?_
    simp only [gaussUnary, SKTG.switch, switchWith, hn]
  · refine lt_of_not_ge fun hn => h ?_
    simp only [gaussUnary, switchLoop, List.getElem?_eq_none hn]
  · change SKTG.unzip ε d ≠ d at h
    unfold SKTG.unzip at h
    split at h
    · split_ifs at h with hl
      · subst hl
        split at h
        · exact fits₁_of_unzipFrom_ne hd (fun s _ e => Or.inl e) h
        · rename_i hi
          split_ifs at h with hl'
          · subst hl'
            obtain ⟨hm, e⟩ := ArrowFlow.strandInto_some hi
            refine fits₁_of_unzipFrom_ne hd (fun s hs e' => Or.inr ?_) h
            rwa [(ArrowFlow.sep2_of_valid hd).eq_of_start hs hm e']
          · exact absurd rfl h
        · exact absurd rfl h
      · exact absurd rfl h
    · exact absurd rfl h

/-- The operation symbols that apply: those with two inputs, and the switches and unzips of the
edges and closed components of a skeleton. -/
def appliedOps : Set sKTGSig.Op :=
  {β | ∀ i s, β = Sum.inl (i, s) → ∃ g : Diagram Unit, IsGraph g ∧ Quot.mk _ g = s.1 ∧ Fits₁ i g}

/-- **A symbol that does not apply acts as the identity.** -/
theorem isTrivialOp_sKTG {β : sKTGSig.Op} (hβ : β ∉ appliedOps) : sKTG.IsTrivialOp β := by
  simp only [appliedOps, Set.mem_ofPred_eq, not_forall] at hβ
  obtain ⟨i, s, rfl, h⟩ := hβ
  intro a
  let x : sKTG.Obj s := a ⟨0, Nat.zero_lt_one⟩
  obtain ⟨d, hd, hx⟩ := x.2.1
  have hs : skeletonOf d = s.1 := (congrArg Class.skeleton hx).trans x.2.2
  have hn : gaussUnary i d = d := by_contra fun hn => h ⟨d.skeleton, isGraph_skeleton hd.1, by
    rw [← hs, skeletonOf, proper_eq hd.1], (fits₁_skeleton i d).2 (fits₁_of_gaussUnary_ne hd.1 hn)⟩
  have hc : s.1.unary i = s.1 := by rw [← hs, ← skeletonOf_gaussUnary i hd, hn]
  have key : ∀ {t : Kind} (y : sKTG.Obj t), t = s → y.1 = x.1 → y ≍ x := by
    rintro _ y rfl hy
    exact heq_of_eq (Subtype.ext hy)
  refine ⟨⟨0, Nat.zero_lt_one⟩, fun j => Subsingleton.elim (α := Fin 1) j _, Subtype.ext hc,
    key _ (Subtype.ext hc) (show x.1.unary i = x.1 from ?_)⟩
  rw [← hx]
  exact congrArg (Quot.mk _) hn

/-- **The symbols that do not apply do not count for the powers of the augmentation ideal** of
signed knotted trivalent graphs. -/
theorem augPow_appliedOps_iff {k : Type*} [CommRing k] {m : ℕ} {α : sKTGSig.Kind}
    {f : sKTG.Obj α →₀ k} :
    AlgStructure.AugPow (sKTG.restrict appliedOps) k m α f ↔ AlgStructure.AugPow sKTG k m α f :=
  AlgStructure.augPow_restrict_iff fun _ => isTrivialOp_sKTG

/-- **The symbols that do not apply do not count for the morphisms** from signed knotted trivalent
graphs to a structure in which they act as the identity too. -/
theorem isHom_appliedOps_iff {A : AlgStructure sKTGSig} (hA : ∀ β ∉ appliedOps, A.IsTrivialOp β)
    (Z : ∀ α, sKTG.Obj α → A.Obj α) :
    AlgStructure.IsHom (sKTG.restrict appliedOps) (A.restrict appliedOps) Z ↔
      AlgStructure.IsHom sKTG A Z :=
  AlgStructure.isHom_restrict_iff (fun _ => isTrivialOp_sKTG) hA Z

end WFoamB.SKTG
