/-
Values on the gaps inside a disc of the boundary come from values at its vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.PlanarPotential
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideMap

/-!
# Boundary curves inside a disc of the boundary

A disc of a trivial side has no circles up to the changes of values at the vertices inside it.  So
values mod two on its gaps that sum to zero round each of its faces are, along whole edges, such
changes.  With exactness this gives zero class to a surface that has all its boundary there.

## Main results

* `PatternedComplex.Pattern.IsDisc.exists_sidePotential`: potentials inside a colour that is a
  disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {L : C.Pattern} {col : Place L.count → Bool}

open Classical in
/-- A value that is the same at related marked points extends to one that is the same in every
class and vanishes in the classes without marked points. -/
theorem exists_classValue {α β : Type*} [Zero β] (r : Setoid α) (q : α → Prop) {val : α → β}
    (hval : ∀ {d e}, r d e → q d → q e → val d = val e) :
    ∃ c : α → β, (∀ d e, r d e → c d = c e) ∧ (∀ d, q d → c d = val d) ∧
      ∀ d, (∀ e, r d e → ¬ q e) → c d = 0 := by
  refine ⟨fun d => if h : ∃ e, r d e ∧ q e then val h.choose else 0, fun d e hde => ?_,
    fun d hd => ?_, fun d hd => dif_neg fun ⟨e, he, hq⟩ => hd e he hq⟩
  · by_cases h : ∃ x, r d x ∧ q x
    · have h' : ∃ x, r e x ∧ q x :=
        ⟨h.choose, Setoid.trans' _ (Setoid.symm' _ hde) h.choose_spec.1, h.choose_spec.2⟩
      simp only [dif_pos h, dif_pos h']
      exact hval (Setoid.trans' _ (Setoid.symm' _ h.choose_spec.1)
        (Setoid.trans' _ hde h'.choose_spec.1)) h.choose_spec.2 h'.choose_spec.2
    · have h' : ¬ ∃ x, r e x ∧ q x := fun ⟨x, hx, hq⟩ => h ⟨x, Setoid.trans' _ hde hx, hq⟩
      simp only [dif_neg h, dif_neg h']
  · have h : ∃ e, r d e ∧ q e := ⟨d, Setoid.refl' _ _, hd⟩
    simp only [dif_pos h]
    exact (hval h.choose_spec.1 hd h.choose_spec.2).symm

/-- **Values inside a disc of the boundary.** Values mod two on the gaps of one colour, the same
from both sides and summing to zero round its faces, are along whole edges the changes of values at
the vertices, which vanish off that colour. -/
theorem IsDisc.exists_sidePotential (hL : L.IsDisc) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices) (hcol : L.IsColouring col) (hside : L.IsDiscSide col)
    {w : Place L.count → ZMod 2} (hwm : ∀ x, C.kind x.1 = .lake → w (L.mateGap x) = w x)
    (hw0 : ∀ x, C.kind x.1 = .lake → col x = false → w x = 0)
    (hwf : ∀ f : Place L.count → ZMod 2, (∀ x, C.kind x.1 = .lake → f (L.nextGap x) = f x) →
      ∑ x with C.kind x.1 = .lake ∧ col x = true, f x * w x = 0) :
    ∃ c : Fin C.size → ZMod 2, (∀ d e, C.vertexSetoid d e → c d = c e) ∧
      (∀ d, C.kind d = .cap → c d = 0) ∧
      ∀ d, C.kind d = .lake → ∑ i, w ⟨d, i⟩ = c d + c (C.next d) := by
  classical
  let p : Place L.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  have hn : ∀ x, p (L.nextPerm x) ↔ p x := fun x => by
    simp only [p, nextPerm_apply, L.kind_nextGap]
    exact and_congr_right fun hx => by rw [hcol.apply_nextGap hx]
  obtain ⟨a, b, ha, hbv, hbne, hconn, hplanar, hvert, z₀, -, hcap⟩ :=
    hL.exists_sideMap hsep hreg hcol hside
  have hb : ∀ x, b (b x) = x := fun x => Subtype.ext (by rw [hbv, hbv, L.mateGap_mateGap])
  obtain ⟨c₀, hc₀turn, hc₀w⟩ := exists_vertexValue_of_planar hb hbne hconn hplanar
    (w := fun x => w x.1) (fun x => by rw [hbv]; exact hwm _ x.2.1) fun f hf => by
      let F : Place L.count → ZMod 2 := fun x => if h : p x then f ⟨x, h⟩ else 0
      have hF := hwf F fun x hx => by
        by_cases hc : p x
        · have hc' : p (L.nextGap x) := by simpa using (hn x).2 hc
          simp only [F, dif_pos hc, dif_pos hc', ← hf ⟨x, hc⟩]
          exact congrArg f (Subtype.ext (ha ⟨x, hc⟩).symm)
        · have hc' : ¬ p (L.nextGap x) := fun h => hc ((hn x).1 (by simpa using h))
          simp only [F, dif_neg hc, dif_neg hc']
      refine Eq.trans ?_ hF
      refine (Finset.sum_bij (fun x _ => x.1) (fun x _ => by simpa [p] using x.2)
        (fun x _ y _ e => Subtype.ext e) (fun x hx => ?_) fun x _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
      · simp only [F]
        rw [dif_pos (show p x.1 from x.2)]
  have hconst : ∀ {x y}, (a * b).SameCycle x y → c₀ x = c₀ y := fun {x y} h =>
    (Perm.sameCycle_setoid_le_of_step (a * b) (Setoid.ker c₀) (fun z => (hc₀turn z).symm) h :)
  -- values at the vertices of the colour, none at the others
  let val : Fin C.size → ZMod 2 := fun d =>
    if h : p ⟨d, 0⟩ then c₀ ⟨_, h⟩ + c₀ z₀ else 0
  have hturnLake : ∀ {d e}, C.kind d = .lake → C.turn.SameCycle d e →
      C.kind e = .lake ∧ col ⟨e, 0⟩ = col ⟨d, 0⟩ := fun hd h => hcol.turn_lake hsep hd h
  have hval : ∀ {d e}, C.vertexSetoid d e → C.kind d = .lake → C.kind e = .lake →
      val d = val e := by
    intro d e h hd he
    have h' := (vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide) (by rw [he]; decide)).1 h
    have hiff : p ⟨d, 0⟩ ↔ p ⟨e, 0⟩ := by
      simp only [p, hd, he, (hturnLake hd h').2]
    by_cases hp : p ⟨d, 0⟩
    · simp only [val, dif_pos hp, dif_pos (hiff.1 hp)]
      exact congrArg (· + c₀ z₀) (hconst ((hvert ⟨_, hp⟩ ⟨_, hiff.1 hp⟩ rfl).2 ⟨rfl, h⟩))
    · simp only [val, dif_neg hp, dif_neg (mt hiff.2 hp)]
  obtain ⟨c, hc, hcl, hc0⟩ :=
    exists_classValue C.vertexSetoid (fun d => C.kind d = .lake) (val := val) hval
  refine ⟨c, hc, fun d hd => hc0 d fun e hde he => ?_, fun d hd => ?_⟩
  · have h := (vertexSetoid_iff_sameCycle hreg (by rw [he]; decide) (by rw [hd]; decide)).1
      (Setoid.symm' _ hde)
    have := (hturnLake he h).1
    rw [hd] at this
    cases this
  · -- each gap changes by the values at its ends
    have hd' : C.kind (C.next d) = .lake := (C.kind_next d).trans hd
    have key : ∀ i : Fin (L.count d + 1), w ⟨d, i⟩ =
        (if i = 0 then val d else 0) + if i = Fin.last _ then val (C.next d) else 0 := by
      intro i
      by_cases hp : p ⟨d, i⟩
      · have h1 : (if i = 0 then val d else 0) = c₀ ⟨_, hp⟩ + c₀ z₀ := by
          split_ifs with hi
          · subst hi
            exact dif_pos hp
          · rw [hconst (hcap ⟨_, hp⟩ fun e => hi (Fin.ext e)), CharTwo.add_self_eq_zero]
        have h2 : (if i = Fin.last _ then val (C.next d) else 0) = c₀ (a ⟨_, hp⟩) + c₀ z₀ := by
          have ha : (a ⟨_, hp⟩).1 = L.nextGap ⟨d, i⟩ := ha ⟨_, hp⟩
          split_ifs with hi
          · subst hi
            have e : L.nextGap ⟨d, Fin.last _⟩ = ⟨C.next d, 0⟩ := dif_neg (lt_irrefl _)
            have hp' : p ⟨C.next d, 0⟩ := by rw [← e, ← ha]; exact (a ⟨_, hp⟩).2
            simp only [val, dif_pos hp']
            exact congrArg (fun z => c₀ z + c₀ z₀) (Subtype.ext (ha.trans e)).symm
          · have hlt : i.1 < L.count d := lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
              fun e => hi (Fin.ext e)
            rw [hconst (hcap (a ⟨_, hp⟩) ?_), CharTwo.add_self_eq_zero]
            rw [ha, nextGap, dif_pos hlt]
            exact Nat.succ_ne_zero _
        rw [h1, h2, hc₀w ⟨_, hp⟩]
        linear_combination -(CharTwo.add_self_eq_zero (c₀ z₀))
      · have hc : col ⟨d, i⟩ = false := Bool.eq_false_iff.2 fun e => hp ⟨hd, e⟩
        rw [hw0 _ hd hc]
        have h1 : (if i = 0 then val d else 0) = 0 := by
          split_ifs with hi
          · subst hi
            exact dif_neg hp
          · rfl
        have h2 : (if i = Fin.last _ then val (C.next d) else 0) = 0 := by
          split_ifs with hi
          · subst hi
            refine dif_neg fun h => hp ⟨hd, ?_⟩
            rw [← hcol.corner d hd]
            exact h.2
          · rfl
        rw [h1, h2, add_zero]
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, hcl d hd, hcl _ hd']
    simp

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
