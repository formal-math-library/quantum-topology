/-
Colours of a boundary in an exact complex come from one parity of the vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.ConnectedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftGaps

/-!
# The parity behind a colouring

In an exact complex a surface whose boundary is coloured parts the vertices into two kinds,
changing along each edge as often as the surface crosses it. Where each component has connected
boundary the colours agree with these kinds up to one change for each component.

## Main results

* `PatternedComplex.Pattern.IsColouring.exists_vertexParity`: the kinds of the vertices.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {col : Place P.count → Bool}

open scoped Classical in
/-- **The parity of the vertices behind a colouring.** -/
theorem IsColouring.exists_vertexParity (hc : P.IsColouring col) (hexact : C.IsExact (ZMod 2))
    (hsph : C.IsSpherical) (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hconn : C.HasConnectedBoundary) :
    ∃ g : Fin C.size → ZMod 2, (∀ d e, C.vertexSetoid d e → g d = g e) ∧
      (∀ d, g (C.next d) = g d + P.count d) ∧
      ∀ d e, C.kind d = .lake → C.kind e = .lake → C.componentSetoid d e →
        g d + (col ⟨d, 0⟩).toNat = g e + (col ⟨e, 0⟩).toNat := by
  -- the colours at the vertices of the lakes
  let c : Fin C.size → ZMod 2 := fun d =>
    if h : ∃ e, C.kind e = .lake ∧ C.vertexSetoid d e then (col ⟨h.choose, 0⟩).toNat else 0
  have hlake : ∀ {d e}, C.kind e = .lake → C.vertexSetoid d e → c d = (col ⟨e, 0⟩).toNat := by
    intro d e he hde
    have h : ∃ e, C.kind e = .lake ∧ C.vertexSetoid d e := ⟨e, he, hde⟩
    simp only [c, dif_pos h]
    rw [hc.apply_eq_of_vertexSetoid hsep hreg he (by rw [h.choose_spec.1]; decide)
      (Setoid.trans' _ (Setoid.symm' _ hde) h.choose_spec.2)]
  have hcv : ∀ {d e}, C.vertexSetoid d e → c d = c e := by
    intro d e hde
    by_cases h : ∃ x, C.kind x = .lake ∧ C.vertexSetoid e x
    · obtain ⟨x, hx, hex⟩ := h
      rw [hlake hx hex, hlake hx (Setoid.trans' _ hde hex)]
    · simp only [c, dif_neg h]
      exact dif_neg fun ⟨x, hx, hdx⟩ => h ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ hde) hdx⟩
  let z : Fin C.size → ZMod 2 := fun d => P.count d + (c d + c (C.next d))
  have hflipv : ∀ d, C.vertexSetoid (C.flip d) (C.next d) := fun d =>
    Relation.EqvGen.rel _ _ (Or.inl (C.next_apply d))
  have hflip : ∀ d, z (C.flip d) = z d := fun d => by
    simp only [z]
    rw [P.count_flip, hcv (hflipv d), C.next_flip,
      ← hcv (Relation.EqvGen.rel d _ (Or.inl rfl)), add_comm (c (C.next d))]
  have hrim : ∀ d, ∑ e with C.SameRegion d e, z e = 0 := by
    intro d
    have hS : ∀ e ∈ C.regionDarts d, C.next e ∈ C.regionDarts d := fun e he => by
      simp only [mem_regionDarts] at he ⊢
      exact he.trans ⟨1, by simp⟩
    have h₁ := sum_eq_zero_of_pairing P (h := fun _ => (1 : ZMod 2))
      (fun _ => CharTwo.add_self_eq_zero _) (C.regionDarts d) hS
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h₁
    have h₂ : ∑ e ∈ C.regionDarts d, c (C.next e) = ∑ e ∈ C.regionDarts d, c e :=
      Finset.sum_equiv C.next (fun e => by
        simp only [mem_regionDarts]
        exact Perm.sameCycle_apply_right.symm) fun _ _ => rfl
    show ∑ e ∈ C.regionDarts d, z e = 0
    simp only [z, Finset.sum_add_distrib]
    rw [h₁, h₂, zero_add, CharTwo.add_self_eq_zero]
  obtain ⟨p, hprot, hpflip⟩ := hsph.exists_cellPotential (z := z)
    (fun d => by rw [hflip, CharTwo.neg_eq]) hrim
  have hpnext : ∀ d, p (C.next d) = p d + z d := fun d => by rw [next_apply, hprot, hpflip]
  have hglue : ∀ d, C.kind d = .glued → z (C.glue d) = z d := fun d hd => by
    simp only [z]
    have e₁ : C.vertexSetoid (C.glue d) (C.next d) :=
      Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.kind_glue d).trans hd,
        congrArg C.next (C.glue_glue d).symm⟩)) (Setoid.refl' _ _)
    rw [P.count_glue, hcv e₁, ← hcv (Relation.EqvGen.rel d _ (Or.inr ⟨hd, rfl⟩)),
      add_comm (c (C.next d))]
  have hcap : ∀ d, C.kind d = .cap → z d = 0 := fun d hd => by
    have hno : ∀ x, C.kind x = .cap → c x = 0 := fun x hx => dif_neg fun ⟨e, he, hxe⟩ => by
      have := (hreg.boundarySetoid_of_vertexSetoid hsep (by rw [hx]; decide) (by rw [he]; decide)
        hxe).1
      rw [hx, he] at this
      cases this
    simp only [z]
    rw [P.count_eq_zero_of_cap d hd, hno d hd, hno _ (by rw [next_apply, C.kind_next, hd])]
    simp
  have hzlake : ∀ d, C.kind d = .lake → z d = 0 := fun d hd => by
    have hn : C.kind (C.next d) = .lake := by rw [next_apply, C.kind_next, hd]
    simp only [z]
    rw [hlake hd (Setoid.refl' _ d), hlake hn (Setoid.refl' _ _), hc.corner d hd]
    have key : ∀ i, ∀ hi : i < P.count d + 1,
        ((col ⟨d, ⟨i, hi⟩⟩).toNat : ZMod 2) = (col ⟨d, 0⟩).toNat + i := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have e : col ⟨d, ⟨i + 1, hi⟩⟩ = !col ⟨d, ⟨i, by omega⟩⟩ :=
          hc.point ⟨d, ⟨i, by omega⟩⟩ hd
        rw [e, Nat.cast_succ, ← add_assoc, ← ih (by omega)]
        cases col ⟨d, ⟨i, by omega⟩⟩ <;> decide
    rw [show (Fin.last (P.count d)) = ⟨P.count d, Nat.lt_succ_self _⟩ from rfl,
      key (P.count d) (Nat.lt_succ_self _)]
    generalize ((col ⟨d, 0⟩).toNat : ZMod 2) = u, (P.count d : ZMod 2) = v
    revert u v
    decide
  have hw : C.IsCocycle z := ⟨fun d => by rw [hflip, CharTwo.neg_eq],
    fun d hd => by rw [hglue d hd, CharTwo.neg_eq], fun d => by
      rw [← hrim d]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl⟩
  have hp := isLevel_of_isCocycle hw hcap hprot hpnext
  obtain ⟨g, hgv, hg⟩ := (hasZeroClass_iff_isNull hp).1
    (hexact p ⟨hp, fun d hd => by rw [hpnext, hzlake d hd, add_zero]⟩)
  have hg' : ∀ d, g (C.next d) = g d + z d := fun d => by
    rw [hg]
    dsimp only
    rw [hpnext, add_sub_cancel_left]
  refine ⟨g + c, fun d e h => by simp only [Pi.add_apply, hgv d e h, hcv h], fun d => ?_,
    fun d e hd he hde => ?_⟩
  · simp only [Pi.add_apply, hg', z]
    generalize g d = u, (P.count d : ZMod 2) = v, c d = w, c (C.next d) = t
    revert u v w t
    decide
  · have hconst : ∀ {x y}, C.boundarySetoid x y → g x = g y := by
      intro x y h
      induction h with
      | rel a b hab =>
        obtain ⟨ha, hb, rfl | rfl⟩ := hab
        · rw [hg', hzlake a ha, add_zero]
        · rw [hgv _ _ (vertexSetoid_next_boundaryMate (by rw [ha]; decide)), hg',
            hzlake _ hb, add_zero]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    simp only [Pi.add_apply, hlake hd (Setoid.refl' _ d), hlake he (Setoid.refl' _ e),
      hconst (hconn.2 d e hd he hde)]
    generalize g e = u, ((col ⟨d, 0⟩).toNat : ZMod 2) = v, ((col ⟨e, 0⟩).toNat : ZMod 2) = w
    revert u v w
    decide

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
