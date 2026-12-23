/-
Parts of band discs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.BandDiscSplit

/-!
# Parts of band discs

Let a set of whole curves of a band disc be connected, and so be the rest, which holds a frontier
side of the disc. Then the set is an open disc. A lake end on its rim is joined round its point to
a side at which the two parts meet, of which at most two flags end in the lakes, or to a frontier
side of the band disc in the set, when it is a lake end of the band disc.

## Main results

* `Pattern.IsBandDisc.openEuler_part`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A E : Point P.count → Prop}

/-- Steps inside one of two parts of a set stay in that part. -/
theorem eqvGen_isPieceStep_split {u v : Point P.count}
    (huv : Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (E u ↔ E v)) u v) :
    ((A u ↔ A v) ∧ (E u ↔ E v)) ∧ (E u → Relation.EqvGen (P.IsPieceStep E) u v) ∧
      (A u ∧ ¬ E u → Relation.EqvGen (P.IsPieceStep fun x => A x ∧ ¬ E x) u v) := by
  induction huv with
  | rel u v e =>
    obtain ⟨⟨hu, hv, e⟩, hEuv⟩ := e
    exact ⟨⟨iff_of_true hu hv, hEuv⟩, fun h' => .rel _ _ ⟨h', hEuv.1 h', e⟩,
      fun h' => .rel _ _ ⟨h', ⟨hv, fun hv' => h'.2 (hEuv.2 hv')⟩, e⟩⟩
  | refl u => exact ⟨⟨Iff.rfl, Iff.rfl⟩, fun _ => .refl _, fun _ => .refl _⟩
  | symm u v _ ih =>
    exact ⟨⟨ih.1.1.symm, ih.1.2.symm⟩, fun h' => .symm _ _ (ih.2.1 (ih.1.2.2 h')),
      fun h' => .symm _ _ (ih.2.2 ⟨ih.1.1.2 h'.1, fun e => h'.2 (ih.1.2.1 e)⟩)⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨⟨ih.1.1.trans ih'.1.1, ih.1.2.trans ih'.1.2⟩,
      fun h' => .trans _ _ _ (ih.2.1 h') (ih'.2.1 (ih.1.2.1 h')),
      fun h' => .trans _ _ _ (ih.2.2 h')
        (ih'.2.2 ⟨ih.1.1.1 h'.1, fun e => h'.2 (ih.1.2.2 e)⟩)⟩

open scoped Classical in
/-- The chain of a lake end on the rim of a set of whole curves ends at a glued side whose
partner is outside the set. -/
theorem chainEnd_lake (hflip : ∀ p, E (P.flipPoint p) ↔ E p) {g' : Perm {p // E p}}
    (hg' : ∀ p, (g' p).1 = if E (P.gluePoint p.1) then P.gluePoint p.1 else p.1)
    (hb : ∀ p, P.flipPoint.subtypePerm (p := fun x => x ∈ {p | E p}) hflip
      (P.flipPoint.subtypePerm (p := fun x => x ∈ {p | E p}) hflip p) = p)
    (hne : ∀ p, P.flipPoint.subtypePerm (p := fun x => x ∈ {p | E p}) hflip p ≠ p)
    (hgg : ∀ p, g' (g' p) = p) (p : {p // E p}) (hk : C.kind p.1.1 = .lake)
    (hr : P.IsRim E p.1) :
    let b' : Perm {p // E p} := P.flipPoint.subtypePerm (p := fun x => x ∈ {p | E p}) hflip
    let far := chainEnd b' g' hb hne hgg
    C.kind (far p).1.1 = .glued ∧ ¬ E (P.gluePoint (far p).1) ∧
      circleSetoid b' g' p (far p) := by
  intro b' far
  have hfix : ∀ {p : {p // E p}}, C.kind p.1.1 ≠ .glued → g' p = p := fun {p} hk =>
    Subtype.ext (by rw [hg']; simp [P.gluePoint_eq_self hk])
  have hp := hfix (p := p) (by rw [hk]; decide)
  have hc := circleSetoid_chainEnd hb hne hgg hp
  have hkf : C.kind (far p).1.1 = .glued := by
    by_contra hkf
    let S : Point P.count → Prop := fun u => ∃ hu : E u, circleSetoid b' g' p ⟨u, hu⟩
    have hSf : ∀ u, S u → S (P.flipPoint u) := fun u ⟨hu, e⟩ =>
      ⟨(hflip u).2 hu, Setoid.trans' _ e (circleSetoid_left b' g' ⟨u, hu⟩)⟩
    have hSg : ∀ u, S u → S (P.gluePoint u) := by
      rintro u ⟨hu, e⟩
      by_cases hg'' : E (P.gluePoint u)
      · refine ⟨hg'', Setoid.trans' _ e ?_⟩
        rw [← show g' ⟨u, hu⟩ = ⟨P.gluePoint u, hg''⟩ from
          Subtype.ext (by rw [hg', if_pos hg''])]
        exact circleSetoid_right b' g' _
      · have hu' : g' ⟨u, hu⟩ = ⟨u, hu⟩ := Subtype.ext (by rw [hg', if_neg hg''])
        have hku : C.kind u.1 ≠ .glued := by
          rcases eq_or_eq_chainEnd hb hne hgg hp hu' e with e' | e'
          · have e'' : u = p.1 := congrArg Subtype.val e'
            rw [e'', hk]
            decide
          · exact fun hk' => hkf ((congrArg Subtype.val e' : u = (far p).1) ▸ hk')
        rw [P.gluePoint_eq_self hku]
        exact ⟨hu, e⟩
    refine IsInner.not_isRim (fun q hq => ?_) hr
    exact ((iff_of_eq (circleSetoid_le (r := Setoid.ker S)
      (fun u => propext ⟨hSf u, fun e => P.flipPoint_flipPoint u ▸ hSf _ e⟩)
      (fun u => propext ⟨hSg u, fun e => P.gluePoint_gluePoint u ▸ hSg _ e⟩) hq)).1
        ⟨p.2, Setoid.refl' _ p⟩).1
  refine ⟨hkf, fun hE => ?_, hc⟩
  have e := (congrArg Subtype.val (apply_chainEnd hb hne hgg hp) :
    (g' (far p)).1 = (far p).1)
  rw [hg', if_pos hE] at e
  exact (C.glue_ne_iff _).2 hkf ((P.fst_gluePoint _).symm.trans (congrArg Sigma.fst e))

/-- **A connected part of a band disc with connected rest is an open disc**, with two lake ends
at most besides those of the band disc at frontier sides in it. -/
theorem IsBandDisc.openEuler_part (h : P.IsBandDisc s A) (hEA : ∀ p, E p → A p)
    (harc : ∀ p, E (P.arc p) ↔ E p) (hflip : ∀ p, E (P.flipPoint p) ↔ E p)
    {p₀ : Point P.count} (hp₀ : E p₀) {f : Point P.count} (hf : P.IsFrontier A f) (hfE : ¬ E f)
    (hjoin : ∀ p q, A p → A q → (E p ↔ E q) →
      Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (E u ↔ E v)) p q) :
    P.openEuler E = 1 ∧ P.lakeEnds E ≤ 2 + Nat.card {p // E p ∧ C.kind p.1 = .lake ∧
      P.IsRim A p ∧ ∃ q, E q ∧ P.IsFrontier A q} := by
  classical
  have hR := @eqvGen_isPieceStep_split _ P A E
  obtain ⟨hone, htwo⟩ := h.openEuler_split hEA harc hflip hp₀ ⟨hf.1, hfE⟩
    (fun p q hp hq =>
      (hR (hjoin p q (hEA p hp) (hEA q hq) (iff_of_true hp hq))).2.1 hp)
    (fun p q hp hq =>
      (hR (hjoin p q hp.1 hq.1 (iff_of_false hp.2 hq.2))).2.2 hp)
    ⟨f, hf.1, hfE, .inl hf.2⟩
  refine ⟨hone, ?_⟩
  let J := fun a b => A a ∧ A b ∧ (b = P.flipPoint a ∨ b = P.gluePoint a)
  let T := {x // E x ∧ A (P.gluePoint x) ∧ ¬ E (P.gluePoint x) ∧
    ∃ z, A z ∧ (¬ A (P.gluePoint z) ∨ P.gluePoint z = z) ∧ Relation.EqvGen J x z}
  have hT : Nat.card T ≤ 2 := by
    by_contra hlt
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := T)
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega)
    exact htwo (fun i => (e i).1) (Subtype.val_injective.comp e.injective) fun i => (e i).2
  let cross : {p // E p} → {p // E p} := fun p =>
    if hp : E (P.gluePoint p.1) then ⟨P.gluePoint p.1, hp⟩ else p
  have hcross : Function.Involutive cross := fun p => by
    by_cases hp : E (P.gluePoint p.1)
    · simp [cross, hp, P.gluePoint_gluePoint, p.2]
    · simp [cross, hp]
  let b' : Perm {p // E p} := P.flipPoint.subtypePerm (p := fun x => x ∈ {p | E p}) hflip
  let g' : Perm {p // E p} := hcross.toPerm cross
  have hg' : ∀ p, (g' p).1 = if E (P.gluePoint p.1) then P.gluePoint p.1 else p.1 := fun p => by
    show (cross p).1 = _
    by_cases hp : E (P.gluePoint p.1) <;> simp [cross, hp]
  have hb'b' : ∀ p, b' (b' p) = p := fun p => Subtype.ext (P.flipPoint_flipPoint p.1)
  have hg'g' : ∀ p, g' (g' p) = p := hcross
  have hb'ne : ∀ p, b' p ≠ p := fun p e => P.flipPoint_ne p.1 (congrArg Subtype.val e)
  let far : {p // E p} → {p // E p} := chainEnd b' g' hb'b' hb'ne hg'g'
  have hfar : Function.Involutive far := chainEnd_chainEnd hb'b' hb'ne hg'g'
  have hle : circleSetoid b' g' ≤ (Relation.EqvGen.setoid J).comap Subtype.val :=
    circleSetoid_le (fun p => .rel _ _ ⟨hEA _ p.2, hEA _ ((hflip _).2 p.2), .inl rfl⟩) fun p => by
      show Relation.EqvGen J p.1 (g' p).1
      rw [hg']
      split_ifs with hp
      exacts [.rel _ _ ⟨hEA _ p.2, hEA _ hp, .inr rfl⟩, .refl _]
  have hleP : circleSetoid b' g' ≤ (circleSetoid P.flipPoint P.gluePoint).comap Subtype.val :=
    circleSetoid_le (fun p => circleSetoid_left P.flipPoint P.gluePoint p.1) fun p => by
      show circleSetoid P.flipPoint P.gluePoint p.1 (g' p).1
      rw [hg']
      split_ifs
      exacts [circleSetoid_right P.flipPoint P.gluePoint _, Setoid.refl' _ _]
  have hend := chainEnd_lake hflip hg' hb'b' hb'ne hg'g'
  let K := {p // E p ∧ C.kind p.1 = .lake ∧ P.IsRim A p ∧ ∃ q, E q ∧ P.IsFrontier A q}
  let F : {p // E p ∧ C.kind p.1 = .lake ∧ P.IsRim E p} → T ⊕ K := fun p =>
    let y := far ⟨p.1, p.2.1⟩
    have hy := hend ⟨p.1, p.2.1⟩ p.2.2.1 p.2.2.2
    if hA : A (P.gluePoint y.1) then
      .inl ⟨y.1, y.2, hA, hy.2.1, p.1, hEA _ p.2.1,
        .inr (P.gluePoint_eq_self (by rw [p.2.2.1]; decide)), .symm _ _ (hle hy.2.2)⟩
    else .inr ⟨p.1, p.2.1, p.2.2.1,
      (isRim_congr (hleP hy.2.2)).2 (IsFrontier.isRim ⟨hEA _ y.2, hA⟩),
      y.1, y.2, hEA _ y.2, hA⟩
  have hF : Function.Injective F := by
    intro p q e
    simp only [F] at e
    by_cases h₁ : A (P.gluePoint (far ⟨p.1, p.2.1⟩).1) <;>
      by_cases h₂ : A (P.gluePoint (far ⟨q.1, q.2.1⟩).1) <;>
      simp only [dif_pos, dif_neg, h₁, h₂, not_false_eq_true, reduceCtorEq] at e
    · have e' := congrArg (fun u : T => u.1) (Sum.inl_injective e)
      have e'' : (⟨p.1, p.2.1⟩ : {p // E p}) = ⟨q.1, q.2.1⟩ :=
        hfar.injective (Subtype.ext e')
      exact Subtype.ext (congrArg (fun u : {p // E p} => u.1) e'')
    · exact Subtype.ext (congrArg (fun u : K => u.1) (Sum.inr_injective e))
  calc P.lakeEnds E ≤ Nat.card (T ⊕ K) := Nat.card_le_card_of_injective F hF
    _ = Nat.card T + Nat.card K := Nat.card_sum
    _ ≤ 2 + Nat.card K := Nat.add_le_add_right hT _

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
