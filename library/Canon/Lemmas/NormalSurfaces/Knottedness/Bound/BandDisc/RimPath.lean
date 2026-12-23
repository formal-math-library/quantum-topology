/-
The frontier of a band disc is one path.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Piece

/-!
# The frontier of a band disc

The boundary of the piece cut out by a band disc is one circle, and it has at most three points
where it passes between the lakes and the frontier. A stretch of frontier that is not the whole
circle has two of them, so there is at most one stretch: any two frontier sides are joined along
the rim without passing a lake side.

## Main definitions

* `PatternedComplex.Pattern.IsRimStep`: one step along the frontier or round a point of the rim.

## Main results

* `PatternedComplex.Pattern.IsCutBandDisc.eqvGen_rimStep`: the frontier is one path.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} (P : C.Pattern) (A I : Point P.count → Prop)

/-- One step along a frontier side, or round a point of the rim across the sides kept. -/
def IsRimStep (p q : Point P.count) : Prop :=
  A p ∧ P.IsCutRim A I p ∧ (q = P.flipPoint p ∨ (¬ I p ∧ q = P.arc p) ∨
    (I p ∧ C.kind p.1 = .glued ∧ q = P.gluePoint p))

variable {P A I} {s : Point P.count → Bool}

/-- Round a point of the piece its rim steps lead everywhere. -/
private theorem eqvGen_of_circleSetoid (h : P.IsCutBandDisc s A I) {u v : {p // A p}}
    (huv : circleSetoid h.pieceFlip h.pieceCross u v) :
    (P.IsCutRim A I u.1 ↔ P.IsCutRim A I v.1) ∧
      (P.IsCutRim A I u.1 → Relation.EqvGen (P.IsRimStep A I) u.1 v.1) := by
  induction huv with
  | rel u v e =>
    rcases e with rfl | rfl
    · exact ⟨isCutRim_congr (circleSetoid_left _ _ u.1),
        fun hu => .rel _ _ ⟨u.2, hu, Or.inl rfl⟩⟩
    · rw [h.coe_pieceCross]
      by_cases hI : I u.1
      · by_cases hk : C.kind u.1.1 = .glued
        · simp only [pieceGlue, hI, if_true]
          exact ⟨isCutRim_congr (circleSetoid_right _ _ u.1),
            fun hu => .rel _ _ ⟨u.2, hu, Or.inr (Or.inr ⟨hI, hk, rfl⟩)⟩⟩
        · rw [pieceGlue, if_pos hI, P.gluePoint_eq_self hk]
          exact ⟨Iff.rfl, fun _ => .refl _⟩
      · rw [pieceGlue, if_neg hI]
        exact ⟨Iff.rfl, fun _ => .refl _⟩
  | refl u => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun hv => .symm _ _ (ih.2 (ih.1.2 hv))⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hu => .trans _ _ _ (ih.2 hu) (ih'.2 (ih.1.1 hu))⟩

/-- A stretch of frontier that misses a rim point of the boundary passes a lake side. -/
private theorem exists_inner_of_not_circleSetoid (h : P.IsCutBandDisc s A I)
    {τ η : Perm {x : {p // A p} // h.pieceCross x = x}}
    (hη : ∀ x, ¬ I x.1.1 → (η x).1 = h.pieceArc x.1)
    (hτ : ∀ x y, y ≠ x → circleSetoid h.pieceFlip h.pieceCross x.1 y.1 → y = τ x)
    {x y : {x : {p // A p} // h.pieceCross x = x}} (hxy : ¬ circleSetoid τ η x y) :
    ∃ z, circleSetoid τ η x z ∧ I z.1.1 := by
  have hS := h.isBorderedSurface_piece
  by_contra hnone
  push Not at hnone
  let R : {p // A p} → Prop := fun u => ∃ hu, circleSetoid τ η x ⟨u, hu⟩
  have hclosed : ∀ u v, boundarySetoid h.pieceArc h.pieceFlip h.pieceCross u v →
      (R u ↔ R v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | hc⟩ := huv
      · constructor
        · rintro ⟨_, hpu⟩
          refine ⟨hv, Setoid.trans' _ hpu ?_⟩
          have := circleSetoid_right τ η ⟨u, hu⟩
          rwa [show η ⟨u, hu⟩ = ⟨h.pieceArc u, hv⟩ from
            Subtype.ext (hη _ (hnone _ hpu))] at this
        · rintro ⟨_, hpv⟩
          refine ⟨hu, Setoid.trans' _ hpv ?_⟩
          have := circleSetoid_right τ η ⟨h.pieceArc u, hv⟩
          rwa [show η ⟨h.pieceArc u, hv⟩ = ⟨u, hu⟩ from
            Subtype.ext ((hη _ (hnone _ hpv)).trans (hS.invol₀ u))] at this
      · have huv : circleSetoid τ η (⟨u, hu⟩ : {x // h.pieceCross x = x}) ⟨v, hv⟩ := by
          by_cases he : (⟨v, hv⟩ : {x // h.pieceCross x = x}) = ⟨u, hu⟩
          · rw [he]
          · rw [hτ ⟨u, hu⟩ ⟨v, hv⟩ he hc]
            exact circleSetoid_left τ η _
        exact ⟨fun ⟨_, hpu⟩ => ⟨hv, Setoid.trans' _ hpu huv⟩,
          fun ⟨_, hpv⟩ => ⟨hu, Setoid.trans' _ hpv (Setoid.symm' _ huv)⟩⟩
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  obtain ⟨_, hpy⟩ := (hclosed _ _ (hS.boundarySetoid_of_eulerChar_eq_one h.isConnected_piece
    h.eulerChar_piece x.2 y.2)).1 ⟨_, Setoid.refl' _ _⟩
  exact hxy hpy

/-- The rim does not pass between the lakes and the frontier at four points. -/
private theorem false_of_four_crossings (h : P.IsCutBandDisc s A I)
    {z w z' w' : {x : {p // A p} // h.pieceCross x = x}} (h₁ : z ≠ z') (h₂ : z ≠ w')
    (h₃ : w ≠ z') (h₄ : w ≠ w') (h₅ : z ≠ w) (h₆ : z' ≠ w')
    (hc : ∀ x, x = z ∨ x = w ∨ x = z' ∨ x = w' →
      C.kind x.1.1.1 = .lake ∧ I x.1.1 ∧ P.IsCutRim A I x.1.1) : False := by
  classical
  let g : Bool × Bool → {x : {p // A p} // h.pieceCross x = x} :=
    fun b => if b.1 then if b.2 then z else w else if b.2 then z' else w'
  have hg : ∀ b, C.kind (g b).1.1.1 = .lake ∧ I (g b).1.1 ∧ P.IsCutRim A I (g b).1.1 := fun b =>
    hc _ (by rcases b with ⟨_ | _, _ | _⟩ <;> simp [g])
  have hinj : Function.Injective g := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hij
    all_goals simp only [g, if_true, if_false, Bool.false_eq_true] at hij
    all_goals first
      | rfl
      | exact absurd hij (by assumption)
      | exact absurd hij.symm (by assumption)
  have hcard := Nat.card_le_card_of_injective
    (fun b => (⟨(g b).1.1, (g b).1.2, hg b⟩ :
      {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p}))
    fun b c hbc => hinj (Subtype.ext (Subtype.ext (congrArg (fun x => x.1) hbc)))
  rw [Nat.card_eq_fintype_card (α := Bool × Bool), Fintype.card_prod, Fintype.card_bool] at hcard
  have := h.crossings_le
  omega

/-- **The frontier is one path.** Any two frontier points are joined by steps along frontier
sides and round points of the rim. -/
theorem IsCutBandDisc.eqvGen_rimStep (h : P.IsCutBandDisc s A I) {p q : Point P.count}
    (hp : A p ∧ ¬ I p) (hq : A q ∧ ¬ I q) : Relation.EqvGen (P.IsRimStep A I) p q := by
  classical
  have hS := h.isBorderedSurface_piece
  set r₀ := h.pieceArc with hr₀
  set r₁ := h.pieceFlip with hr₁
  set r₂ := h.pieceCross with hr₂
  let B := {x : {p // A p} // r₂ x = x}
  have hother : ∀ x : B, ∃ y : B, (y ≠ x ∧ circleSetoid r₁ r₂ x.1 y.1) ∧
      ∀ z : B, z ≠ x → circleSetoid r₁ r₂ x.1 z.1 → z = y := fun x => by
    obtain ⟨y, ⟨hne, hy, hxy⟩, hu⟩ := existsUnique_other_fixed hS.invol₁ hS.ne₁ hS.invol₂ x.2
    exact ⟨⟨y, hy⟩, ⟨fun e => hne (congrArg Subtype.val e), hxy⟩, fun z hz hxz =>
      Subtype.ext (hu z.1 ⟨fun e => hz (Subtype.ext e), z.2, hxz⟩)⟩
  choose T hT hTu using hother
  have hTT : ∀ x, T (T x) = x := fun x =>
    (hTu (T x) x (hT x).1.symm (Setoid.symm' _ (hT x).2)).symm
  let e : B → B := fun x => if I x.1.1 then x else ⟨r₀ x.1, hS.fixed_apply₀ x.2⟩
  have hee : ∀ x, e (e x) = x := fun x => by
    by_cases hI : I x.1.1
    · simp only [e, if_pos hI]
    · have hI' : ¬ I (r₀ x.1).1 := fun hc => hI ((h.side_arc _).1 hc)
      simp only [e, if_neg hI, if_neg hI']
      exact Subtype.ext (hS.invol₀ x.1)
  let τ : Perm B := Function.Involutive.toPerm T hTT
  let η : Perm B := Function.Involutive.toPerm e hee
  have hη : ∀ x, η x = x ↔ I x.1.1 := fun x => by
    refine ⟨fun he => by_contra fun hI => hS.ne₀ x.1 ?_, fun hI => if_pos hI⟩
    have he' : e x = x := he
    simp only [e, if_neg hI] at he'
    exact congrArg Subtype.val he'
  have hstep : ∀ x y : B, circleSetoid τ η x y → (P.IsCutRim A I x.1.1 ↔ P.IsCutRim A I y.1.1) ∧
      (P.IsCutRim A I x.1.1 → Relation.EqvGen (P.IsRimStep A I) x.1.1 y.1.1) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact eqvGen_of_circleSetoid h (hT x).2
      · show (_ ↔ P.IsCutRim A I (e x).1.1) ∧
          (_ → Relation.EqvGen (P.IsRimStep A I) _ (e x).1.1)
        by_cases hI : I x.1.1
        · rw [show e x = x from if_pos hI]
          exact ⟨Iff.rfl, fun _ => .refl _⟩
        · simp only [e, if_neg hI]
          exact ⟨iff_of_true ⟨_, Setoid.refl' _ _, x.1.2, hI⟩
              ⟨_, Setoid.refl' _ _, (r₀ x.1).2, fun hc => hI ((h.side_arc _).1 hc)⟩,
            fun hx => .rel _ _ ⟨x.1.2, hx, Or.inr (Or.inl ⟨hI, rfl⟩)⟩⟩
    | refl x => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => .symm _ _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => .trans _ _ _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩
  let mk : ∀ p, A p ∧ ¬ I p → B := fun p hp =>
    ⟨⟨p, hp.1⟩, (h.pieceCross_eq_self_iff _).2 (Or.inl hp.2)⟩
  have hrim : ∀ p hp, P.IsCutRim A I (mk p hp).1.1 := fun p hp =>
    ⟨p, Setoid.refl' _ p, hp.1, hp.2⟩
  suffices hpq : circleSetoid τ η (mk p hp) (mk q hq) from (hstep _ _ hpq).2 (hrim p hp)
  by_contra hne
  have hlake : ∀ p hp (y : B), ¬ circleSetoid τ η (mk p hp) y →
      ∃ z, circleSetoid τ η (mk p hp) z ∧ I z.1.1 := fun p hp y =>
    exists_inner_of_not_circleSetoid h
      (fun x hI => (congrArg Subtype.val (if_neg hI) :))
      fun x z hne hxz => hTu x z hne hxz
  have hends : ∀ p hp (y : B), ¬ circleSetoid τ η (mk p hp) y → ∃ z w : B, z ≠ w ∧
      ∀ x, x = z ∨ x = w → circleSetoid τ η (mk p hp) x ∧
        C.kind x.1.1.1 = .lake ∧ I x.1.1 ∧ P.IsCutRim A I x.1.1 := by
    intro p hp y hy
    obtain ⟨z, hpz, hz⟩ := hlake p hp y hy
    obtain ⟨w, ⟨hwz, hw, hzw⟩, -⟩ := existsUnique_other_fixed (a := τ) (b := η) hTT
      (fun x => (hT x).1) hee ((hη z).2 hz)
    refine ⟨z, w, hwz.symm, fun x hx => ?_⟩
    have hxI : circleSetoid τ η (mk p hp) x ∧ I x.1.1 := by
      rcases hx with rfl | rfl
      · exact ⟨hpz, hz⟩
      · exact ⟨Setoid.trans' _ hpz hzw, (hη x).1 hw⟩
    exact ⟨hxI.1, ((h.pieceCross_eq_self_iff x.1).1 x.2).resolve_left (not_not_intro hxI.2),
      hxI.2, (hstep _ _ hxI.1).1.1 (hrim p hp)⟩
  obtain ⟨z, w, hzw, hP⟩ := hends p hp _ hne
  obtain ⟨z', w', hzw', hQ⟩ := hends q hq (mk p hp) fun e => hne (Setoid.symm' _ e)
  have hdis : ∀ x x', x = z ∨ x = w → x' = z' ∨ x' = w' → x ≠ x' := fun x x' hx hx' e =>
    hne (Setoid.trans' _ (hP x hx).1 (Setoid.symm' _ (e ▸ (hQ x' hx').1)))
  exact false_of_four_crossings h (hdis z z' (.inl rfl) (.inl rfl))
    (hdis z w' (.inl rfl) (.inr rfl)) (hdis w z' (.inr rfl) (.inl rfl))
    (hdis w w' (.inr rfl) (.inr rfl))
    hzw hzw'
    fun x hx => by
      rcases hx with hx | hx | hx | hx
      exacts [(hP x (.inl hx)).2, (hP x (.inr hx)).2, (hQ x (.inl hx)).2, (hQ x (.inr hx)).2]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
