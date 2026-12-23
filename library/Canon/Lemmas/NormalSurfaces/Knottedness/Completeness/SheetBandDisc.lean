/-
An open disc of new lakes on one side of a surface gives a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetCorners
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups

/-!
# Band discs from discs of new lakes

In the cut along a two-sided surface let some new lakes of the upper side be connected and form
an open disc. The curves along them are then connected and have open Euler characteristic one, so
they are a band disc if their frontier runs along strips that are not inward and they have few
ends in the lakes and few marks inside.

## Main results

* `PatternedComplex.Pattern.isBandDisc_of_beside`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- The classes of the points of a union of classes are the classes inside. -/
private theorem card_classes_in {X : Type*} (r : Setoid X) {p p' : X → Prop}
    (h : ∀ x, p x ↔ ∀ y, r x y → p' y) :
    Nat.card (Quotient (r.comap (Subtype.val : {x // p x} → X))) =
      Nat.card {q : Quotient r // ∀ x, Quotient.mk _ x = q → p' x} := by
  refine Nat.card_eq_of_bijective (Quotient.lift
    (fun x => (⟨Quotient.mk _ x.1, fun y hy => (h x.1).1 x.2 y (Quotient.exact hy.symm)⟩ :
      {q : Quotient r // ∀ x, Quotient.mk _ x = q → p' x}))
    fun x y e => Subtype.ext (Quotient.sound e)) ⟨fun x y => ?_, fun q => ?_⟩
  · induction x using Quotient.inductionOn with
    | _ x => induction y using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound (Quotient.exact (congrArg Subtype.val e) :)
  · obtain ⟨q, hq⟩ := q
    induction q using Quotient.inductionOn with
    | _ z =>
      exact ⟨Quotient.mk _ ⟨z, (h z).2 fun y hy => hq y (Quotient.sound (Setoid.symm' r hy))⟩, rfl⟩

variable {X : Type*} [Finite X] {a b : Perm X} {H : X → Prop}

/-- A set closed along the steps of a permutation holds whole cycles. -/
private theorem card_faces_in (ha : ∀ x, H x → H (a x)) :
    Nat.card (Quotient ((Perm.SameCycle.setoid a).comap (Subtype.val : {x // H x} → X))) =
      Nat.card {q : Quotient (Perm.SameCycle.setoid a) // ∀ x, Quotient.mk _ x = q → H x} := by
  refine card_classes_in _ fun x => ⟨fun hx y hy => ?_, fun h => h x (Setoid.refl' _ x)⟩
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hy
  clear hy
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ha _ ih

/-- Pairs of an involution inside a set are half of their points. -/
private theorem two_mul_card_edges_in (hb : ∀ x, b (b x) = x) (hne : ∀ x, H x → b x ≠ x) :
    2 * Nat.card {q : Quotient (Perm.SameCycle.setoid b) // ∀ x, Quotient.mk _ x = q → H x} =
      Nat.card {x // H x ∧ H (b x)} := by
  have hinv : ∀ x, (H (b x) ∧ H (b (b x))) ↔ (H x ∧ H (b x)) := fun x => by rw [hb, and_comm]
  have h := two_mul_card_cycles_of_involutive (X := {x // H x ∧ H (b x)})
    (f := b.subtypePerm hinv)
    (fun x => Subtype.ext (hb x)) fun x e => hne _ x.2.1 (congrArg Subtype.val e)
  rw [card_cycles_subtypePerm] at h
  rw [← h, ← card_classes_in (p := fun x => H x ∧ H (b x)) _ fun x => ⟨fun hx y hy => ?_,
    fun h => ⟨h x (Setoid.refl' _ x),
      h _ ((sameCycle_iff_of_involutive hb).2 (Or.inr rfl))⟩⟩]
  rcases (sameCycle_iff_of_involutive hb).1 hy with rfl | rfl
  exacts [hx.1, hx.2]

/-- A cycle round a vertex is inside when each of its darts and the one across are. -/
private theorem card_vertices_in (ha : ∀ x, H (a x) ↔ H x) :
    Nat.card (Quotient ((Perm.SameCycle.setoid (a * b)).comap (Subtype.val :
      {x // ∀ n, H ((⇑(a * b))^[n] x) ∧ H (b ((⇑(a * b))^[n] x))} → X))) =
      Nat.card {q : Quotient (Perm.SameCycle.setoid (a * b)) //
        ∀ x, Quotient.mk _ x = q → H x} := by
  refine card_classes_in _ fun x => ⟨fun hx y hy => ?_, fun h n => ?_⟩
  · obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hy
    rw [Perm.coe_pow]
    exact (hx n).1
  · have hcyc : ∀ m : ℕ, H ((⇑(a * b))^[m] x) := fun m =>
      h _ ⟨(m : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩
    refine ⟨hcyc n, (ha _).1 ?_⟩
    have := hcyc (n + 1)
    rwa [Function.iterate_succ_apply'] at this

open scoped Classical in
/-- **An open disc of new lakes on the upper side is a band disc**: its curves, if they have a
frontier, along strips that are not inward, and few ends in the lakes and marks inside. -/
theorem isBandDisc_of_beside (hs : P.IsCoorientation s) {G : Finset (Fin (C.cut P).size)}
    (hG : ∀ d ∈ G, ∃ q, s q = false ∧ cutEquiv P (.beside q) = d)
    (hnext : ∀ d ∈ G, (C.cut P).next d ∈ G)
    (hconn : ∀ d ∈ G, ∀ e ∈ G, Relation.EqvGen
      (fun x y => x ∈ G ∧ y ∈ G ∧ (y = (C.cut P).next x ∨ y = (C.cut P).boundaryMate x)) d e)
    (heuler : 2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
          (Subtype.val : {d // d ∈ G} → Fin (C.cut P).size))) +
        2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).turn).comap (Subtype.val :
          {d // ∀ n, (⇑(C.cut P).turn)^[n] d ∈ G ∧
            (C.cut P).boundaryMate ((⇑(C.cut P).turn)^[n] d) ∈ G} → Fin (C.cut P).size))) =
      Nat.card {d // d ∈ G ∧ (C.cut P).boundaryMate d ∈ G} + 2)
    {A : Point P.count → Prop}
    (hA : ∀ p, A p ↔ cutEquiv P (.beside (if s p then P.arc p else p)) ∈ G)
    (hfr : ∃ p, P.IsFrontier A p)
    (hside : ∀ p, P.IsFrontier A p →
      P.IsStrip (P.upperGap s p) ∧ ¬ P.IsInwardGap s (P.upperGap s p))
    (hcross : P.lakeEnds A + P.innerMarks A ≤ 3) : P.IsBandDisc s A := by
  let a : Perm (Fin (C.cut P).size) := (C.cut P).next
  let b : Perm (Fin (C.cut P).size) := (C.cut P).boundaryMate
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  let φ : Fin (C.cut P).size → Point P.count := fun d =>
    if h : ∃ q, s q = false ∧ cutEquiv P (.beside q) = d then h.choose else hfr.choose
  have hφs : ∀ d ∈ G, s (φ d) = false ∧ bd (φ d) = d := fun d hd => by
    simp only [φ, dif_pos (hG d hd)]
    exact (hG d hd).choose_spec
  have hbd : ∀ {p q}, bd p = bd q → p = q := fun e =>
    CutDart.beside.inj ((cutEquiv P).injective e)
  have hb : ∀ d, b (b d) = d := fun d => boundaryMate_boundaryMate d
  -- the curves
  have harc : ∀ p, A (P.arc p) ↔ A p := fun p => by
    rw [hA, hA]
    cases h : s p <;> simp [h, hs.arc, P.arc_arc]
  have hlow : ∀ p, s p = false → (A p ↔ bd p ∈ G) := fun p hp => by
    rw [hA]
    simp [bd, hp]
  have hφA : ∀ d ∈ G, A (φ d) := fun d hd =>
    (hlow _ (hφs d hd).1).2 (by rw [(hφs d hd).2]; exact hd)
  have hGa : ∀ d, a d ∈ G ↔ d ∈ G := fun d => by
    refine ⟨fun h => ?_, hnext d⟩
    have hpow : ∀ n : ℕ, (a ^ n) (a d) ∈ G := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hnext _ ih
    have := hpow (orderOf a - 1)
    rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one,
      Perm.one_apply] at this
  have hnx : ∀ p, a (bd p) = bd (P.arc (P.flipPoint p)) := fun p => cut_next P _
  have hflip : ∀ p, A (P.flipPoint p) ↔ A p := fun p => by
    have key : ∀ q, s q = false → (A (P.flipPoint q) ↔ A q) := fun q hq => by
      rw [← harc (P.flipPoint q), hlow _ (by rw [hs.arc, hs.flip, hq]; rfl), ← hnx, hGa,
        ← hlow q hq]
    cases hp : s p
    · exact key p hp
    · simpa only [P.flipPoint_flipPoint] using
        (key (P.flipPoint p) (by rw [hs.flip, hp]; rfl)).symm
  have hφ : ∀ p, (A p ∧ s p = false) ↔ ∃ d, d ∈ G ∧ φ d = p := fun p =>
    ⟨fun h => ⟨bd p, (hlow p h.2).1 h.1, hbd (hφs _ ((hlow p h.2).1 h.1)).2⟩,
      fun ⟨d, hd, e⟩ => e ▸ ⟨hφA d hd, (hφs d hd).1⟩⟩
  have hinj : ∀ d e, d ∈ G → e ∈ G → φ d = φ e → d = e := fun d e hd he h => by
    rw [← (hφs d hd).2, ← (hφs e he).2, h]
  have hφa : ∀ d, d ∈ G → φ (a d) = P.arc (P.flipPoint (φ d)) := fun d hd =>
    hbd ((hφs _ ((hGa d).2 hd)).2.trans (by rw [← hnx, (hφs d hd).2]))
  have hmate : ∀ d, d ∈ G → C.kind (φ d).1 = .glued →
      b d = bd (P.gluePoint (P.arc (φ d))) := fun d hd hk => by
    conv_lhs => rw [← (hφs d hd).2]
    simp only [b, bd, boundaryMate_beside, if_pos hk]
  have hφb : ∀ d, d ∈ G → b d ∈ G →
      C.kind (φ d).1 = .glued ∧ φ (b d) = P.gluePoint (P.arc (φ d)) := fun d hd hbd' => by
    by_cases hk : C.kind (φ d).1 = .glued
    · exact ⟨hk, hbd ((hφs _ hbd').2.trans (hmate d hd hk))⟩
    · obtain ⟨q, -, hq⟩ := hG _ hbd'
      have e : b d = cutEquiv P (.along (φ d)) := by
        conv_lhs => rw [← (hφs d hd).2]
        simp only [b, bd, boundaryMate_beside, if_neg hk]
      exact absurd ((cutEquiv P).injective (hq.trans e)) (by simp)
  have hout : ∀ d, d ∈ G → b d ∉ G → C.kind (φ d).1 = .glued → ¬ A (P.gluePoint (φ d)) := by
    intro d hd hbd' hk h
    refine hbd' ?_
    rw [hmate d hd hk, ← hlow _ (by
      rw [hs.glue _ ((P.kind_arc _).trans hk), hs.arc, (hφs d hd).1]; rfl), ← P.arc_gluePoint,
      harc]
    exact h
  -- the counts
  have hF := card_faces_in (a := a) (H := (· ∈ G)) hnext
  have hE := two_mul_card_edges_in (b := b) (H := (· ∈ G)) hb fun d hd => by
    obtain ⟨q, -, hq⟩ := hG d hd
    exact boundaryMate_ne (by rw [← hq, cut_kind]; simp [cutKind])
  have hV := card_vertices_in (a := a) (b := b) (H := (· ∈ G)) hGa
  change 2 * _ + 2 * Nat.card (Quotient ((Perm.SameCycle.setoid (a * b)).comap (Subtype.val :
    {d // ∀ n, (⇑(a * b))^[n] d ∈ G ∧ b ((⇑(a * b))^[n] d) ∈ G} → Fin (C.cut P).size))) =
      _ at heuler
  rw [hF, hV, ← hE] at heuler
  have hopen : P.openEuler A = 1 := by
    rw [openEuler_eq_card_faces (a := a) (b := b) (H := fun d => d ∈ G) (c := false) hb hs harc
      hflip hGa hφ hinj hφa hφb hout]
    omega
  obtain ⟨p₀, hp₀⟩ := hfr
  refine ⟨harc, hflip, ⟨p₀, hp₀⟩, fun p q hp hq => ?_, hopen, fun p hp => (hside p hp).1,
    fun p q hp _ he => eq_of_upperGap_eq_of_isFrontier hs hflip (fun r hr => (hside r hr).2) hp he,
    hcross⟩
  refine isPieceStep_of_faceDisc (a := a) (b := b) (H := fun d => d ∈ G) (c := false) hs harc
    hflip hGa (fun d e hd he => ?_) hφ hφa hφb hp hq
  exact Relation.EqvGen.mono (fun x y h => ⟨iff_of_true h.1 h.2.1, h.2.2⟩) _ _ (hconn d hd e he)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
