/-
The lake sides of an open disc with few crossings.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.OpenCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Piece

/-!
# The lake sides of an open disc with few crossings

Let a set of whole curves be an open disc that crosses the lakes and the marks inside it at most
three times, as end balls and band discs do. Follow its sides in the lakes, on from one to the next
through unmarked inner points. As an open disc has one boundary circle, such a run does not close
up, and as few marks are crossed inside it comes to the rim. So without two ends on the rim the
disc does not meet the lakes, and without inner marks the two ends are joined by such a run.

## Main definitions

* `PatternedComplex.Pattern.IsLakeStep`: along a lake side, or on at an unmarked inner point.

## Main results

* `PatternedComplex.Pattern.exists_rim_of_lake`: each lake side leads to the rim.
* `PatternedComplex.Pattern.eqvGen_lakeStep_of_innerMarks_eq_zero`: the two ends are joined.
* `PatternedComplex.Pattern.even_lakeEnds`: the lake ends are evenly many.
* `PatternedComplex.Pattern.lakeEnds_eq_zero_or_two`: none or two lake ends.
* `PatternedComplex.Pattern.kind_ne_lake_of_lakeEnds_lt`: without two, no lake sides at all.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {U : Point P.count → Prop}

/-- One step in the lake sides of a set of curves: along a side, or on at an unmarked point that
is not on the rim. -/
def IsLakeStep (P : C.Pattern) (U : Point P.count → Prop) (x y : Point P.count) : Prop :=
  U x ∧ U y ∧ C.kind x.1 = .lake ∧ C.kind y.1 = .lake ∧
    (y = P.arc x ∨
      (circleSetoid P.flipPoint P.gluePoint x y ∧ ¬ P.IsRim U x ∧ C.mark x.1 = false))

/-- The members of a closed set come in pairs. -/
private theorem even_card_of_involution {X : Type*} [Finite X] {T : X → Prop} (f : X → X)
    (hinv : ∀ x, f (f x) = x) (hf : ∀ x, T x → T (f x) ∧ f x ≠ x) :
    Even (Nat.card {x // T x}) := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Equiv.Perm.even_card_of_involutive (fun x _ => hinv x)
    (fun x hx => (hf x (by simpa using hx)).2) fun x hx => by
      simpa using (hf x (by simpa using hx)).1

/-- The other lake point at a point of the surface. -/
private noncomputable def lakePartner (P : C.Pattern) (p : Point P.count) : Point P.count :=
  chainEnd P.flipPoint P.gluePoint P.flipPoint_flipPoint P.flipPoint_ne P.gluePoint_gluePoint p

/-- Going to the other lake point twice returns. -/
private theorem lakePartner_lakePartner (p : Point P.count) : lakePartner P (lakePartner P p) = p :=
  chainEnd_chainEnd _ _ _ p

/-- The other lake point is another one of the same point, with the same mark. -/
private theorem lakePartner_spec {p : Point P.count} (hp : C.kind p.1 = .lake) :
    lakePartner P p ≠ p ∧ C.kind (lakePartner P p).1 = .lake ∧
      circleSetoid P.flipPoint P.gluePoint p (lakePartner P p) ∧
      C.mark (lakePartner P p).1 = C.mark p.1 ∧
      ∀ q, C.kind q.1 = .lake → circleSetoid P.flipPoint P.gluePoint p q →
        q = p ∨ q = lakePartner P p := by
  have hfix : ∀ {q : Point P.count}, C.kind q.1 = .lake → P.gluePoint q = q :=
    fun hq => P.gluePoint_eq_self (by rw [hq]; decide)
  have hg := apply_chainEnd (f := P.flipPoint) (g := P.gluePoint) P.flipPoint_flipPoint
    P.flipPoint_ne P.gluePoint_gluePoint (hfix hp)
  have hc := circleSetoid_chainEnd (f := P.flipPoint) (g := P.gluePoint) P.flipPoint_flipPoint
    P.flipPoint_ne P.gluePoint_gluePoint (hfix hp)
  refine ⟨chainEnd_ne _ _ _ (hfix hp), ?_, hc, ?_,
    fun q hq h => eq_or_eq_chainEnd _ _ _ (hfix hp) (hfix hq) h⟩
  · cases hk : C.kind (lakePartner P p).1 with
    | lake => rfl
    | glued =>
      exact absurd (by rw [← P.fst_gluePoint]; exact congrArg Sigma.fst hg)
        ((C.glue_ne_iff (lakePartner P p).1).2 hk)
    | cap =>
      have := P.count_eq_zero_of_cap _ hk
      have := (lakePartner P p).2.2
      omega
  · exact (circleSetoid_le (r := Setoid.ker fun q : Point P.count => C.mark q.1)
      (fun q => by show C.mark q.1 = C.mark (P.flipPoint q).1; rw [fst_flipPoint, C.mark_flip])
      (fun q => by show C.mark q.1 = C.mark (P.gluePoint q).1; rw [fst_gluePoint, C.mark_glue])
      hc).symm

/-- The other lake point of an inner point is inner. -/
private theorem inner_lakePartner {p : Point P.count} (hp : C.kind p.1 = .lake)
    (hU : U p) (hr : ¬ P.IsRim U p) : U (lakePartner P p) ∧ ¬ P.IsRim U (lakePartner P p) :=
  ⟨((isInner_or_isRim hU).resolve_right hr) _ (lakePartner_spec hp).2.2.1,
    fun e => hr ((isRim_congr (lakePartner_spec hp).2.2.1).2 e)⟩

/-- A set of lake points of the disc closed along the sides and on at unmarked inner points has
evenly many points on the rim or with a mark. -/
private theorem even_card_stops {T : Point P.count → Prop}
    (hT : ∀ p, T p → U p ∧ C.kind p.1 = .lake) (harc : ∀ p, T p → T (P.arc p))
    (hplain : ∀ p, T p → ¬ P.IsRim U p → C.mark p.1 = false → T (lakePartner P p)) :
    Even (Nat.card {p // T p ∧ (P.IsRim U p ∨ C.mark p.1 = true)}) := by
  have hall : Even (Nat.card {p // T p}) :=
    even_card_of_involution P.arc P.arc_arc fun p hp => ⟨harc p hp, P.arc_ne p⟩
  have hrest : Even (Nat.card {p // T p ∧ ¬ (P.IsRim U p ∨ C.mark p.1 = true)}) :=
    even_card_of_involution (lakePartner P) lakePartner_lakePartner fun p ⟨hp, hns⟩ => by
      rw [not_or, Bool.not_eq_true] at hns
      obtain ⟨hne, -, -, hm, -⟩ := lakePartner_spec (hT p hp).2
      refine ⟨⟨hplain p hp hns.1 hns.2, ?_⟩, hne⟩
      rw [not_or, Bool.not_eq_true, hm]
      exact ⟨(inner_lakePartner (hT p hp).2 (hT p hp).1 hns.1).2, hns.2⟩
  classical
  have hadd : Nat.card {p // T p} = Nat.card {p // T p ∧ (P.IsRim U p ∨ C.mark p.1 = true)} +
      Nat.card {p // T p ∧ ¬ (P.IsRim U p ∨ C.mark p.1 = true)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter]
    exact (Finset.card_filter_add_card_filter_not _).symm
  rw [hadd] at hall
  exact (Nat.even_add.1 hall).2 hrest

/-- The marked inner lake points are evenly many. -/
private theorem even_card_inner :
    Even (Nat.card {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p}) :=
  even_card_of_involution (lakePartner P) lakePartner_lakePartner fun p ⟨hU, hk, hm, hi⟩ => by
    obtain ⟨hne, hk', hc, hm', -⟩ := lakePartner_spec hk
    exact ⟨⟨hi _ hc, hk', hm'.trans hm, fun q hq => hi q (Setoid.trans' _ hc hq)⟩, hne⟩

variable (harc : ∀ p, U (P.arc p) ↔ U p) (hflip : ∀ p, U (P.flipPoint p) ↔ U p)
  (hconn : ∀ p q, U p → U q → Relation.EqvGen (P.IsPieceStep U) p q)
  (hfr : ∃ p, P.IsFrontier U p) (hone : P.openEuler U = 1)
  (hfew : P.lakeEnds U + P.innerMarks U ≤ 3)

include harc in
/-- **The lake ends of a set of whole curves are evenly many.** -/
theorem even_lakeEnds : Even (P.lakeEnds U) := by
  have h₁ : Even (Nat.card {p // (U p ∧ C.kind p.1 = .lake) ∧
      (P.IsRim U p ∨ C.mark p.1 = true)}) :=
    even_card_stops (fun p e => e) (fun p e => ⟨(harc p).2 e.1, by rw [P.kind_arc, e.2]⟩)
      fun p e hr _ => ⟨(inner_lakePartner e.2 e.1 hr).1, (lakePartner_spec e.2).2.1⟩
  classical
  have hadd : Nat.card {p // (U p ∧ C.kind p.1 = .lake) ∧ (P.IsRim U p ∨ C.mark p.1 = true)} =
      P.lakeEnds U +
        Nat.card {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p} := by
    simp only [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun p _ h₁ h₂ => h₂.2.2.2.not_isRim h₁.2.2)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun ⟨⟨hU, hk⟩, e⟩ => ?_, ?_⟩
    · rcases isInner_or_isRim (P := P) hU with hi | hr
      · exact Or.inr ⟨hU, hk, e.resolve_left hi.not_isRim, hi⟩
      · exact Or.inl ⟨hU, hk, hr⟩
    · rintro (⟨hU, hk, hr⟩ | ⟨hU, hk, hm, -⟩)
      exacts [⟨⟨hU, hk⟩, Or.inl hr⟩, ⟨⟨hU, hk⟩, Or.inr hm⟩]
  rw [hadd] at h₁
  exact (Nat.even_add.1 h₁).2 even_card_inner

include harc hfew in
/-- **The disc has no lake end or two.** -/
theorem lakeEnds_eq_zero_or_two : P.lakeEnds U = 0 ∨ P.lakeEnds U = 2 := by
  have h₂ := Nat.even_iff.1 (even_lakeEnds (P := P) harc)
  have h₃ := hfew
  omega

include harc hflip hconn hfr hone hfew in
/-- **Without two ends the disc does not meet the lakes.** -/
theorem kind_ne_lake_of_lakeEnds_lt (hlt : P.lakeEnds U < 2) {p : Point P.count} (hp : U p) :
    C.kind p.1 ≠ .lake := fun hk => by
  have hzero : Nat.card {p // U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p} = 0 := by
    have := lakeEnds_eq_zero_or_two harc hfew
    unfold lakeEnds at this hlt
    omega
  have hinner : ∀ q, U q ∧ C.kind q.1 = .lake → P.IsInner U q := fun q hq =>
    (isInner_or_isRim hq.1).resolve_right fun hr =>
      ((Nat.card_eq_zero.1 hzero).resolve_right (not_infinite_iff_finite.2 inferInstance)).false
        ⟨q, hq.1, hq.2, hr⟩
  refine not_closedBoundary harc hflip hconn hfr hone
    (S := fun q => U q ∧ C.kind q.1 = .lake) (fun q e => e)
    (fun q e => ⟨(harc q).2 e.1, by rw [P.kind_arc, e.2]⟩)
    (fun q r e hqr => ⟨fun hf => ?_, fun hr => ⟨hinner q e r hqr, hr⟩⟩) p ⟨hp, hk⟩
  exact hf.2 (hinner q e _ (Setoid.trans' _ hqr (circleSetoid_right _ _ r)))

include harc in
/-- The lake sides reached by lake steps. -/
private theorem lakeClass {p : Point P.count} (hp : U p) (hk : C.kind p.1 = .lake) :
    (∀ q, Relation.EqvGen (P.IsLakeStep U) p q → U q ∧ C.kind q.1 = .lake) ∧
      (∀ q, Relation.EqvGen (P.IsLakeStep U) p q →
        Relation.EqvGen (P.IsLakeStep U) p (P.arc q)) ∧
      ∀ q, Relation.EqvGen (P.IsLakeStep U) p q → ¬ P.IsRim U q → C.mark q.1 = false →
        Relation.EqvGen (P.IsLakeStep U) p (lakePartner P q) := by
  have hmem : ∀ q, Relation.EqvGen (P.IsLakeStep U) p q → U q ∧ C.kind q.1 = .lake := by
    suffices ∀ x y, Relation.EqvGen (P.IsLakeStep U) x y →
        ((U x ∧ C.kind x.1 = .lake) ↔ (U y ∧ C.kind y.1 = .lake)) from
      fun q hq => (this p q hq).1 ⟨hp, hk⟩
    intro x y hxy
    induction hxy with
    | rel x y e => exact iff_of_true ⟨e.1, e.2.2.1⟩ ⟨e.2.1, e.2.2.2.1⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨hmem, fun q hq => ?_, fun q hq hr hm => ?_⟩ <;> obtain ⟨hU, hkq⟩ := hmem q hq
  · exact .trans _ _ _ hq (.rel _ _
      ⟨hU, (harc q).2 hU, hkq, by rw [P.kind_arc, hkq], Or.inl rfl⟩)
  · obtain ⟨-, hk', hc, -, -⟩ := lakePartner_spec hkq
    exact .trans _ _ _ hq (.rel _ _
      ⟨hU, (inner_lakePartner hkq hU hr).1, hkq, hk', Or.inr ⟨hc, hr, hm⟩⟩)

include harc hflip hconn hfr hone hfew in
/-- **Each lake side of the disc leads to the rim.** -/
theorem exists_rim_of_lake {p : Point P.count} (hp : U p) (hk : C.kind p.1 = .lake) :
    ∃ r, U r ∧ C.kind r.1 = .lake ∧ P.IsRim U r ∧ Relation.EqvGen (P.IsLakeStep U) p r := by
  classical
  obtain ⟨hmem, hTarc, hplain⟩ := lakeClass harc hp hk
  by_contra hno
  have hinner : ∀ q, Relation.EqvGen (P.IsLakeStep U) p q → P.IsInner U q := fun q hq =>
    (isInner_or_isRim (hmem q hq).1).resolve_right fun hr =>
      hno ⟨q, (hmem q hq).1, (hmem q hq).2, hr, hq⟩
  have heven := even_card_stops hmem hTarc hplain
  -- at most the two lake points of one marked point are left
  have hfew : Nat.card {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p} ≤ 2 := by
    have h₁ : P.lakeEnds U = 2 := (lakeEnds_eq_zero_or_two harc hfew).resolve_left fun e =>
      kind_ne_lake_of_lakeEnds_lt harc hflip hconn hfr hone hfew (by omega) hp hk
    have h₂ := hfew
    have h₃ := even_card_inner (P := P) (U := U)
    unfold innerMarks at h₂
    rw [Nat.even_iff] at h₃
    omega
  refine not_closedBoundary harc hflip hconn hfr hone
    (S := Relation.EqvGen (P.IsLakeStep U) p) hmem hTarc
    (fun q r hq hqr => ⟨fun hf => hf.2
      (hinner q hq _ (Setoid.trans' _ hqr (circleSetoid_right _ _ r))), fun hr => ?_⟩)
    p (.refl p)
  obtain ⟨hU, hkq⟩ := hmem q hq
  obtain ⟨hne, hk', hc, hm', honly⟩ := lakePartner_spec hkq
  rcases honly r hr hqr with rfl | rfl
  · exact hq
  cases hm : C.mark q.1 with
  | false => exact hplain q hq (hinner q hq).not_isRim hm
  | true =>
    by_contra hout
    -- the class has a second marked point
    obtain ⟨z, hz, hzm, hzq⟩ : ∃ z, Relation.EqvGen (P.IsLakeStep U) p z ∧
        C.mark z.1 = true ∧ z ≠ q := by
      by_contra hn
      have hone : Nat.card {z // Relation.EqvGen (P.IsLakeStep U) p z ∧
          (P.IsRim U z ∨ C.mark z.1 = true)} = 1 := by
        refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a c => ?_⟩, ⟨⟨q, hq, Or.inr hm⟩⟩⟩
        have key : ∀ a : {z // Relation.EqvGen (P.IsLakeStep U) p z ∧
            (P.IsRim U z ∨ C.mark z.1 = true)}, a.1 = q := fun a => by
          by_contra e
          exact hn ⟨a.1, a.2.1, a.2.2.resolve_left (hinner a.1 a.2.1).not_isRim, e⟩
        exact Subtype.ext ((key a).trans (key c).symm)
      rw [hone] at heven
      exact absurd heven (by decide)
    let M : Finset (Point P.count) := Finset.univ.filter fun p =>
      U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p
    have hM : ({q, lakePartner P q, z} : Finset (Point P.count)) ⊆ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hU, hkq, hm, hinner _ hq⟩
      · exact ⟨hinner q hq _ hc, hk', hm'.trans hm,
          fun w hw => hinner q hq w (Setoid.trans' _ hc hw)⟩
      · exact ⟨(hmem _ hz).1, (hmem _ hz).2, hzm, hinner _ hz⟩
    have hcard : ({q, lakePartner P q, z} : Finset (Point P.count)).card = 3 :=
      Finset.card_eq_three.2 ⟨q, lakePartner P q, z, hne.symm, hzq.symm,
        fun e => hout (e ▸ hz), rfl⟩
    have := Finset.card_le_card hM
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hfew
    change M.card ≤ 2 at hfew
    omega

include harc hfew in
/-- **Without marks inside, the lake ends on the rim are joined.** -/
theorem eqvGen_lakeStep_of_innerMarks_eq_zero (hmarks : P.innerMarks U = 0) {r r' : Point P.count}
    (hr : U r) (hk : C.kind r.1 = .lake) (hrim : P.IsRim U r) (hr' : U r')
    (hk' : C.kind r'.1 = .lake) (hrim' : P.IsRim U r') :
    Relation.EqvGen (P.IsLakeStep U) r r' := by
  classical
  obtain ⟨hmem, hTarc, hplain⟩ := lakeClass harc hr hk
  by_contra hn
  have heven := even_card_stops hmem hTarc hplain
  have hnone :
      Nat.card {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p} = 0 := by
    have h₃ := even_card_inner (P := P) (U := U)
    unfold innerMarks at hmarks
    rw [Nat.even_iff] at h₃
    omega
  let E : Finset (Point P.count) :=
    Finset.univ.filter fun p => U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p
  let T : Finset (Point P.count) := Finset.univ.filter fun p =>
    Relation.EqvGen (P.IsLakeStep U) r p ∧ (P.IsRim U p ∨ C.mark p.1 = true)
  have hTE : T ⊆ E.erase r' := fun x hx => by
    simp only [T, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
    obtain ⟨hU, hkx⟩ := hmem x hx.1
    refine ⟨fun e => hn (e ▸ hx.1), hU, hkx, hx.2.elim id fun hm => ?_⟩
    exact (isInner_or_isRim hU).resolve_left fun hi =>
      ((Nat.card_eq_zero.1 hnone).resolve_right (not_infinite_iff_finite.2 inferInstance)).false
        ⟨x, hU, hkx, hm, hi⟩
  have hE : E.card ≤ 2 := by
    have := lakeEnds_eq_zero_or_two harc hfew
    rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    change E.card = 0 ∨ E.card = 2 at this
    omega
  have hrT : r ∈ T := by simpa [T] using ⟨Relation.EqvGen.refl r, Or.inl hrim⟩
  have hr'E : r' ∈ E := by simp [E, hr', hk', hrim']
  have h₁ := Finset.card_le_card hTE
  rw [Finset.card_erase_of_mem hr'E] at h₁
  have h₂ : 0 < T.card := Finset.card_pos.2 ⟨r, hrT⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.even_iff] at heven
  change T.card % 2 = 0 at heven
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
