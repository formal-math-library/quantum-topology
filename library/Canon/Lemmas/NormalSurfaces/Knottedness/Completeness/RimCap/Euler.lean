/-
The Euler characteristic of the lakes over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SideTools
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PartCap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Tails
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.TrueFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.UpperLakes

/-!
# The lakes over a band disc are a sphere

The lakes over a band disc are its upper copy, the quads over its frontier and the lakes beyond its
parallel. Their vertices are the corners of the copy, one above each corner on the rim, and those
inside the side of the parallel. With the open disc and the open side of Euler characteristic one
the lakes have Euler characteristic two.

## Main results

* `IsBallRim.lakeEuler_eq_two`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

variable (h : P.IsBallRim s A)
include h

/-- Beyond a far edge followed by no tail lies the far edge of the next side of the frontier. -/
private theorem frontier_step {p q : Point P.count} (hp : P.IsFrontier A p) (hup : s p = true)
    (hq : P.gapBefore q = p.place)
    (hnt : ¬ P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (P.cutNext (.beside q))) :
    P.IsFrontier A (P.flipPoint p) ∧
      P.gapBefore (P.arc (P.flipPoint q)) = (P.arc (P.flipPoint p)).place := by
  have hA : A (P.flipPoint p) := (h.disc.flip p).2 hp.1
  have hd' : s (P.flipPoint p) = false := by rw [h.coorient.flip, hup]; rfl
  have hr := (isRim_congr (circleSetoid_left _ _ p)).1 hp.isRim
  have e : P.gapBefore (P.flipPoint p) = (P.arc (P.arc (P.flipPoint q))).place := by
    rw [P.arc_arc, ← P.flipGap_flipGap (P.flipPoint q).place, flipGap_place,
      P.flipPoint_flipPoint, hq, flipGap_place]
  have hf : P.IsFrontier A (P.flipPoint p) := ⟨hA, fun hg => hnt
    ⟨P.flipPoint p, hA, (isCutRim_iff_isRim h.disc.flip).2 hr, ⟨hA, hg⟩, hd', e⟩⟩
  refine ⟨hf, ?_⟩
  obtain ⟨q', -, hg, -, -, e₃, -⟩ := h.cutNext_quad hf hd'
  obtain rfl : q' = P.arc (P.flipPoint q) := P.arc.injective (place_injective ((CutDart.seg.inj
    e₃).trans ((upperGap_of_down hd').trans e)))
  rw [hg, upperGap_of_up (by rw [h.coorient.arc, hd']; rfl)]

variable (hG : C.IsGoodStage) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)
include hcol hfalse

/-- **A far region without true gaps** has all of the disc along its frontier. -/
private theorem farCurve {d : Fin (C.cut P).size} (hd : IsFarSide s A col d)
    (hno : ∀ e, (C.cut P).SameRegion d e → ¬ IsTrueDart col e) {x : Point P.count} (hx : A x) :
    P.IsFrontier A x ∧ (s x = true → ∃ q, P.gapBefore q = x.place ∧
      (C.cut P).SameRegion d (cutEquiv P (.beside q))) := by
  let R : P.CutDart → Prop := fun u => (C.cut P).SameRegion d (cutEquiv P u)
  have hrun : ∀ u, R u → P.IsRunEdge s A u := fun u hu => by
    obtain ⟨hk, e, hde, he⟩ := hd
    have := (h.isRunEdge_or_isTrueDart hcol hfalse
      (⟨((C.cut P).kind_eq_of_sameRegion hu).trans hk, e, hu.symm.trans hde, he⟩ :
        IsFarSide s A col (cutEquiv P u))).resolve_right (hno _ hu)
    rwa [symm_apply_apply] at this
  have hnext : ∀ u, R u → R (P.cutNext u) := fun u hu => by
    show (C.cut P).SameRegion d (cutEquiv P (P.cutNext u))
    rw [← cut_next]
    exact Perm.sameCycle_apply_right.2 hu
  have hnotail : ∀ u, R u → ¬ P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (P.cutNext u) :=
    fun u hu ht => hno _ (hnext u hu) (h.isTrueDart_of_discTail hcol hfalse
      ((P.cutKind_cutNext u).trans (cutKind_of_isRunEdge (hrun u hu))) ht)
  -- the region has no arcs in the lakes
  have hseg : ∀ p, A p → C.kind p.1 = .lake → P.IsRim A p → s p = true →
      ¬ R (.seg (P.upperGap s p)) := by
    intro p hA hk hr hp hR
    obtain ⟨q, hq, hg, -⟩ := h.exists_above_up hr hp
    obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hg
    have hrun' := hrun _ (hnext _ hR)
    rw [upperGap_of_up hp, P.cutNext_seg_eq_along e₁ e₂] at hrun'
    rcases hrun' with ⟨a, b, -, -, -, e⟩ | ⟨p', -, -, ⟨hd', e⟩ | ⟨-, e⟩⟩ <;> cases e
    rw [hq] at hd'
    cases hd'
  have halong : ∀ p, A p → C.kind p.1 = .lake → s p = false → ¬ R (.along p) := by
    intro p hA hk hp hR
    have hA' : A (P.arc p) := (h.disc.arc p).2 hA
    have hu : s (P.arc p) = true := by rw [h.coorient.arc, hp]; rfl
    by_cases hr : P.IsRim A (P.arc p)
    · refine hseg _ hA' ((P.kind_arc p).trans hk) hr hu ?_
      rw [upperGap_of_up hu]
      exact hnext _ hR
    · exact hnotail _ hR ⟨P.arc p, hA', fun e => hr ((isCutRim_iff_isRim h.disc.flip).1 e), hu, rfl⟩
  have hfar : ∀ u, R u → P.IsFarEdge s A u := by
    intro u hu
    rcases hrun u hu with e | ⟨p, hA, hk, ⟨hp, rfl⟩ | ⟨hr, rfl⟩⟩
    · exact e
    · exact absurd hu (halong p hA hk hp)
    · cases hp : s p
      · refine absurd (hnext _ hu) ?_
        rw [upperGap_of_down hp, P.cutNext_seg_eq_along rfl rfl]
        exact halong p hA hk hp
      · exact absurd hu (hseg p hA hk hr hp)
  -- the edge after one is that of the next side of the frontier
  have hstep : ∀ p q, P.IsFrontier A p → s p = true → P.gapBefore q = p.place → R (.beside q) →
      P.IsFrontier A (P.flipPoint p) ∧
        P.gapBefore (P.arc (P.flipPoint q)) = (P.arc (P.flipPoint p)).place :=
    fun p q hp hup hq hR => h.frontier_step hp hup hq (hnotail _ hR)
  let S : Point P.count → Prop := fun x => ∃ p q, (P.IsFrontier A p ∧ s p = true ∧
    P.gapBefore q = p.place ∧ R (.beside q)) ∧ (x = p ∨ x = P.flipPoint p)
  have hfr : ∀ x, S x → P.IsFrontier A x := by
    rintro x ⟨p, q, ⟨hp, hup, hq, hR⟩, rfl | rfl⟩
    exacts [hp, (hstep p q hp hup hq hR).1]
  have hSf : ∀ x, S x → S (P.flipPoint x) := by
    rintro x ⟨p, q, hpq, rfl | rfl⟩
    exacts [⟨_, q, hpq, Or.inr rfl⟩, ⟨p, q, hpq, Or.inl (P.flipPoint_flipPoint p)⟩]
  have hSa : ∀ x, S x → S (P.arc x) := by
    rintro x ⟨p, q, ⟨hp, hup, hq, hR⟩, rfl | rfl⟩
    · obtain ⟨u, hu⟩ := (cutEquiv P).surjective ((C.cut P).next.symm (cutEquiv P (.beside q)))
      have hu' : P.cutNext u = .beside q :=
        (cutEquiv P).injective (by rw [← cut_next, hu, apply_symm_apply])
      have hRu : R u := by
        show (C.cut P).SameRegion d (cutEquiv P u)
        refine Perm.sameCycle_apply_right.1 ?_
        rwa [cut_next, hu']
      obtain ⟨p₀, q₀, hp₀, hup₀, hq₀, rfl⟩ := hfar u hRu
      have e : q = P.arc (P.flipPoint q₀) := (CutDart.beside.inj hu').symm
      have e' : x = P.arc (P.flipPoint p₀) :=
        place_injective (hq.symm.trans (e ▸ (hstep p₀ q₀ hp₀ hup₀ hq₀ hRu).2))
      exact ⟨p₀, q₀, ⟨hp₀, hup₀, hq₀, hRu⟩, Or.inr (by rw [e', P.arc_arc])⟩
    · obtain ⟨hf, hg⟩ := hstep p q hp hup hq hR
      exact ⟨_, P.arc (P.flipPoint q), ⟨h.isFrontier_arc hf,
        by rw [h.coorient.arc, h.coorient.flip, hup]; rfl, hg, hnext _ hR⟩, Or.inl rfl⟩
  obtain ⟨u₀, rfl⟩ := (cutEquiv P).surjective d
  obtain ⟨p₀, q₀, hp₀, hup₀, hq₀, rfl⟩ := hfar u₀ (Perm.SameCycle.refl _ _)
  have hS : S x := by
    have hrel := h.disc.connected p₀ x hp₀.1 hx
    have key : ∀ u v, Relation.EqvGen (P.IsPieceStep A) u v → (S u ↔ S v) := by
      intro u v huv
      induction huv with
      | rel u v e =>
        obtain ⟨hu, hv, rfl | rfl | rfl⟩ := e
        · exact ⟨hSa u, fun e => P.arc_arc u ▸ hSa _ e⟩
        · exact ⟨hSf u, fun e => P.flipPoint_flipPoint u ▸ hSf _ e⟩
        · exact iff_of_false (fun e => (hfr u e).2 hv)
            fun e => (hfr _ e).2 (by rwa [P.gluePoint_gluePoint])
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ hrel).1
      ⟨p₀, q₀, ⟨hp₀, hup₀, hq₀, Perm.SameCycle.refl _ _⟩, Or.inl rfl⟩
  refine ⟨hfr x hS, fun hup => ?_⟩
  obtain ⟨p, q, ⟨-, hup', hq, hR⟩, rfl | rfl⟩ := hS
  · exact ⟨q, hq, hR⟩
  · rw [h.coorient.flip, hup'] at hup
    cases hup

/-- The true darts are the gaps of the side beyond the parallel. -/
private theorem card_sideGaps :
    Nat.card (h.parallel.sideGaps col) =
      Nat.card {d // (C.cut P).kind d = .lake ∧ IsTrueDart col d} := by
  refine Nat.card_eq_of_bijective (fun x => ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨d, i⟩, hk, hi⟩ ⟨⟨d', j⟩, hk', hj⟩ e
    obtain rfl : d = d' := congrArg Subtype.val e
    obtain rfl := h.eq_of_col_eq_true hcol hfalse hk hi hj
    rfl
  · rintro ⟨d, hk, i, hi⟩
    exact ⟨⟨⟨d, i⟩, hk, hi⟩, rfl⟩

variable (htriv : (∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col)
  (hnone : (¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false)
include hG htriv hnone

/-- **The side beyond the parallel is an open disc.** -/
private theorem farEuler : ∃ E : ℕ,
    2 * E = Nat.card {d // (C.cut P).kind d = .lake ∧ IsTrueDart col d} ∧
    (Nat.card (Quotient ((C.cut P).vertexSetoid.comap
      (Subtype.val : {d // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true} →
        Fin (C.cut P).size))) : ℤ) - E +
      Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // IsFarSide s A col d} → Fin (C.cut P).size))) = 1 := by
  classical
  by_cases hI : ∃ p, A p ∧ A (P.gluePoint p)
  · obtain ⟨-, hcount⟩ := (htriv hI).isDiscSide
    refine ⟨_, (two_mul_card_segments hcol (hG.separateCaps.cut hG.steady P)).trans
      (h.card_sideGaps hcol hfalse), hcount ▸ ?_⟩
    suffices hF : Nat.card (Quotient (h.parallel.faceSetoid.comap
        (Subtype.val : h.parallel.sideGaps col → _))) =
        Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
          (Subtype.val : {d // IsFarSide s A col d} → Fin (C.cut P).size))) by rw [hF]
    let m : h.parallel.sideGaps col → {d // IsFarSide s A col d} := fun x =>
      ⟨x.1.1, x.2.1, _, Perm.SameCycle.refl _ _, Or.inr ⟨x.1.2, x.2.2⟩⟩
    have hface : ∀ u v, h.parallel.faceSetoid u v → (C.cut P).next.SameCycle u.1 v.1 := by
      intro u v huv
      induction huv with
      | rel u v e =>
        subst e
        rw [nextGap]
        split_ifs
        · exact h.parallel.sameRegion_arc ⟨u.1, ⟨_, ‹_›⟩⟩
        · exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      | refl => exact Perm.SameCycle.refl _ _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    refine Nat.card_eq_of_bijective (Quotient.map m fun u v e => hface _ _ e) ⟨?_, ?_⟩
    · intro u v e
      induction u using Quotient.inductionOn with | _ x => ?_
      induction v using Quotient.inductionOn with | _ y => ?_
      exact Quotient.sound (h.faceSetoid_of_sameRegion hcol hfalse x.2.1 (Quotient.exact e :)
        x.2.2 y.2.2)
    · intro c
      induction c using Quotient.inductionOn with | _ d => ?_
      obtain ⟨e, hde, i, hi⟩ : ∃ e, (C.cut P).SameRegion d.1 e ∧ IsTrueDart col e := by
        by_contra hno
        obtain ⟨p, hp, hg⟩ := hI
        exact (h.farCurve hcol hfalse d.2 (fun e he ht => hno ⟨e, he, ht⟩) hp).1.2 hg
      exact ⟨⟦⟨⟨e, i⟩, ((C.cut P).kind_eq_of_sameRegion hde).trans d.2.1, hi⟩⟧,
        Quotient.sound (Perm.SameCycle.symm hde)⟩
  · have hall := hnone hI
    have h₁ : Nat.card (Quotient ((C.cut P).vertexSetoid.comap
        (Subtype.val : {d // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true} →
          Fin (C.cut P).size))) = 0 := by
      have : IsEmpty {d // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true} :=
        ⟨fun d => by simpa [hall] using d.2.2⟩
      exact Nat.card_of_isEmpty
    have h₂ : Nat.card {d // (C.cut P).kind d = .lake ∧ IsTrueDart col d} = 0 := by
      have : IsEmpty {d // (C.cut P).kind d = .lake ∧ IsTrueDart col d} :=
        ⟨fun ⟨d, _, i, hi⟩ => by simp [hall] at hi⟩
      exact Nat.card_of_isEmpty
    refine ⟨0, h₂.symm, ?_⟩
    rw [h₁]
    suffices hF : Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // IsFarSide s A col d} → Fin (C.cut P).size))) = 1 by
      rw [hF]
      rfl
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩, ?_⟩
    · induction u using Quotient.inductionOn with | _ d => ?_
      induction v using Quotient.inductionOn with | _ e => ?_
      refine Quotient.sound (?_ : (C.cut P).SameRegion d.1 e.1)
      have hno : ∀ a, ¬ IsTrueDart col a := fun a ⟨i, hi⟩ => by simp [hall] at hi
      have he := (h.isRunEdge_or_isTrueDart hcol hfalse e.2).resolve_right (hno _)
      rcases he with ⟨p, q, hp, hup, hq, eu⟩ | ⟨p, hA, hk, -⟩
      · obtain ⟨q', hq', hR⟩ := (h.farCurve hcol hfalse d.2 (fun a _ => hno a) hp.1).2 hup
        rw [← apply_symm_apply (cutEquiv P) e.1, eu,
          eq_of_gapBefore_eq (hq.trans hq'.symm)]
        exact hR
      · exact absurd ⟨p, hA, by rwa [P.gluePoint_eq_self (by rw [hk]; decide)]⟩ hI
    · obtain ⟨r, hr, hd⟩ := h.exists_frontier_down
      have hfe := (h.isRimQuadDart_quadTop ⟨r, hr, hd⟩).2
      exact ⟨⟦⟨cutEquiv P (.beside (h.quadTop ⟨r, hr, hd⟩)), by rw [cut_kind]; rfl, _,
        Perm.SameCycle.refl _ _, Or.inl (by rw [symm_apply_apply]; exact Or.inl hfe)⟩⟧⟩

omit htriv hnone

omit hG in
/-- A lake over the disc is a quad, the upper copy or beyond the parallel. -/
private theorem capLake_apart (d : Fin (C.cut P).size) :
    (P.IsRimQuadDart s A ((cutEquiv P).symm d) → ¬ IsUpperDart s A d) ∧
    (P.IsRimQuadDart s A ((cutEquiv P).symm d) → ¬ IsFarSide s A col d) ∧
    (IsUpperDart s A d → ¬ IsFarSide s A col d) := by
  refine ⟨fun hq => ?_, fun hq hf => ?_, ?_⟩
  · rintro ⟨r, -, -, rfl⟩
    rw [symm_apply_apply] at hq
    cases cutKind_of_isRimQuadDart hq
  · have := hf.1
    rw [← apply_symm_apply (cutEquiv P) d, cut_kind, cutKind_of_isRimQuadDart hq] at this
    cases this
  · rintro ⟨r, hA, hd, rfl⟩ hf
    rcases h.isRunEdge_or_isTrueDart hcol hfalse hf with e | ht
    · rw [symm_apply_apply] at e
      rcases e with ⟨p, q, hp, hup, hq, e⟩ | ⟨p, -, -, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> cases e
      obtain ⟨q', hq', hg, -⟩ := h.exists_above_up hp.isRim hup
      rw [eq_of_gapBefore_eq (hq.trans hg.symm), hq'] at hd
      cases hd
    · exact h.not_isTrueDart_upper hfalse hA hd (Or.inr rfl) rfl ht

omit hG in
/-- **The darts of the lakes over the disc.** -/
private theorem card_capLakes :
    Nat.card {d // IsCapLake s A col d} =
      4 * Nat.card {p // P.IsFrontier A p ∧ s p = false} + Nat.card {p // A p ∧ s p = false} +
        (Nat.card {p // P.IsFrontier A p ∧ s p = false} +
          Nat.card {p // (A p ∧ C.kind p.1 = .lake) ∧ s p = false} + P.lakeEnds A +
          Nat.card {d // (C.cut P).kind d = .lake ∧ IsTrueDart col d}) := by
  classical
  rw [card_subtype_three (p := IsCapLake s A col)
    (a := fun d => P.IsRimQuadDart s A ((cutEquiv P).symm d))
    (b := IsUpperDart s A) (c := IsFarSide s A col) (fun _ => Or.inl) (fun _ e => Or.inr (Or.inl e))
    (fun _ e => Or.inr (Or.inr e)) (fun _ e => e) (fun d => (h.capLake_apart hcol hfalse d).1)
    (fun d => (h.capLake_apart hcol hfalse d).2.1) fun d => (h.capLake_apart hcol hfalse d).2.2]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [← h.card_quads]
    exact Nat.card_congr ((cutEquiv P).symm.subtypeEquiv fun _ => Iff.rfl)
  · refine (Nat.card_eq_of_bijective (fun r : {p // A p ∧ s p = false} =>
      (⟨cutEquiv P (.beside r.1), r.1, r.2.1, r.2.2, rfl⟩ : {d // IsUpperDart s A d}))
      ⟨fun r r' e => ?_, ?_⟩).symm
    · exact Subtype.ext (CutDart.beside.inj ((cutEquiv P).injective (congrArg Subtype.val e)))
    · rintro ⟨d, r, hA, hd, rfl⟩
      exact ⟨⟨r, hA, hd⟩, rfl⟩
  · rw [← h.card_runEdges, ← Nat.card_congr ((cutEquiv P).symm.subtypeEquiv
      (p := fun d => P.IsRunEdge s A ((cutEquiv P).symm d)) fun _ => Iff.rfl), ← Nat.card_sum]
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun d => ⟨fun e => ?_, ?_⟩).trans
      (subtypeOrEquiv _ _ (Pi.disjoint_iff.2 fun d => Prop.disjoint_iff.2 ?_)))
    · exact (h.isRunEdge_or_isTrueDart hcol hfalse e).imp id fun e' => ⟨e.1, e'⟩
    · rintro (e | ⟨hk, e⟩)
      · refine ⟨?_, d, Perm.SameCycle.refl _ _, Or.inl e⟩
        rw [← apply_symm_apply (cutEquiv P) d, cut_kind]
        exact cutKind_of_isRunEdge e
      · exact ⟨hk, d, Perm.SameCycle.refl _ _, Or.inr e⟩
    · rintro ⟨e, e'⟩
      refine h.not_isTrueDart_of_isRunEdge hfalse e ?_
      rw [apply_symm_apply]
      exact e'.2

omit hG hcol hfalse in
/-- A tail at a corner of the upper copy. -/
private def AtUpper (d : Fin (C.cut P).size) : Prop :=
  ∃ u, A u ∧ s u = false ∧ h.opened.vertexSetoid (cutEquiv P (.along u)) d

omit hG hcol hfalse in
/-- A tail above a corner on the rim. -/
private def AtTop (d : Fin (C.cut P).size) : Prop :=
  ∃ u, A u ∧ P.IsRim A u ∧ s u = false ∧ h.opened.vertexSetoid (P.riseDart s u) d

include hG

/-- Inside the side beyond the parallel the vertices are those of the cut complex. -/
private theorem card_trueVertices :
    Nat.card (Quotient (h.opened.vertexSetoid.comap
      (Subtype.val : {d // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true} →
        Fin (C.cut P).size))) =
      Nat.card (Quotient ((C.cut P).vertexSetoid.comap
        (Subtype.val : {d // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true} →
          Fin (C.cut P).size))) := by
  exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun d e =>
    ⟨fun hde => h.vertexSetoid_of_opened hde,
      fun hde => h.vertexSetoid_opened_of_col_eq_true hG hcol hfalse d.2.1 d.2.2 hde⟩)

omit hG hcol in
/-- The corners of the upper copy, as vertices. -/
private theorem card_upperVertices (g : Perm {p // A p})
    (hg : ∀ p, (g p).1 = P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) p.1) :
    Nat.card (Quotient (h.opened.vertexSetoid.comap
      (Subtype.val : {d // IsCapLake s A col d ∧ h.AtUpper d} →
        Fin (C.cut P).size))) = numCircles (P.flipPoint.subtypePerm h.disc.flip) g := by
  classical
  have hiff : ∀ p q : {p // A p}, circleSetoid (P.flipPoint.subtypePerm h.disc.flip) g p q ↔
      P.rimCornerSetoid A p.1 q.1 :=
    circleSetoid_subtype_iff (fun _ => rfl) hg P.flipPoint_flipPoint
      h.disc.isCutBandDisc.pieceGlue_pieceGlue
  let ρ : {p // A p} → {p // A p} := fun p =>
    if s p.1 = false then p else P.flipPoint.subtypePerm h.disc.flip p
  have hρ : ∀ p, s (ρ p).1 = false ∧ P.rimCornerSetoid A p.1 (ρ p).1 := fun p => by
    by_cases hp : s p.1 = false
    · rw [show ρ p = p from if_pos hp]
      exact ⟨hp, Setoid.refl' _ _⟩
    · rw [show ρ p = P.flipPoint.subtypePerm h.disc.flip p from if_neg hp]
      refine ⟨?_, circleSetoid_left _ _ p.1⟩
      show s (P.flipPoint p.1) = false
      rw [h.coorient.flip, eq_true_of_ne_false hp]; rfl
  have hw : ∀ p : {p // A p}, ∃ w, IsCapLake s A col w ∧
      h.opened.vertexSetoid (cutEquiv P (.along (ρ p).1)) w := fun p =>
    let ⟨w, hw, _, _, e⟩ := h.exists_false_upper hfalse (ρ p).2 (hρ p).1
    ⟨w, hw, e⟩
  choose w hwl hwv using hw
  let f : {d // IsCapLake s A col d ∧ h.AtUpper d} → {p // A p} :=
    fun d => ⟨_, d.2.2.choose_spec.1⟩
  have hf : ∀ d, s (f d).1 = false ∧
      h.opened.vertexSetoid d.1 (cutEquiv P (.along (f d).1)) := fun d =>
    ⟨d.2.2.choose_spec.2.1, Setoid.symm' _ d.2.2.choose_spec.2.2⟩
  refine card_quotient_eq_of_maps f
    (fun p => ⟨w p, hwl p, _, (ρ p).2, (hρ p).1, hwv p⟩)
    (fun x y e => ?_) (fun p q e => ?_) (fun p => ?_) fun d => ?_
  · exact (hiff _ _).2 ((h.vertexSetoid_along_iff (f x).2 (hf x).1 (hf y).1).1
      (Setoid.trans' _ (Setoid.symm' _ (hf x).2) (Setoid.trans' _ e (hf y).2)))
  · show h.opened.vertexSetoid (w p) (w q)
    refine Setoid.trans' _ (Setoid.symm' _ (hwv p)) (Setoid.trans' _ ?_ (hwv q))
    exact (h.vertexSetoid_along_iff (ρ p).2 (hρ p).1 (hρ q).1).2 (Setoid.trans' _
      (Setoid.symm' _ (hρ p).2) (Setoid.trans' _ ((hiff p q).1 e) (hρ q).2))
  · refine (hiff _ _).2 (Setoid.trans' _ ?_ (Setoid.symm' _ (hρ p).2))
    exact (h.vertexSetoid_along_iff (f _).2 (hf _).1 (hρ p).1).1
      (Setoid.trans' _ (Setoid.symm' _ (hf _).2) (Setoid.symm' _ (hwv p)))
  · show h.opened.vertexSetoid (w (f d)) d.1
    refine Setoid.trans' _ (Setoid.symm' _ (hwv (f d))) ?_
    rw [show ρ (f d) = f d from if_pos (hf d).1]
    exact Setoid.symm' _ (hf d).2

omit hG in
/-- One vertex lies above each corner on the rim. -/
private theorem card_topVertices :
    2 * Nat.card (Quotient (h.opened.vertexSetoid.comap
      (Subtype.val : {d // IsCapLake s A col d ∧ h.AtTop d} →
        Fin (C.cut P).size))) =
      2 * Nat.card {p // P.IsFrontier A p ∧ s p = false} + P.lakeEnds A := by
  classical
  let E := {x // P.IsCornerEnd A x ∧ P.IsRim A x}
  let Ed := {x // (P.IsCornerEnd A x ∧ P.IsRim A x) ∧ s x = false}
  have hother : ∀ x : E, ∃ y : E, s y.1 = !s x.1 ∧ P.rimCornerSetoid A x.1 y.1 ∧
      ∀ z, P.IsCornerEnd A z → P.rimCornerSetoid A x.1 z → z = x.1 ∨ z = y.1 := fun x => by
    obtain ⟨y, hy, -, hxy, hs, -, huniq⟩ := h.exists_cornerMate x.2.1
    exact ⟨⟨y, hy, (h.isRim_iff_of_corner hxy).1 x.2.2⟩, hs, hxy, huniq⟩
  choose o hos hoc hou using hother
  have hoo : ∀ x, o (o x) = x := fun x => Subtype.ext <| by
    refine (hou (o x) x.1 x.2.1 (Setoid.symm' _ (hoc x))).resolve_left (fun e => ?_) |>.symm
    have := hos x
    rw [← e] at this
    simp at this
  -- half the ends are crossed downwards
  have hEd : Nat.card E = 2 * Nat.card Ed := by
    rw [two_mul, ← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun x => if hx : s x.1 = false then .inl ⟨x.1, x.2, hx⟩
          else .inr ⟨(o x).1, (o x).2, by rw [hos, eq_true_of_ne_false hx]; rfl⟩
        invFun := Sum.elim (fun x => ⟨x.1, x.2.1⟩) fun x => o ⟨x.1, x.2.1⟩
        left_inv := fun x => ?_
        right_inv := ?_ }
    · by_cases hx : s x.1 = false <;> simp [hx, hoo]
    · rintro (x | x)
      · simp [x.2.2]
      · simp [hos, x.2.2, hoo]
  have hE : Nat.card E = Nat.card {p // P.IsFrontier A p} + P.lakeEnds A := by
    rw [lakeEnds, ← Nat.card_sum]
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun x => ⟨?_, ?_⟩).trans
      (subtypeOrEquiv _ _ (Pi.disjoint_iff.2 fun x => Prop.disjoint_iff.2 ?_)))
    · rintro ⟨⟨hA, hk | hf⟩, hr⟩
      exacts [Or.inr ⟨hA, hk, hr⟩, Or.inl hf]
    · rintro (hf | ⟨hA, hk, hr⟩)
      exacts [⟨⟨hf.1, Or.inr hf⟩, hf.isRim⟩, ⟨⟨hA, Or.inl hk⟩, hr⟩]
    · rintro ⟨hf, e⟩
      have := hf.kind_eq
      rw [e.2.1] at this
      cases this
  suffices hV : Nat.card (Quotient (h.opened.vertexSetoid.comap
      (Subtype.val : {d // IsCapLake s A col d ∧ h.AtTop d} →
        Fin (C.cut P).size))) = Nat.card Ed by
    have := h.two_mul_card_down (Q := P.IsFrontier A)
      fun p => ⟨fun e => P.arc_arc p ▸ h.isFrontier_arc e, h.isFrontier_arc⟩
    omega
  have hw : ∀ x : Ed, ∃ w, IsCapLake s A col w ∧
      h.opened.vertexSetoid (P.riseDart s x.1) w := fun x =>
    let ⟨w, hw, _, _, e⟩ := h.exists_false_top hcol hfalse x.2.1.1.1 x.2.1.2 x.2.2
    ⟨w, hw, e⟩
  choose w hwl hwv using hw
  refine (Nat.card_eq_of_bijective (fun x : Ed => Quotient.mk _
    (⟨w x, hwl x, x.1, x.2.1.1.1, x.2.1.2, x.2.2, hwv x⟩ :
      {d // IsCapLake s A col d ∧ h.AtTop d})) ⟨fun x y e => ?_,
      fun c => ?_⟩).symm
  · have hxy := (h.vertexSetoid_riseDart_riseDart_iff x.2.1.1.1 x.2.1.2 x.2.2 y.2.1.1.1 y.2.2).1
      (Setoid.trans' _ (hwv x) (Setoid.trans' _ (Quotient.exact e :) (Setoid.symm' _ (hwv y))))
    refine Subtype.ext ((hou ⟨x.1, x.2.1⟩ y.1 y.2.1.1 hxy).resolve_right fun e' => ?_).symm
    have := hos ⟨x.1, x.2.1⟩
    rw [← e', x.2.2, y.2.2] at this
    cases this
  · induction c using Quotient.inductionOn with | _ d => ?_
    obtain ⟨u, hA, hur, hu, e⟩ := d.2.2
    obtain ⟨z, hz, huz⟩ := h.exists_frontier_of_isRim hA hur
    let z' : E := ⟨z, ⟨hz.1, Or.inr hz⟩, hz.isRim⟩
    obtain ⟨x, hxu⟩ : ∃ x : Ed, P.rimCornerSetoid A u x.1 := by
      cases hs : s z
      · exact ⟨⟨z, z'.2, hs⟩, huz⟩
      · exact ⟨⟨(o z').1, (o z').2, by rw [hos]; show (!s z) = false; rw [hs]; rfl⟩,
          Setoid.trans' _ huz (hoc z')⟩
    refine ⟨x, Quotient.sound ?_⟩
    show h.opened.vertexSetoid (w x) d.1
    refine Setoid.trans' _ (Setoid.symm' _ (hwv x)) (Setoid.trans' _ (Setoid.symm' _ ?_) e)
    exact (h.vertexSetoid_riseDart_riseDart_iff hA hur hu x.2.1.1.1 x.2.2).2 hxu

variable (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
    (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
include hP htriv hnone

/-- **The lakes over a band disc are a sphere.** -/
theorem lakeEuler_eq_two {X : PatternedComplex} {f : Fin X.size → Fin h.opened.size}
    (hf : IsPartMap f) (hfd : ∀ d, h.IsOver d ↔ ∃ x, f x = d) : X.lakeEuler = 2 := by
  classical
  have hsep : X.HasSeparateCaps := hf.hasSeparateCaps (h.hasSeparateCaps_opened hG)
  have hreg : X.HasRegularVertices := hf.hasRegularVertices (h.hasRegularVertices_opened hG)
  let D : Fin (C.cut P).size → Prop := IsCapLake s A col
  have := Classical.decPred h.IsOver
  let N : Finset (Fin h.opened.size) := Finset.univ.filter fun d => h.IsOver d
  let e : {d // d ∈ N ∧ h.opened.kind d = .lake} ≃ {d // D d} :=
    Equiv.subtypeEquivRight fun d => (Iff.trans (by simp [N, and_comm])
      (h.isOver_iff_isCapLake hcol hfalse hG hP htriv hnone))
  have hmain := two_mul_lakeEuler_of_isPartMap hf (N := N)
    (fun d => (by simp [N] : d ∈ N ↔ h.IsOver d).trans (hfd d)) hsep hreg
  rw [Nat.card_congr e, Nat.card_congr (Quotient.congr
      (rb := h.opened.vertexSetoid.comap (Subtype.val : {d // D d} → _)) e fun _ _ => Iff.rfl),
    Nat.card_congr (Quotient.congr (rb := (Perm.SameCycle.setoid (C.cut P).next).comap
      (Subtype.val : {d // D d} → _)) e fun _ _ => Iff.rfl)] at hmain
  -- regions
  have hreg' := card_classes_three (Perm.SameCycle.setoid (C.cut P).next) (p := D)
    (a := fun d => P.IsRimQuadDart s A ((cutEquiv P).symm d)) (b := IsUpperDart s A)
    (c := IsFarSide s A col) (fun _ => Or.inl) (fun _ e => Or.inr (Or.inl e))
    (fun _ e => Or.inr (Or.inr e)) (fun _ e => e) (fun d => (h.capLake_apart hcol hfalse d).1)
    (fun d => (h.capLake_apart hcol hfalse d).2.1) (fun d => (h.capLake_apart hcol hfalse d).2.2)
    (fun x y hpx hpy hxy hx => by
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
      clear hxy hpy
      induction n with
      | zero => exact hx
      | succ n ih =>
        obtain ⟨u, hu⟩ := (cutEquiv P).surjective (((C.cut P).next ^ n) x)
        rw [← hu, symm_apply_apply] at ih
        rwa [pow_succ', Perm.mul_apply, ← hu, cut_next, symm_apply_apply,
          h.isRimQuadDart_cutNext_iff])
    (fun x y hpx hpy hxy hx => by
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
      clear hxy hpy
      induction n with
      | zero => exact hx
      | succ n ih =>
        obtain ⟨r, hA, hd, hr⟩ := ih
        rw [pow_succ', Perm.mul_apply, hr, cut_next]
        exact ⟨P.arc (P.flipPoint r), (h.disc.arc _).2 ((h.disc.flip r).2 hA),
          by rw [h.coorient.arc, h.coorient.flip, hd]; rfl, rfl⟩)
  -- vertices
  have hcolour : ∀ x y, h.opened.vertexSetoid x y → (h.AtUpper x ∨ h.AtTop x) →
      ¬ ((C.cut P).kind y = .lake ∧ col ⟨y, 0⟩ = true) := fun x y hxy hx ⟨hk, hc⟩ => by
    obtain ⟨v, hvx, w, -, hwk, hwc, hvw⟩ : ∃ v, h.opened.vertexSetoid v x ∧ ∃ w,
        IsCapLake s A col w ∧ (C.cut P).kind w = .lake ∧ col ⟨w, 0⟩ = false ∧
          h.opened.vertexSetoid v w := by
      rcases hx with ⟨u, hu, hd, e⟩ | ⟨u, hu, hr, hd, e⟩
      exacts [⟨_, e, h.exists_false_upper hfalse hu hd⟩,
        ⟨_, e, h.exists_false_top hcol hfalse hu hr hd⟩]
    rw [h.col_eq_of_vertexSetoid hG hcol hk hwk (h.vertexSetoid_of_opened (Setoid.trans' _
      (Setoid.symm' _ hxy) (Setoid.trans' _ (Setoid.symm' _ hvx) hvw))), hc] at hwc
    cases hwc
  have hvert := card_classes_three h.opened.vertexSetoid (p := D)
    (a := fun d => D d ∧ h.AtUpper d)
    (b := fun d => D d ∧ h.AtTop d)
    (c := fun d => (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true) (fun _ => And.left)
    (fun _ => And.left)
    (fun d hd => Or.inr (Or.inr ⟨hd.1, d, Perm.SameCycle.refl _ _, Or.inr ⟨0, hd.2⟩⟩))
    (fun d hd => (h.exists_tail_of_isCapLake hcol hfalse hd).imp (fun e => ⟨hd, e⟩)
      (Or.imp_left fun e => ⟨hd, e⟩))
    (fun d ⟨_, v, hv, hvd, e⟩ ⟨_, u, hu, hur, hud, e'⟩ =>
      h.not_vertexSetoid_riseDart_along hu hur hud hvd (Setoid.trans' _ e' (Setoid.symm' _ e)))
    (fun d hd => hcolour d d (Setoid.refl' _ _) (Or.inl hd.2))
    (fun d hd => hcolour d d (Setoid.refl' _ _) (Or.inr hd.2))
    (fun x y _ hy hxy ⟨_, u, h₁, h₂, e⟩ =>
      ⟨hy, u, h₁, h₂, Setoid.trans' _ e hxy⟩)
    (fun x y _ hy hxy ⟨_, u, h₁, h₂, h₃, e⟩ =>
      ⟨hy, u, h₁, h₂, h₃, Setoid.trans' _ e hxy⟩)
  -- the open disc
  obtain ⟨g, hg', hopen, hag, hfix⟩ := h.exists_openDiscPerm
  have hU := h.two_mul_card_down (Q := A) h.disc.arc
  have hFr := h.two_mul_card_down (Q := P.IsFrontier A)
    fun p => ⟨fun e => P.arc_arc p ▸ h.isFrontier_arc e, h.isFrontier_arc⟩
  have hL := h.two_mul_card_down (Q := fun p => A p ∧ C.kind p.1 = .lake)
    fun p => by rw [h.disc.arc, P.kind_arc]
  obtain ⟨E, hE, hfar⟩ := h.farEuler hG hcol hfalse htriv hnone
  rw [h.card_quadRegions, h.card_upperRegions] at hreg'
  have hup := h.card_upperVertices hfalse g hg'
  have hin := h.card_trueVertices hG hcol hfalse
  have hdarts := h.card_capLakes hcol hfalse
  have htop := h.card_topVertices hcol hfalse
  have arith : ∀ {χ : ℤ} {V nD R c c' t Vt Vt' F Ff E nT Au L Re ag ab nA nfix nFr nL : ℕ},
      2 * χ = 2 * (V : ℤ) - nD + 2 * R → V = c + t + Vt → c = c' → Vt = Vt' → R = F + ab + Ff →
      nD = 4 * F + Au + (F + L + Re + nT) → 2 * t = 2 * F + Re → 4 * ag = nA + nfix →
      nfix = nFr + nL → nA = 2 * Au → nFr = 2 * F → nL = 2 * L → (c' : ℤ) - ag + ab = 1 →
      2 * E = nT → (Vt' : ℤ) - E + Ff = 1 → χ = 2 := by
    intros
    omega
  exact arith hmain hvert hup hin hreg' hdarts htop hag hfix hU hFr hL hopen hE hfar

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim
