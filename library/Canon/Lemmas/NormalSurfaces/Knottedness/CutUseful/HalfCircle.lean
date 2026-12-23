/-
A marked circle at the coloured part of a sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfCount

/-!
# A circle at the boundary of a coloured sheet

Let a half of a compressed sheet be coloured by a disc that reaches the boundary of the sheet. A
circle of the coloured boundary free of the disc lowers the count of its vertices and faces.

The parallel surface of the half marks a chain of glued edges alike, so the darts of the sheet at
one vertex have one colour. So an even set of marked edges free of the disc that reaches the
colour runs only on the coloured boundary, and closes to such a circle, when the old marks that
start there are at most one; these are counted by the crossings of the parallel surface.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.halfColour_eq_of_vertexSetoid`: one colour at a vertex.
* `PatternedComplex.Pattern.IsSheetHalf.halfColour_eq_false_of_even`: an even set of marked
  edges free of the disc misses the colour.
* `PatternedComplex.Pattern.IsSheetHalf.two_mul_crossings_pushoff`: the count of the old marks.
* `PatternedComplex.Pattern.IsSheetHalf.card_isHalfTail_le_one`: they are at most one when the
  parallel surface crosses little.
* `PatternedComplex.Pattern.IsSheetHalf.forall_halfColour_eq_false`: no marked circle meets a
  half of small key.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

namespace PatternedComplex

variable {C : PatternedComplex} {S : Finset (Fin C.size)}

/-- A chain of glued edges has one end. -/
theorem eq_of_endSetoid {x y : Fin C.size} (h : C.endSetoid x y) (hx : C.kind x ≠ .glued)
    (hy : C.kind y ≠ .glued) : x = y := by
  let step : Fin C.size → Fin C.size → Prop :=
    fun a b => C.kind a = .glued ∧ b = C.flip (C.glue a)
  suffices ∀ a b, C.endSetoid a b → ∀ e, C.kind e ≠ .glued →
      (Relation.ReflTransGen step a e ↔ Relation.ReflTransGen step b e) by
    rcases Relation.ReflTransGen.cases_head ((this x y h y hy).2 .refl) with e | ⟨c, ⟨hc, -⟩, -⟩
    exacts [e, absurd hc hx]
  intro a b hab
  induction hab with
  | rel a b hab =>
    refine fun e he => ⟨fun hr => ?_, fun hr => .head hab hr⟩
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, hc, hr'⟩
    · exact absurd hab.1 he
    · rwa [hab.2, ← hc.2]
  | refl a => exact fun _ _ => Iff.rfl
  | symm a b _ ih => exact fun e he => (ih e he).symm
  | trans a b c _ _ ih ih' => exact fun e he => (ih e he).trans (ih' e he)

/-- On a sheet one dart at most leaves a vertex along the boundary. -/
theorem HasSheetVertices.eq_of_vertexSetoid (hV : C.HasSheetVertices S) {u v : Fin C.size}
    (hu : u ∈ S) (hv : v ∈ S) (hfu : C.kind (C.flip u) ≠ .glued)
    (hfv : C.kind (C.flip v) ≠ .glued) (h : C.vertexSetoid u v) : u = v :=
  C.rot.injective (eq_of_endSetoid (hV.sheet u hu v hv h)
    (by rwa [← C.next_flip, next_apply, C.kind_next])
    (by rwa [← C.next_flip, next_apply, C.kind_next]))

/-- On a sheet one dart at most arrives at a vertex along the boundary. -/
theorem HasSheetVertices.eq_of_vertexSetoid_next (hV : C.HasSheetVertices S) (hS : C.IsPushable S)
    {u v : Fin C.size} (hu : u ∈ S) (hv : v ∈ S) (hfu : C.kind (C.flip u) ≠ .glued)
    (hfv : C.kind (C.flip v) ≠ .glued) (h : C.vertexSetoid (C.next u) (C.next v)) : u = v := by
  have hend : ∀ w, C.kind (C.flip w) ≠ .glued →
      C.kind (C.flip (C.rot (C.next w))) ≠ .glued := fun w hw e => hw ?_
  · exact C.next.injective (C.rot.injective (C.flip.injective (eq_of_endSetoid
      (endSetoid_flip (hV.sheet _ ((hS.next_mem u).2 hu) _ ((hS.next_mem v).2 hv) h))
      (hend u hfu) (hend v hfv))))
  · have hid : C.next (C.flip (C.rot (C.next w))) = C.flip w := by
      rw [C.next_flip, next_apply, C.rot_rot_rot]
    rw [← hid, next_apply, C.kind_next]
    exact e

/-- A marked edge at a sheet of lakes runs on the boundary. -/
theorem IsLakeSheet.kind_flip_ne_of_mark (hL : C.IsLakeSheet S) {d : Fin C.size}
    (hm : C.mark d = true) (hor : d ∈ S ∨ C.flip d ∈ S) :
    C.kind (C.flip d) ≠ .glued := by
  rcases hor with hdS | hdS
  · by_cases hc : C.kind (C.flip d) = .cap
    · simp [hc]
    · rw [(hL.mark_iff d hdS hc).1 hm]
      decide
  · exact hL.pushable.not_glued _ hdS

/-- A set of boundary darts closed under the mates is even. -/
theorem even_card_of_boundaryMate {R : Finset (Fin C.size)} (hk : ∀ d ∈ R, C.kind d ≠ .glued)
    (hmate : ∀ d ∈ R, C.boundaryMate d ∈ R) : Even R.card := by
  let b : Perm {d // d ∈ R} := Involutive.toPerm
    (fun d => ⟨C.boundaryMate d.1, hmate d.1 d.2⟩)
    fun d => Subtype.ext (boundaryMate_boundaryMate _)
  have h2 := two_mul_card_cycles_of_involutive (f := b)
    (fun x => Subtype.ext (boundaryMate_boundaryMate _))
    fun x e => boundaryMate_ne (hk x.1 x.2) (congrArg Subtype.val e)
  rw [Nat.card_eq_finsetCard] at h2
  exact ⟨_, h2.symm.trans (two_mul _)⟩

/-- A member of a set even at its vertex has another there. -/
theorem exists_ne_of_even {X : Set (Fin C.size)}
    (heven : ∀ d ∈ X, Even (Nat.card {e // e ∈ X ∧ C.vertexSetoid d e})) {d : Fin C.size}
    (hd : d ∈ X) : ∃ e, e ∈ X ∧ C.vertexSetoid d e ∧ e ≠ d := by
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ := heven _ hd
  rw [Nat.card_eq_one_iff_unique.2
    ⟨⟨fun x y => Subtype.ext ((hno _ x.2.1 x.2.2).trans (hno _ y.2.1 y.2.2).symm)⟩,
      ⟨⟨d, hd, Setoid.refl' _ _⟩⟩⟩] at hi
  omega

/-- A part of a set even at its vertices that holds whole vertices is even. -/
theorem even_card_of_vertexClosed {X : Set (Fin C.size)}
    (heven : ∀ d ∈ X, Even (Nat.card {e // e ∈ X ∧ C.vertexSetoid d e})) {R : Finset (Fin C.size)}
    (hR : ∀ d ∈ R, d ∈ X) (hclosed : ∀ d ∈ R, ∀ e ∈ X, C.vertexSetoid d e → e ∈ R) :
    Even R.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun d => (⟦d⟧ : Quotient C.vertexSetoid))
    (t := Finset.image (fun d => (⟦d⟧ : Quotient C.vertexSetoid)) R)
    fun d hd => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hd)]
  refine Finset.even_sum _ fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  rw [← Nat.card_eq_finsetCard]
  refine (congrArg Even (Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun e => e ∈ X ∧ C.vertexSetoid d e) fun e => ?_))).mpr (heven d (hR d hd))
  simp only [Finset.mem_filter, Quotient.eq]
  exact ⟨fun he => ⟨hR e he.1, Setoid.symm' _ he.2⟩,
    fun he => ⟨hclosed d hd e he.1 he.2, Setoid.symm' _ he.2⟩⟩

end PatternedComplex

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {S : Finset (Fin C.size)} {D : C.Pattern}
  {M : Finset (Fin (C.cut D).size)}

/-- A set of old marks whose gaps are shared within it is closed under the mates. -/
theorem boundaryMate_mem_of_gap {X : Set (Fin C.size)}
    (hX : ∀ d ∈ X, C.IsLineDart d ∧ D.count d = 0 ∧
      ∃ e ∈ X, e ≠ d ∧ D.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) {d : Fin C.size} (hd : d ∈ X) :
    C.boundaryMate d ∈ X := by
  obtain ⟨⟨-, hk⟩, -, e, he, hne, hg⟩ := hX d hd
  rcases (D.gapSetoid_iff_mateGap (by rw [hk]; decide)
    (by rw [(hX e he).1.2]; decide)).1 hg with h1 | h1
  · exact absurd (congrArg Sigma.fst h1) hne
  · rwa [show e = C.boundaryMate d from congrArg Sigma.fst h1] at he

namespace IsSheetHalf

variable (h : D.IsSheetHalf S M)
include h

/-- The tails of the half are alike along chains. -/
theorem isHalfTail_iff_of_endSetoid (hS : C.IsPushable S) {x y : Fin C.size}
    (hxy : C.endSetoid x y) : D.IsHalfTail M x ↔ D.IsHalfTail M y := by
  induction hxy with
  | rel x y e => rw [e.2]; exact (h.isHalfTail_flip_glue hS e.1).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The darts of the sheet at one vertex have one colour.** -/
theorem halfColour_eq_of_vertexSetoid (hL : C.IsLakeSheet S) (hV : C.HasSheetVertices S)
    {u v : Fin C.size} (hu : u ∈ S) (hv : v ∈ S) (huv : C.vertexSetoid u v) :
    D.halfColour M ⟨v, 0⟩ = D.halfColour M ⟨u, 0⟩ := by
  rw [Bool.eq_iff_iff, ← h.isHalfTail_rot hL hv, ← h.isHalfTail_rot hL hu]
  exact (h.isHalfTail_iff_of_endSetoid hL.pushable (hV.sheet u hu v hv huv)).symm

/-- A coloured vertex colours the darts of the sheet that start there. -/
theorem halfColour_of_vertexSetoid (hL : C.IsLakeSheet S) (hV : C.HasSheetVertices S)
    {d u : Fin C.size} (hu : D.halfColour M ⟨u, 0⟩ = true) (hd : d ∈ S) (hv : C.vertexSetoid d u) :
    D.halfColour M ⟨d, 0⟩ = true :=
  (h.halfColour_eq_of_vertexSetoid hL hV (h.mem_of_halfColour (x := ⟨u, 0⟩) hu) hd
    (Setoid.symm' _ hv)).trans hu

/-- A coloured vertex colours the edges of the sheet free of points that end there. -/
theorem halfColour_flip_of_vertexSetoid (hL : C.IsLakeSheet S) (hV : C.HasSheetVertices S)
    {d u : Fin C.size} (hu : D.halfColour M ⟨u, 0⟩ = true) (hd : C.flip d ∈ S)
    (hv : C.vertexSetoid d u) (h0 : D.count d = 0) : D.halfColour M ⟨C.flip d, 0⟩ = true := by
  have hn := h.halfColour_of_vertexSetoid hL hV hu ((hL.pushable.next_mem _).2 hd)
    (Setoid.trans' _ (Setoid.symm' _ (C.next_flip d ▸ vertexSetoid_rot d)) hv)
  rw [h.halfColour_corner] at hn
  rwa [show (⟨C.flip d, 0⟩ : Place D.count) = ⟨C.flip d, Fin.last _⟩ from
    Place.ext_val rfl (by simp [D.count_flip, h0])]

/-- A coloured edge free of points colours its head. -/
theorem halfColour_next {u : Fin C.size} (h0 : D.count u = 0)
    (hu : D.halfColour M ⟨u, 0⟩ = true) : D.halfColour M ⟨C.next u, 0⟩ = true := by
  rw [h.halfColour_corner, show (⟨u, Fin.last _⟩ : Place D.count) = ⟨u, 0⟩ from
    Place.ext_val rfl (by simp [h0])]
  exact hu

/-- An edge off the sheet at a coloured vertex leaves the half. -/
theorem isHalfTail_of_off (hL : C.IsLakeSheet S) (hV : C.HasSheetVertices S)
    {d u : Fin C.size} (hu : D.halfColour M ⟨u, 0⟩ = true) (hv : C.vertexSetoid d u)
    (h₁ : d ∉ S) (h₂ : C.flip d ∉ S) : D.IsHalfTail M d := by
  have huS := h.mem_of_halfColour (x := ⟨u, 0⟩) hu
  exact (h.isHalfTail_iff_of_endSetoid hL.pushable (hV.off u huS d h₁ h₂ (Setoid.symm' _ hv))).1
    ((h.isHalfTail_rot hL huS).2 hu)

/-- **An even set of marked edges free of the surface misses the colour**, if at most one such edge
leaves the sheet at a coloured vertex and the key of the half is negative. -/
theorem halfColour_eq_false_of_even (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges)
    (hV : C.HasSheetVertices S) (hD : D.IsDisc) {q₀ : Point D.count} (hq₀ : q₀.1 ∈ S)
    (hq₀' : C.kind (C.flip q₀.1) ≠ .glued)
    (hkey : pushoffKey (h.pushable hL.pushable) < 0)
    (hone : Nat.card {d // C.IsLineDart d ∧ D.count d = 0 ∧ D.IsHalfTail M d} ≤ 1)
    (X : Set (Fin C.size))
    (hX' : ∀ d ∈ X, C.IsLineDart d ∧ D.count d = 0 ∧
      ∃ e ∈ X, e ≠ d ∧ D.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ X, Even (Nat.card {e // e ∈ X ∧ C.vertexSetoid d e})) {d u : Fin C.size}
    (hd : d ∈ X) (hdu : C.vertexSetoid d u) : D.halfColour M ⟨u, 0⟩ = false := by
  classical
  refine Bool.eq_false_iff.2 fun hu => ?_
  have hS := hL.pushable
  have hX : ∀ d ∈ X, C.mark d = true ∧ C.kind d = .lake ∧ D.count d = 0 ∧ C.boundaryMate d ∈ X :=
    fun d hd => ⟨(hX' d hd).1.1, (hX' d hd).1.2, (hX' d hd).2.1, boundaryMate_mem_of_gap hX' hd⟩
  let P : Fin C.size → Prop :=
    fun d => ∃ u, D.halfColour M ⟨u, 0⟩ = true ∧ C.vertexSetoid d u
  have hPv : ∀ {d e}, C.vertexSetoid d e → P d → P e := fun he ⟨u, hu, hv⟩ =>
    ⟨u, hu, Setoid.trans' _ (Setoid.symm' _ he) hv⟩
  let Z : Set (Fin C.size) :=
    {u | u ∈ X ∧ u ∈ S ∧ D.halfColour M ⟨u, 0⟩ = true}
  -- the edges of the sheet in the set
  have hflip : ∀ d ∈ X, (d ∈ S ∨ C.flip d ∈ S) →
      C.kind (C.flip d) ≠ .glued ∧ C.flip d ∈ X := fun d hd hor => by
    obtain ⟨hm, hk, -, hmate⟩ := hX d hd
    have hk' := hL.kind_flip_ne_of_mark hm hor
    exact ⟨hk', boundaryMate_eq_flip (by simp [hk]) hk' ▸ hmate⟩
  have hhead : ∀ u ∈ Z, C.vertexSetoid (C.flip u) (C.next u) ∧
      D.halfColour M ⟨C.next u, 0⟩ = true := fun u hu =>
    ⟨C.next_apply u ▸ vertexSetoid_rot (C.flip u),
      h.halfColour_next (hX u hu.1).2.2.1 hu.2.2⟩
  have hZ₁ : ∀ d ∈ X, P d → d ∈ S → d ∈ Z := fun d hd ⟨u, hu, hv⟩ hdS =>
    ⟨hd, hdS, h.halfColour_of_vertexSetoid hL hV hu hdS hv⟩
  have hZ₂ : ∀ d ∈ X, P d → C.flip d ∈ S → C.flip d ∈ Z := fun d hd ⟨u, hu, hv⟩ hdS =>
    ⟨(hflip d hd (.inr hdS)).2, hdS,
      h.halfColour_flip_of_vertexSetoid hL hV hu hdS hv (hX d hd).2.2.1⟩
  -- the rest of the set
  let R : Finset (Fin C.size) := {d | d ∈ X ∧ d ∉ Z ∧ C.flip d ∉ Z}
  have hmemR : ∀ {d}, d ∈ R ↔ d ∈ X ∧ d ∉ Z ∧ C.flip d ∉ Z := fun {d} => by simp [R]
  have hmate : ∀ d ∈ R, C.boundaryMate d ∈ R := fun d hd => by
    obtain ⟨hdX, h₁, h₂⟩ := hmemR.1 hd
    refine hmemR.2 ⟨(hX d hdX).2.2.2, fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨hk, -⟩ := hflip _ hz.1 (.inl hz.2.1)
      have e := boundaryMate_eq_flip (hS.not_glued _ hz.2.1) hk
      rw [boundaryMate_boundaryMate] at e
      exact h₂ (by rwa [e, C.flip_flip])
    · obtain ⟨hk, -⟩ := hflip _ (hX d hdX).2.2.2 (.inr hz.2.1)
      have e := boundaryMate_eq_flip (by simp [(hX _ (hX d hdX).2.2.2).2.1]) hk
      rw [boundaryMate_boundaryMate] at e
      exact h₁ (e ▸ hz)
  have hR : Even R.card :=
    even_card_of_boundaryMate (fun d hd => by rw [(hX d (hmemR.1 hd).1).2.1]; decide) hmate
  have hR₀ : Even (R.filter fun d => ¬ P d).card :=
    even_card_of_vertexClosed heven (fun d hd => (hmemR.1 (Finset.mem_filter.1 hd).1).1)
      fun d hd e heX he => by
        have hdP := (Finset.mem_filter.1 hd).2
        refine Finset.mem_filter.2 ⟨hmemR.2 ⟨heX, fun hz => ?_, fun hz => ?_⟩, fun hp =>
          hdP (hPv (Setoid.symm' _ he) hp)⟩
        · exact hdP (hPv (Setoid.symm' _ he) ⟨e, hz.2.2, Setoid.refl' _ _⟩)
        · obtain ⟨hv, hc⟩ := hhead _ hz
          rw [C.flip_flip] at hv
          exact hdP (hPv (Setoid.symm' _ he) ⟨_, hc, hv⟩)
  have hR₁ : R.filter P = ∅ := by
    refine Finset.card_eq_zero.1 ?_
    have hle : (R.filter P).card ≤ 1 := Finset.card_le_one.2 fun d hd e he => by
      obtain ⟨hdR, hdP⟩ := Finset.mem_filter.1 hd
      obtain ⟨heR, heP⟩ := Finset.mem_filter.1 he
      obtain ⟨hdX, hd₁, hd₂⟩ := hmemR.1 hdR
      obtain ⟨heX, he₁, he₂⟩ := hmemR.1 heR
      obtain ⟨u, hu, hdu⟩ := hdP
      obtain ⟨v, hv, hev⟩ := heP
      have key : ∀ d ∈ X, ∀ u, d ∉ Z → C.flip d ∉ Z → D.halfColour M ⟨u, 0⟩ = true →
          C.vertexSetoid d u → D.IsHalfTail M d := fun d hd u h₁ h₂ hc hv =>
        h.isHalfTail_of_off hL hV hc hv (fun hs => h₁ (hZ₁ d hd ⟨u, hc, hv⟩ hs))
          fun hs => h₂ (hZ₂ d hd ⟨u, hc, hv⟩ hs)
      have := Finite.card_le_one_iff_subsingleton.1 hone
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨d, (hX' d hdX).1, (hX d hdX).2.2.1, key d hdX u hd₁ hd₂ hu hdu⟩ :
          {d // C.IsLineDart d ∧ D.count d = 0 ∧ D.IsHalfTail M d})
        ⟨e, (hX' e heX).1, (hX e heX).2.2.1, key e heX v he₁ he₂ hv hev⟩)
    have := Finset.card_filter_add_card_filter_not (s := R) P
    obtain ⟨i, hi⟩ := hR
    obtain ⟨j, hj⟩ := hR₀
    omega
  have hall : ∀ d ∈ X, P d → d ∈ Z ∨ C.flip d ∈ Z := fun d hd hp => by
    by_contra hno
    push Not at hno
    exact Finset.eq_empty_iff_forall_notMem.1 hR₁ d
      (Finset.mem_filter.2 ⟨hmemR.2 ⟨hd, hno.1, hno.2⟩, hp⟩)
  have hclosed : ∀ u ∈ Z, ∀ v ∈ S, C.vertexSetoid (C.next u) v →
      C.kind (C.flip v) ≠ .glued → v ∈ Z := by
    intro u hu v hv huv hfv
    obtain ⟨hfu, hfuX⟩ := hflip u hu.1 (.inl hu.2.1)
    obtain ⟨hat, hcu⟩ := hhead u hu
    -- a second edge of the set at the head
    obtain ⟨e, heX, hev, hne⟩ := exists_ne_of_even heven hfuX
    have hnu := Setoid.trans' _ (Setoid.symm' _ hat) hev
    rcases hall e heX ⟨C.next u, hcu, Setoid.symm' _ hnu⟩ with hz | hz
    · obtain rfl := hV.eq_of_vertexSetoid hz.2.1 hv (hflip e heX (.inl hz.2.1)).1 hfv
        (Setoid.trans' _ (Setoid.symm' _ hnu) huv)
      exact hz
    · refine absurd ?_ hne
      rw [← hV.eq_of_vertexSetoid_next hS hz.2.1 hu.2.1 (hflip _ hz.1 (.inl hz.2.1)).1 hfu
        (Setoid.trans' _ (Setoid.symm' _ (hhead _ hz).1)
          (by rw [C.flip_flip]; exact Setoid.symm' _ hnu)), C.flip_flip]
  have hne : Z.Nonempty :=
    (hall d hd ⟨u, hu, hdu⟩).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩
  have := h.vertices_add_faces_lt hL hb hD hq₀ hq₀' hne
    (fun u hu => ⟨(hflip u hu.1 (.inl hu.2.1)).1, (hX u hu.1).2.2.1, hu.2.2⟩) hclosed
  have hK := h.pushoffKey_add_eq hL hV
  rw [hD.2.1] at hK
  omega

open Classical in
/-- **The crossings of the parallel surface**: those of the surface off the sheet and one for each
marked edge that leaves the sheet at a coloured vertex. -/
theorem two_mul_crossings_pushoff (hS : C.IsPushable S) (hb : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) :
    2 * (pushoff (h.pushable hS)).crossings =
      (∑ d with C.mark d ∧ C.kind d = .lake, D.offCount S d) +
        2 * Nat.card {d // C.IsLineDart d ∧ D.IsHalfTail M d} := by
  rw [← crossings_lift (h.isOnSegments_pushoff hS), two_mul_crossings]
  show ∑ d with C.mark d ∧ C.kind d = .lake, (h.halfSurface hS).count d = _
  simp only [h.count_halfSurface hS, Finset.sum_add_distrib]
  have hmate : ∀ d, C.mark d = true ∧ C.kind d = .lake →
      C.mark (C.boundaryMate d) = true ∧ C.kind (C.boundaryMate d) = .lake := fun d hd =>
    ⟨(mark_boundaryMate d).trans hd.1, hsep d hd.2⟩
  have hswap : ∀ d, C.kind d ≠ .glued →
      (D.IsHalfTail M (C.flip (C.boundaryMate d)) ↔ D.IsHalfTail M d) := fun d hd => by
    by_cases hf : C.kind (C.flip d) = .glued
    · have hx := h.isHalfTail_flip_glue hS (x := C.glue (C.flip d)) ((C.kind_glue _).trans hf)
      rw [C.glue_glue, C.flip_flip] at hx
      rw [hb.boundaryMate_eq_flip_glue_flip hd hf, C.flip_flip]
      exact hx.symm
    · rw [boundaryMate_eq_flip hd hf, C.flip_flip]
  have hsum : ∑ d with C.mark d ∧ C.kind d = .lake,
      (if D.IsHalfTail M (C.flip d) then 1 else 0) =
      ∑ d with C.mark d ∧ C.kind d = .lake, if D.IsHalfTail M d then 1 else 0 := by
    refine (Finset.sum_equiv C.boundaryMate (fun d => ?_) fun d hd => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmate d, fun e => by simpa [boundaryMate_boundaryMate] using hmate _ e⟩
    · exact if_congr (hswap d (by rw [(Finset.mem_filter.1 hd).2.2]; decide)).symm rfl rfl
  have hcard : Nat.card {d // C.IsLineDart d ∧ D.IsHalfTail M d} =
      ∑ d with C.mark d ∧ C.kind d = .lake, if D.IsHalfTail M d then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun d _ => by simp only [IsLineDart])
  rw [hsum, hcard, two_mul]

/-- **One old mark at most starts at the colour**, if the surface meets the boundary of the sheet
twice and crosses at most three times, and the parallel surface at most twice as often as that,
less four. -/
theorem card_isHalfTail_le_one (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) (hcr : D.crossings ≤ 3)
    (hsum : ∑ d ∈ S with C.kind (C.flip d) ≠ .glued, D.count d = 2)
    (hT : ((pushoff (h.pushable hL.pushable)).crossings : ℤ) ≤ 2 * (D.crossings : ℤ) - 4) :
    Nat.card {d // C.IsLineDart d ∧ D.count d = 0 ∧ D.IsHalfTail M d} ≤ 1 := by
  classical
  have hS := hL.pushable
  have hsplit : ∑ d with C.mark d ∧ C.kind d = .lake, D.count d =
      (∑ d with C.mark d ∧ C.kind d = .lake, D.offCount S d) +
        ∑ d with C.mark d ∧ C.kind d = .lake, D.onCount S d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => (congrFun (D.offCount_add_onCount S) d).symm
  have hon := D.sum_marked_onCount hL
  rw [hsum] at hon
  have hle : Nat.card {d // C.IsLineDart d ∧ D.count d = 0 ∧ D.IsHalfTail M d} ≤
      Nat.card {d // C.IsLineDart d ∧ D.IsHalfTail M d} :=
    Nat.card_le_card_of_injective (fun d => ⟨d.1, d.2.1, d.2.2.2⟩)
      fun a b e => Subtype.ext (congrArg Subtype.val e :)
  have h2 := h.two_mul_crossings_pushoff hS hb hsep
  have h3 := D.two_mul_crossings
  omega

/-- **No marked circle meets a half of small key** along a disc that meets the boundary of the
sheet twice and crosses at most three times. -/
theorem forall_halfColour_eq_false (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) (hV : C.HasSheetVertices S) (hD : D.IsDisc) (hcr : D.crossings ≤ 3)
    (hsum : ∑ d ∈ S with C.kind (C.flip d) ≠ .glued, D.count d = 2)
    (hkey : pushoffKey (h.pushable hL.pushable) ≤ 2 * (D.crossings : ℤ) - 8) :
    ∀ A : Set (Fin C.size),
      (∀ d ∈ A, C.IsLineDart d ∧ D.count d = 0 ∧
        ∃ e ∈ A, e ≠ d ∧ D.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
      (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) →
      ∀ d ∈ A, ∀ e, C.kind e = .lake → C.vertexSetoid d e → D.halfColour M ⟨e, 0⟩ = false := by
  classical
  intro A hA heven d hd e _ hde
  obtain ⟨d₀, hd₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne two_ne_zero)
  obtain ⟨hdS, hdf⟩ := Finset.mem_filter.1 hd₀
  refine h.halfColour_eq_false_of_even hL hb hV hD
    (q₀ := ⟨d₀, ⟨0, Nat.pos_of_ne_zero hne⟩⟩) hdS hdf (by omega)
    (h.card_isHalfTail_le_one hL hb hsep hcr hsum ?_) A hA heven hd hde
  set hM := h.pushable hL.pushable
  by_cases hp : ∃ p : Point (pushoff hM).count, (C.cut D).kind p.1 = .lake
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨keep, hk, -, hle, hall⟩ := hM.exists_disc_part
      (h.part.free fun d => free_compressedRegions (D := D) hL.pushable hL.apart d) h.connected
      (by omega) hp
    suffices (pushoff hM).crossings ≤ (Pattern.part hk).crossings by omega
    refine Nat.div_le_div_right (Finset.sum_le_sum fun u hu => ?_)
    have hkept : keptNumbers keep u = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
      simp [keptNumbers, hall ⟨u, i⟩ (Finset.mem_filter.1 hu).2.2]
    show _ ≤ partCount keep u
    rw [partCount, hkept, Finset.card_univ, Fintype.card_fin]
  · have h0 : (pushoff hM).crossings = 0 := by
      rw [crossings, Finset.sum_eq_zero fun u hu => ?_, Nat.zero_div]
      by_contra hne
      exact hp ⟨⟨u, ⟨0, Nat.pos_of_ne_zero hne⟩⟩, (Finset.mem_filter.1 hu).2.2⟩
    have hon : ∑ d with C.mark d ∧ C.kind d = .lake, D.onCount S d = 2 * 2 := by
      rw [← hsum]
      convert D.sum_marked_onCount hL
    have h3 := D.two_mul_crossings
    have hle := Finset.sum_le_sum fun d (_ : d ∈ ({d | C.mark d ∧ C.kind d = .lake} : Finset _)) =>
      (Nat.le_add_left (D.onCount S d) (D.offCount S d)).trans_eq
        (congrFun (D.offCount_add_onCount S) d)
    omega

end IsSheetHalf

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
