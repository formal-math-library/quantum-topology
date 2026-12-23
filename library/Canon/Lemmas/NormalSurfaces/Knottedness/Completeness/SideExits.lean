/-
Marks in a trivial side leave it along one tree.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Marks in a trivial side

In a trivial side the marked edges off the surface make no circle and have no loose end, so each
of their connected pieces leaves the side at two points at least. A disc crossing the pattern at
most three times leaves room for one piece only.

## Main definitions

* `PatternedComplex.Pattern.markJoinSetoid`: marked tails joined by marked edges off the surface.

## Main results

* `IsTrivialSide.two_le_card_exits`, `IsTrivialSide.markJoinSetoid_of_crossings`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {L : C.Pattern} {col : Place L.count → Bool}

variable (L) in
/-- Marked tails of a colour joined at a vertex or along a marked edge off the surface. -/
def markJoinSetoid (col : Place L.count → Bool) : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => L.IsMarkedTail col d ∧ L.IsMarkedTail col e ∧
    (C.vertexSetoid d e ∨ (L.count d = 0 ∧ e = C.boundaryMate d))

/-- An edge without points has marked tails of the colour at both ends. -/
theorem IsColouring.isMarkedTail_boundaryMate (hc : L.IsColouring col)
    (hsep : C.HasSeparateCaps) {d : Fin C.size} (hd : L.IsMarkedTail col d)
    (h0 : L.count d = 0) : L.IsMarkedTail col (C.boundaryMate d) := by
  refine ⟨(mark_boundaryMate d).trans hd.1, hsep d hd.2.1, ?_⟩
  rw [show (⟨C.boundaryMate d, 0⟩ : Place L.count) = L.mateGap ⟨d, 0⟩ from
    Place.ext_val rfl (by simp [val_mateGap, h0]), hc.apply_mateGap hd.2.1]
  exact hd.2.2

open scoped Classical in
/-- **A piece of the marks in a trivial side leaves it twice at least.** -/
theorem IsTrivialSide.two_le_card_exits (ht : L.IsTrivialSide col) (hsep : C.HasSeparateCaps)
    (hclosed : C.HasClosedMarks) {d₀ : Fin C.size} (hd₀ : L.IsMarkedTail col d₀) :
    2 ≤ (Finset.univ.filter fun e => L.markJoinSetoid col d₀ e ∧ L.IsMarkedTail col e ∧
      L.count e ≠ 0).card := by
  by_contra hlt
  have hc := ht.isColouring
  let S : Finset (Fin C.size) :=
    Finset.univ.filter fun e => L.markJoinSetoid col d₀ e ∧ L.IsMarkedTail col e
  let E₀ := S.filter fun e => L.count e = 0
  let R := E₀.filter fun d => d < C.boundaryMate d
  let q : Fin C.size → Quotient C.vertexSetoid := Quotient.mk _
  have hstep : ∀ d ∈ S, ∀ e, L.IsMarkedTail col e →
      (C.vertexSetoid d e ∨ (L.count d = 0 ∧ e = C.boundaryMate d)) → e ∈ S := fun d hd e he h => by
    obtain ⟨-, hd, hdt⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Setoid.trans' _ hd (Relation.EqvGen.rel _ _ ⟨hdt, he, h⟩), he⟩
  have hne : ∀ d ∈ S, C.boundaryMate d ≠ d := fun d hd =>
    boundaryMate_ne (by rw [(Finset.mem_filter.1 hd).2.2.2.1]; decide)
  have hE₀ : ∀ d ∈ E₀, C.boundaryMate d ∈ E₀ := fun d hd => by
    obtain ⟨hd, h0⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨hstep d hd _ (hc.isMarkedTail_boundaryMate hsep
      (Finset.mem_filter.1 hd).2.2 h0) (.inr ⟨h0, rfl⟩), by rw [L.count_boundaryMate, h0]⟩
  have hpairs : ∀ T ⊆ R, Disjoint T (T.image C.boundaryMate) := fun T hT => by
    refine Finset.disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd'
    have h1 := (Finset.mem_filter.1 (hT hd)).2
    rw [boundaryMate_boundaryMate] at h1
    exact lt_asymm h1 (Finset.mem_filter.1 (hT he)).2
  have hsplit : E₀.card = 2 * R.card :=
    card_eq_two_mul_filter_lt C.boundaryMate boundaryMate_boundaryMate E₀ hE₀ fun d hd =>
      hne d (Finset.mem_filter.1 hd).1
  have hS : S.card ≤ E₀.card + 1 := by
    have h1 : (S.filter fun e => ¬ L.count e = 0).card ≤ 1 := by
      refine le_trans (Finset.card_le_card fun e he => ?_) (Nat.lt_succ_iff.1 (not_le.1 hlt))
      obtain ⟨he, h0⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1,
        (Finset.mem_filter.1 he).2.2, h0⟩
    have h2 : E₀.card + (S.filter fun e => ¬ L.count e = 0).card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun e => L.count e = 0)
    omega
  have hfib : ∀ v ∈ S.image q, 2 ≤ (S.filter (q · = v)).card := fun v hv => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨-, -, hm, hk, hcol⟩ := Finset.mem_filter.1 hd
    obtain ⟨e, hne', he, hde⟩ := hclosed d ⟨hm, hk⟩
    obtain ⟨hke, hce, hv⟩ := hc.colour_eq_of_sameCycle hsep hk hde
    exact Finset.one_lt_card.2 ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩, e,
      Finset.mem_filter.2 ⟨hstep d hd e ⟨he.1, he.2, hce.trans hcol⟩ (.inl hv),
        Quotient.sound (Setoid.symm' _ hv)⟩, hne'.symm⟩
  have hKS := Finset.mul_card_image_le_card S 2 hfib
  have hd₀S : d₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, Setoid.refl' _ _, hd₀⟩
  have hKpos : 0 < (S.image q).card := Finset.card_pos.2 ⟨q d₀, Finset.mem_image_of_mem q hd₀S⟩
  obtain ⟨T, hT, hTne, hev⟩ := exists_even_subgraph R (S.image q) q
    (fun d => q (C.boundaryMate d))
    (fun d hd => Finset.mem_image_of_mem q (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1)
    (fun d hd => Finset.mem_image_of_mem q
      (Finset.mem_filter.1 (hE₀ d (Finset.mem_filter.1 hd).1)).1) (by omega)
    (Finset.card_pos.1 (by omega))
  let A := T ∪ T.image C.boundaryMate
  have hAA : ∀ d ∈ A, d ∈ E₀ ∧ C.boundaryMate d ∈ A := fun d hd => by
    rcases Finset.mem_union.1 hd with h | h
    · exact ⟨(Finset.mem_filter.1 (hT h)).1,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hE₀ e (Finset.mem_filter.1 (hT he)).1,
        Finset.mem_union_left _ (by rwa [boundaryMate_boundaryMate])⟩
  have hempty := ht.no_circle (A : Set (Fin C.size)) (fun d hd => ?_) fun d _ => ?_
  · obtain ⟨d, hd⟩ := hTne
    have : d ∈ (A : Set (Fin C.size)) := Finset.mem_union_left _ hd
    rw [hempty] at this
    exact this
  · obtain ⟨hd₁, hd'⟩ := hAA d hd
    obtain ⟨hdS, h0⟩ := Finset.mem_filter.1 hd₁
    refine ⟨(Finset.mem_filter.1 hdS).2.2, h0, C.boundaryMate d, hd', hne d hdS, ?_⟩
    have hk : C.kind d ≠ .glued := by rw [(Finset.mem_filter.1 hdS).2.2.2.1]; decide
    refine Setoid.trans' _ (L.gapSetoid_boundaryMate hk 0) ?_
    rw [show (⟨C.boundaryMate d, 0⟩ : Place L.count) = L.mateGap ⟨d, 0⟩ from
      Place.ext_val rfl (by simp [val_mateGap, h0])]
    exact Setoid.refl' _ _
  · have hcard : Nat.card {e // e ∈ (A : Set (Fin C.size)) ∧ C.vertexSetoid d e} =
        (T.filter (q · = q d)).card + (T.filter (fun e => q (C.boundaryMate e) = q d)).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun e => e ∈ A.filter (q · = q d))
        fun e => by
          rw [Finset.mem_filter, Finset.mem_coe]
          exact and_congr_right' ⟨fun h => (Quotient.sound h).symm,
            fun h => Quotient.exact h.symm⟩), Nat.card_eq_finsetCard, Finset.filter_union,
        Finset.card_union_of_disjoint ((hpairs T hT).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)), Finset.filter_image,
        Finset.card_image_of_injective _ C.boundaryMate.injective]
    rw [hcard]
    exact hev (q d)

open scoped Classical in
/-- The marks leave a side at no more places than the surface crosses. -/
theorem IsColouring.card_exits_le_crossings (hc : L.IsColouring col) (hsep : C.HasSeparateCaps) :
    (Finset.univ.filter fun e => L.IsMarkedTail col e ∧ L.count e ≠ 0).card ≤ L.crossings := by
  let M : Finset (Fin C.size) := Finset.univ.filter fun d => C.mark d ∧ C.kind d = .lake
  let g : Fin C.size → ℕ := fun e => if L.IsMarkedTail col e ∧ L.count e ≠ 0 then 1 else 0
  have hM : ∀ d ∈ M, C.boundaryMate d ∈ M := fun d hd => by
    obtain ⟨-, hm, hk⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, by rw [mark_boundaryMate, hm], hsep d hk⟩
  have hgM : (Finset.univ.filter fun e => L.IsMarkedTail col e ∧ L.count e ≠ 0).card =
      ∑ d ∈ M, g d := by
    rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ M) fun d _ hd =>
      if_neg fun h => hd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.1, h.1.2.1⟩)]
  have hswap : ∑ d ∈ M, g (C.boundaryMate d) = ∑ d ∈ M, g d :=
    Finset.sum_nbij' C.boundaryMate C.boundaryMate hM hM
      (fun d _ => boundaryMate_boundaryMate d) (fun d _ => boundaryMate_boundaryMate d)
      fun _ _ => rfl
  have hle : ∀ d ∈ M, g d + g (C.boundaryMate d) ≤ L.count d := by
    intro d hd
    obtain ⟨-, hm, hk⟩ := Finset.mem_filter.1 hd
    have hg : ∀ e, g e ≤ 1 := fun e => by simp only [g]; split_ifs <;> omega
    have h1 := hg d
    have h2 := hg (C.boundaryMate d)
    by_contra hlt
    have hd1 : L.IsMarkedTail col d ∧ L.count d ≠ 0 := by
      by_contra h
      have : g d = 0 := if_neg h
      by_cases h0 : L.count d = 0
      · have : g (C.boundaryMate d) = 0 := if_neg fun h' => h'.2 (by rw [L.count_boundaryMate, h0])
        omega
      · omega
    have hd2 : L.IsMarkedTail col (C.boundaryMate d) := by
      by_contra h
      have : g (C.boundaryMate d) = 0 := if_neg fun h' => h h'.1
      have := hd1.2
      omega
    have hone : L.count d = 1 := by have := hd1.2; omega
    have hp := hc.point ⟨d, ⟨0, by omega⟩⟩ hk
    have e : L.mateGap ⟨C.boundaryMate d, 0⟩ = Point.place (count := L.count) ⟨d, ⟨0, by omega⟩⟩ :=
      Place.ext_val (boundaryMate_boundaryMate d)
        (by simp [val_mateGap, Point.place, L.count_boundaryMate, hone])
    have h := hc.apply_mateGap (x := ⟨C.boundaryMate d, 0⟩) hd2.2.1
    rw [e, hd2.2.2, hp, show L.gapBefore ⟨d, ⟨0, by omega⟩⟩ = ⟨d, 0⟩ from Place.ext_val rfl rfl,
      hd1.1.2.2] at h
    cases h
  have key := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, hswap] at key
  rw [hgM, crossings]
  change _ ≤ (∑ d ∈ M, L.count d) / 2
  omega

/-- **With at most three crossings the marks in a trivial side are one piece.** -/
theorem IsTrivialSide.markJoinSetoid_of_crossings (ht : L.IsTrivialSide col)
    (hsep : C.HasSeparateCaps) (hclosed : C.HasClosedMarks) (hcr : L.crossings ≤ 3)
    {d e : Fin C.size} (hd : L.IsMarkedTail col d) (he : L.IsMarkedTail col e) :
    L.markJoinSetoid col d e := by
  classical
  by_contra hne
  have h1 := ht.two_le_card_exits hsep hclosed hd
  have h2 := ht.two_le_card_exits hsep hclosed he
  have h3 := ht.isColouring.card_exits_le_crossings hsep
  have hdis : Disjoint
      (Finset.univ.filter fun x => L.markJoinSetoid col d x ∧ L.IsMarkedTail col x ∧ L.count x ≠ 0)
      (Finset.univ.filter fun x => L.markJoinSetoid col e x ∧ L.IsMarkedTail col x ∧
        L.count x ≠ 0) :=
    Finset.disjoint_left.2 fun x hx hx' => hne (Setoid.trans' _ (Finset.mem_filter.1 hx).2.1
      (Setoid.symm' _ (Finset.mem_filter.1 hx').2.1))
  have h4 := Finset.card_union_of_disjoint hdis
  have hsub : ∀ y, (Finset.univ.filter fun x => L.markJoinSetoid col y x ∧ L.IsMarkedTail col x ∧
      L.count x ≠ 0) ⊆ Finset.univ.filter fun x => L.IsMarkedTail col x ∧ L.count x ≠ 0 :=
    fun y x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.2⟩
  have h5 := Finset.card_le_card (Finset.union_subset (hsub d) (hsub e))
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
