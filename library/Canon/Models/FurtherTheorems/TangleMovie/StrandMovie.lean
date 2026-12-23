/-
Movies of a vertical strand: nothing happens, or a mark is erased.
-/
import Canon.Models.FurtherTheorems.TangleMovie.CircleCobordism
import Canon.Models.FurtherTheorems.TangleMovie.SameSurface
import Canon.Models.FurtherTheorems.TangleMovie.StrandFrame
import Canon.Lemmas.Knot.Cobordism.Cap

/-!
# Movies of a strand

The movie without steps presents the products with the interval, and no other cobordism.  Erasing
the mark of a strand is a movie of the product.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

section Nil

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {k l : ℕ} {T : TangleB k l}

/-- A cobordism whose surface is the product of a tangle with the interval shows this tangle at
every time. -/
theorem TangleCobordism.hasLevel_of_product {S : TangleCobordism T T}
    (h : S.carrier = {p | p.1 ∈ longCarrier T}) (t : ℝ) : S.HasLevel T t := by
  obtain ⟨δ, hδ, h0⟩ := S.bottom'
  have hT : HasStraightEnds T := (h0 0 hδ).2.2.1
  refine ⟨rfl, rfl, hT, fun x => by rw [h]; rfl, fun i s => ?_⟩
  have ho := TangleCobordism.orientsAlike_of_carrier_eq (S := TangleCobordism.product hT) (S' := S)
    h.symm (exists_isPreconnected_of_product (T := T) rfl)
  have hJ : ∀ t ∈ (univ : Set ℝ), IsLevel T.width T.height (TangleCobordism.product hT).carrier
      (TangleCobordism.product hT).coframe T t := fun t _ =>
    ⟨rfl, rfl, hT, fun _ => Iff.rfl, fun i s => by
      show 0 < Knot.wedge (velocityCoframe (velocityAt T (T.curve i s))) _ _
      rw [velocityAt_curve hT]
      exact wedge_velocityCoframe_pos (hT.deriv_curve_ne_zero i s) _⟩
  have hc := isPositiveChart_of_isLevel isOpen_univ hJ i s
  have hq : (s, t) ∈ Ioo (s - 1 / 2) (s + 1 / 2) ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have := (ho _ (hc.mapsTo hq)).wedge_pos hc hq
  rwa [fderiv_traceMap_fst hT.isMotion.isSmoothFamily, fderiv_traceMap_const] at this

/-- A cobordism that shows a tangle at all times up to `1` is the product of this tangle with the
interval. -/
theorem TangleCobordism.carrier_eq_of_hasLevel {S : TangleCobordism T T}
    (h : ∀ t ≤ 1, S.HasLevel T t) : S.carrier = {p | p.1 ∈ longCarrier T} := by
  ext p
  rcases le_or_gt p.2 1 with hp | hp
  · exact (h p.2 hp).2.2.2.1 p.1
  · obtain ⟨δ, hδ, h1⟩ := S.top'
    exact (h1 p.2 (by linarith)).2.2.2.1 p.1

/-- The movie without steps presents the cobordisms that are isotopic to the product with the
interval, and no other ones. -/
theorem presents_nil_iff {F : Frame ε} {S S₀ : TangleCobordism F.tangle F.tangle}
    (h₀ : S₀.carrier = {p | p.1 ∈ longCarrier F.tangle}) :
    Movie.Presents (@Quiver.Path.nil _ (movieQuiver ε) F) S ↔ S.IsotopicB S₀ := by
  constructor
  · rintro ⟨S', hS', h⟩
    have hc := TangleCobordism.carrier_eq_of_hasLevel h
    exact hS'.trans (TangleCobordism.isotopicB_of_carrier_eq (hc.trans h₀.symm)
      (exists_isPreconnected_of_product hc))
  · exact fun h => ⟨S₀, h, fun t _ => TangleCobordism.hasLevel_of_product h₀ t⟩

end Nil

section Erase

variable (l : ℕ) (hl : l ≤ 1)

/-- The mark in the middle of the strand. -/
def middleMark : (strandCode l 1).Mark :=
  Sum.inr (Sum.inl ⟨⟨Sum.inr (Sum.inl 0), rfl⟩, 0⟩)

/-- A mark of the strand with one mark is the middle mark or a mark of the strand without marks. -/
theorem eq_middleMark_or (x : (strandCode l 1).Mark) : x = middleMark l ∨ x ≠ middleMark l ∧
    ∃ y, (strandFrame l 1 hl).place x = (strandFrame l 0 hl).place y := by
  rcases x with p | ⟨⟨d, hd⟩, r⟩ | ⟨j, r⟩
  · exact Or.inr ⟨Sum.inl_ne_inr, Sum.inl p, rfl⟩
  · rcases d with x | i | i
    · exact x.1.elim0
    · left
      rw [Subsingleton.elim i 0, middleMark, Subsingleton.elim r 0]
    · cases hd
  · exact Or.inr ⟨fun h => (by cases h), Sum.inr (Sum.inr ⟨j, r⟩), rfl⟩

/-- A mark of the strand without marks is a mark of the strand with one mark. -/
theorem exists_ne_middleMark (y : (strandCode l 0).Mark) : ∃ x ≠ middleMark l,
    (strandFrame l 1 hl).place x = (strandFrame l 0 hl).place y := by
  rcases y with p | ⟨_, r⟩ | ⟨j, r⟩
  · exact ⟨Sum.inl p, Sum.inl_ne_inr, rfl⟩
  · exact r.elim0
  · exact ⟨Sum.inr (Sum.inr ⟨j, r⟩), fun h => (by cases h), rfl⟩

/-- When the mark in the middle of the strand is erased, it is identified with the bottom end point,
and every other mark stays. -/
def EraseRel (x : (strandFrame l 1 hl).diagram.Mark) (y : (strandFrame l 0 hl).diagram.Mark) :
    Prop :=
  x = middleMark l ∧ (1, 0, 0) = (strandFrame l 0 hl).place y ∨
    x ≠ middleMark l ∧ (strandFrame l 1 hl).place x = (strandFrame l 0 hl).place y

/-- The strand runs from its bottom end point to the mark in its middle. -/
theorem mem_arcs_strandCode :
    (Sum.inl (Sum.inl 0), middleMark l) ∈ (strandCode l 1).arcs := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨Sum.inr (Sum.inl 0), ?_, ?_⟩)
  · simp [KhovanovRozansky.allDarts]
  · have h : (strandCode l 1).orientation.out (Sum.inr (Sum.inl 0)) = true := rfl
    rw [KhovanovRozansky.Marking.arcsAt, dif_pos h]
    exact List.mem_cons_self

/-- The product of a strand with the interval shows that its mark is erased. -/
theorem shows_erase {S : TangleCobordism (strandTangle l hl) (strandTangle l hl)}
    (h : S.carrier = {p | p.1 ∈ longCarrier (strandTangle l hl)}) :
    S.Shows (strandFrame l 1 hl) (strandFrame l 0 hl) none (EraseRel l hl) 0 1 := by
  have hS : ∀ t, S.HasLevel (strandTangle l hl) t := TangleCobordism.hasLevel_of_product h
  have hne : (Sum.inl (Sum.inl 0) : (strandCode l 1).Mark) ≠ middleMark l := Sum.inl_ne_inr
  exact ⟨one_pos, Eventually.of_forall hS,
    Eventually.of_forall hS, Or.inl ⟨⟨empty_subset _, fun t _ x _ => (hS t).2.2.2.1 x⟩,
      ⟨Equiv.refl _, fun _ => rfl⟩, Sum.inl (Sum.inl 0), middleMark l, hne,
      Or.inl (mem_arcs_strandCode l),
      fun y => ⟨fun h => h.elim (fun h => Or.inr ⟨hne, h.2⟩) fun h => absurd rfl h.1,
        fun h => h.elim (fun h => absurd h.1 hne) fun h => Or.inl ⟨rfl, h.2⟩⟩,
      fun x hx y => ⟨fun h => h.elim (fun h => absurd h.1 hx) And.right, fun h => Or.inr ⟨hx, h⟩⟩,
      fun x hx => ((eq_middleMark_or l hl x).resolve_left hx).2, exists_ne_middleMark l hl⟩⟩

/-- The step that erases the mark in the middle of the strand. -/
noncomputable def eraseStep : Step (strandFrame l 1 hl) (strandFrame l 0 hl) :=
  ⟨none, EraseRel l hl, strandFrame l 1 hl, strandFrame l 0 hl,
    TangleCobordism.product (hasStraightEnds_strandTangle (hl := hl)), 0, 1, shows_erase l hl rfl⟩

/-- Erasing the mark of a strand is a movie of the product with the interval. -/
theorem presents_eraseStep {S : TangleCobordism (strandFrame l 1 hl).tangle
    (strandFrame l 0 hl).tangle} (h : S.carrier = {p | p.1 ∈ longCarrier (strandTangle l hl)}) :
    Movie.Presents (@Quiver.Hom.toPath _ (movieQuiver _) _ _ (eraseStep l hl)) S :=
  ⟨S, TangleCobordism.IsotopicB.refl S, 0, fun t _ => TangleCobordism.hasLevel_of_product h t,
    shows_erase l hl h⟩

end Erase

end FurtherTheorems.TangleMovie
