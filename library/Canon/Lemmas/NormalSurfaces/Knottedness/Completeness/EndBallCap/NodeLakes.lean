/-
The old lakes of the node of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Counts
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.NodeConnected
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.PartAgree
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.FaceCount
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The old lakes of the node

On the part of an end ball the pushed ball colours one gap of each old lake dart off the band and
no other gap. From this gap the rim of its face runs to that of the next dart off the band, so
each old lake of the part has one face of the colour, and each edge of it two gaps. So the old
lakes off the band are an open disc, as the colour is.

## Main definitions

* `IsEndColour.innerGap`, `sideGapsEquiv`: the coloured gaps are the old lake darts off the band.

## Main results

* `IsEndColour.two_mul_card_segments`: each edge has two.
* `IsEndColour.card_faces`: each old lake has one face.
* `IsEndColour.inner_euler`: the old lakes off the band are an open disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

namespace IsEndColour

variable {h : P.IsEndBall s K b U} {hS : C.HasSteadyBridges} {hcap : C.HasSeparateCaps}
  {hs : P.IsCoorientation s} {N : Finset (Fin (C.cut P).size)}
  {col : Place (h.pushed hS hcap hs).count → Bool}

open Classical in
/-- The number of the gap of a dart that is inside. -/
noncomputable def innerIndex (d : Fin (C.cut P).size) :
    Fin ((h.pushed hS hcap hs).count d + 1) :=
  ⟨if bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) d
    then 1 else 0, by
    rw [h.count_pushed hS hcap hs]
    unfold markCount
    split_ifs <;> omega⟩

/-- The gap of a dart that is inside. -/
noncomputable def innerGap (d : Fin (C.cut P).size) : Place (h.pushed hS hcap hs).count :=
  ⟨d, innerIndex d⟩

variable (hcol : P.IsEndColour h hS hcap hs N col)
include hcol

/-- The gap of an old lake dart off the band is coloured. -/
theorem colour_innerGap {d : Fin (C.cut P).size} (hd : d ∈ P.innerLakeDarts s b K U N) :
    col (innerGap d) = true := by
  simp only [innerLakeDarts, Finset.mem_filter] at hd
  refine (hcol.middle (innerGap d) hd.1 hd.2.1).2 ⟨hd.2.2, ?_⟩
  simp only [innerGap, innerIndex]
  congr

/-- A coloured gap is that of an old lake dart off the band. -/
theorem exists_of_colour {x : Place (h.pushed hS hcap hs).count}
    (hk : (C.cut P).kind x.1 = .lake) (hx : col x = true) :
    x.1 ∈ P.innerLakeDarts s b K U N ∧ innerGap x.1 = x := by
  have hold : P.IsOldLakeDart x.1 := ⟨hk, fun p e => by
    obtain ⟨d, i⟩ := x
    cases e
    have h0 := hcol.beside p i
    exact absurd (hx.symm.trans h0) (by decide)⟩
  have hN := hcol.mem x hk hx
  obtain ⟨hb, hi⟩ := (hcol.middle x hN hold).1 hx
  refine ⟨by simp [innerLakeDarts, hN, hold, hb], Place.ext_val rfl ?_⟩
  simp only [innerGap, innerIndex, hi]

/-- **The coloured gaps are the old lake darts of the part off the band.** -/
noncomputable def sideGapsEquiv :
    {d // d ∈ P.innerLakeDarts s b K U N} ≃ (h.pushed hS hcap hs).sideGaps col where
  toFun d := ⟨innerGap d.1, by
    classical
    exact (Finset.mem_filter.1 d.2).2.1.1, hcol.colour_innerGap d.2⟩
  invFun x := ⟨x.1.1, (hcol.exists_of_colour x.2.1 x.2.2).1⟩
  left_inv d := rfl
  right_inv x := Subtype.ext (hcol.exists_of_colour x.2.1 x.2.2).2

/-- **Each edge has two coloured gaps.** -/
theorem two_mul_card_segments (hsep : (C.cut P).HasSeparateCaps) :
    2 * Nat.card (Quotient ((h.pushed hS hcap hs).gapSetoid.comap
      (Subtype.val : (h.pushed hS hcap hs).sideGaps col → _))) =
      (P.innerLakeDarts s b K U N).card := by
  classical
  have hne : ∀ x : (h.pushed hS hcap hs).sideGaps col, (C.cut P).kind x.1.1 ≠ .glued :=
    fun x => by
      rw [x.2.1]
      decide
  have hmate : ∀ x : (h.pushed hS hcap hs).sideGaps col,
      (C.cut P).kind ((h.pushed hS hcap hs).mateGap x.1).1 = .lake ∧
      col ((h.pushed hS hcap hs).mateGap x.1) = true := fun x => ⟨hsep _ x.2.1, by
    rw [← hcol.isTrivialSide.isColouring.segment _ _
      ((gapSetoid_iff_mateGap (h.pushed hS hcap hs) (hne x)
        (by rw [fst_mateGap, hsep _ x.2.1]; decide)).2
        (Or.inr rfl))]
    exact x.2.2⟩
  let g : Perm ((h.pushed hS hcap hs).sideGaps col) := 
    Function.Involutive.toPerm (fun x => ⟨(h.pushed hS hcap hs).mateGap x.1, hmate x⟩)
    fun x => Subtype.ext ((h.pushed hS hcap hs).mateGap_mateGap x.1)
  have : Finite ((h.pushed hS hcap hs).sideGaps col) :=
    inferInstanceAs (Finite {x // _})
  set q := (h.pushed hS hcap hs).gapSetoid.comap
    (Subtype.val : (h.pushed hS hcap hs).sideGaps col → _)
  have hq : ∀ x, Quotient.mk q (g x) = Quotient.mk q x := fun x =>
    (Quotient.sound (s := q) (show (h.pushed hS hcap hs).gapSetoid x.1 (g x).1 from
      (gapSetoid_iff_mateGap (h.pushed hS hcap hs) (hne x) (hne (g x))).2 (Or.inr rfl))).symm
  have hout : ∀ x, (Quotient.mk q x).out = x ∨ (Quotient.mk q x).out = g x := fun x => by
    have hr : (h.pushed hS hcap hs).gapSetoid x.1 (Quotient.mk q x).out.1 :=
      Setoid.symm' _ (Quotient.mk_out (s := q) x)
    exact ((gapSetoid_iff_mateGap (h.pushed hS hcap hs) (hne x) (hne _)).1 hr).imp
      Subtype.ext Subtype.ext
  have hgne : ∀ x, g x ≠ x := fun x e =>
    boundaryMate_ne (hne x) (((h.pushed hS hcap hs).fst_mateGap x.1).symm.trans
      (congrArg (fun z : (h.pushed hS hcap hs).sideGaps col => z.1.1) e))
  have hcard := card_eq_two_mul_half g
    (fun x => Subtype.ext ((h.pushed hS hcap hs).mateGap_mateGap x.1))
    (S := fun _ => True) (H := fun x => (Quotient.mk q x).out = x) (fun _ _ => trivial)
    fun x _ => by
      rw [hq]
      rcases hout x with e | e <;> rw [e]
      · exact iff_of_false (fun e' => hgne x e'.symm) fun f => f rfl
      · exact iff_of_true rfl (hgne x)
  rw [← Nat.card_eq_finsetCard, Nat.card_congr hcol.sideGapsEquiv,
    ← Nat.card_congr (Equiv.subtypeUnivEquiv (p :=
      fun _ : (h.pushed hS hcap hs).sideGaps col => True) fun _ => trivial),
    hcard]
  refine congrArg (2 * ·) (Nat.card_congr
    ⟨fun c => ⟨c.out, trivial, by rw [Quotient.out_eq]⟩, fun x => Quotient.mk q x.1,
      fun c => Quotient.out_eq c, fun x => Subtype.ext x.2.2⟩)

/-- The rim of the face of a coloured gap runs to the gap of the next dart off the band. -/
theorem nextGap_innerGap {d : Fin (C.cut P).size} (hd : d ∈ P.innerLakeDarts s b K U N) :
    ∃ hb : ¬ P.capBand s b K U d,
      (h.pushed hS hcap hs).nextGap (innerGap d) =
        innerGap (h := h) (hS := hS) (hcap := hcap) (hs := hs)
          (firstReturn (C.cut P).next (fun e => ¬ P.capBand s b K U e) ⟨d, hb⟩).1 := by
  classical
  obtain ⟨hdN, hold, hb⟩ := Finset.mem_filter.1 hd
  refine ⟨hb, ?_⟩
  set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  have hk : (C.cut P).kind (innerGap (h := h) (hS := hS) (hcap := hcap) (hs := hs) d).1 = .lake :=
    hold.1
  have hk' : (C.cut P).kind ((h.pushed hS hcap hs).nextGap (innerGap d)).1 = .lake := by
    rw [kind_nextGap]; exact hk
  have hcn : col ((h.pushed hS hcap hs).nextGap (innerGap d)) = true := by
    rw [hcol.isTrivialSide.isColouring.apply_nextGap hk]
    exact hcol.colour_innerGap hd
  obtain ⟨hmem, hgap⟩ := hcol.exists_of_colour hk' hcn
  rw [← hgap]
  refine congrArg innerGap ?_
  have hcnt : (h.pushed hS hcap hs).count d = markCount (bandEndTail (C := X) (P.capBand s b K U))
      (bandEndHead (C := X) (P.capBand s b K U)) d := h.count_pushed hS hcap hs d
  by_cases hh : bandEndHead (C := X) (P.capBand s b K U) d
  · have hlt : (innerGap (h := h) (hS := hS) (hcap := hcap) (hs := hs) d).2.1 <
        (h.pushed hS hcap hs).count d := by
      rw [hcnt]
      simp only [innerGap, innerIndex, markCount, hh, if_true]
      split_ifs <;> omega
    unfold nextGap
    split
    swap
    · next hlt' => exact absurd hlt hlt'
    have e : (⟨d, ⟨(innerIndex (h := h) (hS := hS) (hcap := hcap) (hs := hs) d).1, hlt⟩⟩ :
        Point (h.pushed hS hcap hs).count) = headPoint hh :=
      Point.ext_val rfl (by
        simp only [headPoint, innerIndex, markCount, hh, if_true]
        split_ifs <;> simp)
    show (H.markArc (⟨d, ⟨(innerIndex (h := h) (hS := hS) (hcap := hcap) (hs := hs) d).1,
      hlt⟩⟩ : Point (h.pushed hS hcap hs).count)).1 = _
    erw [e, H.markArc_headPoint hh]
    rfl
  · have hlt : ¬ (innerGap (h := h) (hS := hS) (hcap := hcap) (hs := hs) d).2.1 <
        (h.pushed hS hcap hs).count d := by
      rw [hcnt]
      simp only [innerGap, innerIndex, markCount, hh, if_false]
      split_ifs <;> omega
    have hn : ¬ P.capBand s b K U ((C.cut P).next d) := by
      have := (Finset.mem_filter.1 hmem).2.2
      unfold nextGap at this
      split at this
      · next hlt' => exact absurd hlt' hlt
      · exact this
    unfold nextGap
    split
    · next hlt' => exact absurd hlt' hlt
    show (C.cut P).next d = _
    have ht : returnTime (C.cut P).next (fun e => ¬ P.capBand s b K U e) ⟨d, hb⟩ = 0 :=
      returnTime_eq (by simpa using hn) fun j hj => absurd hj (Nat.not_lt_zero j)
    show _ = ((C.cut P).next ^ (returnTime (C.cut P).next _ ⟨d, hb⟩ + 1)) d
    rw [ht, zero_add, pow_one]

/-- **Each old lake of the part with a dart off the band has one coloured face.** -/
theorem card_faces (hN : P.IsEndPart h N)
    (hreg : ∀ d ∈ N, P.IsOldLakeDart d → ∃ n, ¬ P.capBand s b K U ((C.cut P).next^[n] d)) :
    Nat.card (Quotient ((h.pushed hS hcap hs).faceSetoid.comap
        (Subtype.val : (h.pushed hS hcap hs).sideGaps col → _))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // d ∈ N ∧ P.IsOldLakeDart d} → Fin (C.cut P).size))) := by
  classical
  let P₀ : (h.pushed hS hcap hs).sideGaps col → {d // d ∈ N ∧ P.IsOldLakeDart d} := fun x =>
    ⟨x.1.1, Finset.mem_filter.1 (hcol.exists_of_colour x.2.1 x.2.2).1 |>.imp_right (·.1)⟩
  have hiter : ∀ (n : ℕ) (d : Fin (C.cut P).size), d ∈ N → P.IsOldLakeDart d →
      (C.cut P).next^[n] d ∈ N ∧ P.IsOldLakeDart ((C.cut P).next^[n] d) := by
    intro n d hd ho
    induction n with
    | zero => exact ⟨hd, ho⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hN.next_mem _).2 ih.1, ih.2.next⟩
  have key : ∀ (n : ℕ) (d : Fin (C.cut P).size), d ∈ P.innerLakeDarts s b K U N →
      ¬ P.capBand s b K U ((C.cut P).next^[n] d) →
      (h.pushed hS hcap hs).faceSetoid (innerGap d) (innerGap ((C.cut P).next^[n] d)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Setoid.refl' _ _
      obtain ⟨hb, hnext⟩ := hcol.nextGap_innerGap hd
      set r := returnTime (C.cut P).next (fun e => ¬ P.capBand s b K U e) ⟨d, hb⟩ with hr
      have hle : r + 1 ≤ n := by
        by_contra hlt
        exact not_mem_of_le_returnTime (π := (C.cut P).next) hpos (show n ≤ r by omega)
          (by rwa [Perm.coe_pow])
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle
      have hd' : (C.cut P).next^[r + 1] d ∈ P.innerLakeDarts s b K U N := by
        obtain ⟨h₁, h₂, -⟩ := Finset.mem_filter.1 hd
        refine Finset.mem_filter.2 ⟨(hiter _ _ h₁ h₂).1, (hiter _ _ h₁ h₂).2, ?_⟩
        rw [← Perm.coe_pow]
        exact (firstReturn (C.cut P).next (fun e => ¬ P.capBand s b K U e) ⟨d, hb⟩).2
      rw [Function.iterate_add_apply] at hn ⊢
      refine Setoid.trans' _ (Relation.EqvGen.rel _ _ ?_) (ih m (by omega) _ hd' hn)
      rw [hnext, ← Perm.coe_pow]
      rfl
  refine Nat.card_eq_of_bijective (Quotient.map P₀ fun x y hxy => ?_) ⟨?_, ?_⟩
  · exact IsHeight.sameRegion_of_faceSetoid hxy
  · rintro ⟨x⟩ ⟨y⟩ e
    obtain ⟨n, hn⟩ := SameRegion.exists_iterate
      (Quotient.exact (s := (Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // d ∈ N ∧ P.IsOldLakeDart d} → _)) e :
          (C.cut P).SameRegion x.1.1 y.1.1)
    obtain ⟨hx, hx'⟩ := hcol.exists_of_colour x.2.1 x.2.2
    obtain ⟨hy, hy'⟩ := hcol.exists_of_colour y.2.1 y.2.2
    refine Quotient.sound (show (h.pushed hS hcap hs).faceSetoid x.1 y.1 from ?_)
    change (C.cut P).next^[n] x.1.1 = y.1.1 at hn
    rw [← hx', ← hy', ← hn]
    exact key n _ hx (by rw [hn]; exact (Finset.mem_filter.1 hy).2.2)
  · rintro ⟨⟨d, hd, ho⟩⟩
    obtain ⟨n, hn⟩ := hreg d hd ho
    have hmem : (C.cut P).next^[n] d ∈ P.innerLakeDarts s b K U N :=
      Finset.mem_filter.2 ⟨(hiter n d hd ho).1, (hiter n d hd ho).2, hn⟩
    exact ⟨Quotient.mk _ ⟨innerGap _, (hiter n d hd ho).2.1, hcol.colour_innerGap hmem⟩,
      Quotient.sound (show (C.cut P).SameRegion _ d from
        (sameRegion_iterate_next n d).symm)⟩

/-- **The old lakes of the part off the band are an open disc.** -/
theorem inner_euler (hN : P.IsEndPart h N) (hnd : ∃ p, U p ∧ U (P.gluePoint p)) :
    2 * (Nat.card (Quotient ((((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid).comap
        (Subtype.val : {d // d ∈ P.innerLakeDarts s b K U N ∧
          ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
            (P.capBand s b K U) d} → Fin (C.cut P).size))) : ℤ) -
      (P.innerLakeDarts s b K U N).card +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // d ∈ N ∧ P.IsOldLakeDart d} → Fin (C.cut P).size))) = 2 := by
  classical
  have hdisc := hcol.isTrivialSide.isDiscSide.2
  have hE := hcol.two_mul_card_segments (hcap.cut hS P)
  have hF := hcol.card_faces hN fun d _ hd => h.exists_not_capBand hS hcap hs hnd hd
  have hiff : ∀ d, ((C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true) ↔
      d ∈ P.innerLakeDarts s b K U N ∧
        ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U) d := fun d => by
    refine ⟨fun ⟨hk, hd⟩ => ?_, fun ⟨hd, ht⟩ => ?_⟩
    · obtain ⟨hmem, -⟩ := hcol.exists_of_colour (x := ⟨d, 0⟩) hk hd
      obtain ⟨hN', ho, -⟩ := Finset.mem_filter.1 hmem
      exact ⟨hmem, ((hcol.zero d hN' ho).1 hd).2⟩
    · obtain ⟨hN', ho, hb⟩ := Finset.mem_filter.1 hd
      exact ⟨ho.1, (hcol.zero d hN' ho).2 ⟨hb, ht⟩⟩
  have hV : Nat.card (Quotient ((((C.cut P).unglue
      h.isUngluable_frontierRegions).vertexSetoid).comap
      (Subtype.val : {d // d ∈ P.innerLakeDarts s b K U N ∧
        ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U) d} → Fin (C.cut P).size))) =
      Nat.card (Quotient ((C.cut P).vertexSetoid.comap
        (Subtype.val : {d // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true} →
          Fin (C.cut P).size))) := by
    refine Nat.card_congr (Quotient.congr
      (Equiv.subtypeEquivRight fun d => (hiff d).symm) fun x y => ?_)
    obtain ⟨hN', -, hb⟩ := Finset.mem_filter.1 x.2.1
    exact hN.vertexSetoid_iff hS hcap hs hN' hb x.2.2
  rw [hV, ← hE, ← hF]
  push_cast
  linarith

end IsEndColour

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
