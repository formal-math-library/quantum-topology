/-
A disc crossing a sheet with a light half has trivial boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfBound
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfCircle
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetTurn
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideUnion

/-!
# A disc that crosses a sheet

Let a disc cross the pattern at most three times, meet the seams of a sheet twice and have a half
of key at most twice its crossings less eight. The surface parallel to the half has its boundary on
one disc, with a trivial side away from the sheet, or has none. So its crossings are few, no marked
circle meets the coloured gaps of the half, and these gaps with that side are a trivial side of the
disc.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.isAbsorbed`: the coloured gaps are absorbed.
* `PatternedComplex.Pattern.IsSheetHalf.hasTrivialBoundary_of_meets`: the trivial side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {D : C.Pattern} {S : Finset (Fin C.size)}
  {M : Finset (Fin (C.cut D).size)}

/-- Where all points of a dart are kept a part has all of them, with their numbers. -/
theorem partCount_and_val_oldPoint {P : C.Pattern} {keep : Point P.count → Prop} {d : Fin C.size}
    (hd : ∀ i, keep ⟨d, i⟩) :
    partCount keep d = P.count d ∧ ∀ i, (oldPoint keep ⟨d, i⟩).2.1 = i.1 := by
  classical
  have hu : keptNumbers keep d = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => by simp [keptNumbers, hd i]
  have hc : partCount keep d = P.count d := by
    rw [partCount, hu, Finset.card_univ, Fintype.card_fin]
  refine ⟨hc, fun i => ?_⟩
  have e := Finset.orderEmbOfFin_unique (s := keptNumbers keep d) (k := partCount keep d) rfl
    (f := Fin.cast hc) (fun _ => by rw [hu]; exact Finset.mem_univ _)
    fun _ _ hab => hab
  exact (congrArg Fin.val (congrFun e i)).symm

namespace IsSheetHalf

open Classical in
/-- **The coloured gaps of a light half are absorbed**, when the disc meets the seams of the sheet
twice. -/
theorem isAbsorbed (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S) (hb : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) (hv : C.HasSheetVertices S) (hD : D.IsDisc)
    (hcr : D.crossings ≤ 3)
    (hsum : ∑ d ∈ S with C.kind (C.flip d) ≠ .glued, D.count d = 2)
    (hkey : pushoffKey (h.pushable hS.pushable) ≤ 2 * (D.crossings : ℤ) - 8) :
    IsAbsorbed D M where
  pushable := h.pushable hS.pushable
  kind_eq x hx := hS.kind_eq _ (h.mem_of_halfColour hx)
  beside_iff p _ := by
    have e := h.halfSide_arc p
    simp only [halfSide] at e
    by_cases hp : cutEquiv D (.beside p) ∈ M <;> simp_all
  beside_of_along p _ hp := by
    have := h.part.flip_mem _ hp (by rw [cut_flip]; exact mem_compressedRegions.2 trivial)
    rwa [cut_flip] at this
  joined := by
    obtain ⟨q, -⟩ := hD.2.2
    exact h.exists_joined_place hS.pushable hb ⟨q⟩
  euler := h.card_halfSegments_le hS hb hv hD.2.1 (by omega)
  turn d e hd _ hde he := hv.sameCycle_turn hS hb hd (h.mem_of_halfColour he) hde
  no_circle := h.forall_halfColour_eq_false hS hb hsep hv hD hcr hsum hkey

open Classical in
/-- **A disc meeting the seams of a sheet with a light half has trivial boundary**, when the
discs with no more points than the surface parallel to the half have trivial sides off the
sheet. -/
theorem hasTrivialBoundary_of_meets (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hsep : C.HasSeparateCaps) (hclosed : C.HasClosedMarks)
    (hv : C.HasSheetVertices S) (hD : D.IsDisc) (hcr : D.crossings ≤ 3)
    (hsum : ∑ d ∈ S with C.kind (C.flip d) ≠ .glued, D.count d = 2)
    (hkey : pushoffKey (h.pushable hS.pushable) ≤ 2 * (D.crossings : ℤ) - 8)
    (hdiscs : ∀ Q : C.Pattern, Q.IsDisc → Q.crossings ≤ 3 →
      (∀ d, Q.count d ≤ (h.halfSurface hS.pushable).count d) →
        ∃ R, Q.IsTrivialSide R ∧ ∀ x : Place Q.count, x.1 ∈ S → R x = false) :
    D.HasTrivialBoundary := by
  have hkey2 : pushoffKey (h.pushable hS.pushable) ≤ -2 := by omega
  have hA := h.isAbsorbed hS hb hsep hv hD hcr hsum hkey
  have hM := h.pushable hS.pushable
  have hfree := h.part.free fun d => free_compressedRegions (D := D) hS.pushable hS.apart d
  obtain ⟨q, hqS, hqf⟩ : ∃ q : Point D.count, q.1 ∈ S ∧ C.kind (C.flip q.1) ≠ .glued := by
    obtain ⟨d, hd, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hsum.symm ▸ two_ne_zero :
        ∑ d ∈ S with C.kind (C.flip d) ≠ .glued, D.count d ≠ 0)
    exact ⟨⟨d, ⟨0, Nat.pos_of_ne_zero hpos⟩⟩, Finset.mem_filter.1 hd⟩
  have hqk : C.kind q.1 = .lake := hS.kind_eq _ hqS
  by_cases hp : ∃ p : Point (pushoff hM).count, (C.cut D).kind p.1 = .lake
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨keep, hk, hdisc, hcross, hall⟩ :=
      hM.exists_disc_part hfree h.connected hkey2 hp
    have hle : ∀ u, (Pattern.part hk).count u ≤ (pushoff hM).count u := fun u =>
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _) : partCount keep u ≤ _)
    have hT : IsOnSegments (Pattern.part hk) := fun r =>
      Nat.le_zero.1 ((hle _).trans (h.isOnSegments_pushoff hS.pushable r).le)
    obtain ⟨R, hR, hfalse⟩ := hdiscs _ (isDisc_lift hT hdisc)
      (by rw [crossings_lift hT]; omega)
      (fun d => count_lift_le hT (h.isOnSegments_pushoff hS.pushable) hle d)
    have hkeep : ∀ u, (C.cut D).kind u = .lake → ∀ i, keep ⟨u, i⟩ := fun u hu i => hall _ hu
    obtain ⟨r, hr⟩ := exists_oldPoint keep (hall p hp)
    have hrk : (C.cut D).kind r.1 = .lake := (congrArg (fun x => (C.cut D).kind x.1) hr).trans hp
    refine Exists.imp (fun _ e => e.1) (hA.exists_isTrivialSide_of_lift hD hsep hb hclosed hcr hT
      (fun u hu => (partCount_and_val_oldPoint (hkeep u hu)).1)
      (fun hM' x hx hxi => ?_) hR hrk
      (fun x hx => ?_) (fun x hx => hfalse _ (h.mem_of_halfColour (x := x.1) hx)))
    · have hx' : oldPoint keep x = ⟨x.1, ⟨x.2.1, hxi⟩⟩ :=
        Point.ext_val rfl ((partCount_and_val_oldPoint (hkeep x.1 hx)).2 x.2)
      have e := oldPoint_partArc hk x
      have hy : (C.cut D).kind ((Pattern.part hk).arc x).1 = .lake :=
        ((Pattern.part hk).kind_arc x).trans hx
      rw [hx'] at e
      refine ⟨congrArg Sigma.fst e, ?_⟩
      rw [← (partCount_and_val_oldPoint (hkeep _ hy)).2 ((Pattern.part hk).arc x).2]
      exact congrArg (fun z => z.2.1) e
    · rw [hD.apply_pointGap_eq hT hb hsep hR.isColouring hqk hx]
      exact hfalse _ hqS
  · have hnone : ∀ u, (C.cut D).kind u = .lake → (pushoff hM).count u = 0 := fun u hu => by
      by_contra e
      exact hp ⟨⟨u, ⟨0, Nat.pos_of_ne_zero e⟩⟩, hu⟩
    have hfk : C.kind (D.flipPoint q).1 = .lake := by
      rw [fst_flipPoint]
      cases hc : C.kind (C.flip q.1)
      · exact absurd hc hqf
      · rfl
      · exact absurd (by rwa [C.flip_flip]) (hS.pushable.flip_notMem_of_cap _ hc)
    have hfS : (D.flipPoint q).1 ∉ S := by
      rw [fst_flipPoint]
      exact hS.apart _ hqS
    obtain ⟨r, hrk, hrS, hrb⟩ : ∃ r : Point D.count, C.kind r.1 = .lake ∧ r.1 ∉ S ∧
        cutEquiv D (.beside r) ∈ M := by
      by_cases e : cutEquiv D (.beside (D.flipPoint q)) ∈ M
      · exact ⟨_, hfk, hfS, e⟩
      · refine ⟨D.arc (D.flipPoint q), (D.kind_arc _).trans hfk, fun e' => hfS
          ((hS.pushable.mem_iff_of_sameRegion (D.sameRegion_arc _)).1 e'), ?_⟩
        exact not_not.1 fun e' => e ((hA.beside_iff (D.flipPoint q) hfk).2 e')
    obtain ⟨col, hcol, -⟩ := hA.exists_isTrivialSide_of_no_point (T := pushoff hM) hD hsep hb
      hclosed hcr (fun u _ => rfl) hnone hrk
      (fun e => hrS (mem_compressedRegions.1 (h.part.subset e) :
        D.IsCompressedDart S (.along r))) hrb
    exact ⟨col, hcol⟩

end IsSheetHalf

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
