/-
The regions of a compressed set away from the disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.ComplexityBound
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses

/-!
# Regions away from a disc

A part of a set of lakes that a disc does not meet gives a part of the compressed set, its
segments. The two copies of the disc have in all a key of at least minus eight, so the key of the
segments is at most that of the part.

## Main definitions

* `PatternedComplex.Pattern.segRegions`: the segments on a set.

## Main results

* `PatternedComplex.Pattern.isPushablePart_segRegions`, `isJoined_segRegions`.
* `PatternedComplex.IsPushable.neg_four_le_pushoffKey`: keys with a side in a lake beside the set.
* `PatternedComplex.Pattern.pushoffKey_segRegions_le`: the key.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {L L' M N : Finset (Fin C.size)}

/-- A part is one of each smaller set that holds it. -/
theorem IsPushablePart.mono (hp : C.IsPushablePart L M) (hL : L' ⊆ L) (hM : M ⊆ L') :
    C.IsPushablePart L' M where
  subset := hM
  next_mem := hp.next_mem
  flip_mem d hd hd' := hp.flip_mem d hd (hL hd')
  glue_mem := hp.glue_mem

/-- A part of a part is one of the whole. -/
theorem IsPushablePart.trans (hN : C.IsPushablePart L N) (hM : C.IsPushablePart N M) :
    C.IsPushablePart L M where
  subset := hM.subset.trans hN.subset
  next_mem := hM.next_mem
  flip_mem d hd hd' := hM.flip_mem d hd (hN.flip_mem d (hM.subset hd) hd')
  glue_mem := hM.glue_mem

/-- A part of a lake sheet is one. -/
theorem IsLakeSheet.part (hL : C.IsLakeSheet L) (hM : C.IsPushablePart L M) :
    C.IsLakeSheet M where
  pushable := hM.pushable hL.pushable
  apart d hd e := hL.apart d (hM.subset hd) (hM.subset e)
  kind_eq d hd := hL.kind_eq d (hM.subset hd)
  mark_iff d hd := hL.mark_iff d (hM.subset hd)

/-- A joined set with an edge to a lake or cap outside has key at least minus four. -/
theorem IsPushable.neg_four_le_pushoffKey (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L) (hL : ∀ a b, IsJoined L a b)
    {v : Fin C.size} (hv : v ∉ L) (hfv : C.flip v ∈ L) (hk : C.kind v ≠ .glued) :
    -4 ≤ pushoffKey h := by
  classical
  have hcost := h.cost_pushoff_add_le hfree hL
  have hnn := (pushoff h).cost_nonneg
  rcases h.isBandRegion_or_exists_point hv hfv with hb | ⟨p, hp⟩
  · have : 0 < Nat.card {q : Quotient (bandPairSetoid L) //
        ∃ n, ⟦n⟧ = q ∧ C.kind n.1 ≠ .glued} :=
      Nat.card_pos_iff.2 ⟨⟨⟨⟦⟨v, hb⟩⟧, ⟨v, hb⟩, rfl, hk⟩⟩, inferInstance⟩
    omega
  · have : 0 < Nat.card {q : Quotient (FlagSurface.flagSetoid (pushoff h).arc
        (pushoff h).flipPoint (pushoff h).gluePoint) //
          ∃ p, ⟦p⟧ = q ∧ (pushoff h).gluePoint p = p} :=
      Nat.card_pos_iff.2 ⟨⟨⟨⟦p⟧, p, rfl,
        (pushoff h).gluePoint_eq_self (by rw [hp]; exact hk)⟩⟩, inferInstance⟩
    omega

namespace Pattern

variable (D : C.Pattern) (S : Finset (Fin C.size))

/-- A segment on a set. -/
def IsSegOn : D.CutDart → Prop
  | .seg x => x.1 ∈ S
  | .along _ => False
  | .beside _ => False

open Classical in
/-- The segments on a set, in the complex cut along the surface. -/
noncomputable def segRegions : Finset (Fin (C.cut D).size) :=
  Finset.univ.filter fun u => D.IsSegOn S ((cutEquiv D).symm u)

variable {D S}

/-- Membership in the segments on a set. -/
@[simp]
theorem mem_segRegions {u : D.CutDart} : cutEquiv D u ∈ D.segRegions S ↔ D.IsSegOn S u := by
  simp [segRegions]

variable (hA : C.IsApart S) (hM : C.IsPushablePart S M)
  (h0 : ∀ d ∈ M, D.count d = 0)

include hA hM h0 in
/-- **The segments on a part without points of the disc make up a part.** -/
theorem isPushablePart_segRegions :
    (C.cut D).IsPushablePart (D.compressedRegions S) (D.segRegions M) := by
  refine ⟨fun d hd => ?_, fun d => ?_, fun d hd hd' => ?_, fun d hd => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  · rw [mem_segRegions] at hd
    rw [mem_compressedRegions]
    rcases u with x | q | q
    exacts [hM.subset hd, hd.elim, hd.elim]
  · rw [cut_next, mem_segRegions, mem_segRegions]
    rcases u with x | q | q
    · by_cases hx : x.2.1 < D.count x.1
      · rw [cutNext, dif_pos hx]
        refine iff_of_false not_false fun e => ?_
        change x.1 ∈ M at e
        have := h0 _ e
        omega
      · rw [cutNext, dif_neg hx]
        exact hM.next_mem x.1
    · refine iff_of_false (fun e => ?_) not_false
      change (D.arc q).1 ∈ M at e
      exact absurd (h0 _ e) (Nat.ne_zero_of_lt (D.arc q).2.2)
    · exact Iff.rfl
  · rw [mem_segRegions] at hd
    rw [cut_flip, mem_compressedRegions] at hd'
    rcases u with x | q | q
    · exact absurd hd' (hA x.1 (hM.subset hd))
    · exact hd.elim
    · exact hd.elim
  · rw [cut_flip, mem_segRegions] at hd
    rw [cut_glue, cut_flip, mem_segRegions]
    rcases u with x | q | q
    · by_cases hk : C.kind x.1 = .glued
      · simp only [cutGlue, if_pos hk, cutFlip, IsSegOn]
        exact hM.glue_mem _ hd
      · simp only [cutGlue, if_neg hk]
        exact hd
    · exact hd.elim
    · exact hd.elim

include h0 in
/-- What the segments on a part leave of the compressed set. -/
theorem compressedRegions_sdiff_segRegions :
    D.compressedRegions S \ D.segRegions M = D.compressedRegions (S \ M) := by
  ext d
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rw [Finset.mem_sdiff, mem_compressedRegions, mem_compressedRegions, mem_segRegions]
  rcases u with x | q | q
  · exact Finset.mem_sdiff.symm
  · show q.1 ∈ S ∧ ¬ False ↔ q.1 ∈ S \ M
    rw [Finset.mem_sdiff, and_congr_right_iff]
    exact fun _ => iff_of_true not_false fun e => absurd (h0 _ e) (Nat.ne_zero_of_lt q.2.2)
  · exact iff_of_true ⟨trivial, not_false⟩ trivial

/-- The segments on a difference. -/
theorem segRegions_sdiff (N M : Finset (Fin C.size)) :
    D.segRegions N \ D.segRegions M = D.segRegions (N \ M) := by
  ext d
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rw [Finset.mem_sdiff, mem_segRegions, mem_segRegions, mem_segRegions]
  rcases u with x | q | q
  exacts [Finset.mem_sdiff.symm, ⟨fun e => e.1, fun e => e.elim⟩, ⟨fun e => e.1, fun e => e.elim⟩]

/-- Segments on a smaller set. -/
theorem segRegions_subset {N M : Finset (Fin C.size)} (h : M ⊆ N) :
    D.segRegions M ⊆ D.segRegions N := fun d hd => by
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rw [mem_segRegions] at hd ⊢
  rcases u with x | q | q
  exacts [h hd, hd.elim, hd.elim]

include h0 in
/-- The segments on a joined set without points of the disc are joined. -/
theorem isJoined_segRegions (hj : ∀ a b, IsJoined M a b) (u v : {d // d ∈ D.segRegions M}) :
    IsJoined (D.segRegions M) u v := by
  classical
  let g : {d // d ∈ M} → {d // d ∈ D.segRegions M} := fun a =>
    ⟨cutEquiv D (.seg ⟨a.1, 0⟩), mem_segRegions.2 a.2⟩
  have hsurj : Function.Surjective g := fun ⟨d, hd⟩ => by
    obtain ⟨w, rfl⟩ := (cutEquiv D).surjective d
    have hw := mem_segRegions.1 hd
    rcases w with x | q | q
    · refine ⟨⟨x.1, hw⟩, Subtype.ext (congrArg (cutEquiv D ∘ CutDart.seg) ?_)⟩
      refine Place.ext_val rfl (show 0 = x.2.1 from ?_)
      have := x.2.2
      have := h0 _ hw
      omega
    · exact hw.elim
    · exact hw.elim
  obtain ⟨a, rfl⟩ := hsurj u
  obtain ⟨c, rfl⟩ := hsurj v
  induction hj a c with
  | rel a c e =>
    have hca := h0 _ a.2
    refine .rel _ _ ?_
    rcases e with e | e | e
    · refine .inl ?_
      show _ = (C.cut D).next _
      rw [cut_next]
      refine congrArg (cutEquiv D) (Eq.symm ?_)
      refine D.cutNext_seg_eq_seg (by simp [hca]) ?_ rfl
      exact e
    · refine .inr (.inl ?_)
      show _ = (C.cut D).flip _
      rw [cut_flip]
      exact congrArg (cutEquiv D ∘ CutDart.seg) (Place.ext_val e (by simp [hca]))
    · refine .inr (.inr ?_)
      show _ = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip _))
      rw [cut_flip, cut_glue, cut_flip]
      refine congrArg (cutEquiv D) ?_
      by_cases hk : C.kind (C.flip a.1) = .glued
      · simp only [cutFlip, cutGlue, if_pos hk]
        exact congrArg CutDart.seg (Place.ext_val e (by simp [D.count_glue, D.count_flip, hca]))
      · simp only [cutFlip, cutGlue, if_neg hk]
        exact congrArg CutDart.seg (Place.ext_val
          (by rw [e, C.glue_eq_self hk]) (by simp [D.count_flip, hca]))
  | refl a => exact .refl _
  | symm a c _ ih => exact .symm _ _ ih
  | trans a c e _ _ ih ih' => exact .trans _ _ _ ih ih'

variable {q₀ : Point D.count}

/-- **The copies of a surface with a point in a lake have key at least minus eight.** -/
theorem neg_eight_le_pushoffKey_copies (hD : D.IsConnected) (hq₀ : C.kind q₀.1 ≠ .glued)
    (h : (C.cut D).IsPushable (D.compressedRegions ∅)) : -8 ≤ pushoffKey h := by
  classical
  have hne : C.IsPushable (∅ : Finset (Fin C.size)) :=
    ⟨by simp, by simp, by simp, by simp⟩
  have hA : C.IsApart (∅ : Finset (Fin C.size)) := by simp [IsApart]
  have hfree : ∀ d ∈ D.compressedRegions (∅ : Finset (Fin C.size)),
      (C.cut D).flip d ∈ D.compressedRegions ∅ →
        (C.cut D).flip ((C.cut D).next d) ∉ D.compressedRegions ∅ :=
    fun d => free_compressedRegions hne hA d
  have hall : ∀ a, IsJoined (D.compressedRegions ∅) (besideDart D ∅ q₀) a ∨
      IsJoined (D.compressedRegions ∅) (besideDart D ∅ (D.arc q₀)) a := by
    rintro ⟨d, hd⟩
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    have hu := mem_compressedRegions.1 hd
    rcases u with x | q | q
    · simp [IsCompressedDart] at hu
    · simp [IsCompressedDart] at hu
    · exact (isJoined_besideDart hD q₀ q).imp (fun e => e.1) fun e => e.2
  obtain ⟨K, hK, hyK, hKj, hRj, hzR⟩ := exists_isPushablePart_of_joined_two h hall
  have hside : ∀ q : Point D.count, C.kind q.1 ≠ .glued →
      cutEquiv D (.along q) ∉ D.compressedRegions ∅ ∧
        (C.cut D).flip (cutEquiv D (.along q)) = (besideDart D ∅ q).1 ∧
        (C.cut D).kind (cutEquiv D (.along q)) ≠ .glued := fun q hq => by
    refine ⟨fun e => ?_, by rw [cut_flip]; rfl, by rw [cut_kind]; exact hq⟩
    simpa [IsCompressedDart] using mem_compressedRegions.1 e
  by_cases hKL : K = D.compressedRegions ∅
  · exact (h.four_mul_complexity_pushoff_le hfree (hKL ▸ hKj)).2
  obtain ⟨a₁, a₂, a₃⟩ := hside q₀ hq₀
  obtain ⟨b₁, b₂, b₃⟩ := hside (D.arc q₀) (by rw [D.kind_arc]; exact hq₀)
  have hk₁ := (hK.pushable h).neg_four_le_pushoffKey (hK.free hfree) hKj
    (fun e => a₁ (hK.subset e)) (by rw [a₂]; exact hyK) a₃
  have hk₂ := ((hK.compl h).pushable h).neg_four_le_pushoffKey ((hK.compl h).free hfree) hRj
    (fun e => b₁ (Finset.mem_sdiff.1 e).1) (by rw [b₂]; exact hzR hKL) b₃
  rw [hK.pushoffKey_add h]
  omega

/-- **The key of the segments on a lake sheet without points of the disc.** -/
theorem pushoffKey_segRegions_le (hM : C.IsLakeSheet M) (h0 : ∀ d ∈ M, D.count d = 0)
    (hD : D.IsDisc) (hcr : D.crossings = 0)
    (h : (C.cut D).IsPushable (D.segRegions M)) : pushoffKey h ≤ pushoffKey hM.pushable := by
  classical
  obtain ⟨hconn, hχ, q₀, hq₀⟩ := hD
  have hMM : C.IsPushablePart M M := ⟨subset_rfl, hM.pushable.next_mem, fun d hd e => e,
    fun d e => (hM.pushable.flip_glue_mem d).2 e⟩
  have hL := isPushable_compressedRegions (D := D) hM.pushable
  have hpart := isPushablePart_segRegions hM.apart hMM h0
  have hadd := hpart.pushoffKey_add hL
  have hrest : D.compressedRegions M \ D.segRegions M = D.compressedRegions ∅ := by
    rw [compressedRegions_sdiff_segRegions h0, Finset.sdiff_self]
  have hB := neg_eight_le_pushoffKey_copies (q₀ := q₀) hconn (by rw [hq₀]; decide)
    (hrest ▸ (hpart.compl hL).pushable hL)
  have hcongr : ∀ {A B : Finset (Fin (C.cut D).size)} (hA : (C.cut D).IsPushable A)
      (hB : (C.cut D).IsPushable B), A = B → pushoffKey hA = pushoffKey hB := by
    rintro A B hA hB rfl
    rfl
  have hkey := D.pushoffKey_compressed_le hM
  rw [hadd, hcongr ((hpart.compl hL).pushable hL) (hrest ▸ (hpart.compl hL).pushable hL) hrest, hcr,
    hχ] at hkey
  change pushoffKey h + _ ≤ _ at hkey
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
