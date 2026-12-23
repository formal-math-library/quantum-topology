/-
The parts of the regions pushed off by a compression, at the copies of the disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.DualSurface
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Drop
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses

/-!
# Parts of a compression at the copies of the disc

The regions pushed off by a compression are the compressed lakes of one side of the surface, so
they are free and pure, and so are their parts. If a part holds one copy of the disc at a point
and not the other, then it holds one copy at every point: the copy beside a point changes along
each arc, across the edge of the point and to a glued point.

## Main results

* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressor.free_pushSet`,
  `NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressor.isPure_pushSet`.
* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.beside_flipPoint_mem_iff_not`: one copy
  at every point.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

namespace IsPushablePart

variable {L M : Finset (Fin C.size)} (hp : C.IsPushablePart L M)
include hp

/-- A part sees the edges inside it as the whole set does. -/
theorem flip_mem_iff {d : Fin C.size} (hd : d ∈ M) : C.flip d ∈ M ↔ C.flip d ∈ L :=
  ⟨fun e => hp.subset e, hp.flip_mem d hd⟩

/-- A part of a pure set is pure. -/
theorem isPure (hL : IsPushable.IsPure L) : IsPushable.IsPure M := fun d hd hflip hk => by
  have he : C.flip (C.glue (C.flip d)) ∈ M := hp.glue_mem _ (by rwa [C.flip_flip])
  rw [hp.flip_mem_iff ((hp.next_mem d).2 hd),
    hp.flip_mem_iff ((hp.next_mem _).1 (by simpa using he))]
  exact hL d (hp.subset hd) (fun e => hflip (hp.flip_mem d hd e)) hk

end IsPushablePart

namespace Pattern

variable {P : C.Pattern}

variable {D : (C.cut P).Pattern} {s : Point P.count → Bool} {b : Bool}

/-- No corner has three regions pushed off. -/
theorem IsCompressor.free_pushSet (h : IsCompressor D s b) :
    ∀ d ∈ pushSet D s b, ((C.cut P).cut D).flip d ∈ pushSet D s b →
      ((C.cut P).cut D).flip (((C.cut P).cut D).next d) ∉ pushSet D s b := by
  rw [h.pushSet_eq]
  have hS := h.coorientation.isLakeSheet_sheetLakes (b := !b)
  exact free_compressedRegions hS.pushable hS.apart

/-- The compressed set of lakes without common edges is pure. -/
theorem isPure_compressedRegions {C : PatternedComplex} {D : C.Pattern}
    {S : Finset (Fin C.size)} (hS : C.IsPushable S) (hA : C.IsApart S) :
    IsPushable.IsPure (D.compressedRegions S) := by
  have hprev : ∀ u v : D.CutDart, D.cutNext v = u →
      (C.cut D).next⁻¹ (cutEquiv D u) = cutEquiv D v := fun u v e => by
    rw [← e, ← cut_next]
    exact Equiv.symm_apply_apply _ _
  intro d hd hflip hk
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rw [cut_flip, mem_compressedRegions] at hflip
  rw [cut_flip, cut_kind] at hk
  rw [mem_compressedRegions] at hd
  rw [cut_next, cut_flip, cut_flip, cut_glue, cut_flip, mem_compressedRegions]
  rcases u with y | q | q
  · replace hk : C.kind (C.flip y.1) = .glued := hk
    replace hd : y.1 ∈ S := hd
    have hd' : C.flip (C.glue (C.flip y.1)) ∈ S := (hS.flip_glue_mem _).2 (by rwa [C.flip_flip])
    have hc : D.count (C.flip (C.glue (C.flip y.1))) = D.count y.1 := by
      rw [D.count_flip, D.count_glue, D.count_flip]
    have := y.2.2
    have he : D.cutFlip (D.cutGlue (D.cutFlip (.seg y))) = .seg
        ⟨C.flip (C.glue (C.flip y.1)), ⟨D.count y.1 - y.2.1, by omega⟩⟩ := by
      simp only [cutFlip, cutGlue, if_pos hk]
      refine congrArg CutDart.seg (Place.ext_val rfl ?_)
      simp only [D.count_glue, D.count_flip]
      omega
    rw [he]
    have hend : ∀ z : Place D.count, z.1 ∈ S →
        ¬ D.IsCompressedDart S (D.cutFlip (.seg z)) := fun z hz => hA z.1 hz
    by_cases hlast : y.2.1 < D.count y.1
    · rw [D.cutNext_seg_eq_along (q := ⟨y.1, ⟨y.2.1, hlast⟩⟩) rfl rfl]
      let r : Point D.count :=
        ⟨C.flip (C.glue (C.flip y.1)), ⟨D.count y.1 - y.2.1 - 1, by omega⟩⟩
      rw [hprev _ (.along (D.arc r)) (by
        rw [cutNext.eq_2, D.arc_arc]
        refine congrArg CutDart.seg (Place.ext_val rfl ?_)
        simp only [Point.place, Fin.val_succ, r]
        omega), cut_flip, mem_compressedRegions]
      exact Iff.rfl
    · rw [D.cutNext_seg_eq_seg (y := ⟨C.next y.1, 0⟩) (by omega) rfl rfl]
      let w : Fin C.size := C.next⁻¹ (C.flip (C.glue (C.flip y.1)))
      have hw : C.next w = C.flip (C.glue (C.flip y.1)) := Equiv.apply_symm_apply _ _
      rw [hprev _ (.seg ⟨w, Fin.last _⟩) (D.cutNext_seg_eq_seg rfl hw.symm (by
        show D.count y.1 - y.2.1 = 0
        omega)), cut_flip, mem_compressedRegions]
      refine iff_of_false (hend _ ((hS.next_mem _).2 hd)) (hend _ ?_)
      exact (hS.next_mem w).1 (by rwa [hw])
  · exact absurd trivial hflip
  · replace hk : C.kind q.1 = .glued := hk
    have he : D.cutFlip (D.cutGlue (D.cutFlip (.beside q))) =
        .beside (D.gluePoint (D.arc q)) := by
      simp only [cutFlip, cutGlue, if_pos hk]
    rw [he, hprev _ (.beside (D.flipPoint (D.gluePoint q))) (by
      rw [cutNext.eq_3, D.flipPoint_flipPoint, D.arc_gluePoint]), cut_flip,
      mem_compressedRegions]
    show (D.arc (D.flipPoint q)).1 ∈ S ↔ (D.flipPoint (D.gluePoint q)).1 ∈ S
    rw [hS.mem_iff_of_sameRegion (D.sameRegion_arc (D.flipPoint q)), D.fst_flipPoint,
      D.fst_flipPoint, D.fst_gluePoint, hS.flip_glue_mem]

/-- The regions pushed off are pure. -/
theorem IsCompressor.isPure_pushSet (h : IsCompressor D s b) :
    IsPushable.IsPure (pushSet D s b) := by
  rw [h.pushSet_eq]
  have hS := h.coorientation.isLakeSheet_sheetLakes (b := !b)
  exact isPure_compressedRegions hS.pushable hS.apart

section Copies

variable {C : PatternedComplex} {D : C.Pattern} {L M : Finset (Fin (C.cut D).size)}

/-- Round a region of a copy. -/
theorem beside_arc_flipPoint_mem_iff (hp : (C.cut D).IsPushablePart L M) (q : Point D.count) :
    cutEquiv D (.beside (D.arc (D.flipPoint q))) ∈ M ↔ cutEquiv D (.beside q) ∈ M := by
  rw [← hp.next_mem (cutEquiv D (.beside q)), cut_next]
  exact Iff.rfl

/-- A copy goes on in the glued region. -/
theorem beside_gluePoint_arc_mem_iff (hp : (C.cut D).IsPushablePart L M) {q : Point D.count}
    (hk : C.kind q.1 = .glued) :
    cutEquiv D (.beside (D.gluePoint (D.arc q))) ∈ M ↔ cutEquiv D (.beside q) ∈ M := by
  have key : ∀ r : Point D.count, C.kind r.1 = .glued → cutEquiv D (.beside r) ∈ M →
      cutEquiv D (.beside (D.gluePoint (D.arc r))) ∈ M := fun r hr hm => by
    have := hp.glue_mem (cutEquiv D (.along r)) (by rwa [cut_flip])
    rw [cut_glue, cut_flip] at this
    simpa only [cutGlue, if_pos hr, cutFlip] using this
  refine ⟨fun e => ?_, key q hk⟩
  have := key _ (by rw [D.fst_gluePoint, C.kind_glue, D.kind_arc, hk]) e
  rwa [D.arc_gluePoint, D.arc_arc, D.gluePoint_gluePoint] at this

variable (hp : (C.cut D).IsPushablePart L M) (hD : D.IsConnected) {q₀ : Point D.count}
  (hq₀ : cutEquiv D (.beside q₀) ∈ M) (hq₁ : cutEquiv D (.beside (D.flipPoint q₀)) ∉ M)
include hp hD hq₀ hq₁

/-- **One copy at every point.** -/
theorem beside_flipPoint_mem_iff_not (q : Point D.count) :
    cutEquiv D (.beside (D.flipPoint q)) ∈ M ↔ cutEquiv D (.beside q) ∉ M := by
  let one : Point D.count → Prop := fun r =>
    (cutEquiv D (.beside (D.flipPoint r)) ∈ M ↔ cutEquiv D (.beside r) ∉ M)
  have harc : ∀ r, cutEquiv D (.beside (D.arc r)) ∈ M ↔
      cutEquiv D (.beside (D.flipPoint r)) ∈ M := fun r => by
    simpa only [D.flipPoint_flipPoint] using beside_arc_flipPoint_mem_iff hp (D.flipPoint r)
  have harc' : ∀ r, cutEquiv D (.beside (D.flipPoint (D.arc r))) ∈ M ↔
      cutEquiv D (.beside r) ∈ M := fun r => by
    rw [← harc (D.arc r), D.arc_arc]
  have hstep : ∀ x y, (y = D.arc x ∨ y = D.flipPoint x ∨ y = D.gluePoint x) →
      (one x ↔ one y) := by
    rintro x y (rfl | rfl | rfl)
    · simp only [one, harc', harc]
      tauto
    · simp only [one, D.flipPoint_flipPoint]
      tauto
    · by_cases hk : C.kind x.1 = .glued
      · have e₁ : cutEquiv D (.beside (D.gluePoint x)) ∈ M ↔
            cutEquiv D (.beside (D.flipPoint x)) ∈ M := by
          have := beside_gluePoint_arc_mem_iff hp (q := D.arc x) ((D.kind_arc x).trans hk)
          rw [D.arc_arc] at this
          exact this.trans (harc x)
        have e₂ : cutEquiv D (.beside (D.flipPoint (D.gluePoint x))) ∈ M ↔
            cutEquiv D (.beside x) ∈ M := by
          rw [← harc, D.arc_gluePoint]
          exact beside_gluePoint_arc_mem_iff hp hk
        simp only [one, e₁, e₂]
        tauto
      · rw [D.gluePoint_eq_self hk]
  have hall : ∀ x y, one x ↔ one y := fun x y => by
    induction hD x y with
    | rel x y e => exact hstep x y e
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact (hall q₀ q).1 (iff_of_false hq₁ (not_not.2 hq₀))

/-- The copy changes along an arc. -/
theorem beside_arc_mem_iff_not (q : Point D.count) :
    cutEquiv D (.beside (D.arc q)) ∈ M ↔ cutEquiv D (.beside q) ∉ M := by
  rw [← beside_flipPoint_mem_iff_not hp hD hq₀ hq₁ q,
    ← beside_arc_flipPoint_mem_iff hp (D.flipPoint q), D.flipPoint_flipPoint]

/-- The copy changes to a glued point. -/
theorem beside_gluePoint_mem_iff_not {q : Point D.count} (hk : C.kind q.1 = .glued) :
    cutEquiv D (.beside (D.gluePoint q)) ∈ M ↔ cutEquiv D (.beside q) ∉ M := by
  have := beside_gluePoint_arc_mem_iff hp (q := D.arc q) ((D.kind_arc q).trans hk)
  rw [D.arc_arc] at this
  rw [this, beside_arc_mem_iff_not hp hD hq₀ hq₁]

end Copies

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
