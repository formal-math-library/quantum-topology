/-
The product part of a cut given on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCodes

/-!
# The product part from codes

The cells between parallel discs make the product part of a purge. Whether a dart is in it is read
from its code.

## Main definitions

* `PatternedComplex.Pattern.parallelGaps`: all parallel gaps.

## Main results

* `IsBundleClosed.mem_productDarts_iff`: the cells over a closed set of gaps.
* `IsCompressedBy.inProduct_cutCode_iff`: the product part on codes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset

variable {C : PatternedComplex}

/-- A dart is in the cells of a product part when it or one of the other two at its tail is a
vertical. -/
theorem mem_productDarts_iff {V : Finset (Fin C.size)} {d : Fin C.size} :
    d ∈ C.productDarts V ↔ d ∈ V ∨ C.rot d ∈ V ∨ C.rot (C.rot d) ∈ V := by
  simp only [productDarts, mem_union, mem_image]
  constructor
  · rintro ((hd | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · exact .inl hd
    · exact .inr (.inr ((C.rot_rot_rot e).symm ▸ he))
    · exact .inr (.inl ((C.rot_rot_rot e).symm ▸ he))
  · rintro (hd | hd | hd)
    · exact .inl (.inl hd)
    · exact .inr ⟨_, hd, C.rot_rot_rot d⟩
    · exact .inl (.inr ⟨_, hd, C.rot_rot_rot d⟩)

/-- More verticals have more cells. -/
theorem productDarts_mono {V V' : Finset (Fin C.size)} (h : V ⊆ V') :
    C.productDarts V ⊆ C.productDarts V' :=
  union_subset_union (union_subset_union h (image_subset_image h)) (image_subset_image h)

/-- The cells of a product part are closed under the rotation. -/
theorem rot_mem_productDarts {V : Finset (Fin C.size)} {d : Fin C.size}
    (hd : d ∈ C.productDarts V) : C.rot d ∈ C.productDarts V := by
  rw [mem_productDarts_iff] at hd ⊢
  rw [C.rot_rot_rot]
  tauto

/-- The cells of a product part are closed under the flip. -/
theorem IsProductSet.flip_mem_productDarts {V : Finset (Fin C.size)} (h : C.IsProductSet V)
    {d : Fin C.size} (hd : d ∈ C.productDarts V) : C.flip d ∈ C.productDarts V := by
  rw [mem_productDarts_iff] at hd ⊢
  rcases hd with hd | hd | hd
  · exact .inl (h.flip_mem d hd)
  · -- then the flipped dart follows the vertical at the other end of its side
    refine .inr (.inr ?_)
    have hn : C.next (C.flip d) = C.rot d := C.next_flip d
    have hprev : C.flip d = C.next (C.next (C.next (C.rot d))) :=
      C.next.injective (hn.trans (h.rim _ hd).symm)
    have : C.rot (C.rot (C.flip d)) = C.flip (C.next (C.next (C.rot d))) := by
      rw [hprev]
      simp [C.rot_rot_rot]
    rw [this]
    exact h.flip_mem _ (h.next_next_mem _ hd)
  · refine .inr (.inl ?_)
    have hd' : d = C.next (C.flip (C.rot (C.rot d))) := by
      simp [C.flip_flip, C.rot_rot_rot]
    have hm := h.next_next_mem _ (h.flip_mem _ hd)
    rwa [← hd', next_apply] at hm

namespace Pattern

variable (P : C.Pattern)

/-- The parallel gaps. -/
noncomputable def parallelGaps : Finset (Place P.count) :=
  haveI := Classical.decPred P.IsParallelGap
  univ.filter P.IsParallelGap

variable {P}

/-- A gap is among the parallel gaps when it is parallel. -/
@[simp]
theorem mem_parallelGaps {x : Place P.count} : x ∈ P.parallelGaps ↔ P.IsParallelGap x := by
  classical
  simp [parallelGaps]

/-- The parallel gaps are a closed set. -/
theorem isBundleClosed_parallelGaps : P.IsBundleClosed P.parallelGaps :=
  ⟨fun _ hx => mem_parallelGaps.1 hx, fun _ _ _ hy => mem_parallelGaps.2 hy.2.1⟩

/-- A dart is in the cells over a closed set of parallel gaps when its gap is in the set. -/
theorem IsBundleClosed.mem_productDarts_iff {s : Finset (Place P.count)}
    (hs : P.IsBundleClosed s) (d : Fin (C.cut P).size) :
    d ∈ (C.cut P).productDarts (P.bundleVerticals s) ↔
      dartGap ((cutEquiv P).symm d) ∈ s := by
  have hmate : ∀ x ∈ s, P.stripMate x ∈ s := fun x hx =>
    hs.step x hx _ ⟨hs.parallel x hx, (hs.parallel x hx).stripMate, .inr (.inl rfl)⟩
  have hseg : ∀ u : P.CutDart, cutEquiv P u ∈ P.bundleVerticals s →
      ∃ x ∈ s, u = .seg x := fun u hu => by
    obtain ⟨x, hx, e⟩ := mem_bundleVerticals.1 hu
    exact ⟨x, hx, ((cutEquiv P).injective e).symm⟩
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [PatternedComplex.mem_productDarts_iff, cut_rot, cut_rot, Equiv.symm_apply_apply]
  constructor
  · rintro (hu | hu | hu) <;> obtain ⟨x, hx, e⟩ := hseg _ hu
    · subst e
      exact hx
    · have e' := congrArg (fun v => P.cutNext (P.cutFlip (P.cutNext (P.cutFlip v)))) e
      rw [P.cutNext_cutFlip_iterate] at e'
      obtain ⟨q, hq, h₁, -⟩ := (hs.parallel x hx).flipGap.isStrip.cutNext_cutNext
      subst e'
      show dartGap (P.cutNext (P.cutFlip (P.cutNext (.seg (P.flipGap x))))) ∈ s
      rw [h₁]
      simpa [cutFlip, cutNext, dartGap, P.arc_arc, ← flipGap_gapBefore, hq, P.flipGap_flipGap]
        using hx
    · have e' := congrArg (fun v => P.cutNext (P.cutFlip v)) e
      rw [P.cutNext_cutFlip_iterate] at e'
      obtain ⟨q, hq, h₁, -⟩ := (hs.parallel x hx).flipGap.isStrip.cutNext_cutNext
      subst e'
      show dartGap (P.cutNext (.seg (P.flipGap x))) ∈ s
      rw [h₁, dartGap, ← stripMate_eq hq]
      exact hmate _ ((hs.mem_flipGap_iff x).1 hx)
  · intro hu
    rcases u with y | p | p
    · exact .inl (mem_bundleVerticals.2 ⟨y, hu, rfl⟩)
    · refine .inr (.inr (mem_bundleVerticals.2 ⟨(P.flipPoint p).place, ?_, ?_⟩))
      · change (P.arc p).place ∈ s at hu
        have hm : P.stripMate (P.arc p).place = P.gapBefore p := by
          obtain ⟨p', q, hp', hq, hd, hn⟩ := (hs.parallel _ hu).isStrip
          have e : p' = P.arc p := by
            refine Point.ext_val (congrArg Sigma.fst hp' :) ?_
            have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp'
            simpa [Point.place] using this
          subst e
          rw [P.arc_arc] at hd hn
          rw [stripMate_eq hq]
          exact (P.gapBefore_eq_iff.2
            ⟨hd.symm, by simp only [Point.place, Fin.val_succ]; omega⟩).symm
        rw [← flipGap_gapBefore, ← hm]
        exact (hs.mem_flipGap_iff _).1 (hmate _ hu)
      · simp [cutFlip, cutNext, P.arc_arc]
    · exact .inr (.inl (mem_bundleVerticals.2 ⟨_, hu, by simp [cutFlip, cutNext, dartGap]⟩))

namespace IsCompressedBy

variable {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **The product part on codes.** -/
theorem inProduct_cutCode_iff (d : Fin (C.cut P).size) :
    m.inProduct (P.cutCode d) = true ↔
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  simp only [CompressedPattern.inProduct, Bool.not_eq_true',
    isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps,
    Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not]

end IsCompressedBy

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
