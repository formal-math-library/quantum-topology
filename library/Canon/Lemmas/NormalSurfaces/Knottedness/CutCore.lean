/-
The core of a cut complex, listed from a compressed surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleExclusion

/-!
# The core of a cut

Each dart of a cut complex belongs to a gap: a segment to its own, the two sides of an arc to the
gap after the other end of the arc. Rotation and flip lead from darts of parallel gaps to such
darts only, so the cells that are not between parallel discs consist of the darts of the gaps
outside the parallelity bundle. Each gap has at most three darts, so these cells, the core, are
listed on codes from the short list of these gaps, with no search.

## Main definitions

* `PatternedComplex.Pattern.dartGap`: the gap of a dart of the cut complex.
* `CompressedPattern.coreBlock`, `CompressedPattern.coreCodes`: the codes of the core.

## Main results

* `Pattern.isParallelGap_dartGap_rot`, `Pattern.isParallelGap_dartGap_flip`: parallel cells.
* `IsCompressedBy.exists_core`: the listed codes are the cells outside the bundle.
* `CompressedPattern.polyTime_coreCodes`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Complexity.PCode

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The codes of the darts of a gap. -/
def coreBlock (g : ℕ × ℕ) : List CutCode :=
  (0, g) :: if 0 < g.2 then [(1, m.arcAt g.1 (g.2 - 1)), (2, m.arcAt g.1 (g.2 - 1))] else []

/-- The codes of the darts of the gaps outside the parallelity bundle. -/
def coreCodes : List CutCode :=
  m.bundleExclusion.flatMap m.coreBlock

/-- There are at most three codes for each gap. -/
theorem length_coreCodes_le : m.coreCodes.length ≤ 3 * m.bundleExclusion.length := by
  rw [coreCodes]
  induction m.bundleExclusion with
  | nil => simp
  | cons g l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, coreBlock]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

variable {γ : Type} [PCode γ] {m : γ → CompressedPattern}

/-- **The core is listed in polynomial time.** -/
theorem polyTime_coreCodes (hm : PolyTime m) : PolyTime fun c => (m c).coreCodes := by
  have hg : PolyTime fun p : γ × (ℕ × ℕ) => p.2 := PolyTime.snd'
  have harc : PolyTime fun p : γ × (ℕ × ℕ) => (m p.1).arcAt p.2.1 (p.2.2 - 1) :=
    polyTime_arcAt (hm.comp PolyTime.fst') hg.fst (hg.snd.natSub (polyTime_const 1))
  exact PolyTime.flatMap (g := fun c g => (m c).coreBlock g)
    (((polyTime_const (0 : Fin 3)).prodMk hg).cons
      (PolyTime.ite (PolyTime.natLT (polyTime_const 0) hg.snd)
        (((polyTime_const (1 : Fin 3)).prodMk harc).cons
          (((polyTime_const (2 : Fin 3)).prodMk harc).cons (polyTime_const [])))
        (polyTime_const [])))
    (polyTime_bundleExclusion hm)

end CompressedPattern

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern}

/-- The gap of a dart of the cut complex. -/
def dartGap : P.CutDart → Place P.count
  | .seg x => x
  | .along p => (P.arc p).place
  | .beside p => (P.arc p).place

/-- The other end of an edge of a parallel cell is in the cell. -/
theorem isParallelGap_dartGap_flip {u : P.CutDart} (h : P.IsParallelGap (dartGap u)) :
    P.IsParallelGap (dartGap (P.cutFlip u)) := by
  rcases u with x | p | p
  · exact h.flipGap
  · exact h
  · exact h

/-- The next dart along a rim of a parallel cell is in the cell. -/
theorem isParallelGap_dartGap_next {u : P.CutDart} (h : P.IsParallelGap (dartGap u)) :
    P.IsParallelGap (dartGap (P.cutNext u)) := by
  rcases u with x | p | p
  · change P.IsParallelGap x at h
    obtain ⟨-, q, -, hq, -, -⟩ := h.isStrip
    obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
    rw [P.cutNext_seg_eq_along hq₁ hq₂]
    show P.IsParallelGap (P.arc q).place
    rw [← stripMate_eq hq]
    exact h.stripMate
  · exact h
  · have hback : P.IsParallelGap (P.gapBefore p) := by
      change P.IsParallelGap (P.arc p).place at h
      obtain ⟨p', q, hp', hq, hd, hn⟩ := h.isStrip
      have e : p' = P.arc p := by
        refine Point.ext_val (congrArg Sigma.fst hp' :) ?_
        have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp'
        simpa [Point.place] using this
      subst e
      rw [P.arc_arc] at hd hn
      have hm := stripMate_eq hq
      rw [show (P.arc q).place = P.gapBefore p from (P.gapBefore_eq_iff.2
        ⟨hd.symm, by simp only [Point.place, Fin.val_succ]; omega⟩).symm] at hm
      exact hm ▸ h.stripMate
    show P.IsParallelGap (P.arc (P.arc (P.flipPoint p))).place
    rw [P.arc_arc]
    exact P.flipGap_gapBefore p ▸ hback.flipGap

/-- The next dart at a tail of a parallel cell is in the cell. -/
theorem isParallelGap_dartGap_rot {u : P.CutDart} (h : P.IsParallelGap (dartGap u)) :
    P.IsParallelGap (dartGap (P.cutNext (P.cutFlip u))) :=
  isParallelGap_dartGap_next (isParallelGap_dartGap_flip h)

namespace IsCompressedBy

variable {m : CompressedPattern} (h : P.IsCompressedBy m)
include h

/-- The block of a gap holds the codes of its darts. -/
theorem mem_coreBlock_iff (x : Place P.count) (a : CutCode) :
    a ∈ m.coreBlock (gapPair x) ↔ ∃ u, dartGap u = x ∧ P.code u = a := by
  by_cases h0 : 0 < (x.2 : ℕ)
  · let r : Point P.count := ⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩
    have ha : m.arcAt x.1 (x.2 - 1) = (((P.arc r).1 : ℕ), ((P.arc r).2 : ℕ)) := h.arcAt_eq r
    have hr : (P.arc (P.arc r)).place = x := by
      rw [P.arc_arc]
      refine Place.ext_val rfl ?_
      simp only [r, Point.place, Fin.val_succ]
      omega
    simp only [CompressedPattern.coreBlock, gapPair, if_pos h0, List.mem_cons,
      List.not_mem_nil, or_false, ha]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨.seg x, rfl, rfl⟩, ⟨.along (P.arc r), hr, rfl⟩, ⟨.beside (P.arc r), hr, rfl⟩]
    · rintro ⟨u, hu, rfl⟩
      rcases u with y | p | p <;> change _ = x at hu
      · exact .inl (by rw [show y = x from hu]; rfl)
      all_goals
        have e : p = P.arc r := by
          refine ((P.arc_arc p).symm).trans (congrArg P.arc (Point.ext_val ?_ ?_))
          · exact (congrArg Sigma.fst hu :)
          · have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hu
            simp only [dartGap, Point.place, Fin.val_succ] at this
            simp only [r]
            omega
        subst e
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  · simp only [CompressedPattern.coreBlock, gapPair, h0, ↓reduceIte, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.seg x, rfl, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases u with y | p | p
      · rw [show y = x from hu]
        rfl
      all_goals
        subst hu
        simp [dartGap, Point.place] at h0

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- **The core**: the listed codes are those of a list of the darts of the cut complex, without
repetition, that holds exactly the cells with gaps outside the parallelity bundle. -/
theorem exists_core : ∃ L : List (Fin (C.cut P).size), L.Nodup ∧
    L.map (fun d => P.code ((cutEquiv P).symm d)) = m.coreCodes ∧
    (∀ d, d ∈ L ↔ ¬ P.IsParallelGap (dartGap ((cutEquiv P).symm d))) ∧
    (∀ d ∈ L, (C.cut P).rot d ∈ L) ∧ ∀ d ∈ L, (C.cut P).flip d ∈ L := by
  have hmem : ∀ g, g ∈ m.bundleExclusion ↔ ∃ x, gapPair x = g ∧ ¬ P.IsParallelGap x := fun g => by
    refine ⟨fun hg => (h.isReached_bundleSeeds_iff g).1 (isReached_of_mem_iterate hg), ?_⟩
    rintro ⟨x, rfl, hx⟩
    exact (h.isExclusion_bundleExclusion hedge x).2 hx
  have hcore : ∀ a, a ∈ m.coreCodes ↔ ∃ u, ¬ P.IsParallelGap (dartGap u) ∧ P.code u = a := by
    intro a
    simp only [CompressedPattern.coreCodes, List.mem_flatMap, hmem]
    constructor
    · rintro ⟨_, ⟨x, rfl, hx⟩, ha⟩
      obtain ⟨u, rfl, rfl⟩ := (h.mem_coreBlock_iff x a).1 ha
      exact ⟨u, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨_, rfl, hu⟩, (h.mem_coreBlock_iff _ _).2 ⟨u, rfl, rfl⟩⟩
  have hnodup : m.coreCodes.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun g _ => ?_, (nodup_closeList _).imp_of_mem
      fun {a b} ha hb hne c hca hcb => ?_⟩
    · simp only [CompressedPattern.coreBlock]
      split_ifs <;> simp
    · obtain ⟨x, rfl, -⟩ := (hmem a).1 ha
      obtain ⟨y, rfl, -⟩ := (hmem b).1 hb
      obtain ⟨u, rfl, rfl⟩ := (h.mem_coreBlock_iff x c).1 hca
      obtain ⟨v, rfl, hv⟩ := (h.mem_coreBlock_iff y _).1 hcb
      exact hne (by rw [P.code_injective hv])
  set code : Fin (C.cut P).size → CutCode := fun d => P.code ((cutEquiv P).symm d) with hcode_def
  have hcode : Function.Injective code := P.code_injective.comp (cutEquiv P).symm.injective
  have hall : ∀ a ∈ m.coreCodes, ∃ d, code d = a := fun a ha => by
    obtain ⟨u, -, rfl⟩ := (hcore a).1 ha
    exact ⟨cutEquiv P u, by simp [hcode_def]⟩
  choose f hf using hall
  let L : List (Fin (C.cut P).size) := m.coreCodes.attach.map fun a => f a.1 a.2
  have hLM : L.map code = m.coreCodes := by
    simp [L, Function.comp_def, hf, List.attach_map_subtype_val]
  have hiff : ∀ d, d ∈ L ↔ ¬ P.IsParallelGap (dartGap ((cutEquiv P).symm d)) := fun d => by
    rw [← List.mem_map_of_injective hcode, hLM, hcore]
    exact ⟨fun ⟨u, hu, e⟩ => P.code_injective e ▸ hu, fun hd => ⟨_, hd, rfl⟩⟩
  refine ⟨L, List.Nodup.of_map code (hLM.symm ▸ hnodup), hLM, hiff, fun d hd => ?_, fun d hd => ?_⟩
    <;> obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d <;> rw [hiff] at hd ⊢ <;>
    simp only [cut_rot, cut_flip, Equiv.symm_apply_apply] at hd ⊢ <;> refine fun hp => hd ?_
  · have := isParallelGap_dartGap_rot (isParallelGap_dartGap_rot hp)
    rwa [P.cutNext_cutFlip_iterate] at this
  · have := isParallelGap_dartGap_flip hp
    rwa [P.cutFlip_cutFlip] at this

end IsCompressedBy

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
