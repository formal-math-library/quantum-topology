/-
A purge makes no new pairs of bridges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Measure
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PurgeDescent
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions

/-!
# Bridge pairs through a purge

The core bridge darts of a purge are core bridge darts of the complex that is purged, and two of
them on one edge come from one edge: at a seam of a plate the two receiving regions meet in one
edge, as the regions of the chain of a collapsed group do, and ungluing, leaving out and
truncation only split edges.

## Main results

* `PatternedComplex.bridgePairs_le_of_injOn`: the pairs along a map of the core bridge darts.
* `PatternedComplex.IsPurgedBy.bridgePairs_le`: **a purge makes no new pairs.**
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

open scoped Classical

variable {C C' : PatternedComplex}

/-- Core bridge darts that go one to one to core bridge darts, those on one edge to one edge,
have no more pairs. -/
theorem bridgePairs_le_of_injOn {f : {e // C'.IsCore e} → Fin C.size}
    (hmem : ∀ e, C'.IsBridge e.1 → C.IsCore (f e) ∧ C.IsBridge (f e))
    (hinj : ∀ a b, C'.IsBridge a.1 → C'.IsBridge b.1 → f a = f b → a = b)
    (hedge : ∀ a b, C'.IsBridge a.1 → C'.IsBridge b.1 →
      circleSetoid C'.flip C'.glue a.1 b.1 → circleSetoid C.flip C.glue (f a) (f b)) :
    C'.bridgePairs ≤ C.bridgePairs := by
  refine (le_of_eq ?_).trans (Finset.card_le_card_of_injOn (Prod.map f f)
    (s := (Finset.univ : Finset ({e // C'.IsCore e} × {e // C'.IsCore e})).filter
      fun p => (p.1.1, p.2.1) ∈ C'.edgePairs) (fun p hp => ?_) fun p hp q hq e => ?_)
  · refine Finset.card_bij (fun p hp => (⟨p.1, (mem_edgePairs.1 hp).1.1⟩,
      ⟨p.2, (mem_edgePairs.1 hp).2.1.1⟩)) (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
      (fun p _ q _ e => ?_) fun p hp => ⟨(p.1.1, p.2.1), (Finset.mem_filter.1 hp).2, rfl⟩
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    exact Prod.ext e.1 e.2
  · obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, hab⟩ := mem_edgePairs.1 (Finset.mem_filter.1 hp).2
    exact mem_edgePairs.2 ⟨hmem _ ha, hmem _ hb, hedge _ _ ha hb hab⟩
  · obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, -⟩ := mem_edgePairs.1 (Finset.mem_filter.1 hp).2
    obtain ⟨⟨-, ha'⟩, ⟨-, hb'⟩, -⟩ := mem_edgePairs.1 (Finset.mem_filter.1 hq).2
    exact Prod.ext (hinj _ _ ha ha' (congrArg Prod.fst e)) (hinj _ _ hb hb' (congrArg Prod.snd e))

/-- Plates make no new pairs when the edges at each seam of a plate are one. -/
theorem bridgePairs_plated_le {D : C.PlateData}
    (hjoin : ∀ i d e, D.side i = some d → D.side (D.succ i) = some e →
      circleSetoid C.flip C.glue (C.next d) (C.next (C.next (C.next e)))) :
    (C.plated D).bridgePairs ≤ C.bridgePairs := by
  refine bridgePairs_le_of_injOn (f := D.coreOrigin) (fun e he => ?_) (fun a b _ _ e => ?_)
    fun a b _ _ hab => ?_
  · obtain ⟨h, heq⟩ := D.dartNumber_coreOrigin e
    obtain ⟨hk, hk'⟩ := he
    rw [← heq, PlateData.plated_kind_apply] at hk
    rw [← heq, PlateData.plated_flip_apply, PlateData.plated_kind_apply] at hk'
    exact ⟨D.isShrinking_plated.core e, hk, hk'⟩
  · obtain ⟨_, hae⟩ := D.dartNumber_coreOrigin a
    obtain ⟨_, hbe⟩ := D.dartNumber_coreOrigin b
    refine Subtype.ext ?_
    rw [← hae, ← hbe]
    exact congrArg (fun x => D.dartNumber (.old x)) (Subtype.ext e)
  · obtain ⟨_, hae⟩ := D.dartNumber_coreOrigin a
    obtain ⟨_, hbe⟩ := D.dartNumber_coreOrigin b
    rw [← hae, ← hbe] at hab
    exact PlateData.rel_of_circleSetoid_plated _ (circleSetoid_left _ _) (circleSetoid_right _ _)
      hjoin hab

/-- Ungluing makes no new pairs. -/
theorem bridgePairs_unglue_le {W : Finset (Fin C.size)} (hW : C.IsUngluable W) :
    (C.unglue hW).bridgePairs ≤ C.bridgePairs := by
  refine bridgePairs_le_of_injOn (C' := C.unglue hW) (f := fun e => (e.1 : Fin C.size))
    (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) fun a b _ _ hab => ?_
  · obtain ⟨(e : Fin C.size), hc⟩ := e
    obtain ⟨hk, hk'⟩ := he
    have hkind : ∀ x : Fin C.size, (C.unglue hW).kind x = .glued → C.kind x = .glued :=
      fun x hx => by
        by_cases h : x ∈ W
        · rw [kind_unglue_of_mem hW h] at hx
          cases hx
        · rwa [kind_unglue_of_not_mem hW h] at hx
    exact ⟨(isShrinking_unglue hW).core ⟨e, hc⟩, hkind e hk, hkind (C.flip e) hk'⟩
  · refine circleSetoid_le (r := circleSetoid C.flip C.glue) (circleSetoid_left C.flip C.glue)
      (fun (x : Fin C.size) => ?_) hab
    show circleSetoid C.flip C.glue x (hW.keptGlue x)
    rw [IsUngluable.keptGlue_apply]
    split_ifs
    · exact Setoid.refl' _ x
    · exact circleSetoid_right _ _ x

/-- Leaving out parts makes no new pairs. -/
theorem bridgePairs_restrict_le {L : List (Fin C.size)} (hL : C.IsClosedList L) :
    (C.restrict L hL).bridgePairs ≤ C.bridgePairs := by
  refine bridgePairs_le_of_injOn (C' := C.restrict L hL) (f := fun e => L.get e.1)
    (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext (hL.get_injective h)) fun a b _ _ hab => ?_
  · obtain ⟨e, hc⟩ := e
    obtain ⟨hk, hk'⟩ := he
    replace hk : C.kind (L.get e) = .glued := hk
    replace hk' : C.kind (L.get ((C.restrict L hL).flip e)) = .glued := hk'
    rw [show L.get ((C.restrict L hL).flip e) = C.flip (L.get e) from get_restrict_flip hL e]
      at hk'
    exact ⟨(isShrinking_restrict hL).core ⟨e, hc⟩, hk, hk'⟩
  · exact circleSetoid_le (r := Setoid.comap L.get (circleSetoid C.flip C.glue)) (fun x => by
        show circleSetoid C.flip C.glue (L.get x) (L.get ((C.restrict L hL).flip x))
        rw [get_restrict_flip]
        exact circleSetoid_left _ _ _) (fun x => by
        show circleSetoid C.flip C.glue (L.get x) (L.get ((C.restrict L hL).glue x))
        rw [get_restrict_glue]
        exact circleSetoid_right _ _ _) hab

/-- A bridge after truncation is an old dart that is not truncated. -/
theorem exists_old_of_isBridge_truncateSeamed {E : Fin C.size → Bool} (hE : C.IsTruncatable E)
    {e : Fin (C.truncateSeamed hE).size} (he : (C.truncateSeamed hE).IsBridge e) :
    ∃ x, e = truncEquiv E (.old x) ∧ C.IsBridge x := by
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
  obtain ⟨hk, hk'⟩ := he
  rw [truncateSeamed_kind] at hk
  rw [truncateSeamed_flip, truncateSeamed_kind] at hk'
  rcases u with x | x | x | x
  · by_cases hx : E x = true
    · simp [truncFlip, hx, truncKind] at hk'
    · simp only [truncFlip, dif_neg hx, truncKind] at hk'
      exact ⟨x, rfl, hk, hk'⟩
  · cases hk
  · cases hk
  · exact absurd hk (hE.third x.1 x.2)

/-- Truncation makes no new pairs. -/
theorem bridgePairs_truncateSeamed_le (hC : C.IsSpherical) {E : Fin C.size → Bool}
    (hE : C.IsTruncatable E) : (C.truncateSeamed hE).bridgePairs ≤ C.bridgePairs := by
  refine bridgePairs_le_of_injOn (C' := C.truncateSeamed hE)
    (f := fun e => truncOrigin ((truncEquiv E).symm e.1))
    (fun e hb => ?_) (fun a b ha hb hab => ?_) fun a b _ _ hab => ?_
  · obtain ⟨e, hc⟩ := e
    obtain ⟨x, rfl, hx⟩ := exists_old_of_isBridge_truncateSeamed hE hb
    have := (isShrinking_truncateSeamed hC hE).core ⟨_, hc⟩
    simp only [Equiv.symm_apply_apply, truncOrigin] at this ⊢
    exact ⟨this, hx⟩
  · obtain ⟨a, hca⟩ := a
    obtain ⟨b, hcb⟩ := b
    obtain ⟨x, rfl, -⟩ := exists_old_of_isBridge_truncateSeamed hE ha
    obtain ⟨y, rfl, -⟩ := exists_old_of_isBridge_truncateSeamed hE hb
    simp only [Equiv.symm_apply_apply, truncOrigin] at hab
    exact Subtype.ext (congrArg (fun z => truncEquiv E (.old z)) hab)
  · refine circleSetoid_le
      (r := (circleSetoid C.flip C.glue).comap fun e => truncOrigin ((truncEquiv E).symm e))
      (fun z => ?_) (fun z => ?_) hab <;>
      obtain ⟨w, rfl⟩ := (truncEquiv E).surjective z <;>
      show circleSetoid C.flip C.glue (truncOrigin ((truncEquiv E).symm (truncEquiv E w)))
        (truncOrigin ((truncEquiv E).symm _))
    · rw [truncateSeamed_flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases w with y | y | y | y
      · by_cases h : E y = true
        · simp only [truncFlip, dif_pos h, truncOrigin]
          exact Setoid.refl' _ y
        · simp only [truncFlip, dif_neg h, truncOrigin]
          exact circleSetoid_left _ _ _
      all_goals exact Setoid.refl' _ _
    · rw [truncateSeamed_glue, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases w with y | y | y | y
      · exact circleSetoid_right _ _ y
      all_goals exact Setoid.refl' _ _

/-- **A purge makes no new pairs.** -/
theorem IsPurgedBy.bridgePairs_le {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsPurgedBy V rs C') (hsph : C.IsSpherical) : C'.bridgePairs ≤ C.bridgePairs := by
  obtain ⟨-, hrs, D, W, hW, L, hL, hE, hplates, -, -, -, htable⟩ := h
  obtain rfl := table_injective htable
  have hR : (((C.plated D).unglue hW).restrict L hL).IsSpherical := by
    have hPl : (C.plated D).IsSpherical := PlateData.isSpherical_plated hsph
    exact IsSpherical.restrict hL hPl
  exact (((bridgePairs_truncateSeamed_le hR hE).trans (bridgePairs_restrict_le hL)).trans
    (bridgePairs_unglue_le hW)).trans
    (bridgePairs_plated_le fun _ _ _ => hplates.circleSetoid_join hrs)

end NormalSurfaces.Knottedness.PatternedComplex
