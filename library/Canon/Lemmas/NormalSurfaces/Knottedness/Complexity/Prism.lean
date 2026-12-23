/-
A side cut off without change of the census is a prism over one lake.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Census

/-!
# Sides that are prisms over a lake

Suppose that the side cut off has no uncrossed bridge or cap and that its glued rims have one
uncrossed edge for each arc.  Then it contains an uncrossed lake, and if this is the only one the
side is a prism over it: every tail lies on its rim and the third edge there is crossed.

## Main results

* `PatternedComplex.IsCurveSide.exists_uncrossed_lake`.
* `PatternedComplex.IsCurveSide.isPrismSide_of_unique`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

open scoped Classical

/-- The side is a prism over one uncrossed lake: each of its tails lies on the rim of that lake and
the edge leaving the rim there is crossed. -/
def IsPrismSide (X T : Finset (Fin C.size)) : Prop :=
  ∃ u ∈ T, C.kind u = .lake ∧ ¬ C.Crosses X u ∧
    ∀ d ∈ T, ∃ a, AtTail d a ∧ C.SameRegion u a ∧ C.rot a ∈ X

variable {X T : Finset (Fin C.size)}

/-- Without uncrossed bridges an uncrossed dart of the side is no bridge. -/
private theorem not_isBridge_of_inner (hb : bridgeDarts (innerDarts X T) = ∅) (a : Fin C.size)
    (haT : a ∈ T) (haX : a ∉ X) : ¬ C.IsBridge a := fun h => by
  have hmem : a ∈ bridgeDarts (innerDarts X T) :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨haT, haX⟩, h⟩
  rw [hb] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-- Two glued edges after a crossed one would give a parallel run. -/
private theorem false_of_glued_run (hX : C.IsNormalCrossing X)
    (hall : ∀ g ∈ T, g ∉ X → C.kind g = .glued → C.Crosses X (C.flip g) →
      C.next g ∈ T ∧ C.next g ∈ X ∧ C.Crosses X (C.rot (C.next g)) ∧
        C.Crosses X (C.rot (C.rot (C.next g))))
    (hfacts : ∀ e ∈ T, C.kind e = .glued → C.Crosses X (C.rot e) →
      C.Crosses X (C.rot (C.rot e)) →
      C.kind (C.flip e) = .lake ∧ C.kind (C.rot (C.rot e)) = .lake)
    (q : Fin C.size) (hqT : q ∈ T) (hqX : q ∉ X) (hk : C.kind q = .glued)
    (hp : C.rot (C.rot q) ∈ X) (hcf : C.Crosses X (C.flip q)) : False := by
  obtain ⟨hnT, hn, hc₁, hc₂⟩ := hall q hqT hqX hk hcf
  obtain ⟨a₁, a₂⟩ := hfacts q hqT hk (crosses_rot_iff.2 hcf) (crosses_of_mem hp)
  have hkn : C.kind (C.next q) = .glued := (C.kind_next q).trans hk
  obtain ⟨b₁, -⟩ := hfacts (C.next q) hnT hkn hc₁ hc₂
  refine hX.not_parallelRun (C.flip (C.rot (C.rot q))) 1
    ⟨(kind_flip_rot_rot q).trans hk, hX.flip_mem _ hp, ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_⟩
  · rwa [Function.iterate_succ_apply, Function.iterate_one, next_flip_rot_rot]
  · match i, hi with
    | 0, _ => rwa [Function.iterate_zero_apply, C.flip_flip]
    | 1, _ => rwa [Function.iterate_one, next_flip_rot_rot]
    | 2, _ => rwa [Function.iterate_succ_apply, Function.iterate_one, next_flip_rot_rot]
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    rwa [Function.iterate_one, next_flip_rot_rot]
  · match i, hi with
    | 0, _ =>
      rw [Function.iterate_zero_apply, C.flip_flip]
      exact crosses_of_mem hp
    | 1, _ => rwa [Function.iterate_one, next_flip_rot_rot]
    | 2, _ =>
      rw [Function.iterate_succ_apply, Function.iterate_one, next_flip_rot_rot]
      exact crosses_of_mem (hX.flip_mem _ hn)

namespace IsCurveSide

variable (hT : C.IsCurveSide X T)
include hT

/-- If the child has as many glued rim darts, each uncrossed glued rim dart of the side is followed
by a crossed one. -/
theorem next_mem_of_card_eq (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X)
    (hb : bridgeDarts (innerDarts X T) = ∅)
    (hr : (rimDarts (innerDarts X T)).card ≤ {d ∈ legDarts X T | C.kind d = .glued}.card)
    {g : Fin C.size} (hg : g ∈ innerDarts X T) (hk : C.kind g = .glued) : C.next g ∈ X := by
  have hnb : C.kind (C.flip g) ≠ .glued := fun h => by
    have hmem : g ∈ bridgeDarts (innerDarts X T) := Finset.mem_filter.2 ⟨hg, hk, h⟩
    rw [hb] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ {d ∈ legDarts X T | C.kind d = .glued},
      C.flip (C.rot (C.rot x)) = g := by
    have himg : {d ∈ legDarts X T | C.kind d = .glued}.image
        (fun d => C.flip (C.rot (C.rot d))) = rimDarts (innerDarts X T) := by
      refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨hdl, hdk⟩ := Finset.mem_filter.1 hd
        obtain ⟨hdT, hdX⟩ := Finset.mem_filter.1 hdl
        have hp := hT.flip_rot_rot_mem_inner hV hX hdT hdX hdk
        refine Finset.mem_filter.2 ⟨hp, (kind_flip_rot_rot d).trans hdk, fun h => ?_⟩
        have hmem : C.flip (C.rot (C.rot d)) ∈ bridgeDarts (innerDarts X T) :=
          Finset.mem_filter.2 ⟨hp, (kind_flip_rot_rot d).trans hdk, h⟩
        rw [hb] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · rwa [Finset.card_image_of_injective _
          fun a b h => C.rot.injective (C.rot.injective (C.flip.injective h))]
    have hmem : g ∈ rimDarts (innerDarts X T) := Finset.mem_filter.2 ⟨hg, hk, hnb⟩
    rw [← himg] at hmem
    exact Finset.mem_image.1 hmem
  rw [next_flip_rot_rot]
  exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2

/-- A side without uncrossed bridges and caps, with one uncrossed glued rim edge for each arc,
contains an uncrossed lake, and all its uncrossed regions are lakes. -/
theorem exists_uncrossed_lake (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X)
    (hne : T.Nonempty) (hb : bridgeDarts (innerDarts X T) = ∅)
    (hc : capDarts (innerDarts X T) = ∅)
    (hr : (rimDarts (innerDarts X T)).card ≤ {d ∈ legDarts X T | C.kind d = .glued}.card) :
    (∀ a ∈ T, ¬ C.Crosses X a → C.kind a = .lake) ∧ ∃ u ∈ T, ¬ C.Crosses X u := by
  have hnb := not_isBridge_of_inner hb
  refine ⟨fun a haT hca => ?_, ?_⟩
  · have haX : a ∉ X := fun h => hca (crosses_of_mem h)
    rcases hk : C.kind a with _ | _ | _
    · refine absurd ((crosses_of_mem ?_).congr (sameRegion_iterate_next 1 a).symm) hca
      exact hT.next_mem_of_card_eq hV hX hb hr (Finset.mem_filter.2 ⟨haT, haX⟩) hk
    · rfl
    · have hmem : a ∈ capDarts (innerDarts X T) :=
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨haT, haX⟩, hk⟩
      rw [hc] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  · obtain ⟨d, hd⟩ := hne
    obtain ⟨n, hn⟩ := hT.exists_reachesIn hV hX hd
    induction n generalizing d with
    | zero =>
      obtain ⟨a, -, haT, haX, ha⟩ := hn
      exact ⟨a, haT, ha.resolve_left (hnb a haT haX)⟩
    | succ n ih =>
      obtain ⟨a, -, haT, haX, ha⟩ := hn
      exact ih _ ((hT.flip_mem_iff a haT).2 haX) ha

/-- A glued edge between two crossed regions is followed by a tail with crossed regions only. -/
private theorem crosses_at_next (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X)
    (hb : bridgeDarts (innerDarts X T) = ∅)
    (hr : (rimDarts (innerDarts X T)).card ≤ {d ∈ legDarts X T | C.kind d = .glued}.card)
    (g : Fin C.size) (hgT : g ∈ T) (hgX : g ∉ X) (hk : C.kind g = .glued)
    (hcf : C.Crosses X (C.flip g)) :
    C.next g ∈ T ∧ C.next g ∈ X ∧ C.Crosses X (C.rot (C.next g)) ∧
      C.Crosses X (C.rot (C.rot (C.next g))) := by
  have hn := hT.next_mem_of_card_eq hV hX hb hr (Finset.mem_filter.2 ⟨hgT, hgX⟩) hk
  refine ⟨hT.next_mem hgT hgX, hn, crosses_rot_iff.2 (crosses_of_mem (hX.flip_mem _ hn)), ?_⟩
  rwa [next_apply, C.rot_rot_rot]

/-- A side without uncrossed bridges, with one uncrossed glued rim edge for each arc and with one
uncrossed region, which is a lake, is a prism over it. -/
theorem isPrismSide_of_unique (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hX : C.IsNormalCrossing X) (hb : bridgeDarts (innerDarts X T) = ∅)
    (hr : (rimDarts (innerDarts X T)).card ≤ {d ∈ legDarts X T | C.kind d = .glued}.card)
    {u : Fin C.size} (huT : u ∈ T) (huk : C.kind u = .lake) (hu : ¬ C.Crosses X u)
    (hone : ∀ a ∈ T, ¬ C.Crosses X a → C.SameRegion u a) : IsPrismSide X T := by
  have hnb := not_isBridge_of_inner hb
  have hall := hT.crosses_at_next hV hX hb hr
  have hfacts : ∀ e ∈ T, C.kind e = .glued → C.Crosses X (C.rot e) →
      C.Crosses X (C.rot (C.rot e)) →
      C.kind (C.flip e) = .lake ∧ C.kind (C.rot (C.rot e)) = .lake :=
    fun e he hk h₁ h₂ => hX.kinds_of_crosses hV h₁ h₂ (hnb e he)
      (hnb _ (hT.rot_mem _ (hT.rot_mem e he))) hk
  have hrun := false_of_glued_run hX hall hfacts
  have hcross : ∀ d ∈ T, ∃ a, AtTail d a ∧ a ∈ T ∧ C.SameRegion u a := fun d hd => by
    by_contra hno
    have hc' : ∀ a, AtTail d a → a ∈ T → C.Crosses X a := fun a hda haT => by
      by_contra hca
      exact hno ⟨a, hda, haT, hone a haT hca⟩
    have h₁ := hT.rot_mem d hd
    have h₂ := hT.rot_mem _ h₁
    obtain ⟨g, hgd, hgT, hgk⟩ : ∃ g, AtTail d g ∧ g ∈ T ∧ C.kind g = .glued := by
      by_contra hg
      have hk : ∀ a, AtTail d a → a ∈ T → C.kind a = .lake := fun a hda haT => by
        rcases hk : C.kind a with _ | _ | _
        · exact absurd ⟨a, hda, haT, hk⟩ hg
        · rfl
        · exact absurd hk (hX.kind_ne_cap_of_crosses (hc' a hda haT))
      have k₀ := hk d (Or.inl rfl) hd
      have k₁ := hk _ (Or.inr (Or.inl rfl)) h₁
      have k₂ := hk _ (Or.inr (Or.inr rfl)) h₂
      exact hX.corner d k₀ k₁ k₂ ⟨hc' _ (Or.inl rfl) hd, hc' _ (Or.inr (Or.inl rfl)) h₁,
        hc' _ (Or.inr (Or.inr rfl)) h₂⟩
    have hg₁ : C.Crosses X (C.rot g) := hc' _
      ((atTail_iff_of_atTail hgd _).1 (Or.inr (Or.inl rfl))) (hT.rot_mem g hgT)
    have hg₂ : C.Crosses X (C.rot (C.rot g)) := hc' _
      ((atTail_iff_of_atTail hgd _).1 (Or.inr (Or.inr rfl))) (hT.rot_mem _ (hT.rot_mem g hgT))
    obtain ⟨e₁, e₂⟩ := hfacts g hgT hgk hg₁ hg₂
    have hq₀ := hT.rot_mem _ (hT.rot_mem g hgT)
    have hkq : C.kind (C.flip (C.rot (C.rot g))) = .glued := (kind_flip_rot_rot g).trans hgk
    by_cases hr' : C.rot (C.rot g) ∈ X
    · by_cases hgX : g ∈ X
      · have hmem := hT.flip_rot_rot_mem_inner hV hX hgT hgX hgk
        exact (Finset.mem_filter.1 hmem).2 (hX.flip_mem _ hr')
      · exact hrun g hgT hgX hgk hr' (crosses_rot_iff.1 hg₁)
    · have hqT : C.flip (C.rot (C.rot g)) ∈ T := (hT.flip_mem_iff _ hq₀).2 hr'
      have hqX : C.flip (C.rot (C.rot g)) ∉ X := fun h => hr' ((hX.flip_mem_iff _).1 h)
      refine hrun _ hqT hqX hkq ?_ (by rwa [C.flip_flip])
      by_contra hp
      have hp' := hT.rot_mem _ (hT.rot_mem _ hqT)
      have h := hT.next_mem_of_card_eq hV hX hb hr (Finset.mem_filter.2
        ⟨(hT.flip_mem_iff _ hp').2 hp, fun h => hp ((hX.flip_mem_iff _).1 h)⟩)
        ((kind_flip_rot_rot _).trans hkq)
      rw [next_flip_rot_rot] at h
      exact hqX h
  refine ⟨u, huT, huk, hu, fun d hd => ?_⟩
  obtain ⟨a, hda, haT, hua⟩ := hcross d hd
  refine ⟨a, hda, hua, ?_⟩
  by_contra hx
  have hca : ¬ C.Crosses X a := fun h => hu (h.congr hua.symm)
  have haX : a ∉ X := fun h => hca (crosses_of_mem h)
  have h₁ := hT.rot_mem a haT
  have hY : C.Crosses X (C.rot a) := by
    by_contra h
    exact hB a ((hua.symm.trans (hone _ h₁ h)).trans (sameRegion_flip_rot a).symm)
  have hZ : C.Crosses X (C.flip (C.rot a)) := by
    by_contra h
    have e : C.SameRegion (C.rot (C.rot a)) a :=
      (sameRegion_flip_rot (C.rot a)).symm.trans
        ((hone _ ((hT.flip_mem_iff _ h₁).2 hx) h).symm.trans hua)
    have e' : C.SameRegion a (C.flip (C.rot (C.rot a))) := by
      have h := (sameRegion_flip_rot (C.rot (C.rot a))).symm
      rwa [C.rot_rot_rot] at h
    exact hB _ (e.trans e')
  rcases hk : C.kind (C.rot a) with _ | _ | _
  · obtain ⟨hnT, hn, hc₁, hc₂⟩ := hall (C.rot a) h₁ hx hk hZ
    obtain ⟨b, hb', -, hub⟩ := hcross _ hnT
    refine hu (Crosses.congr hub.symm ?_)
    rcases hb' with rfl | rfl | rfl
    exacts [crosses_of_mem hn, hc₁, hc₂]
  · rcases hk' : C.kind (C.flip (C.rot a)) with _ | _ | _
    · have hfX : C.flip (C.rot a) ∉ X := fun h => hx ((hX.flip_mem_iff _).1 h)
      obtain ⟨-, hn, -, -⟩ := hall _ ((hT.flip_mem_iff _ h₁).2 hx) hfX hk' (by rwa [C.flip_flip])
      rw [next_apply, C.flip_flip] at hn
      refine hca ((crosses_of_mem (hX.flip_mem _ hn)).congr ?_)
      simpa only [C.rot_rot_rot] using sameRegion_flip_rot (C.rot (C.rot a))
    · obtain ⟨b, hb', -, hub⟩ := hcross _ ((hT.flip_mem_iff _ h₁).2 hx)
      rcases hb' with rfl | rfl | rfl
      · exact hu (hZ.congr hub.symm)
      · exact hu (Crosses.congr hub.symm (crosses_rot_iff.2 (by rwa [C.flip_flip])))
      · have h := hX.separated _ hx hk hk' hY hZ
        rw [C.rot_rot_rot] at h
        exact hca (h (hua.symm.trans hub))
    · exact hX.kind_ne_cap_of_crosses hZ hk'
  · exact hX.kind_ne_cap_of_crosses hY hk

end IsCurveSide

end NormalSurfaces.Knottedness.PatternedComplex
