import Canon.Lemmas.InfinityCat.NerveCompact
import Canon.Lemmas.SatakeTheory.IndCompletion.CompactGroups
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve
import Canon.Lemmas.SSet.MapsToColimitNerve
import Mathlib.Topology.Sets.Opens

/-!
# Functors that preserve filtered colimits: sets, groups and open sets

The forgetful functor from groups to sets preserves filtered colimits. Maps out of a set preserve
them exactly when the set is finite, and maps out of a group exactly when the group is finitely
presented. For an open set `U`, the truth value of the inclusion of `U` in another open set
preserves them exactly when `U` is compact.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial TopologicalSpace

namespace SatakeTheory.IndCompletion

/-- **The forgetful functor from groups to sets preserves filtered colimits.** -/
theorem preservesFilteredColimits_nerveMap_forget_grpCat :
    InfinityCat.PreservesFilteredColimits.{u} (nerveMap (forget GrpCat.{u})) :=
  (preservesFilteredColimits_nerveMap_iff.{u, u + 1} _).2 inferInstance

/-- **Maps out of a set preserve filtered colimits exactly when the set is finite.** -/
theorem preservesFilteredColimits_nerveMap_coyoneda_type_iff (X : Type u) :
    InfinityCat.PreservesFilteredColimits.{u} (nerveMap (coyoneda.obj (op X))) ↔ Finite X := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  rw [preservesFilteredColimits_nerveMap_iff.{u, u + 1},
    ← isFinitelyPresentable_iff_preservesFilteredColimits, IsFinitelyPresentable,
    Types.isCardinalPresentable_iff, hasCardinalLT_aleph0_iff]

/-- **Maps out of a group preserve filtered colimits exactly when the group is finitely
presented.** -/
theorem preservesFilteredColimits_nerveMap_coyoneda_grpCat_iff (G : GrpCat.{u}) :
    InfinityCat.PreservesFilteredColimits.{u} (nerveMap (coyoneda.obj (op G))) ↔
      Group.IsFinitelyPresented G :=
  (preservesFilteredColimits_nerveMap_iff.{u, u + 1} _).trans
    (preservesFilteredColimits_coyoneda_grpCat_iff G)

/-- The truth value of the inclusion of an open set in another one. -/
def inclusionTruth {X : Type} [TopologicalSpace X] (U : Opens X) : Opens X →o Prop where
  toFun V := U ≤ V
  monotone' _ _ h h' := h'.trans h

/-- **The truth value of the inclusion of an open set preserves filtered colimits exactly when
the open set is compact.** -/
theorem preservesFilteredColimits_nerveMap_inclusionTruth_iff {X : Type} [TopologicalSpace X]
    (U : Opens X) :
    InfinityCat.PreservesFilteredColimits.{0} (nerveMap (inclusionTruth U).monotone.functor) ↔
      IsCompact (U : Set X) := by
  rw [← Opens.isCompactElement_iff]
  constructor
  · intro h S V hne hdir hV hU
    have : IsDirectedOrder S := ⟨fun a b => by
      obtain ⟨c, hc, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
      exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
    have : Nonempty S := hne.to_subtype
    let i : S →o Opens X := ⟨fun W => W.1, fun _ _ h => h⟩
    let p : nerve S ⟶ nerve (Opens X) := nerveMap i.monotone.functor
    have hp : Set.range (fun k : (nerve S) _⦋0⦌ => nerveEquiv (p.app _ k)) = S := by
      ext W
      exact ⟨fun ⟨k, hk⟩ => hk ▸ (nerveEquiv k).2, fun hW => ⟨nerveEquiv.symm ⟨W, hW⟩, rfl⟩⟩
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p V fun k =>
      hV.1 (nerveEquiv k).2
    have hcol : SSet.IsColimitCocone c :=
      (isColimitCocone_nerve_iff_isLUB p c).2 (by rw [hc, hp]; exact hV)
    have hl := (mapsToColimit_nerve_iff_isLUB _ p c).1
      (h _ (fun _ => inferInstance) p c (isCardinalFiltered_nerve.{0, 0, 0} (D := S)) hcol)
    have hT : nerveEquiv ((nerveMap (inclusionTruth U).monotone.functor).app _
        (coconeApex c)) := by
      change U ≤ nerveEquiv (coconeApex c)
      rwa [hc]
    by_contra hn
    push Not at hn
    have hF : False ∈ upperBounds (Set.range fun k : (nerve S) _⦋0⦌ =>
        nerveEquiv ((p ≫ nerveMap (inclusionTruth U).monotone.functor).app _ k)) := by
      rintro _ ⟨k, rfl⟩ hk
      exact hn _ (nerveEquiv k).2 hk
    exact isLUB_le_iff hl |>.2 hF hT
  · intro h K _ p c hfil hcol
    rw [mapsToColimit_nerve_iff_isLUB]
    obtain ⟨hne, hdir⟩ := InfinityCat.NerveCompact.directed_range hfil p
    have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hcol
    refine ⟨?_, fun Q hQ hU => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact fun h' => h'.trans (hl.1 ⟨k, rfl⟩)
    · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h _ _ hne hdir hl hU
      exact hQ ⟨k, rfl⟩ hk

end SatakeTheory.IndCompletion
