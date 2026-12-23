import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres

/-!
# Discrete mapping spaces from shifts

If there are no maps from an object to the negative shifts of another one in the homotopy category
of a stable ∞-category, the mapping space between them is discrete.  This is stated after an
equivalence.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `SatakeTheory.exists_filler_mapSpace_of_shift`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityFoundations LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {C D : SSet.{u}} (hC : IsStableCategory C) {E : C ⟶ D} (hE : IsEquivalence E)
  [HasShift (hoFunctor.obj C) ℤ]
  (ψ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))

include hC hE ψ

/-- Loops of shifts, after an equivalence. -/
theorem nonempty_iso_shift_of_isSuspension {L : hoFunctor.obj C} {m : ℤ} {w y : D _⦋0⦌}
    (hy : Nonempty (hoObj y ≅ (hoFunctor.map E).toFunctor.obj (L⟦m⟧)))
    (h : InfinityCat.IsSuspension D w y) :
    Nonempty (hoObj w ≅ (hoFunctor.map E).toFunctor.obj (L⟦m - 1⟧)) := by
  have := hE.1
  have := hE.2.1
  have hD := isStableCategory_of_isEquivalence hE hC
  let S := shiftFunctor (hoFunctor.obj C) (1 : ℤ)
  obtain ⟨c, hc⟩ : ∃ c : C _⦋0⦌, hoObj c = L⟦m⟧ :=
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C) _
  obtain ⟨c', hc'⟩ := exists_isSuspension_to hC c
  obtain ⟨i⟩ := nonempty_shift_iso_of_isSuspension ψ hc'
  obtain ⟨j⟩ := (nonempty_iso_iff_of_isSuspension hD h (hE.isSuspension_app hc')).2
    (hy.map fun e => e ≪≫ eqToIso (congrArg (hoFunctor.map E).toFunctor.obj hc.symm))
  have e : S.obj (hoObj c') ≅ S.obj (L⟦m - 1⟧) :=
    i ≪≫ eqToIso hc ≪≫ (shiftFunctorAdd' _ (m - 1) 1 m (by omega)).app L
  exact ⟨j ≪≫ (hoFunctor.map E).toFunctor.mapIso (S.preimageIso e)⟩

/-- **Discrete mapping spaces** between objects without maps into negative shifts. -/
theorem exists_filler_mapSpace_of_shift {K L : hoFunctor.obj C}
    (h : ∀ m : ℤ, m < 0 → Subsingleton (K ⟶ L⟦m⟧)) {y z : D _⦋0⦌}
    (hy : Nonempty (hoObj y ≅ (hoFunctor.map E).toFunctor.obj K))
    (hz : Nonempty (hoObj z ≅ (hoFunctor.map E).toFunctor.obj L)) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ D.mapSpace y z) :
    ∃ σ : Δ[n + 2] ⟶ D.mapSpace y z, ∂Δ[n + 2].ι ≫ σ = β := by
  have := hE.1
  have := hE.2.1
  have := isEquivalence_hoFunctor_map hE
  have hD := isStableCategory_of_isEquivalence hE hC
  obtain ⟨w, hw⟩ := exists_isSuspension_to hD z
  refine exists_filler_mapSpace_of_loop hD hw (fun m => arrowsFill_of_orthogonal
    (N := {w | ∃ m : ℤ, m < 0 ∧ Nonempty (hoObj w ≅ (hoFunctor.map E).toFunctor.obj (L⟦m⟧))}) hD
    (fun y ⟨m, hm, hy⟩ w hw => ⟨m - 1, by omega,
      nonempty_iso_shift_of_isSuspension hC hE ψ hy hw⟩) (exists_isSuspension_to hD)
    (fun t ⟨m, hm, ht⟩ => ?_) ⟨-1, by omega, ?_⟩ m) n β
  · have := h m hm
    obtain ⟨i⟩ := hy
    obtain ⟨j⟩ := ht
    exact ((i.homCongr j).trans (Functor.FullyFaithful.ofFullyFaithful
      (hoFunctor.map E).toFunctor).homEquiv.symm).subsingleton
  · exact nonempty_iso_shift_of_isSuspension hC hE ψ (m := 0)
      (hz.map fun e => e ≪≫ (hoFunctor.map E).toFunctor.mapIso ((shiftFunctorZero _ ℤ).app L).symm)
      hw

end SatakeTheory

end
