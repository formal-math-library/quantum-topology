import Canon.Lemmas.FurtherTheory.TStructure.Suspension
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues

/-!
# Shifts of crystals

The crystal of a complex of D-modules shifted by one is a suspension of that of the complex.  So the
mapping space between the crystals of two complexes is discrete if there are no maps of negative
degree between the complexes.

## Main results

* `SatakeTheory.IsCrystalComparison.isSuspension`: suspensions.
* `SatakeTheory.IsCrystalComparison.exists_filler_mapSpace`: mapping spaces.
-/

universe u w

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.IsCrystalComparison

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] {X : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule X.obj)] {E : DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : IsCrystalComparison X E) {K K' : DerivedCategory (DModule X.obj)}
  {F F' : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}

include hE

/-- **Complexes shifted by one have the suspensions as crystals.** -/
theorem isSuspension (i : K' ≅ K⟦(1 : ℤ)⟧) (e : E.obj K ≅ hoObj F) (e' : E.obj K' ≅ hoObj F') :
    InfinityCat.IsSuspension _ F F' :=
  have := quasicategory_qcoh (schemePrestack X.obj).deRham
  FurtherTheory.isShift_one_iff.1 (hE.isShift i e e')

/-- Loops of the crystal of a complex. -/
theorem nonempty_iso_of_isSuspension (i : K' ≅ K⟦(1 : ℤ)⟧) (e' : E.obj K' ≅ hoObj F')
    (h : InfinityCat.IsSuspension _ F F') : Nonempty (E.obj K ≅ hoObj F) := by
  have hC := isStableCategory_qcoh (schemePrestack X.obj).deRham
  have := hC.quasicategory
  obtain ⟨G, hG⟩ : ∃ G, hoObj G = E.obj K := ⟨_, rfl⟩
  exact ⟨eqToIso hG.symm ≪≫ (((hE.isShift i (eqToIso hG.symm) e').neg hC).nonempty_iso hC
    (Iso.refl _) ((FurtherTheory.isShift_one_iff.2 h).neg hC)).some⟩

/-- **Mapping spaces of crystals are discrete** if there are no maps of negative degree between the
complexes. -/
theorem exists_filler_mapSpace (h : ∀ m : ℕ, Subsingleton (K ⟶ K'⟦-(m + 1 : ℤ)⟧))
    (e : E.obj K ≅ hoObj F) (e' : E.obj K' ≅ hoObj F') (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}).mapSpace F F') :
    ∃ σ : Δ[n + 2] ⟶ (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}).mapSpace F F',
      ∂Δ[n + 2].ι ≫ σ = β := by
  have hC := isStableCategory_qcoh (schemePrestack X.obj).deRham
  have := hE.isEquivalence
  obtain ⟨w, hw⟩ := exists_isSuspension_to hC F'
  refine exists_filler_mapSpace_of_loop hC hw (fun m => arrowsFill_of_orthogonal
    (N := {G | ∃ m : ℕ, Nonempty (E.obj (K'⟦-(m + 1 : ℤ)⟧) ≅ hoObj G)}) hC ?_
    (exists_isSuspension_to hC) ?_ ?_ m) n β
  · rintro y ⟨m, ⟨i⟩⟩ w hw
    exact ⟨m + 1, hE.nonempty_iso_of_isSuspension ((shiftFunctorAdd' _ (-((m + 1 : ℕ) + 1 : ℤ)) 1 _
      (by push_cast; ring)).app K') i hw⟩
  · rintro y ⟨m, ⟨i⟩⟩
    have := h m
    exact ((e.homCongr i).symm.trans
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton
  · exact ⟨0, hE.nonempty_iso_of_isSuspension ((shiftFunctorZero _ ℤ).symm.app K' ≪≫
      (shiftFunctorAdd' _ (-((0 : ℕ) + 1 : ℤ)) 1 _ (by norm_num)).app K') e' hw⟩

end SatakeTheory.IsCrystalComparison

end
