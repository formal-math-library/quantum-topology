import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder
import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames

/-!
# Orders of the frames of a torsor of a split torus

A rational section of a torsor of a split torus on a curve gives rational frames of the lines of
all characters. The orders of these frames at a point are those of the torsor.

## Main results

* `AlgebraicGeometry.SplitTorus.toFibre_sectionFrame`: the frames in the generic fibre.
* `AlgebraicGeometry.SplitTorus.orderAt_sectionFrame`: their orders.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules ClassicalLanglands ClassicalLanglands.CurveBridge
open LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor (scheme k M) Y)

/-- The lines of a torsor have frames. -/
theorem hasFrames_associatedBundle [Module.Free ℤ M] [IsLocallyNoetherian Y.left] (χ : M) :
    HasFrames (F.associatedBundle (FDComod.character k χ)) := fun y ↦ by
  obtain ⟨U, hy, σ, hσ⟩ := exists_local_sections F y
  exact ⟨U, hy, 1, _,
    isFrame_single_of_isTrivializingSection (isTrivializingSection_sectionFrame F hσ χ)⟩

variable [IsIntegral Y.left] {U V : Y.left.Opens} [Nonempty U] [Nonempty V]
  {σ : openOver U ⟶ F.tot} {ρ : openOver V ⟶ F.tot} (hσ : σ ≫ F.proj = openι U)
  (hρ : ρ ≫ F.proj = openι V)

/-- The frames of two rational sections in the generic fibre. -/
theorem toFibre_sectionFrame (χ : M) :
    letI := torsorActObj F
    toFibre (F.associatedBundle (FDComod.character k χ)) U (sectionFrame F hσ χ) =
      (ratTranslation F.isPullback hρ hσ (Multiplicative.ofAdd χ) : Y.left.functionField) •
        toFibre (F.associatedBundle (FDComod.character k χ)) V (sectionFrame F hρ χ) := by
  let _ := torsorActObj F
  have := nonempty_inf V U
  obtain ⟨τ, hτ, h1⟩ := exists_ratTranslation_eq (M := M) F.isPullback hρ hσ
    (inf_le_left : V ⊓ U ≤ V) inf_le_right
  have hincl : ∀ {V' V : Y.left.Opens} (h : V' ≤ V), openIncl h = openRes h :=
    fun h ↦ openι_cancel (by rw [openIncl_ι, openRes_openι])
  rw [hincl, hincl] at hτ
  have h2 := sectionRes_sectionFrame F hρ hσ hτ χ
  have h3 := congrArg (toFibre (F.associatedBundle (FDComod.character k χ)) (V ⊓ U)) h2
  rw [toFibre_smul] at h3
  have h4 := toFibre_res (M := F.associatedBundle (FDComod.character k χ))
    (inf_le_right : V ⊓ U ≤ U) (sectionFrame F hσ χ)
  have h5 := toFibre_res (M := F.associatedBundle (FDComod.character k χ))
    (inf_le_left : V ⊓ U ≤ V) (sectionFrame F hρ χ)
  rw [← h4, ← h5, ← h1]
  exact h3

variable [Module.Free ℤ M] [IsLocallyNoetherian Y.left]

/-- **The orders of the frames** of a rational section are those of the torsor. -/
theorem orderAt_sectionFrame (x : Y.left) [IsDiscreteValuationRing (Y.left.presheaf.stalk x)]
    (χ : M) : (F.associatedBundle (FDComod.character k χ)).orderAt (sectionFrame F hσ χ) x =
      trivialisedOrder (M := M) (U := U) x ⟨F, σ, hσ⟩ χ := by
  let _ := torsorActObj F
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨V, hx, ρ, hρ⟩ := exists_local_sections F x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  rw [orderAt_eq_ord (hasFrames_associatedBundle F χ) (isTrivializingSection_sectionFrame F hρ χ)
    hx (Units.ne_zero _) (toFibre_sectionFrame F hσ hρ χ), ord_eq_pointOrder]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun
    (torsorOrder_eq F.isPullback hσ hρ hx) (Multiplicative.ofAdd χ))

end AlgebraicGeometry.SplitTorus

end
