import Canon.Lemmas.LanglandsStatement.Whittaker.TorusRhoTorsor

/-!
# Frames of the lines of a torsor of a split torus

A section of a torsor of a split torus over an open gives a frame of the line of each character,
and two sections give frames that change by the character of their difference.

## Main definitions

* `AlgebraicGeometry.SplitTorus.sectionFrame`: the frame of the line of a character.

## Main results

* `AlgebraicGeometry.SplitTorus.sectionRes_sectionFrame`: the change of frames.
* `AlgebraicGeometry.SplitTorus.exists_local_sections`: sections near every point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor (scheme k M) Y)

/-- The point of the torus that carries a section of the torsor to the points of the torsor. -/
def sectionDifference {U : Y.left.Opens} {σ : openOver U ⟶ F.tot} (hσ : σ ≫ F.proj = openι U) :
    openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U) ⟶ scheme k M :=
  (existsUnique_translation_section F σ hσ).exists.choose

theorem lift_sectionDifference {U : Y.left.Opens} {σ : openOver U ⟶ F.tot}
    (hσ : σ ≫ F.proj = openι U) :
    lift (openRestrict F.proj le_rfl ≫ σ) (sectionDifference F hσ) ≫ F.act =
      openι (F.proj.left ⁻¹ᵁ U) :=
  (existsUnique_translation_section F σ hσ).exists.choose_spec

/-- The frame of the line of a character given by a section of the torsor. -/
def sectionFrame {U : Y.left.Opens} {σ : openOver U ⟶ F.tot} (hσ : σ ≫ F.proj = openι U) (χ : M) :
    Γ(F.associatedBundle (FDComod.character k χ), U) :=
  ⟨_, frameFun_tmul_mem F hσ (lift_sectionDifference F hσ) χ⟩

theorem isTrivializingSection_sectionFrame {U : Y.left.Opens} {σ : openOver U ⟶ F.tot}
    (hσ : σ ≫ F.proj = openι U) (χ : M) :
    (F.associatedBundle (FDComod.character k χ)).IsTrivializingSection (sectionFrame F hσ χ) :=
  isTrivializingSection_frame F hσ (lift_sectionDifference F hσ) χ

/-- The frames of two sections change by the character of their difference. -/
theorem sectionRes_sectionFrame {U₀ U₁ : Y.left.Opens} {σ₀ : openOver U₀ ⟶ F.tot}
    {σ₁ : openOver U₁ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀) (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    {τ : openOver (U₀ ⊓ U₁) ⟶ scheme k M}
    (hτ : lift (openRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) ≫ σ₀) τ ≫ F.act =
      openRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) ≫ σ₁) (χ : M) :
    sectionRes (F.associatedBundle (FDComod.character k χ)) inf_le_right (sectionFrame F hσ₁ χ) =
      charFun _ τ (Multiplicative.ofAdd χ) •
        sectionRes (F.associatedBundle (FDComod.character k χ)) inf_le_left
          (sectionFrame F hσ₀ χ) :=
  res_frame_transition F hσ₀ hσ₁ (lift_sectionDifference F hσ₀) (lift_sectionDifference F hσ₁)
    hτ.symm χ

/-- A torsor of a split torus has sections near every point. -/
theorem exists_local_sections [Module.Free ℤ M] [IsLocallyNoetherian Y.left] (y : Y.left) :
    ∃ (U : Y.left.Opens) (_ : y ∈ U) (σ : openOver U ⟶ F.tot), σ ≫ F.proj = openι U := by
  let _ : RightActObj (scheme k M) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  exact exists_section_nhds (k := k) (M := M) (X := Y) F.proj F.isPullback y

end AlgebraicGeometry.SplitTorus

end
