import Canon.Lemmas.LanglandsStatement.Whittaker.LineValues
import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames

/-!
# Values of the frames of a torsor of a split torus

A section of a torsor of a split torus over an affine open gives frames of the lines of the
characters. These have the value one at the section, so sections of lines of two torsors with equal
values are equal multiples of the frames.

## Main results

* `LanglandsStatement.valueAt_sectionFrame`: the values of the frames.
* `LanglandsStatement.exists_eq_smul_sectionFrame`: sections with equal values.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open AlgebraicGeometry.SplitTorus ClassicalLanglands ClassicalLanglands.CurveBridge HopfAlgebra
open BunUnipotent BunUnipotent.Cospan
open scoped MonObj

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup X} {U : X.left.Opens} {hU : IsAffineOpen U}

/-- The frame of a section of the torsor has the value one at it. -/
theorem valueAt_sectionFrame {σ : affineBase (chartAlg X.hom U) ⟶ F.tot}
    (hσ : σ ≫ F.proj = chartι hU) (hσ' : (openToChart hU ≫ σ) ≫ F.proj = openι U)
    (hx : ⊤ ≤ (σ ≫ F.proj).left ⁻¹ᵁ U) (α : Λ) :
    valueAt σ hx (lineFunction (sectionFrame F hσ' α)) = 1 := by
  let g := sectionDifference F hσ'
  have e : ⊤ ≤ σ.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U) := hx
  have : Mono (chartι hU).left := inferInstanceAs (Mono hU.fromSpec)
  have : Mono (chartι hU) := Over.mono_of_mono_left (chartι hU)
  have h₂ : openRestrict σ e ≫ openRestrict F.proj le_rfl ≫ openToChart hU = openι ⊤ := by
    refine (cancel_mono (chartι hU)).1 ?_
    refine Eq.trans ?_ (congrArg (openι ⊤ ≫ ·) hσ)
    rw [Category.assoc, Category.assoc, openToChart_chartι, openRestrict_openι,
      openRestrict_openι_assoc]
  have h₃ : openRestrict σ e ≫ openRestrict F.proj le_rfl ≫ openToChart hU ≫ σ = openι ⊤ ≫ σ :=
    (congrArg (openRestrict σ e ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) h₂))
  have h₁ : openRestrict σ e ≫ g = 1 := by
    have h := congrArg (openRestrict σ e ≫ ·) (lift_sectionDifference F hσ')
    refine (F.existsUnique_translation (openι ⊤ ≫ σ) (openι ⊤ ≫ σ) rfl).unique ?_
      (F.action.act_one_point _)
    refine Eq.trans ?_ (h.trans (openRestrict_openι σ e))
    rw [comp_lift_assoc, h₃]
  rw [lineFunction_eq (a := frameFun F g (-α)) rfl]
  refine (BunG.bijective_toSpecSections_algebra (k := k)).1 ?_
  refine (BunG.toSpecSections_specPullback _).trans (Eq.trans ?_ (map_one _).symm)
  refine (charFun_openRestrict σ e g (Multiplicative.ofAdd (-α))).symm.trans ?_
  rw [h₁, map_one]
  rfl

/-- Sections of the lines of two torsors with equal values are equal multiples of the frames. -/
theorem exists_eq_smul_sectionFrame {F' : SchemeTorsor P.torusGroup X}
    {σ : affineBase (chartAlg X.hom U) ⟶ F.tot} {σ' : affineBase (chartAlg X.hom U) ⟶ F'.tot}
    (hσ : σ ≫ F.proj = chartι hU) (hσ' : σ' ≫ F'.proj = chartι hU)
    (h₁ : (openToChart hU ≫ σ) ≫ F.proj = openι U)
    (h₁' : (openToChart hU ≫ σ') ≫ F'.proj = openι U)
    {hx : ⊤ ≤ (σ ≫ F.proj).left ⁻¹ᵁ U} {hx' : ⊤ ≤ (σ' ≫ F'.proj).left ⁻¹ᵁ U} {α : Λ}
    {q : Γ(F.associatedBundle (FDComod.character k α), U)}
    {q' : Γ(F'.associatedBundle (FDComod.character k α), U)}
    (h : valueAt σ hx (lineFunction q) = valueAt σ' hx' (lineFunction q')) :
    ∃ c : Γ(X.left, U), q = c • sectionFrame F h₁ α ∧ q' = c • sectionFrame F' h₁' α := by
  have ht {G : SchemeTorsor P.torusGroup X} {ρ : openOver U ⟶ G.tot} (hρ : ρ ≫ G.proj = openι U)
      (q : Γ(G.associatedBundle (FDComod.character k α), U)) :
      ∃ c : Γ(X.left, U), q = c • sectionFrame G hρ α := by
    obtain ⟨c, hc⟩ := (isTrivializingSection_sectionFrame G hρ α U le_rfl).2 q
    exact ⟨c, hc.symm.trans (congrArg (c • ·) (Scheme.Modules.sectionRes_self _ _))⟩
  obtain ⟨c, rfl⟩ := ht h₁ q
  obtain ⟨c', rfl⟩ := ht h₁' q'
  rw [valueAt_lineFunction_smul hU hσ, valueAt_sectionFrame hσ, mul_one,
    valueAt_lineFunction_smul hU hσ', valueAt_sectionFrame hσ', mul_one] at h
  obtain rfl : c = c' := h
  exact ⟨c, rfl, rfl⟩

end LanglandsStatement
