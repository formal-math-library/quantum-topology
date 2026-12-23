import Canon.Lemmas.ClassicalLanglands.TorusTorsor.CurveCharts
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameOrders

/-!
# Sections of a torsor of a split torus with given rational coordinates

A rational section of a torsor of a split torus on a curve gives rational coordinates to all other
sections. Over an open subset with a section all coordinates with the orders of the torsor occur.

Two torsors are compared by maps of their lines, which may be checked on rational sections.

## Main results

* `LanglandsStatement.isRationalUnit_of_pointOrder_eq_one`: functions without zeros and poles.
* `LanglandsStatement.exists_section_ratTranslation_eq`: the sections.
* `LanglandsStatement.app_sectionFrame_eq`: maps of the lines of two torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicSet ClassicalLanglands CurveBridge CurveField
open scoped MonObj

namespace LanglandsStatement

/-- Maps from the lines of two torsors that agree on the frames of rational sections agree on the
frames of all sections with equal rational coordinates. -/
theorem app_sectionFrame_eq {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] {F F' : SchemeTorsor (scheme k M) X}
    {N : X.left.Modules} (hN : HasFrames N) {χ : M}
    {f : F.associatedBundle (FDComod.character k χ) ⟶ N}
    {f' : F'.associatedBundle (FDComod.character k χ) ⟶ N} {U V : X.left.Opens} [Nonempty U]
    [Nonempty V] {σ : openOver U ⟶ F.tot} {σ' : openOver U ⟶ F'.tot} {ρ : openOver V ⟶ F.tot}
    {ρ' : openOver V ⟶ F'.tot} (hσ : σ ≫ F.proj = openι U) (hσ' : σ' ≫ F'.proj = openι U)
    (hρ : ρ ≫ F.proj = openι V) (hρ' : ρ' ≫ F'.proj = openι V)
    (h : letI := torsorActObj F; letI := torsorActObj F'
      ratTranslation (M := M) F'.isPullback hρ' hσ' = ratTranslation (M := M) F.isPullback hρ hσ)
    (hf : f.app U (sectionFrame F hσ χ) = f'.app U (sectionFrame F' hσ' χ)) :
    f.app V (sectionFrame F hρ χ) = f'.app V (sectionFrame F' hρ' χ) := by
  let _ := torsorActObj F
  let _ := torsorActObj F'
  refine toFibre_injective hN V ?_
  have h₁ := congrArg (toFibre N U) hf
  rw [← fibreMap_toFibre, ← fibreMap_toFibre, toFibre_sectionFrame F hσ hρ,
    toFibre_sectionFrame F' hσ' hρ', h, map_smul, map_smul, fibreMap_toFibre,
    fibreMap_toFibre] at h₁
  exact smul_right_injective _ (Units.ne_zero _) h₁

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left] [IsLocallyNoetherian X.left]

/-- A rational function of order zero at the closed points of an open set is a unit there. -/
theorem isRationalUnit_of_pointOrder_eq_one {V : X.left.Opens} {f : X.left.functionFieldˣ}
    (h : ∀ x ∈ V, IsClosed {x} → ∀ [IsDiscreteValuationRing (X.left.presheaf.stalk x)],
      pointOrder x f = 1) : IsRationalUnit V f := @fun _ ↦ by
  refine exists_unit_germ_eq X.hom f.ne_zero fun x hx ↦ ?_
  have := isDiscreteValuationRing_stalk X.hom x.2
  rw [← ord_toPlace, ord_eq_pointOrder, h x.1 hx x.2]
  rfl

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] {F : SchemeTorsor (scheme k M) X}
  {U V : X.left.Opens} [Nonempty U] [Nonempty V] {σ : openOver U ⟶ F.tot}
  {hσ : σ ≫ F.proj = openι U}

/-- **Sections of a torsor of a split torus with given rational coordinates.** -/
theorem exists_section_ratTranslation_eq {τ : openOver V ⟶ F.tot} (hτ : τ ≫ F.proj = openι V)
    {g : Multiplicative M →* X.left.functionFieldˣ}
    (hg : ∀ x ∈ V, IsClosed {x} → ∀ [IsDiscreteValuationRing (X.left.presheaf.stalk x)],
      (pointOrder x).comp g = AddMonoidHom.toMultiplicative (trivialisedOrder x ⟨F, σ, hσ⟩)) :
    letI := torsorActObj F
    ∃ (ρ : openOver V ⟶ F.tot) (hρ : ρ ≫ F.proj = openι V),
      ratTranslation F.isPullback hρ hσ = g := by
  let _ := torsorActObj F
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨θ, hθ⟩ := exists_genericChar_eq V (ratTranslation F.isPullback hτ hσ * g⁻¹) fun m ↦
    isRationalUnit_of_pointOrder_eq_one fun x hx hx' _ ↦ by
      have h₁ := DFunLike.congr_fun (torsorOrder_eq F.isPullback hσ hτ hx) m
      have h₂ := DFunLike.congr_fun (hg x hx hx') m
      rw [MonoidHom.comp_apply] at h₁ h₂
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, h₁, h₂]
      exact mul_inv_cancel _
  have hρ : (lift τ θ ≫ F.act) ≫ F.proj = openι V := (F.lift_act_proj τ θ).trans hτ
  have h₁ : ratTranslation F.isPullback hτ hρ = ratTranslation F.isPullback hτ hσ * g⁻¹ :=
    (ratTranslation_act F.isPullback hτ θ hρ).trans hθ
  refine ⟨_, hρ, (ratTranslation_mul F.isPullback hρ hτ hσ).symm.trans ?_⟩
  rw [← ratTranslation_inv F.isPullback hτ hρ, h₁]
  exact MonoidHom.ext fun m ↦ by simp

end LanglandsStatement
