import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameOrders

/-!
# Charts of a torsor of a split torus from rational translations

Sections of a torsor of a split torus over two affine opens that cover the base give charts of the
torsor. Their transition is known if it is known at the generic point.

## Main results

* `SatakeTheory.exists_twoCharts_ratTranslation`: the charts of two sections of a torsor.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SplitTorus
open ClassicalLanglands CurveBridge BunUnipotent LanglandsStatement BunUnipotent.Cospan
open scoped MonObj

namespace SatakeTheory

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))}

/-- An affine open subscheme is isomorphic to the spectrum of its functions over the constants. -/
theorem isIso_openToChart {U : X.left.Opens} (hU : IsAffineOpen U) : IsIso (openToChart hU) := by
  have : IsIso ((Over.forget _).map (openToChart hU)) := inferInstanceAs (IsIso hU.isoSpec.hom)
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- **Two sections of a torsor of a split torus** give charts with their rational translation. -/
theorem exists_twoCharts_ratTranslation [IsIntegral X.left] {F : SchemeTorsor (scheme k M) X}
    {U₀ U₁ : X.left.Opens} [Nonempty U₀] [Nonempty U₁] [Nonempty ↑(U₀ ⊓ U₁)]
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (hcov : U₀ ⊔ U₁ = ⊤)
    {ρ₀ : openOver U₀ ⟶ F.tot} {ρ₁ : openOver U₁ ⟶ F.tot} (hρ₀ : ρ₀ ≫ F.proj = openι U₀)
    (hρ₁ : ρ₁ ≫ F.proj = openι U₁) {p : Multiplicative M →* chartAlg X.hom (U₀ ⊓ U₁)}
    (hp : letI := torsorActObj F
      ∀ m, X.left.germToFunctionField (U₀ ⊓ U₁) (p m) = ratTranslation F.isPullback hρ₀ hρ₁ m) :
    ∃ c : TwoCharts M X F (chartAlg X.hom U₀) (chartAlg X.hom U₁) (chartAlg X.hom (U₀ ⊓ U₁))
        (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right),
      c.chart₀ = chartι h₀ ∧ c.chart₁ = chartι h₁ ∧ openToChart h₀ ≫ c.sect₀ = ρ₀ ∧
        c.point = p := by
  let _ := torsorActObj F
  have := isIso_openToChart h₀
  have := isIso_openToChart h₁
  have := isIso_openToChart h₀₁
  obtain ⟨τ, hτ, h1⟩ := exists_ratTranslation_eq (M := M) F.isPullback hρ₀ hρ₁
    (inf_le_left : U₀ ⊓ U₁ ≤ U₀) inf_le_right
  have hincl : ∀ {V' V : X.left.Opens} (h : V' ≤ V), openIncl h = openRes h :=
    fun h ↦ openι_cancel (by rw [openIncl_ι, openRes_openι])
  rw [hincl, hincl] at hτ
  have h2 : τ = openToChart h₀₁ ≫ charPoint p := by
    refine genericChar_injective _ (h1.trans (MonoidHom.ext fun m ↦ Units.ext ?_))
    exact (hp m).symm.trans (congrArg (X.left.germToFunctionField (U₀ ⊓ U₁))
      (charFun_openToChart h₀₁ p m)).symm
  let s₀ : chartSpec U₀ ⟶ F.tot := inv (openToChart h₀) ≫ ρ₀
  let s₁ : chartSpec U₁ ⟶ F.tot := inv (openToChart h₁) ≫ ρ₁
  have hs₀ : openToChart h₀ ≫ s₀ = ρ₀ := IsIso.hom_inv_id_assoc _ _
  have hs₁ : openToChart h₁ ≫ s₁ = ρ₁ := IsIso.hom_inv_id_assoc _ _
  have hp₀ : s₀ ≫ F.proj = chartι h₀ := by
    rw [← cancel_epi (openToChart h₀), ← Category.assoc, hs₀, hρ₀, openToChart_chartι]
  have hp₁ : s₁ ≫ F.proj = chartι h₁ := by
    rw [← cancel_epi (openToChart h₁), ← Category.assoc, hs₁, hρ₁, openToChart_chartι]
  refine ⟨
    { chart₀ := chartι h₀
      chart₁ := chartι h₁
      isPullback := isPullback_chartι h₀ h₁ h₀₁
      isOpenPair := isOpenPair_chartι h₀ h₁ hcov
      sect₀ := s₀
      sect₁ := s₁
      point := p
      sect₀_proj := hp₀
      sect₁_proj := hp₁
      transition := ?_ }, rfl, rfl, hs₀, rfl⟩
  refine (cancel_epi (openToChart h₀₁)).1 ?_
  refine (openToChart_chartRes_assoc h₁ h₀₁ inf_le_right s₁).trans ?_
  rw [hs₁, ← hτ, h2]
  refine Eq.symm ((comp_lift_assoc _ _ _ _).trans (congrArg (fun z ↦ lift z _ ≫ F.act) ?_))
  exact (openToChart_chartRes_assoc h₀ h₀₁ inf_le_left s₀).trans (congrArg _ hs₀)

end SatakeTheory
