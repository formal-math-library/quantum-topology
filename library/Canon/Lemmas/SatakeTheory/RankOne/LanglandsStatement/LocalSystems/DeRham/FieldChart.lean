import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeSections
import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.KernelGenerator
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FieldResidue
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DiagonalNeighbourhood.FamilyKaehler
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.FormsMap

/-!
# Charts of a curve after extension of the field

For a curve `X` over `k` and a field `K` over `k`, the functions on the first neighbourhood of
the diagonal of `X_K` over an affine open that vanish on the diagonal are the differentials over
`K`, the one-forms have frames near every point, and two charts of `X` pull back to two charts of
`X_K` with a residue that restricts to the residue of `X`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_isFormsMap`,
  `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.hasFormFrames`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_chartResidue`,
  `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.preimage_twoChartCover`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.diagonalNeighbourhood KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.CurveBridge (constants)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open _root_.AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))

/-- The projection of the neighbourhood and its section. -/
theorem firstDiag_whisker_fst_left (S : Over (Spec (CommRingCat.of k))) :
    (firstDiag X ▷ S).left ≫ (firstFst X ▷ S).left = 𝟙 (X ⊗ S).left := by
  rw [← Over.comp_left, firstDiag_whisker_fst]
  rfl

/-- **Over an affine open of `X_K` the differentials over `K` are the functions on the
neighbourhood vanishing on the diagonal.** -/
theorem exists_isFormsMap {W : (X ⊗ Over.mk t).left.Opens} (hW : IsAffineOpen W) :
    letI := (constants (CartesianMonoidalCategory.snd X (Over.mk t)).left W).toAlgebra
    ∃ θ : Ω[Γ((X ⊗ Over.mk t).left, W)⁄K] →+
        Γ((firstOver X ⊗ Over.mk t).left, (firstFst X ▷ Over.mk t).left ⁻¹ᵁ W),
      IsFormsMap θ := by
  obtain ⟨θ, hi, h0, hs, hsq, hsmul, hD⟩ := exists_familyKaehlerSections t hW _ rfl
    (preimage_firstSnd_whisker W) (le_firstDiag_preimage W)
  let _ := (constants (CartesianMonoidalCategory.snd X (Over.mk t)).left W).toAlgebra
  exact ⟨θ, hi, h0, hs, fun ω ω' => hsq _ _ (h0 ω) (h0 ω'), hsmul, hD⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The one-forms on `X_K` have frames near every point.** -/
theorem hasFormFrames [SmoothOfRelativeDimension 1 X.hom]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk t)) (V : FDComod.{u, u} k H) : HasFormFrames P V := fun x => by
  let f := (CartesianMonoidalCategory.snd X (Over.mk t)).left
  have : SmoothOfRelativeDimension 1 f :=
    have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} 1) :=
      smoothOfRelativeDimension_isStableUnderBaseChange 1
    this.of_isPullback (IsPullback.of_hasPullback X.hom t) inferInstance
  obtain ⟨U₁, e, hx₁, he⟩ := P.exists_spanning V x
  obtain ⟨U₂, hx₂, hU₂, ⟨b⟩⟩ := CurveBridge.exists_omegaChart f x
  obtain ⟨g, -, -, hg⟩ := Scheme.exists_kernel_generator (f := f)
    (p := (firstFst X ▷ Over.mk t).left)
    (q := (firstSnd X ▷ Over.mk t).left) (δ := (firstDiag X ▷ Over.mk t).left)
    (fun W hW h₁ h₀ => exists_familyKaehlerSections t hW _ rfl h₁ h₀)
    (firstDiag_whisker_fst_left _) preimage_firstSnd_whisker hU₂ b
  have hgen : IsFormGenerator X (Over.mk t) g := hg
  exact ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, ⟨_, he.res inf_le_left⟩, _, hgen.res inf_le_right⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra k K]

open DeRhamPairing ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace
  ClassicalLanglands.Picard

omit [IsSeparated X.hom] in
/-- **Two charts of the curve give two charts of its base change, with a residue.**  The residue
is determined on the functions and differentials of the curve by that of the curve. -/
theorem exists_chartResidue {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (C : TwoChartCover X.hom)
    (R : ChartDuality (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁))
    (hR : ∀ a w, R.B a w = R.B 1 (a • w)) (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0) :
    let U₀ := π ⁻¹ᵁ C.U₀
    let U₁ := π ⁻¹ᵁ C.U₁
    letI := (constants Y.hom U₀).toAlgebra
    letI := (constants Y.hom U₁).toAlgebra
    letI := (constants Y.hom (U₀ ⊓ U₁)).toAlgebra
    letI := (Y.left.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
    letI := (Y.left.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
    haveI : IsScalarTower K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁) :=
      .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_left c).symm
    haveI : IsScalarTower K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁) :=
      .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_right c).symm
    Function.Injective (KaehlerDifferential.map K K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)) ∧
    Function.Injective (KaehlerDifferential.map K K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)) ∧
    ∃ (v : Γ(Y.left, U₀ ⊓ U₁)ˣ) (ρ : Ω[Γ(Y.left, U₀ ⊓ U₁)⁄K] →ₗ[K] K),
      (v : Γ(Y.left, U₀ ⊓ U₁)) = Y.left.presheaf.map (homOfLE inf_le_left).op (π.app C.U₀ C.t) ∧
      ((v⁻¹ : Γ(Y.left, U₀ ⊓ U₁)ˣ) : Γ(Y.left, U₀ ⊓ U₁)) =
        Y.left.presheaf.map (homOfLE inf_le_right).op (π.app C.U₁ C.s) ∧
      IsResidue (IsScalarTower.toAlgHom K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)).range
        (IsScalarTower.toAlgHom K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)).range
        (LinearMap.range
          ((KaehlerDifferential.map K K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)).restrictScalars K))
        (LinearMap.range
          ((KaehlerDifferential.map K K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)).restrictScalars K))
        v (D K Γ(Y.left, U₀ ⊓ U₁)) ρ ∧
      let φ : C.toTwoChartCurve.A → Γ(Y.left, U₀ ⊓ U₁) := fun a => π.app (C.U₀ ⊓ C.U₁) a
      ∀ a b : C.toTwoChartCurve.A, ρ (φ a • D K Γ(Y.left, U₀ ⊓ U₁) (φ b)) =
          algebraMap k K (R.B a (D k C.toTwoChartCurve.A b)) := by
  intro U₀ U₁
  have hC : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let _ := (constants Y.hom U₀).toAlgebra
  let _ := (constants Y.hom U₁).toAlgebra
  let _ := (constants Y.hom (U₀ ⊓ U₁)).toAlgebra
  let _ := (Y.left.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
  let _ := (Y.left.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
  have : IsScalarTower K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_left c).symm
  have : IsScalarTower K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_right c).symm
  let _ : Algebra k Γ(Y.left, U₀) := groundAlgebra k Y U₀
  let _ : Algebra k Γ(Y.left, U₁) := groundAlgebra k Y U₁
  let _ : Algebra k Γ(Y.left, U₀ ⊓ U₁) := groundAlgebra k Y (U₀ ⊓ U₁)
  have : IsScalarTower k K Γ(Y.left, U₀) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K Γ(Y.left, U₁) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K Γ(Y.left, U₀ ⊓ U₁) := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra C.toTwoChartCurve.A₀ Γ(Y.left, U₀) := (π.app C.U₀).hom.toAlgebra
  let _ : Algebra C.toTwoChartCurve.A₁ Γ(Y.left, U₁) := (π.app C.U₁).hom.toAlgebra
  let _ : Algebra C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) := (π.app (C.U₀ ⊓ C.U₁)).hom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A₀ Γ(Y.left, U₀) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ C.U₀ c).symm
  have : IsScalarTower k C.toTwoChartCurve.A₁ Γ(Y.left, U₁) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ C.U₁ c).symm
  have : IsScalarTower k C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ (C.U₀ ⊓ C.U₁) c).symm
  have : Algebra.IsPushout k K C.toTwoChartCurve.A₀ Γ(Y.left, U₀) :=
    isPushout_sections π hπ C.isAffineOpen₀
  have : Algebra.IsPushout k K C.toTwoChartCurve.A₁ Γ(Y.left, U₁) :=
    isPushout_sections π hπ C.isAffineOpen₁
  have : Algebra.IsPushout k K C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :=
    isPushout_sections π hπ hC
  have h₀ : ∀ a : C.toTwoChartCurve.A₀,
      algebraMap Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)
          (algebraMap C.toTwoChartCurve.A₀ Γ(Y.left, U₀) a) =
        algebraMap C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) (C.toTwoChartCurve.i₀ a) := fun a =>
    (app_restrictSections π inf_le_left a).symm
  have h₁ : ∀ a : C.toTwoChartCurve.A₁,
      algebraMap Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)
          (algebraMap C.toTwoChartCurve.A₁ Γ(Y.left, U₁) a) =
        algebraMap C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) (C.toTwoChartCurve.i₁ a) := fun a =>
    (app_restrictSections π inf_le_right a).symm
  obtain ⟨ρ, hρ, hone, hi₀, hi₁⟩ := exists_isResidue R hR hexact K h₀ h₁
  refine ⟨hi₀, hi₁,
    Units.map (algebraMap C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :
      C.toTwoChartCurve.A →* Γ(Y.left, U₀ ⊓ U₁)) (coordUnit C.toTwoChartCurve), ρ,
    (h₀ C.t).symm, (h₁ C.s).symm, hρ, fun a b => ?_⟩
  rw [hR, ← hone, map_smul, map_D, ← algebraMap_smul Γ(Y.left, U₀ ⊓ U₁) a]
  rfl

omit [IsSeparated X.hom] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The charts of `X` pull back to affine charts covering the base change. -/
theorem preimage_twoChartCover {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (C : TwoChartCover X.hom) :
    IsAffineOpen (π ⁻¹ᵁ C.U₀) ∧ IsAffineOpen (π ⁻¹ᵁ C.U₁) ∧
      (∀ y, y ∈ π ⁻¹ᵁ C.U₀ ∨ y ∈ π ⁻¹ᵁ C.U₁) ∧
      π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁ = Y.left.basicOpen (π.app C.U₀ C.t) ∧
      π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁ = Y.left.basicOpen (π.app C.U₁ C.s) := by
  refine ⟨isAffineOpen_preimage π hπ C.isAffineOpen₀, isAffineOpen_preimage π hπ C.isAffineOpen₁,
    fun y => ?_, ?_, ?_⟩
  · have h : π y ∈ C.U₀ ⊔ C.U₁ := by rw [C.sup_eq_top]; trivial
    exact h
  · exact (congrArg (π ⁻¹ᵁ ·) C.basicOpen_t.symm).trans (Scheme.preimage_basicOpen π C.t)
  · exact (congrArg (π ⁻¹ᵁ ·) C.basicOpen_s.symm).trans (Scheme.preimage_basicOpen π C.s)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
