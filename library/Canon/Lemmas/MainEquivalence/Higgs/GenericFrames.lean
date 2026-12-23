import Canon.Lemmas.MainEquivalence.Higgs.FieldExpansions
import Canon.Lemmas.MainEquivalence.Uniformisation.ConstantFrame
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowLattice
import Canon.MainEquivalence.DiscFrame

/-!
# Frames on a disc as points over the function field

Let `L` be an extension of the ground field `k` of a curve and let `F` be the function field of the
curve over `L`, with its expansions in a coordinate at a point. A frame of a bundle on the disc at
the point gives a point of the generic fibre of the bundle with values in the Laurent series over
`L`.

## Main results

* `SatakeTheory.MainEquivalence.exists_genericFrame`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra LanglandsStatement LaurentSeries
  Opposite TensorProduct
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {L F : Type u} [Field L] [Algebra k L] [Field F] [Algebra L F]
  [Algebra k F] [IsScalarTower k L F] {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {B : Restriction C ⟨.of k L, T⟩} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

/-- **Frames on the disc at a point** are points of the torsor over the function field. -/
theorem exists_genericFrame (r : DiscFrame ht ⟨.of k L, T⟩) {ε : F →ₐ[L] L⸨X⸩}
    (hε : ∀ a, ε (ψ (1 ⊗ₜ a)) =
      mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a)))) :
    ∃ ρ : B.family.generic ψ →ₐ[k] L⸨X⸩, (∀ a, ρ (algebraMap F _ a) = ε a) ∧
      B.family.P.pointEquiv (ρ.comp (B.family.genericHom ψ).toAlgHom) ≫
        B.family.ι₀.specMap ≫ B.map₀ = puncturedDiscInclusion k L ≫ r.hom := by
  have : @IsScalarTower k L L⸨X⸩ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun c ↦ by
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
  have h : ratPointImage x ∈ C.U₀ ⊔ C.U₁ := C.sup_eq_top ▸ trivial
  rcases h with hx | hx
  · obtain ⟨ε₀, hj, hε₀⟩ := exists_chartExpansion₀ ht hx
    obtain ⟨σ, hσ, hσ'⟩ := exists_chartFrame ht hj B.isRealisation.isBaseChange₀ r.hom_proj
    obtain ⟨ρ, ⟨hρ, hρ'⟩, -⟩ := (B.family.genericHom₀ ψ).existsUnique_algHom
      ((ofPowerSeriesAlgHom k L).comp σ) (ε.restrictScalars k) fun b ↦
        (congrArg _ (hσ' b)).trans (fieldExpansion_map hε hε₀ (fun _ _ ↦ rfl) b).symm
    refine ⟨ρ, DFunLike.congr_fun hρ', ?_⟩
    have h := AffineTorsor.pointEquiv_specMap B.family.ι₀ (ρ.comp (B.family.genericHom ψ).toAlgHom)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B.map₀) (h.trans
      ((congrArg B.family.P₀.pointEquiv hρ).trans (AffineTorsor.pointEquiv_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg _ hσ)
  · obtain ⟨ε₁, hj, hε₁⟩ := exists_chartExpansion₁ ht hx
    obtain ⟨σ, hσ, hσ'⟩ := exists_chartFrame ht hj B.isRealisation.isBaseChange₁ r.hom_proj
    obtain ⟨ρ, ⟨hρ, hρ'⟩, -⟩ := (B.family.genericHom₁ ψ).existsUnique_algHom
      ((ofPowerSeriesAlgHom k L).comp σ) (ε.restrictScalars k) fun b ↦
        (congrArg _ (hσ' b)).trans (fieldExpansion_map hε hε₁ (fun _ _ ↦ rfl) b).symm
    refine ⟨ρ, DFunLike.congr_fun hρ', ?_⟩
    have h := AffineTorsor.pointEquiv_specMap B.family.ι₁ (ρ.comp (B.family.genericHom ψ).toAlgHom)
    refine (congrArg _ B.isRealisation.comm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B.map₁) (h.trans ((congrArg B.family.P₁.pointEquiv hρ).trans
        (AffineTorsor.pointEquiv_comp _ _)))).trans ?_))
    exact (Category.assoc _ _ _).trans (congrArg _ hσ)

end SatakeTheory.MainEquivalence
