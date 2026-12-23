import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.FieldChart
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.ResidueEquiv

/-!
# Horizontal sections and residues on a curve over a field

For a local system on a curve after extending the field to `K` and a perfect invariant form, the
horizontal sections of the bundle of `V'` are the dual of the one-forms on the overlap of two
charts with values in the bundle of `V` modulo those on the charts and the derivatives, by the
residue of the pairing.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_horizontalEquivDual`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (constants)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- The constants act on sections as the scalars of the base. -/
theorem presheaf_map_globalScalars {K : Type u} [Field K]
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (W : (X ⊗ Over.mk t).left.Opens)
    (r : K) :
    (X ⊗ Over.mk t).left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
        (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X (Over.mk t)).left ≫
          𝟙 (Spec (CommRingCat.of K))) r) =
      constants (CartesianMonoidalCategory.snd X (Over.mk t)).left W r := by
  simp [Scheme.Modules.globalScalars, constants]

variable {K : Type u} [Field K] [Algebra k K] [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom]

open DeRhamPairing ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace
  ClassicalLanglands.Picard

/-- **Horizontal sections of the dual bundle are the dual of the top de Rham cohomology on two
charts**, by the residue of the pairing; the residue is the one of the curve on its functions and
differentials, so the duality depends on the charts alone. -/
theorem exists_horizontalEquivDual (hperf : Function.Bijective B) (C : TwoChartCover X.hom)
    (R : ChartDuality (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁))
    (hR : ∀ a w, R.B a w = R.B 1 (a • w)) (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0)
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (c : P.ConnectionAlongFst) :
    let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let U := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁
    letI := (constants (CartesianMonoidalCategory.snd X S).left U).toAlgebra
    ∃ (θ : Ω[Γ((X ⊗ S).left, U)⁄K] →+
        Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U))
      (ρ : Ω[Γ((X ⊗ S).left, U)⁄K] →ₗ[K] K), IsFormsMap θ ∧
      (∀ a b : Γ(X.left, C.U₀ ⊓ C.U₁),
        ρ ((show Γ((X ⊗ S).left, U) from (CartesianMonoidalCategory.fst X S).left.app _ a) •
          D K Γ((X ⊗ S).left, U) ((CartesianMonoidalCategory.fst X S).left.app _ b)) =
        algebraMap k K (R.B a (D k C.toTwoChartCurve.A b))) ∧
      ∃ e, IsResiduePairing (A := CommRingCat.of K) c B hB (𝟙 _)
        (W₀ := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀)
        (W₁ := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁) θ ρ e := by
  intro S U
  let sK : S.left ⟶ Spec (CommRingCat.of K) := 𝟙 _
  let π := (CartesianMonoidalCategory.fst X S).left
  let Y := (X ⊗ S).left
  let f := (CartesianMonoidalCategory.snd X S).left
  let U₀ := π ⁻¹ᵁ C.U₀
  let U₁ := π ⁻¹ᵁ C.U₁
  let _ := (constants f U₀).toAlgebra
  let _ := (constants f U₁).toAlgebra
  let _ := (constants f U).toAlgebra
  let _ := (Y.presheaf.map (homOfLE (inf_le_left : U ≤ U₀)).op).hom.toAlgebra
  let _ := (Y.presheaf.map (homOfLE (inf_le_right : U ≤ U₁)).op).hom.toAlgebra
  have : IsScalarTower K Γ(Y, U₀) Γ(Y, U) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants f inf_le_left c).symm
  have : IsScalarTower K Γ(Y, U₁) Γ(Y, U) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants f inf_le_right c).symm
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨hU₀, hU₁, hcover, ht₀, ht₁⟩ := preimage_twoChartCover (Y := Over.mk f) π hπ C
  obtain ⟨hi₀, hi₁, v, ρ, hv₀, hv₁, hρ, hφ⟩ :=
    exists_chartResidue (Y := Over.mk f) π hπ C R hR hexact
  obtain ⟨θ₀, hθ₀⟩ := exists_isFormsMap S.hom (X := X) hU₀
  obtain ⟨θ₁, hθ₁⟩ := exists_isFormsMap S.hom (X := X) hU₁
  obtain ⟨θ, hθ⟩ := exists_isFormsMap S.hom (X := X) (W := U)
    (Eq.subst (motive := IsAffineOpen) ht₀.symm (hU₀.basicOpen _))
  exact ⟨θ, ρ, hθ, hφ, exists_residueEquiv c B hB sK (fun _ => rfl) (fun _ => rfl) hθ₀ hθ₁ hθ hρ
    hperf (hasFormFrames S.hom P V) hU₀ hU₁ hcover hi₀ hi₁ _ _ ht₀ ht₁ hv₀ hv₁
    fun r => (presheaf_map_globalScalars S.hom U r).symm⟩

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
