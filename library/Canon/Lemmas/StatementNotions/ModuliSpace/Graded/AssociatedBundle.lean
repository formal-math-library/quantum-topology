/-
The vector bundles of torsors on a curve over one field of functions.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AssociatedLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts

/-!
# Associated bundles over one field of functions

The lattices of the vector bundles that a representation associates with the torsors on a curve are
those of the rows of the torsors over one field of functions.

## Main results

* `StatementNotions.nonempty_associatedBundle_iso`
* `StatementNotions.exists_forall_fibreEquiv`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open BeilinsonDrinfeldGrassmannian ClassicalLanglands ClassicalLanglands.BunG.Chart
open ClassicalLanglands.CurveBridge LanglandsSpectral
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped TensorProduct

namespace StatementNotions

/-- Isomorphic torsors have isomorphic associated bundles. -/
theorem nonempty_associatedBundle_iso {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X S : Over (Spec (CommRingCat.of k))}
    {E E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (u : (⟨S, E'⟩ : Bun X _) ⟶ ⟨S, E⟩) (hu : u.base = 𝟙 S) (V : FDComod.{u, u} k H) :
    Nonempty (E.associatedBundle V ≅ E'.associatedBundle V) := by
  have := isIso_comparison (X ◁ u.base).left (Over.w _) u.map.hom.left
    (congrArg CommaMorphism.left u.map.isPullback.w) (SchemeTorsor.schemeAct_comp_mapOver u.map) V
    E.isTorsorAction E'.isTorsorAction
  have h : (X ◁ u.base).left = 𝟙 (X ⊗ S).left := by
    rw [hu, MonoidalCategory.whiskerLeft_id]
    rfl
  exact ⟨(Scheme.Modules.pullbackId _).symm.app _ ≪≫ (Scheme.Modules.pullbackCongr h).symm.app _ ≪≫
    @asIso _ _ _ _ _ this⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  [AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of k)).asOver (Spec (.of k))).left]
  [IsSmoothProjectiveCurve (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left]

/-- **The lattices of associated bundles** over one field of functions. -/
theorem exists_forall_fibreEquiv :
    letI := functionFieldAlgebra (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left
    ∃ ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k]
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k))).left.functionField,
      TwoChartCurve.IsFunctionField ψ ∧ ∀ {T : TwoChartTorsor H C.toTwoChartCurve k} (M : Model T)
        {V : FDComod.{u, u} k H} {d : ℕ} (b : Module.Basis (Fin d) k V) {c : Fin d → Fin d → H}
        (_ : ∀ i l, HopfAlgebra.antipode k (FDComod.coeff V b l i) = c i l),
        letI := fibreModule (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left
          (M.E.associatedBundle V)
        ∃ Φ : GenericFibre (M.E.associatedBundle V) ≃ₗ[
            (X ⊗ (Spec (.of k)).asOver (Spec (.of k))).left.functionField] T.Fibre ψ c,
          ∀ P v, Φ v ∈ T.lattice ψ c P ↔
            v ∈ lattice (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left
              (M.E.associatedBundle V) P := by
  let Y := X ⊗ (Spec (.of k)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of k) := (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  have hj := C.isOpenPair_chart k
  have hpb := C.isPullback_chart k
  have : Nonempty (openLeft hj) :=
    (inferInstance : Nonempty (Spec (.of (k ⊗[k] C.toTwoChartCurve.A₀)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openRight hj) :=
    (inferInstance : Nonempty (Spec (.of (k ⊗[k] C.toTwoChartCurve.A₁)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens) :=
    ⟨⟨_, genericPoint_mem _, genericPoint_mem _⟩⟩
  let _ := functionFieldAlgebra f
  obtain ⟨ψ, hψ, hψa⟩ := TwoChartTorsor.exists_isFunctionField hj hpb
    (snd X ((Spec (.of k)).asOver (Spec (.of k)))) (prodChart_snd C.ι₀ k)
  refine ⟨ψ, hψ, fun M V d b c hc ↦ ?_⟩
  obtain rfl := funext₂ hc
  have hM : HasFrames (M.E.associatedBundle V) :=
    hasFrames_of_isLocallyFreeOfRank (M.E.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := TwoChartTorsor.exists_genericFibreEquiv hj hpb
    M.isRealisation.isBaseChange₀ M.isRealisation.isBaseChange₁ M.isRealisation.comm b hψ hψa hM
  exact ⟨Φ, TwoChartTorsor.mem_lattice_iff hj hpb M.isRealisation.isBaseChange₀
    M.isRealisation.isBaseChange₁ b f hψ hψa hΦ₀ hΦ₁⟩

end StatementNotions
