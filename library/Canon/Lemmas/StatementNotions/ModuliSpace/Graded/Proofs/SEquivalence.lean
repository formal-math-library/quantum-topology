/-
S-equivalence of semistable bundles of the special linear group.
-/
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.DirectSum
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Proofs.Degeneration
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Proofs.PolystableBundles
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Proofs.VectorBundles

/-!
# S-equivalence of semistable bundles of the special linear group

Two semistable bundles of the special linear group on a curve are S-equivalent exactly if the graded
bundles of their vector bundles are isomorphic.

## Main result

* `StatementNotions.isSEquivalent_iff_nonempty_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet Limits
open ComplementaryLemmas BundleQuotient ClassicalLanglands ComplexAlgebraicGroup CurveField HopfAlgebra
open ClassicalLanglands.CurveBridge FurtherNotions.Semistable
open FurtherNotions.SemistableBundles SpecialLinearFunctions
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_isRealisation_family nonempty_model)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped Matrix TensorProduct

namespace StatementNotions

variable {n : ℕ} {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {E E' : SchemeTorsor ((Spec (.of (SpecialLinearFunctions ℂ (n + 1)))).asOver (Spec (.of ℂ)))
    (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ)))}

/-- The vector bundle of a semistable bundle is semistable. -/
theorem isSemistableFamily_associatedBundle
    [AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left]
    [IsSmoothProjectiveCurve (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left]
    (hE : Bun.HasSemistableAdjoint ⟨_, E⟩) :
    letI := functionFieldAlgebra (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
    letI := fibreModule (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
      (E.associatedBundle (specialLinearStandard (n + 1)))
    haveI := fibreModule_isScalarTower (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
      (E.associatedBundle (specialLinearStandard (n + 1)))
    IsSemistableFamily (lattice (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
      (E.associatedBundle (specialLinearStandard (n + 1)))) := by
  have hG := isReductive n
  have := isDomain_functions n
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let f : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left ⟶ Spec (.of ℂ) :=
    (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨ψ, hψ, H⟩ := exists_forall_fibreEquiv (H := SpecialLinearFunctions ℂ (n + 1)) C
  obtain ⟨T, q₀, q₁, hq⟩ := exists_isRealisation_family C E
  let M : Model T := ⟨E, q₀, q₁, hq⟩
  let b : Module.Basis (Fin (n + 1)) ℂ (specialLinearStandard (n + 1)) := Pi.basisFun ℂ _
  obtain ⟨Φ, hΦ⟩ := H M b (c := dualEntry ℂ (n + 1)) fun i l ↦ congrArg _ (coeff_standard l i)
  have := T.finiteDimensional_fibre ψ (isComatrix_dualEntry ℂ (n + 1))
  let V := E.associatedBundle (specialLinearStandard (n + 1))
  let _ := fibreModule f V
  have := fibreModule_isScalarTower f V
  have := finiteDimensional_genericFibre (hasFrames_of_isLocallyFreeOfRank
    (E.isTorsorAction.isLocallyFreeOfRank_associatedBundle (specialLinearStandard (n + 1))))
  have hT := (hasSemistableAdjoint_iff_isSemistableFamily hψ M).1
    ((isSemistable_point_iff hG (isIrreducible_blocks n) E).1 hE)
  exact hT.of_equiv Φ.symm (L' := lattice f V) fun P v ↦ by rw [← hΦ, Φ.apply_symm_apply]

/-- **Semistable bundles degenerate** to the sum of a stable quotient of degree zero and the
kernel. -/
theorem exists_isSEquivalent_biprod (hE : Bun.HasSemistableAdjoint ⟨_, E⟩)
    {S : ShortComplex (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left.Modules} (hS : S.ShortExact)
    (h₃ : stableBundles (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left S.X₃)
    (θ : E.associatedBundle (specialLinearStandard (n + 1)) ≅ S.X₂) :
    ∃ (E₁ : SchemeTorsor _ _) (hE₁ : Bun.HasSemistableAdjoint ⟨_, E₁⟩),
      IsSEquivalent (bundlePoint Bun.HasSemistableAdjoint E hE) (bundlePoint _ E₁ hE₁) ∧
        Nonempty (E₁.associatedBundle (specialLinearStandard (n + 1)) ≅ S.X₁ ⊞ S.X₃) := by
  have hG := isReductive n
  have := isDomain_functions n
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left :=
    (C.model ℂ).isIntegral
  let f : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left ⟶ Spec (.of ℂ) :=
    (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd ℂ
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨ψ, hψ, H⟩ := exists_forall_fibreEquiv (H := SpecialLinearFunctions ℂ (n + 1)) C
  obtain ⟨T, q₀, q₁, hq⟩ := exists_isRealisation_family C E
  let M : Model T := ⟨E, q₀, q₁, hq⟩
  let b : Module.Basis (Fin (n + 1)) ℂ (specialLinearStandard (n + 1)) := Pi.basisFun ℂ _
  have hc (i l) : antipode ℂ (FDComod.coeff _ b l i) = dualEntry ℂ (n + 1) i l :=
    congrArg _ (coeff_standard l i)
  obtain ⟨Φ, hΦ⟩ := H M b hc
  have hV (F : SchemeTorsor ((Spec (.of (SpecialLinearFunctions ℂ (n + 1)))).asOver _)
      (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ)))) :=
    F.isTorsorAction.isLocallyFreeOfRank_associatedBundle (specialLinearStandard (n + 1))
  have h₂ := hasFrames_of_isLocallyFreeOfRank ((hV E).of_iso θ)
  obtain ⟨r, hr, hr₃, -⟩ := id h₃
  have h₃' := hasFrames_of_isLocallyFreeOfRank hr₃
  obtain ⟨r', hr'⟩ := exists_isLocallyFreeOfRank_X₁ f hS h₂ h₃'
  have h₁ := hasFrames_of_isLocallyFreeOfRank hr'
  have := T.finiteDimensional_fibre ψ (isComatrix_dualEntry ℂ (n + 1))
  have := finiteDimensional_genericFibre h₂
  let _ := fibreModule f S.X₂
  have := fibreModule_isScalarTower f S.X₂
  let A := fibreEquiv θ.symm ≪≫ₗ Φ
  have hA (P) (v : GenericFibre S.X₂) : A v ∈ T.lattice ψ (dualEntry ℂ (n + 1)) P ↔
      v ∈ lattice f S.X₂ P :=
    (hΦ P _).trans (mem_stalkSubgroup_fibreEquiv_iff θ.symm)
  have hT := (hasSemistableAdjoint_iff_isSemistableFamily hψ M).1
    ((isSemistable_point_iff hG (isIrreducible_blocks n) E).1 hE)
  have hW : bundleDegree (restrict (T.lattice ψ (dualEntry ℂ (n + 1)))
      ((LinearMap.ker (fibreMap S.g)).map A.toLinearMap)) = 0 := by
    have h2 := hT.of_equiv A.symm (L' := lattice f S.X₂) fun P v ↦ by
      rw [← hA, A.apply_symm_apply]
    have := hS.epi_g
    rw [h2.bundleDegree_restrict_map A hA]
    exact bundleDegree_restrict_ker f h₂ S.g h₃ h2
  obtain ⟨T', hT', ⟨Ψ, hΨ⟩, h⟩ := exists_isDegeneration hψ hT hW
  obtain ⟨M'⟩ := nonempty_model T'
  obtain ⟨Φ', hΦ'⟩ := H M' b hc
  have hE₁ := (isSemistable_point_iff hG (isIrreducible_blocks n) M'.E).2
    ((hasSemistableAdjoint_iff_isSemistableFamily hψ M').2 hT')
  exact ⟨M'.E, hE₁, .rel _ _ (h M M' (𝟙 _) (𝟙 _) rfl rfl),
    nonempty_iso_biprod_of_shortExact f hS h₁ h₂ h₃'
      (hasFrames_of_isLocallyFreeOfRank (hV _)) A rfl (Φ' ≪≫ₗ Ψ) hA
      fun P v ↦ (hΦ' P v).symm.trans (hΨ P _)⟩

/-- Semistable bundles are S-equivalent to one whose vector bundle is the graded bundle. -/
theorem exists_isSEquivalent_of_isGradedObject (hE : Bun.HasSemistableAdjoint ⟨_, E⟩)
    {G : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left.Modules}
    (hG : IsGradedObject (stableBundles (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left)
      (E.associatedBundle (specialLinearStandard (n + 1))) G) :
    ∃ (E₁ : SchemeTorsor _ _) (hE₁ : Bun.HasSemistableAdjoint ⟨_, E₁⟩),
      IsSEquivalent (bundlePoint Bun.HasSemistableAdjoint E hE) (bundlePoint _ E₁ hE₁) ∧
        Nonempty (E₁.associatedBundle (specialLinearStandard (n + 1)) ≅ G) := by
  let Q : ObjectProperty (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left.Modules := fun B ↦
    ∃ (E₁ : SchemeTorsor _ _) (hE₁ : Bun.HasSemistableAdjoint ⟨_, E₁⟩),
      IsSEquivalent (bundlePoint Bun.HasSemistableAdjoint E hE) (bundlePoint _ E₁ hE₁) ∧
        Nonempty (E₁.associatedBundle (specialLinearStandard (n + 1)) ≅ B)
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨E₁, hE₁, h, ⟨θ⟩⟩ ↦ ⟨E₁, hE₁, h, ⟨θ ≪≫ e⟩⟩⟩
  refine hG.of_forall (Q := Q) (fun S hS h₃ ⟨E₁, hE₁, h, ⟨θ⟩⟩ ↦ ?_) ⟨E, hE, .refl _, ⟨.refl _⟩⟩
  obtain ⟨E₂, hE₂, h', h''⟩ := exists_isSEquivalent_biprod hE₁ hS h₃ θ
  exact ⟨E₂, hE₂, h.trans _ _ _ h', h''⟩

/-- Bundles with isomorphic vector bundles are S-equivalent. -/
theorem isSEquivalent_of_associatedBundle_iso {hE : Bun.HasSemistableAdjoint ⟨_, E⟩}
    {hE' : Bun.HasSemistableAdjoint ⟨_, E'⟩}
    (e : E.associatedBundle (specialLinearStandard (n + 1)) ≅
      E'.associatedBundle (specialLinearStandard (n + 1))) :
    IsSEquivalent (bundlePoint Bun.HasSemistableAdjoint E hE) (bundlePoint _ E' hE') := by
  obtain ⟨u, hu⟩ := exists_hom_of_iso e
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint (SpecialLinearFunctions ℂ (n + 1)) X
  let v : bundlePoint Bun.HasSemistableAdjoint E' hE' ⟶ bundlePoint _ E hE :=
    CostructuredArrow.homMk (ObjectProperty.homMk u) ((Category.comp_id _).trans hu)
  exact .rel _ _ (isDegeneration_of_hom v)

/-- The vector bundle of a semistable bundle has a graded bundle. -/
theorem exists_isGradedObject_associatedBundle (hE : semistableFamilies X (n + 1) ⟨_, E⟩) :
    ∃ G, IsGradedObject (stableBundles (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left)
      (E.associatedBundle (specialLinearStandard (n + 1))) G := by
  have := isDomain_functions n
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left :=
    (C.model ℂ).isIntegral
  have : IsSmoothProjectiveCurve (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left :=
    C.isSmoothProjectiveCurve_snd ℂ
  exact exists_isGradedObject _ (hasFrames_of_isLocallyFreeOfRank
    (E.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)) (isSemistableFamily_associatedBundle
      ((Bun.isSemistable_iff_hasSemistableAdjoint (isReductive n) _).1 hE))

/-- **S-equivalence of semistable bundles with trivial determinant**: they are S-equivalent exactly
if the graded bundles of their vector bundles are isomorphic. -/
theorem isSEquivalent_iff_nonempty_iso (hE : semistableFamilies X (n + 1) ⟨_, E⟩)
    (hE' : semistableFamilies X (n + 1) ⟨_, E'⟩)
    {G G' : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left.Modules}
    (hG : IsGradedObject (stableBundles (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left)
      (E.associatedBundle (specialLinearStandard (n + 1))) G)
    (hG' : IsGradedObject (stableBundles (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left)
      (E'.associatedBundle (specialLinearStandard (n + 1))) G') :
    IsSEquivalent (bundlePoint (semistableFamilies X (n + 1)) E hE) (bundlePoint _ E' hE') ↔
      Nonempty (G ≅ G') := by
  have := isDomain_functions n
  revert hE hE'
  rw [semistableFamilies, Bun.isSemistable_eq_hasSemistableAdjoint (isReductive n) X]
  intro hE hE'
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left :=
    (C.model ℂ).isIntegral
  let f : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left ⟶ Spec (.of ℂ) :=
    (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd ℂ
  have hP {F₁ : SchemeTorsor _ _} {M B : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left.Modules}
      (hB : IsGradedObject (stableBundles f) M B)
      (θ : F₁.associatedBundle (specialLinearStandard (n + 1)) ≅ B) : IsPolystable f _ :=
    have h := hasFrames_of_isLocallyFreeOfRank
      ((F₁.isTorsorAction.isLocallyFreeOfRank_associatedBundle _).of_iso θ)
    .of_iso f h (.of_isGradedObject f hB h) θ.symm
  obtain ⟨E₁, hE₁, h, ⟨θ⟩⟩ := exists_isSEquivalent_of_isGradedObject hE hG
  obtain ⟨E₁', hE₁', h', ⟨θ'⟩⟩ := exists_isSEquivalent_of_isGradedObject hE' hG'
  refine ⟨fun h₁ ↦ ?_, fun ⟨e⟩ ↦ (h.trans _ _ _ (isSEquivalent_of_associatedBundle_iso
    (θ ≪≫ e ≪≫ θ'.symm))).trans _ _ _ h'.symm⟩
  obtain ⟨e⟩ := nonempty_iso_of_isSEquivalent ((h.symm.trans _ _ _ h₁).trans _ _ _ h') (hP hG θ)
    (hP hG' θ')
  exact ⟨θ.symm ≪≫ e ≪≫ θ'⟩

end StatementNotions
