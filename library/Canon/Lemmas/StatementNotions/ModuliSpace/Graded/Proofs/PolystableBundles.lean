/-
S-equivalent bundles of the special linear group with polystable vector bundles.
-/
import Canon.ClassicalLanglands.BunSemistable.Witnesses.AssociatedBundles
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Sections
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.AssociatedBundle
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.DualBlocks
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Isomorphism
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.StableBundles

/-!
# S-equivalent polystable bundles of the special linear group

S-equivalent bundles of the special linear group on a curve have isomorphic vector bundles if these
are polystable.

## Main definition

* `StatementNotions.bundlePoint`

## Main result

* `StatementNotions.nonempty_iso_of_isSEquivalent`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ComplementaryLemmas BundleQuotient ClassicalLanglands ComplexAlgebraicGroup CurveField HopfAlgebra
open ClassicalLanglands.CurveBridge
open FurtherNotions.SemistableBundles SpecialLinearFunctions
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_isRealisation_family)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped Matrix TensorProduct

namespace StatementNotions

/-- A bundle with the property `P` on a curve as an object over the ground field. -/
def bundlePoint {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (P : ObjectProperty (Bun X G)) (E : SchemeTorsor G (X ⊗ (Spec (.of k)).asOver (Spec (.of k))))
    (hE : P ⟨_, E⟩) : CostructuredArrow (P.ι ⋙ Bun.toBase)
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) :=
  let a : P.FullSubcategory := ⟨⟨_, E⟩, hE⟩
  .mk (Y := a) (𝟙 ((Spec (.of k)).asOver (Spec (.of k))))

instance {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (P : ObjectProperty (Bun X G)) (E : SchemeTorsor G (X ⊗ (Spec (.of k)).asOver (Spec (.of k))))
    (hE : P ⟨_, E⟩) : IsIso (bundlePoint P E hE).hom :=
  inferInstanceAs (IsIso (𝟙 ((Spec (.of k)).asOver (Spec (.of k)))))

variable {n : ℕ} {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {E E' : SchemeTorsor ((Spec (.of (SpecialLinearFunctions ℂ (n + 1)))).asOver (Spec (.of ℂ)))
    (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ)))}

/-- The trace form of the sum of the standard representation of `SL_n` and its dual is
nondegenerate. -/
theorem nondegenerate_traceForm_blocks (n : ℕ) :
    (FDComod.ofMatrix (blocks n).c (blocks n).isComatrix).traceForm.Nondegenerate := by
  let B : LinearMap.BilinForm ℂ (SpecialLinearLie.Lie n) :=
    (FDComod.ofMatrix (blocks n).c (blocks n).isComatrix).traceForm
  have h (ξ η : SpecialLinearLie.Lie n) : killingForm ℂ _ ξ η = n * B ξ η := by
    have h1 : B ξ η = 2 * (SpecialLinearLie.mat ξ * SpecialLinearLie.mat η).trace :=
      (LinearMap.congr_fun₂ (SemistableModuli.traceForm_blocks n) ξ η).trans <|
        (congrArg (fun t : ℂ ↦ 2 • t) (traceForm_ofMatrix (isComatrix_entry n) ξ η)).trans
          (nsmul_eq_mul _ _)
    rw [SpecialLinearLie.killingForm_apply, h1]
    ring
  have := SpecialLinearLie.isKilling (n := n)
  have hk := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (SpecialLinearLie.Lie n)
  exact ⟨fun ξ hξ ↦ hk.1 ξ fun η ↦ (h ξ η).trans (mul_eq_zero_of_right _ (hξ η)),
    fun η hη ↦ hk.2 η fun ξ ↦ (h ξ η).trans (mul_eq_zero_of_right _ (hη ξ))⟩

/-- **S-equivalent bundles with polystable vector bundles** have isomorphic vector bundles. -/
theorem nonempty_iso_of_isSEquivalent
    [AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left]
    {hE : Bun.HasSemistableAdjoint ⟨_, E⟩} {hE' : Bun.HasSemistableAdjoint ⟨_, E'⟩}
    (h : IsSEquivalent (bundlePoint Bun.HasSemistableAdjoint E hE) (bundlePoint _ E' hE'))
    (hP : IsPolystable (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
      (E.associatedBundle (specialLinearStandard (n + 1))))
    (hP' : IsPolystable (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
      (E'.associatedBundle (specialLinearStandard (n + 1)))) :
    Nonempty (E.associatedBundle (specialLinearStandard (n + 1)) ≅
      E'.associatedBundle (specialLinearStandard (n + 1))) := by
  have hG := isReductive n
  have := isDomain_functions n
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have := C.isDedekindDomain₀ ℂ
  have := C.isDedekindDomain₁ ℂ
  let f : (X ⊗ (Spec (.of ℂ)).asOver (Spec (.of ℂ))).left ⟶ Spec (.of ℂ) :=
    (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left
  have := IsSmoothProjectiveCurve.isNoetherian f
  let _ := functionFieldAlgebra f
  obtain ⟨ψ, hψ, H⟩ := exists_forall_fibreEquiv (H := SpecialLinearFunctions ℂ (n + 1)) C
  have := hψ.isCurveField
  have key {T : TwoChartTorsor (SpecialLinearFunctions ℂ (n + 1)) C.toTwoChartCurve ℂ}
      (M : Model T) (hM : M.E.HasSemistableAdjoint f)
      (hM' : IsPolystable f (M.E.associatedBundle (specialLinearStandard (n + 1)))) :
      IsPolystableFamily (T.lattice ψ (blocks (n + 1)).c) := by
    let A := M.E.associatedBundle (adjointComodule ℂ (SpecialLinearFunctions ℂ (n + 1)))
    let e := Module.finBasis ℂ (adjointComodule ℂ (SpecialLinearFunctions ℂ (n + 1)))
    have he := FDComod.isComatrix_coeff _ e
    have hc := he.transpose_antipode
    obtain ⟨Φ, hΦ⟩ := H M e (c := adjointCoeff e) fun _ _ ↦ rfl
    have hF : HasFrames A :=
      hasFrames_of_isLocallyFreeOfRank (M.E.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
    have := T.finiteDimensional_fibre ψ hc
    have := finiteDimensional_genericFibre hF
    let _ := fibreModule f A
    have := fibreModule_isScalarTower f A
    have hA : IsSemistableFamily (T.lattice ψ (adjointCoeff e)) :=
      ⟨T.isLatticeFamily_lattice hψ hc, by
        rw [T.chi_lattice hψ hc (he.det_transpose_antipode (hG.det_coeff_adjointComodule e)),
          T.finrank_fibre ψ hc],
        CurveField.chi_restrict_le_of_equiv (isLatticeFamily_lattice f hF) Φ hΦ
          ((forall_degree_nonpos_iff f hF).1 hM.2)⟩
    have hL := (isIrreducible_blocks n).isSemistableFamily hψ hA
    let b : Module.Basis (Fin (n + 1)) ℂ (specialLinearStandard (n + 1)) := Pi.basisFun ℂ _
    obtain ⟨g, hg⟩ := exists_blockIndex (n + 1)
    obtain ⟨Φ, hΦ⟩ := H M (b.reindex g) (c := (blocks (n + 1)).blockCoeff 0) fun i l ↦ by
      rw [coeff_reindex]
      refine (congrArg (antipode ℂ) (coeff_standard _ _)).trans ((hg _ _).trans ?_)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let B := M.E.associatedBundle (specialLinearStandard (n + 1))
    have hB : HasFrames B :=
      hasFrames_of_isLocallyFreeOfRank (M.E.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
    have := finiteDimensional_genericFibre hB
    let _ := fibreModule f B
    have := fibreModule_isScalarTower f B
    have hσ (p) : (blocks (n + 1)).σ (finSumFinEquiv p) = finSumFinEquiv p.swap :=
      congrArg (fun q : Fin (n + 1) ⊕ Fin (n + 1) ↦ finSumFinEquiv q.swap)
        (finSumFinEquiv.symm_apply_apply p)
    refine TwoChartTorsor.isPolystableFamily_of_block hψ (isIrreducible_blocks n) hL (b := 0)
      (b' := 1) ?_ ?_ ?_ (hM'.of_equiv Φ hΦ) <;> refine finSumFinEquiv.surjective.forall.2 ?_
    · rintro (a | a)
      exacts [.inl (block_inl _ a), .inr (block_inr _ a)]
    · rintro (a | a) <;> rw [hσ]
      · exact fun h ↦ one_ne_zero ((block_inr _ a).symm.trans (h.trans (block_inl _ a)))
      · exact fun h ↦ one_ne_zero ((block_inr _ a).symm.trans (h.symm.trans (block_inl _ a)))
    · intro p
      rw [hσ, hσ, Sum.swap_swap]
  obtain ⟨D, hDV, -, hD⟩ := exists_detectsSemistable C hG (isIrreducible_blocks n) 0
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, q₀, q₁, hq⟩ := exists_isRealisation_family C E
  obtain ⟨T', q₀', q₁', hq'⟩ := exists_isRealisation_family C E'
  let M : Model T := ⟨E, q₀, q₁, hq⟩
  let M' : Model T' := ⟨E', q₀', q₁', hq'⟩
  have hT := key M ((isSemistable_point_iff hG (isIrreducible_blocks n) E).1 hE) hP
  have hT' := key M' ((isSemistable_point_iff hG (isIrreducible_blocks n) E').1 hE') hP'
  have ht := nondegenerate_traceForm_blocks (n + 1)
  rw [← hDV] at hT hT' ht
  obtain ⟨φ⟩ := Setting.nonempty_hom_of_isSEquivalent hD hμ ht hψ h M M' (𝟙 _) (𝟙 _) rfl rfl hT hT'
  exact nonempty_associatedBundle_iso (M.map M' φ) algHomEquivSpec_id _

end StatementNotions
