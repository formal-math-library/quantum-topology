import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedExists
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.RealisationCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.NilpotentCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.TransitionForms
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitBundle

/-!
# Nilpotent covectors and reductions to a Borel subgroup

A covector over the constants of a nilpotent crystal vanishes on the deformations of a reduction of
its bundle to any given Borel subgroup.

## Main result

* `SatakeTheory.MainEquivalence.IsBunCovectorOf.exists_vanishesAlong`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open HopfAlgebra.BorelTorus ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor AlgebraicGeometry.SchemeTorsor
open LanglandsSpectral (TorsorMapAlong)

/-- Bundles of a Borel subgroup induce bundles of the torus, and these come from the curve if the
parameters are a point. -/
theorem HopfAlgebra.BorelTorus.exists_inducesTorusTorsor {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hH : IsReductive k H) {Q : BorelTorus k H Λ} {X S : Over (Spec (CommRingCat.of k))}
    [IsIso (fst X S)] (Z : SchemeTorsor Q.borelGroup (X ⊗ S)) :
    ∃ (F : SchemeTorsor Q.torusGroup X) (v : Z.tot ⟶ F.tot),
      InducesTorusTorsor (fst X S) Z F v := by
  classical
  obtain ⟨deg, hA, -⟩ := Q.exists_isPositiveGrading_radical hH
  have hinj := Q.productHom_injective (Q.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := Q.exists_torusRetraction hinj hA
  obtain ⟨⟨_, T, t, ht, _, _, _⟩, rfl⟩ := exists_bunInduced_bundle_eq hinj hr ⟨S, Z⟩
  obtain ⟨h1, h2⟩ := (inducesTorusTorsor_iff hinj hr).1 ht
  let m := MapOver.ofPullback T (inv (fst X S))
  let v := m.isPullback.lift t (Z.proj ≫ fst X S) (by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, h1, Category.comp_id])
  have hv : v ≫ m.hom = t := IsPullback.lift_fst _ _ _ _
  have hv' : v ≫ (T.pullback (inv (fst X S))).proj = Z.proj ≫ fst X S := IsPullback.lift_snd _ _ _ _
  refine ⟨T.pullback (inv (fst X S)), v, (inducesTorusTorsor_iff hinj hr).2
    ⟨hv', m.isPullback.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc, hv, h2, act_lift_mapOver, Category.assoc, hv]
  · rw [Category.assoc, hv', act_lift_proj, Category.assoc, hv', ← Category.assoc, Z.act_proj,
      Category.assoc]

/-- Covectors of the stack of bundles have nilpotent residues if an extension has. -/
theorem SatakeTheory.CoarseFunctor.hasNilpotentResidues_of_hom {k H : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {F : Type u} [Field F]
    [Algebra k F] {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k F))}
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint (.of k F) E)}
    {y : (bunStack X (hopfGroup k H)).obj} (m : bunPoint (.of k F) E ⟶ y) {ζ : Covector y}
    (hη : η.IsExtension m ζ) (hy : IsField (BunPoint.algebra y))
    (h : letI := hy.toField
      HasNilpotentResidues (F := BunPoint.algebra y) (E := BunPoint.torsor y) ζ) :
    HasNilpotentResidues η := by
  obtain ⟨A, E'⟩ := y
  obtain ⟨F', _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), A = CommAlgCat.of k F :=
    ⟨A, hy.toField, inferInstance, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, BunPoint.Hom.map m = φ := ⟨_, rfl⟩
  obtain ⟨n, rfl, -⟩ := exists_bunHom m φ hφ
  have h1 : HasNilpotentResidues (F := F') (E := E') ζ := by exact h
  exact h1.of_isExtension hH φ n hη

namespace SatakeTheory.MainEquivalence

/-- **Covectors of nilpotent crystals vanish on the deformations of a reduction** of the bundle to
any Borel subgroup. -/
theorem IsBunCovectorOf.exists_vanishesAlong {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {M : HoHalfTwisted L} {K : Type u} [CommRing K]
    [Algebra k K] {α : K →ₐ[k] End ((onGerbe L).obj M)}
    (hα : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ)
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k k))}
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint _ E)} (h : IsBunCovectorOf α η)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (Q : BorelTorus k H Λ) :
    ∃ (Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme (.of k k)))
      (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom Q.borel) Z E)
      (F : SchemeTorsor Q.torusGroup X) (v : Z.tot ⟶ F.tot),
        InducesTorusTorsor (fst X _) Z F v ∧ VanishesAlong η q := by
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  obtain ⟨y, m, ζ, -, hη, hζ⟩ := h
  have h1 := hα _ hζ
  obtain ⟨hy, hc, -⟩ := hζ
  have h2 := hasNilpotentResidues_of_isNilpotent hH (η := ζ) (fun w g D => rfl) hy hc h1
  have h3 := hasNilpotentResidues_of_hom hH m hη hy h2
  obtain ⟨Z, q, -, hq⟩ := h3.exists_borelReduction hH Q
  have : IsIso (fst X (testScheme (.of k k))) := BunG.IsRealisation.isIso_fst_point
  obtain ⟨F, v, hv⟩ := exists_inducesTorusTorsor hH Z
  exact ⟨Z, q, F, v, hv, fun N W w m n h => hq w m n h⟩

end SatakeTheory.MainEquivalence

end
