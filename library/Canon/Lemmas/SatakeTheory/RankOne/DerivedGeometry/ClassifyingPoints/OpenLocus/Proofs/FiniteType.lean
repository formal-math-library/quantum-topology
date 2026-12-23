import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.GeneralLinear.Proofs.Loops
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.LoopsTransfer
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.ChartFibre
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.TorsorSliceAffine
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Subgroup.OpenChart

/-!
# The loops of the classifying stack of an affine algebraic group

Over a field of characteristic zero an affine group `G` of finite type is a closed subgroup of
some `GL_n` with an affine chart of the cosets around the unit one.  The classifying stack of
`GL_n` has loops `GL_n` at the trivial torsor, so that of `G` has loops `G`, and the trivial
torsor is an affine map to it.

## Main results

* `DerivedGeometry.exists_classifyingStack_loops_of_chart`: a stack with loops the subgroup.
* `DerivedGeometry.isInitialOver_torsorArrows_of_finiteType`: every classifying stack of `G` has
  loops `G`.
* `DerivedGeometry.isAffineMorphism_forget_trivialTorsor_of_finiteType`: the trivial torsor is
  affine over it.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

section Subgroup

variable {k : Type u} [Field k] [Algebra ℚ k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] (π : H' →ₐc[k] H) {S : Over (animatedAlgebras k)}

/-- **The classifying stack of a closed subgroup has the subgroup as loops**, when that of the
group has the group as loops and the cosets have an affine chart around the unit one. -/
theorem exists_classifyingStack_loops_of_chart (ηS : classifyingPoints k H' ⟶ S)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hS : IsDerivedStack S)
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' ηS)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows ηS).app _ (universalPair R)))
    (hπ : Function.Surjective π) {b : H'} (hb : (subgroupCoaction π).coact b = b ⊗ₜ[k] 1)
    (hb₁ : IsUnit (Coalgebra.counit (R := k) b))
    {B : CommAlgCat.{u} k} (ι : B →ₐ[k] Localization.Away b) (hι : ι.toRingHom.Flat)
    (hfib : ∀ (R : CommAlgCat.{u} k) (x₁ x₂ : Localization.Away b →ₐ[k] R),
      x₁.comp ι = x₂.comp ι ↔
        (HopfAlgebra.Points.ofAlgHom k H' (x₁.comp (IsScalarTower.toAlgHom k _ _)))⁻¹ *
          HopfAlgebra.Points.ofAlgHom k H' (x₂.comp (IsScalarTower.toAlgHom k _ _)) ∈
            subgroupPoints π R)
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (x : Localization.Away b →ₐ[k] R'), f.hom.toRingHom.Etale ∧
        f.hom.toRingHom.FaithfullyFlat ∧ x.comp ι = (y ≫ f).hom) :
    ∃ (BG : Over (animatedAlgebras k)) (η : classifyingPoints k H ⟶ BG),
      IsUniversalMapTo IsDerivedStack η ∧ ∀ R : TrivialTorsors k H, IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
        ((torsorArrows η).app _ (universalPair R)) := by
  obtain ⟨L, l, hl⟩ := exists_stackification k
  have := animatedAlgebras.quasicategory k
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H' ηS))) V) :=
    fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hS hV (leftFibrations_sliceEnd _)
  obtain ⟨W, φ, -, η', hφ, -, hη', hfac, -⟩ := exists_quotientModel ηS
    (l.app (ClassicalPrestack.quotient (cosetAction π)).animatedPoints) hS (hl _)
  obtain ⟨r, e, hr, he, hre, x, hx, hpts⟩ := exists_chartFibre π ηS η' φ hfac hb ι hfib hT hS hη'
    hφ hM hloop hcover
    (q := trivialisedBase ηS φ) (pullback.condition_assoc _)
  have hu := isUnit_antipodeValue_precomp π hb hb₁ (R := CommAlgCat.of k k) 1
  rw [map_one] at hu
  have hg : groupHomComap (pointsPrecompHom π) = pointAlgebraHom (R := CommAlgCat.of k H)
      (pointsPrecomp π (CommAlgCat.of k H) (HopfAlgebra.universalPoint k H)) :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  have hcH : IsUnit ((groupHomComap (pointsPrecompHom π)).hom (antipodeValue b)) := by
    rw [hg]
    exact isUnit_antipodeValue_precomp π hb hb₁ (R := CommAlgCat.of k H)
      (HopfAlgebra.universalPoint k H)
  refine ⟨W, _, isUniversalMapTo_toCosets_comp π hπ
    (fun F hF => ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra hT⟩) hη', fun R => ?_⟩
  refine isInitialOver_torsorArrows_of_subgroup_unitLocus (pointsPrecompHom π) _ ηS φ
    (toCosets_comp_fac π ηS η' φ hfac) hT hS.1 hφ hloop hr (antipodeValue b) e he hre hu
    hcH
    hx (chartAntipode ι) (flat_chartAntipode ι hι) hpts
    (isPushout_chartAntipode π ι hfib hπ _ _) R

end Subgroup

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **The loops of a classifying stack of an affine algebraic group are the group.** -/
theorem isInitialOver_torsorArrows_of_finiteType {BG : Over (animatedAlgebras k)}
    {η : classifyingPoints k H ⟶ BG} (hη : IsUniversalMapTo IsDerivedStack η)
    (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
      ((torsorArrows η).app _ (universalPair R)) := by
  obtain ⟨n, π, hπ, b, hb, hb₁, B, ι, hι, hfib, hcover⟩ := exists_affineCosetChart k H
  obtain ⟨S, ηS, hS, hloop⟩ := exists_generalLinear_loops (k := k) n
  obtain ⟨BG₁, η₁, hη₁, hloop₁⟩ := exists_classifyingStack_loops_of_chart π ηS
    (isEquivalence_toAnimated k) hS hloop hπ hb hb₁ ι hι hfib hcover
  exact (isInitialOver_torsorArrows_iff_of_isUniversalMapTo η hη hη₁ R).2 (hloop₁ R)

/-- **The trivial torsor is affine over a classifying stack of an affine algebraic group**, given
effective étale descent of affines. -/
theorem isAffineMorphism_forget_trivialTorsor_of_finiteType
    (hdesc : ∀ {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k),
      leftFibrations p → leftFibrations r → IsDerivedStack (Over.mk (p ≫ r)) →
      ∀ (l₀ b : L _⦋0⦌) (e : SSet.Edge l₀ b), IsStronglyInitial l₀ →
        r.app _ e.edge ∈ etaleCoverings k →
        (∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial u) →
        ∃ t : T _⦋0⦌, IsStronglyInitial t)
    (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (hη : IsClassifyingStack k H η) :
    IsAffineMorphism (altSlice.forget
      (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)) :=
  isAffineMorphism_forget_trivialTorsor η hdesc hη
    (isInitialOver_torsorArrows_of_finiteType hη _)

end SatakeTheory.RankOne.DerivedGeometry
