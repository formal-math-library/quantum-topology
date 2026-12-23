import Canon.Lemmas.Algebra.Homology.KInjectiveQuasiIso
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualInputs
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualSource
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DisjointSupportLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.Target

/-!
# The comparison of the two complexes behind duality along a closed immersion

Along a closed immersion `g : X ⟶ Y` an identification of `D_{Y←X} ⊗ (D_X ⊗ ω⁻¹)` with
`D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)` gives a quasi-isomorphism `D_{Y←X} ⊗ I_X ⟶ Hom(D_{Y←X}, g⁻¹I_Y)`. Near
each point the source has one module as cohomology, and by `ClosedDual.Target` the target the same.

## Main results

* `LanglandsSatake.exists_quasiIso_transferDualityResolution`: as the lemma of that name in
  `ClassicalLanglands`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SatakePackage.LanglandsStatement

namespace SatakePackage.LanglandsSatake

open SatakePackage

open ClassicalLanglands _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- Let a functor carry a complex to one with zero differential, whose terms agree on finitely
many disjoint opens covering the space with the cohomology of a K-injective `J` in one degree on
each, and carry a map out of it to a quasi-isomorphism. Then the target is quasi-isomorphic to
`J`. -/
theorem exists_quasiIso_of_disjoint_support_map {Z : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} {C : Type (u + 1)} [Category.{u} C]
    [Preadditive C] (F : C ⥤ SheafOfModules.{u} R) [F.Additive]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} R)] {K L : CochainComplex C ℤ} (q : K ⟶ L)
    {S J : CochainComplex (SheafOfModules.{u} R) ℤ}
    (hS : S = (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) (hJ : J.IsKInjective)
    (hq : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q))
    {ι : Type*} [Finite ι] (U : ι → Opens Z) (hdisj : Pairwise fun i j => U i ⊓ U j = ⊥)
    (hcov : ⨆ i, U i = ⊤) (a : ι → ℤ) (hd : ∀ i j, F.map (K.d i j) = 0)
    (hK : ∀ i j, j ≠ a i → IsZero (sectionsSupportedIn (F.obj (K.X j)) (U i)))
    (hJ' : ∀ i j, j ≠ a i → IsZero (sectionsSupportedIn (J.homology j) (U i)))
    (he : ∀ i, Nonempty (sectionsSupportedIn (F.obj (K.X (a i))) (U i) ≅
      sectionsSupportedIn (J.homology (a i)) (U i))) :
    ∃ b : S ⟶ J, QuasiIso b := by
  subst hS
  obtain ⟨b₀, hb₀⟩ := exists_quasiIso_of_disjoint_support
    (K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (J := J) U hdisj hcov a hd hK hJ' he
  exact CochainComplex.exists_quasiIso_of_isKInjective
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) b₀

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

omit [IsAlgClosed k] in
/-- The comparison with any K-injective complex having the cohomology of
`Hom(D_{Y←X}, g⁻¹I_Y)` on the parts. -/
theorem exists_quasiIso_transferDualityResolution_of_homology
    {J : CochainComplex (SheafOfModules.{u}
      (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base))) ℤ}
    (hJ : J.IsKInjective)
    (h₀ : ∀ (p : ℕ × ℕ) (j : ℤ), j ≠ -(p.1 : ℤ) →
      IsZero (sectionsSupportedIn (J.homology j) (dimensionPairLocus g p)))
    (h₁ : ∀ p : ℕ × ℕ, Nonempty (sectionsSupportedIn ((transferFirstTensor g).obj
        ((dualityComplex Y).X (-(p.2 : ℤ)))) (dimensionPairLocus g p) ≅
      sectionsSupportedIn (J.homology (-(p.1 : ℤ))) (dimensionPairLocus g p)))
    (e : (transferSecondTensor g).obj (dualityTarget X) ≅
      (transferFirstTensor g).obj (dualityTarget Y)) :
    ∃ b : transferDualityResolution g ⟶ J, QuasiIso b := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base)))
  have hq := quasiIso_transferSecondTensor_dualityResolutionι g
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
  have hcpt : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : ℕ × ℕ => (dimensionPairLocus g p : Set X.left))
    (fun p => (dimensionPairLocus g p).isOpen) fun x _ => by
      obtain ⟨p, hp⟩ := Opens.mem_iSup.1 ((iSup_dimensionPairLocus g).ge
        (show x ∈ (⊤ : X.left.Opens) from trivial))
      exact Set.mem_iUnion.2 ⟨p, hp⟩
  have hcov : ⨆ p : t, dimensionPairLocus g p.1 = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨p, hp⟩, hx⟩
  exact exists_quasiIso_of_disjoint_support_map (transferSecondTensor g) (dualityResolutionι X)
    (S := transferDualityResolution g)
    (eq_of_heq (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl)) hJ hq
    (fun p : t => dimensionPairLocus g p.1)
    (fun p q hpq => pairwise_disjoint_dimensionPairLocus g fun h => hpq (Subtype.ext h)) hcov
    (fun p => -(p.1.1 : ℤ))
    (fun i j => (transferSecondTensor g).map_zero ((dualityComplex X).X i)
      ((dualityComplex X).X j))
    (fun p _ hj => isZero_sectionsSupportedIn_transferSecondTerm g p.1 hj)
    (fun p _ hj => h₀ p.1 _ hj)
    fun p => ⟨(nonempty_transferSecondTerm_iso g p.1).some ≪≫
      (sectionsSupportedInFunctor (dimensionPairLocus g p.1)).mapIso e ≪≫
      (nonempty_transferFirstTerm_iso g p.1).some.symm ≪≫
      (h₁ p.1).some⟩

/-- **`D_{Y←X} ⊗ I_X` is quasi-isomorphic to `Hom(D_{Y←X}, g⁻¹I_Y)`.** -/
theorem exists_quasiIso_transferDualityResolution
    (e : (transferSecondTensor g).obj (dualityTarget X) ≅
      (transferFirstTensor g).obj (dualityTarget Y)) :
    ∃ b : transferDualityResolution g ⟶ embeddingDualityResolution g, QuasiIso b :=
  exists_quasiIso_transferDualityResolution_of_homology g
    (isKInjective_embeddingDualityResolution_of_isClosedImmersion g)
    (fun p => (sectionsSupportedIn_homology_embeddingDualityResolution g p).1)
    (fun p => (sectionsSupportedIn_homology_embeddingDualityResolution g p).2) e

end SatakePackage.LanglandsSatake

end
