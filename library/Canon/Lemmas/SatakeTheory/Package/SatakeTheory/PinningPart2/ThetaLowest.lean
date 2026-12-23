import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.LowestClassChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightFunctorExact

/-!
# A class of lowest degree is seen at the lowest translation

The cohomology of `IC_μ` of degree `-⟨2ρ, μ⟩` has the weight of the lowest translation alone, so
its non-zero classes restrict to non-zero classes on every neighbourhood of that translation.

## Main results

* `SatakeTheory.exists_antidominant_mem_arcOrbit`: the antidominant translation of an orbit.
* `SatakeTheory.restriction_ne_zero_of_lowest`: the detection.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG

/-- The orbit of a dominant cocharacter has an antidominant translation. -/
theorem exists_antidominant_mem_arcOrbit {μ : X →+ ℤ} (hμ : P.IsDominant μ) :
    ∃ y, P.IsDominant (-y) ∧ P.grassmannianPoint y ∈ P.arcOrbit μ := by
  classical
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  obtain ⟨w, hw, hcone, -⟩ := b.exists_longest
  have hroot : ∀ i (l : X →+ ℤ), D.P.root' i l = l (D.P.root i) := fun i l => hev _ _
  refine ⟨w μ, fun α hα => ?_,
    HopfAlgebra.BorelTorus.grassmannianPoint_apply_mem_arcOrbit hev htor hw μ⟩
  rw [hpos] at hα
  obtain ⟨j, hj, rfl⟩ := hα
  let := D.P.indexNeg
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
  obtain ⟨i, rfl⟩ := σ.surjective j
  have hi : ¬b.IsPos i := fun hi => by
    have h := b.coroot_mem_corootCone_of_isPos hj
    rw [(hσ i).1, hcone] at h
    exact D.P.flip.ne_zero i
      (b.eq_zero_of_mem_corootCone (b.coroot_mem_corootCone_of_isPos hi) h)
  have h : 0 ≤ D.P.root' (-i) μ := (hroot _ μ).symm ▸
    hμ _ (hpos ▸ Set.mem_image_of_mem _ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi))
  rw [show D.P.root' (-i) μ = -D.P.root' i μ by
    simp [RootPairing.root', RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]] at h
  rw [AddMonoidHom.neg_apply, ← hroot, (hσ i).2]
  omega

variable (ρ : MatrixRealisation k H) {N : ℕ} {μ y : X →+ ℤ} (hμ : P.IsDominant μ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N μ A) (hy : P.IsDominant (-y))
  (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ)

include hμ hA hy hyμ in
/-- The cohomology of `IC_μ` of the degree of the lowest translation has its weight. -/
theorem mem_closureWeights_lowest
    (a : (pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A) :
    a ∈ ρ.closureWeights P N y A := by
  have := hG.1
  have hS : ρ.IsSatakeModule P N A := IsIntersectionCohomology.isSatakeModule hG P ρ hμ hA
  obtain ⟨μ', hμ', hyμ', habove⟩ :=
    P.exists_dominant_above hG (fun m hm => P.closure_arcOrbit_eq hG hm) hy
  obtain rfl : μ' = μ := (P.existsUnique_mem_arcOrbit hG _).unique ⟨hμ', hyμ'⟩ ⟨hμ, hyμ⟩
  have hbij := fun l => (weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hS l).1
  rw [ρ.closureWeights_eq_of_surjective P N y A (hbij y).2]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro m hne hm
  revert a
  rw [← hm]
  intro a
  have hW : Subsingleton ((ρ.weightFunctor P N m).obj A) :=
    subsingleton_weightFunctor_intersectionCohomology hG P ρ N m hμ hA fun hcl => hne <| by
      obtain ⟨j, hj, hj0⟩ := P.exists_twoRho_eq_two_mul hG (habove m hcl)
      exact sub_eq_zero.1 (hj0 (by rw [AddMonoidHom.sub_apply] at hj; omega))
  obtain ⟨z, hz⟩ := (hbij m).2 (((deRhamRestriction (ρ.latticeAmbient N k)
    (ρ.isClosed_semiInfiniteClosure P N m) (m P.twoRho)).app A).hom a)
  rw [← hz, Subsingleton.elim z 0, map_zero]

variable {n s : ℕ} (hsn : (s : ℤ) + μ P.twoRho = n)

include hμ hA hy hyμ hsn in
/-- **A non-zero class of degree the codimension of the orbit is seen near the lowest
translation.** -/
theorem restriction_ne_zero_of_lowest
    {v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A s} (hv : v ≠ 0)
    {W : (ρ.latticeAmbient N k).left.Opens}
    (hW : ρ.loopClosedPoint N (P.loopPoint y) ∈ W)
    (hWn : W ≤ dimensionLocus (ρ.latticeAmbient N k) n) :
    (Ext.mk₀ (sectionsSupportedInOfLE (structureModule (ρ.latticeAmbient N k)) hWn)).comp v
      (zero_add s) ≠ 0 := by
  have hS : ρ.IsSatakeModule P N A := IsIntersectionCohomology.isSatakeModule hG P ρ hμ hA
  have hy2 : y P.twoRho = -μ P.twoRho := (lowest_translation hG P hμ hy hyμ).1
  let a : (pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A :=
    Pi.single n fun m => (show s = m.1 by have := m.2; omega) ▸ v
  have han : ∀ m, a n m = (show s = m.1 by have := m.2; omega) ▸ v := fun m =>
    congrFun (Pi.single_eq_same (M := fun n' : ℕ => IntExt (structureModuleOfDim
      (ρ.latticeAmbient N k) n') A ((n' : ℤ) + y P.twoRho)) n _) m
  have ha : a ≠ 0 := fun h0 => hv <| by
    have h1 := han ⟨s, by omega⟩
    rw [h0] at h1
    exact h1.symm
  have hres : ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N y)
      (y P.twoRho)).app A).hom a ≠ 0 := fun h0 => ha
    ((weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hS y).2.2.1
      (mem_closureWeights_lowest hG P ρ hμ hA hy hyμ a) (Submodule.zero_mem _)
      (h0.trans (map_zero _).symm))
  obtain ⟨⟨m, hm⟩, hne⟩ :=
    exists_restriction_ne_zero_of_closure hG P ρ hμ hy hyμ hA hres hW (hWn hW)
  obtain rfl : s = m := by omega
  rw [han ⟨s, hm⟩] at hne
  intro h0
  refine hne ?_
  have hle : dimensionLocus (ρ.latticeAmbient N k) n ⊓ W ≤ W := inf_le_right
  rw [show sectionsSupportedInOfLE (structureModule (ρ.latticeAmbient N k))
      (inf_le_left : dimensionLocus (ρ.latticeAmbient N k) n ⊓ W ≤ _) =
      sectionsSupportedInOfLE (structureModule (ρ.latticeAmbient N k)) hle ≫
        sectionsSupportedInOfLE (structureModule (ρ.latticeAmbient N k)) hWn by
    rw [← cancel_mono (sectionsSupportedInι
      (structureModule (ρ.latticeAmbient N k)) (dimensionLocus (ρ.latticeAmbient N k) n)),
      Category.assoc, sectionsSupportedInOfLE_ι, sectionsSupportedInOfLE_ι,
      sectionsSupportedInOfLE_ι],
    ← Ext.mk₀_comp_mk₀_assoc]
  exact (congrArg ((Ext.mk₀ (sectionsSupportedInOfLE _ hle)).comp · (zero_add s)) h0).trans
    (Ext.comp_zero _ _ _ _ _)

end SatakePackage.SatakeTheory

end
