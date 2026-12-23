/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtThrough
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Parts
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClosedDetection
import Canon.Lemmas.SatakeTheory.PinningPart2.LevelRestriction
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.LowestLine
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.OrbitLine
import Canon.Lemmas.SatakeTheory.SchubertCells.SchubertClasses

/-!
# Extensions with supports in Schubert varieties

Let the lowest classes of intersection cohomologies reach the classes with supports in their
Schubert varieties. Then all extensions by `O` with supports in the union of these Schubert
varieties are sums of composites through the intersection cohomologies.

## Main results

* `SatakeTheory.mem_through_of_reaches`: one Schubert variety.
* `SatakeTheory.extensionsFactor_of_reaches`: several of them.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake Semipurity SheafOfModules
  ExtExternal

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z D Z' : Set X.left}
  {S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X))}

/-- The quotient supported on a closed subset is the restriction to it. -/
theorem isRestrictedOn_restrictToClosed (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hZ : IsClosed Z) : IsRestrictedOn Z (restrictToClosed M hZ) :=
  ⟨fun x hx => by
    have h := restrictToClosed_stalk (M := M) hZ hx
    rw [← Iso.eq_comp_inv, Category.id_comp] at h
    rw [h]
    infer_instance, fun _ hx => isZero_stalkAb_extendByZero _ M hx⟩

/-- Extensions with supports factor over a closed subset as soon as they do on one between. -/
theorem extensionsFactor_of_subset (hZ : IsClosed Z) (hD : IsClosed D) (hZ' : IsClosed Z')
    (h₁ : Z ⊆ D) (h₂ : D ⊆ Z')
    (h : ∀ (q : ℕ) (y : Ext.{u} ((extendByZero hD.isLocallyClosed).obj (structureModule X))
      (structureModule X) q), y ∈ through S _ _ q) : ExtensionsFactor S Z Z' := by
  obtain ⟨η, hη⟩ := exists_natural_closedRestriction (R := differentialOperatorSheaf X) hZ' hD h₂
  obtain ⟨θ, hθ⟩ := exists_natural_closedRestriction (R := differentialOperatorSheaf X) hD hZ h₁
  refine ⟨_, _, restrictToClosed _ hZ', η.app _ ≫ θ.app _, isRestrictedOn_restrictToClosed _ hZ',
    ?_, fun n y => ?_⟩
  · rw [← Category.assoc, (hη _).restrictToClosed_comp hZ' hD h₂,
      (hθ _).restrictToClosed_comp hD hZ h₁]
    exact isRestrictedOn_restrictToClosed _ hZ
  · rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega)]
    exact precomp_mem_through _ _ (h n _)

/-- Extensions of the structure sheaf with supports factor when those of its parts do. -/
theorem mem_through_of_parts [Smooth X.hom] [QuasiCompact X.hom] (hZ : IsClosed Z)
    (h : ∀ (n q : ℕ) (y : Ext.{u} ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) q), y ∈ through S _ _ q) {q : ℕ}
    (y : Ext.{u} ((extendByZero hZ.isLocallyClosed).obj (structureModule X))
      (structureModule X) q) : y ∈ through S _ _ q := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  have h₁ : ∑ n ∈ s, structureModuleRetraction X n ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X n) = 𝟙 (structureModule X) :=
    (Finset.sum_congr rfl fun n _ =>
      structureModuleRetraction_sectionsSupportedInι n).trans (sum_dimensionProjection X hs)
  have h₂ := congrArg (extendByZero hZ.isLocallyClosed).map h₁
  simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at h₂
  refine mem_through_of_sum_target h₁ fun n => mem_through_of_sum_source h₂ fun m => ?_
  by_cases hm : m = n
  · subst hm
    exact h m q _
  · have h₀ (c : Ext.{u} ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X m))
        (structureModuleOfDim X n) q) : c ∈ through S _ _ q := by
      obtain rfl : c = 0 :=
        Ext.ext ((eq_zero_of_parts_ne hZ hm q _).trans (Ext.zero_hom _ _ _).symm)
      exact zero_mem _
    exact h₀ _

end

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ} {μ : X →+ ℤ}
  (hμ : P.IsDominant μ) {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N μ A)
  {S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))}

include hG hμ hA in
/-- **Where the lowest class reaches, the extensions with supports in the Schubert variety are
composites** through the intersection cohomology. -/
theorem mem_through_of_reaches (hS : S A) (hZ : IsClosed (ρ.schubertVariety P N μ))
    (hr : ∀ (n s : ℕ) (v : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A s),
      ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) n →
      (s : ℤ) + μ P.twoRho = n → v ≠ 0 →
      Reaches hZ.isLocallyClosed v (structureModuleOfDim (ρ.latticeAmbient N k) n)) (n q : ℕ)
    (y : Ext.{u} ((extendByZero hZ.isLocallyClosed).obj
        (structureModuleOfDim (ρ.latticeAmbient N k) n))
      (structureModuleOfDim (ρ.latticeAmbient N k) n) q) : y ∈ through S _ _ q := by
  obtain ⟨m, hm⟩ := exists_schubertVariety_subset_dimensionLocus hG P ρ N hμ
    (ρ.isIrreducible_schubertCell hG P hμ hA.1)
  by_cases hn : n = m
  swap
  · have := subsingleton_ext_structureModuleOfDim_of_disjoint
      (M := structureModuleOfDim (ρ.latticeAmbient N k) n) hZ.isLocallyClosed
      (Set.disjoint_left.2 fun x hx hxn => hn (dimensionLocus_unique hxn (hm hx))) q
    rw [Subsingleton.elim y 0]
    exact zero_mem _
  subst hn
  obtain ⟨s, hs, -, v, hv, -⟩ := exists_lowest_ext hG P ρ hμ hA hm
  rcases lt_or_ge q s with hq | hq
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = μ P.twoRho :=
      ⟨_, Int.toNat_of_nonneg (twoRho_nonneg_of_isDominant P hμ)⟩
    have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
    have : CompactSpace (ρ.latticeAmbient N k).left :=
      QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
    have : IsNoetherian (ρ.latticeAmbient N k).left := { }
    have := subsingleton_ext_structureModuleOfDim_of_topologicalKrullDim_le hZ.isLocallyClosed hm
      (ρ.topologicalKrullDim_schubertVariety_le hG P hμ
        ((ρ.schubertPoints_nonempty_iff P).2 hA.1) he) (q := q) (by omega)
    rw [Subsingleton.elim y 0]
    exact zero_mem _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
    obtain ⟨b, rfl⟩ := hr n s v hm hs hv r _ rfl y
    have := isIso_restrictToClosed hZ fun _ =>
      isZero_stalkAb_of_notMem_schubertVariety hG P ρ hμ hA
    let i := asIso (restrictToClosed A hZ)
    have := comp_mem_through hS rfl ((Strata.restrictedClass _ v).comp (Ext.mk₀ i.inv)
      (add_zero s)) ((Ext.mk₀ i.hom).comp b (zero_add r))
    convert this using 1
    rw [Ext.comp_assoc _ _ _ (add_zero s) (zero_add r) (by omega),
      ← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add r) (by omega), Ext.mk₀_comp_mk₀, i.inv_hom_id,
      Ext.mk₀_id_comp]

omit hμ hA in
include hG in
/-- **Extensions with supports in several Schubert varieties** are sums of composites through their
intersection cohomologies, where the lowest classes reach. -/
theorem extensionsFactor_of_reaches {ι : Type*} {μ : ι → X →+ ℤ} (hμ : ∀ i, P.IsDominant (μ i))
    {A : ι → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ∀ i, ρ.IsIntersectionCohomology P N (μ i) (A i)) (hS : ∀ i, S (A i))
    (hr : ∀ i (n s : ℕ) (v : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) (A i) s),
      ρ.schubertVariety P N (μ i) ⊆ dimensionLocus (ρ.latticeAmbient N k) n →
      (s : ℤ) + μ i P.twoRho = n → v ≠ 0 →
      Reaches (isClosed_closure (s := ρ.schubertPoints P N (μ i))).isLocallyClosed v
        (structureModuleOfDim (ρ.latticeAmbient N k) n))
    {Z Z' : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (h₁ : Z ⊆ ⋃ i, ρ.schubertVariety P N (μ i)) (h₂ : ∀ i, ρ.schubertVariety P N (μ i) ⊆ Z') :
    ExtensionsFactor S Z Z' := by
  obtain ⟨hfin, o, T, m, d, C, E, hcell, hdim, -, -, hE, -⟩ :=
    exists_cells_schubertVarieties hG P ρ μ hμ fun i => (ρ.schubertPoints_nonempty_iff P).2 (hA i).1
  have key : ∀ i {W : Set (ρ.latticeAmbient N k).left} (hW : IsClosed W),
      ρ.schubertVariety P N (μ i) = W → ∀ (n q : ℕ) (y : Ext.{u}
        ((extendByZero hW.isLocallyClosed).obj (structureModuleOfDim (ρ.latticeAmbient N k) n))
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q), y ∈ through S _ _ q := by
    rintro i _ hW rfl n q y
    exact mem_through_of_reaches hG (hμ i) (hA i) (hS i) hW (hr i) n q y
  have hD : T.closedUnion (⨆ i, E i) = ⋃ i, ρ.schubertVariety P N (μ i) := by
    ext x
    simp only [← hE, Set.mem_iUnion, Strata.mem_closedUnion, LowerSet.mem_iSup_iff]
    exact ⟨fun ⟨a, ⟨i, hi⟩, ha⟩ => ⟨i, a, hi, ha⟩, fun ⟨i, a, hi, ha⟩ => ⟨a, ⟨i, hi⟩, ha⟩⟩
  refine extensionsFactor_of_subset hZ (T.isClosed_closedUnion (⨆ i, E i)) hZ' (hD ▸ h₁)
    (hD ▸ Set.iUnion_subset h₂) fun q y =>
      mem_through_of_parts (T.isClosed_closedUnion _) (fun n q y => ?_) y
  have h := eq_zero_of_forall_restr_cells T hcell hdim n E (le_iSup E)
    (fun b hb => LowerSet.mem_iSup_iff.1 hb) (QuotientAddGroup.mk' (through S _ _ q)) fun i z =>
      (QuotientAddGroup.eq_zero_iff _).2 (precomp_mem_through _ _
        (key i (T.isClosed_closedUnion _) (hE i).symm n q z))
  exact (QuotientAddGroup.eq_zero_iff y).1 (DFunLike.congr_fun h y)

end SatakeTheory

end
