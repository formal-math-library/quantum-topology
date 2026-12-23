import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.Pi

/-!
# The unit of an open and closed part

On a variety of dimension zero a non-empty open and closed subset has cohomology in degree zero:
the restriction of the unit to it is not zero. So one of two points has cohomology of degree
zero although it is not the whole variety.

See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology
of algebraic maps*, 5.4.

## Main results

* `SatakeTheory.exists_closedCohomology_ne_zero_of_isClopen`
* `SatakeTheory.exists_two_points_closedCohomology_ne_zero`
-/

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The structure module has non-zero stalks. -/
theorem id_stalkAb_structureModule_ne_zero (x : X.left) :
    𝟙 ((stalkAb (differentialOperatorSheaf X) x).obj (structureModule X)) ≠ 0 := fun h => by
  have h1 : stalkGerm (structureModule X) ⊤ x trivial (1 : Γ(X.left, ⊤)) =
      stalkGerm (structureModule X) ⊤ x trivial 0 := by
    rw [map_zero]
    exact ConcreteCategory.congr_hom h (stalkGerm (structureModule X) ⊤ x trivial (1 : Γ(X.left, ⊤)))
  obtain ⟨W, hx, i, j, hij⟩ := TopCat.Presheaf.germ_eq (U := (⊤ : X.left.Opens)) (V := ⊤)
    (structureModule X).val.presheaf x trivial trivial (1 : Γ(X.left, ⊤)) (0 : Γ(X.left, ⊤)) h1
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  exact one_ne_zero ((map_one (X.left.presheaf.map i.op).hom).symm.trans
    (hij.trans (map_zero (X.left.presheaf.map j.op).hom)))

/-- **An open and closed part of a variety of dimension zero has cohomology in degree zero.** -/
theorem exists_closedCohomology_ne_zero_of_isClopen [SmoothOfRelativeDimension 0 X.hom]
    {Z : Set X.left} (hZ : IsClopen Z) (hne : Z.Nonempty) :
    ∃ x : Paired.closedCohomology X hZ.1 0, x 0 ≠ 0 := by
  let O := structureModuleOfDim X 0
  have hι := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X 0)
  have hu := isClosed_univ (X := X.left)
  have hopen : IsClosed ((Set.univ : Set X.left) \ Z) := by
    rw [← Set.compl_eq_univ_sdiff]
    exact hZ.2.isClosed_compl
  have := isIso_restrictToClosed_univ (R := differentialOperatorSheaf X) O
  let r := restrictToClosed O hu
  let f := (extendByZeroOpen (R := differentialOperatorSheaf X) hZ.1.isLocallyClosed hu hopen).app O
  have hg : coborder (Set.univ : Set X.left) ⊆ coborder Z := by
    rw [coborder_eq_univ_iff.2 hZ.1]
    exact Set.subset_univ _
  let g := (extendByZeroTrans (R := differentialOperatorSheaf X) hu.isLocallyClosed
    hZ.1.isLocallyClosed hg (closure_mono (Set.subset_univ Z))).app O
  have hfg : f ≫ g = 𝟙 _ :=
    ((isCanonical_extendByZeroOpen hZ.1.isLocallyClosed hu hopen).comp
      (isCanonical_extendByZeroTrans hg (closure_mono (Set.subset_univ Z)))
      (Set.subset_univ _)).eq isCanonical_id
  let a : IntExt O O (((0 : ℕ) : ℤ) + (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) := fun m =>
    (show 0 = m.1 by have := m.2; omega) ▸ Ext.mk₀ (𝟙 O)
  let b : IntExt ((extendByZero (R := differentialOperatorSheaf X) hZ.1.isLocallyClosed).obj O) O
      (((0 : ℕ) : ℤ) - (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) := fun m =>
    (show 0 = m.1 by have := m.2; omega) ▸ Ext.mk₀ (f ≫ inv r)
  let F : ℕ → Type u := fun n => (SupportDual.equivariantFunctor
    (R := differentialOperatorSheaf X) k (structureModuleOfDim X n) hZ.1.isLocallyClosed n
      (((0 : ℕ) : ℤ) - n)).obj (structureModuleOfDim X n)
  let y : F 0 := ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X) O
    hZ.1 0 (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))).app O).hom a
  refine ⟨(Pi.single 0 y : ∀ n, F n), fun h => ?_⟩
  have h0 : y.1 b = 0 :=
    LinearMap.congr_fun (congrArg Subtype.val ((Pi.single_eq_same (M := F) 0 y).symm.trans h)) b
  have h1 : IntExt.comp (k := k) O O _ _ (2 * 0) (by simp) a
      (IntExt.precomp (k := k) (restrictToClosed O hZ.1) O _ b) = 0 := h0
  rw [intExt_comp_zero _ _ (mul_zero 2) _ (by simp) (by simp)] at h1
  have h2 : (Ext.mk₀ (𝟙 O)).comp
      ((Ext.mk₀ (restrictToClosed O hZ.1)).comp (Ext.mk₀ (f ≫ inv r)) (zero_add 0))
      (zero_add 0) = 0 := h1
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Category.id_comp] at h2
  have h3 := (Ext.mk₀_bijective _ _).1 (h2.trans (Ext.mk₀_zero ..).symm)
  rw [← Category.assoc, IsIso.comp_inv_eq, Limits.zero_comp] at h3
  have h4 : restrictToClosed O hZ.1 = 0 := by
    rw [← Category.comp_id (restrictToClosed O hZ.1), ← hfg, ← Category.assoc, h3,
      Limits.zero_comp]
  obtain ⟨x, hx⟩ := hne
  have h5 := restrictToClosed_stalk (M := O) hZ.1 hx
  rw [h4, Functor.map_zero, Limits.zero_comp] at h5
  let e := (stalkAb (differentialOperatorSheaf X) x).mapIso
    (@asIso _ _ _ _ (sectionsSupportedInι (structureModule X) (dimensionLocus X 0)) hι)
  exact id_stalkAb_structureModule_ne_zero X x
    (e.inv_hom_id.symm.trans ((e.inv ≫= (Category.id_comp e.hom).symm).trans
      (by rw [← h5, Limits.zero_comp, Limits.comp_zero])))

variable (k) in
/-- **One of two points has cohomology in degree zero**, though it is not everything. -/
theorem exists_two_points_closedCohomology_ne_zero :
    ∃ (Y : Over (Spec (CommRingCat.of k))) (_ : Smooth Y.hom) (_ : IsProper Y.hom) (p : Y.left)
      (hp : IsClosed ({p} : Set Y.left)), ({p} : Set Y.left) ≠ Set.univ ∧
        ∃ x : Paired.closedCohomology Y hp 0, x 0 ≠ 0 := by
  let Y : Over (Spec (CommRingCat.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Fin 2 → k))))
  have : Etale Y.hom :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)
  have : IsFinite Y.hom :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : SmoothOfRelativeDimension 0 Y.hom := inferInstance
  have : DiscreteTopology Y.left := inferInstanceAs (DiscreteTopology (PrimeSpectrum (Fin 2 → k)))
  let q : Fin 2 → Y.left := fun i => PrimeSpectrum.sigmaToPi (fun _ : Fin 2 => k)
    ⟨i, ⟨⊥, Ideal.isPrime_bot⟩⟩
  refine ⟨Y, inferInstance, inferInstance, q 0, isClosed_discrete _, fun h => ?_,
    exists_closedCohomology_ne_zero_of_isClopen Y (isClopen_discrete _) ⟨q 0, rfl⟩⟩
  have h1 : q 1 ∈ ({q 0} : Set Y.left) := h ▸ Set.mem_univ _
  have h2 : (1 : Fin 2) = 0 := congrArg Sigma.fst (PrimeSpectrum.sigmaToPi_injective _ h1)
  exact absurd h2 (by decide)

end SatakeTheory

end
