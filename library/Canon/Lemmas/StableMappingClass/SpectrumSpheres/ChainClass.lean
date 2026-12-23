import Canon.Lemmas.StableMappingClass.RationalLoop.TensorRank
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Classes of cycles of simplicial vector spaces

The class in homology of a cycle of positive degree of a simplicial rational vector space, with its
naturality and the criterion for its vanishing.

## Main definitions

* `StableMappingClass.RationalLoop.boundaryMap M n`: the boundary of the alternating face complex.
* `StableMappingClass.RationalLoop.classOf M n`: the class of a cycle.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace StableMappingClass.RationalLoop

variable {M N : SMod} {n : ℕ}

/-- The boundary of chains. -/
abbrev boundaryMap (M : SMod) (n : ℕ) : M.obj (op ⦋n + 1⦌) →ₗ[ℚ] M.obj (op ⦋n⦌) :=
  ((chains M).d (n + 1) n).hom

/-- The boundary is the alternating sum of the faces. -/
theorem boundaryMap_apply (z : M.obj (op ⦋n + 1⦌)) :
    boundaryMap M n z = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (M.δ i).hom z := by
  simp only [boundaryMap, chains, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Maps of simplicial vector spaces commute with the boundary. -/
theorem map_boundaryMap (f : M ⟶ N) (z : M.obj (op ⦋n + 1⦌)) :
    (f.app (op ⦋n⦌)).hom (boundaryMap M n z) =
      boundaryMap N n ((f.app (op ⦋n + 1⦌)).hom z) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((alternatingFaceMapComplex _).map f).comm (n + 1) n).symm) z

/-- The cycles of positive degree. -/
abbrev cycles (M : SMod) (n : ℕ) : Submodule ℚ (M.obj (op ⦋n + 1⦌)) :=
  (boundaryMap M n).ker

/-- A map on cycles. -/
def cyclesMap (f : M ⟶ N) (n : ℕ) : cycles M n →ₗ[ℚ] cycles N n :=
  ((f.app (op ⦋n + 1⦌)).hom.comp (cycles M n).subtype).codRestrict _ fun z => by
    show boundaryMap N n ((f.app (op ⦋n + 1⦌)).hom z.1) = 0
    rw [← map_boundaryMap, z.2, map_zero]

/-- A cycle as an element of the cycles of the complex. -/
def complexCycle (z : cycles M n) : (chains M).cycles (n + 1) :=
  (chains M).cyclesMk (i := n + 1) z.1 n (ChainComplex.next_nat_succ n) z.2

/-- The chain of a cycle. -/
theorem iCycles_complexCycle (z : cycles M n) :
    ((chains M).iCycles (n + 1)).hom (complexCycle z) = z.1 :=
  (chains M).i_cyclesMk (i := n + 1) z.1 n (ChainComplex.next_nat_succ n) z.2

/-- The cycles of the complex are chains. -/
theorem iCycles_injective : Function.Injective ((chains M).iCycles (n + 1)).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

variable (M n) in
/-- The cycles of the complex, linearly in the cycle. -/
def complexCycleMap : cycles M n →ₗ[ℚ] (chains M).cycles (n + 1) where
  toFun := complexCycle
  map_add' z w := iCycles_injective (by
    rw [map_add, iCycles_complexCycle, iCycles_complexCycle, iCycles_complexCycle]; rfl)
  map_smul' r z := iCycles_injective (by
    rw [map_smul, iCycles_complexCycle, iCycles_complexCycle]; rfl)

variable (M n) in
/-- The class of a cycle. -/
def classOf : cycles M n →ₗ[ℚ] homol M (n + 1) :=
  ((chains M).homologyπ (n + 1)).hom.comp (complexCycleMap M n)

/-- Every class is the class of a cycle. -/
theorem classOf_surjective : Function.Surjective (classOf M n) := fun c => by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective ((chains M).homologyπ (n + 1))).1 inferInstance c
  exact ⟨⟨((chains M).iCycles (n + 1)).hom y,
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((chains M).iCycles_d (n + 1) n)) y⟩,
    congrArg ((chains M).homologyπ (n + 1)).hom (iCycles_injective (iCycles_complexCycle _))⟩

/-- A class vanishes exactly when the cycle bounds. -/
theorem classOf_eq_zero_iff (z : cycles M n) :
    classOf M n z = 0 ↔ ∃ w, boundaryMap M (n + 1) w = z.1 := by
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk _ _ ((chains M).toCycles_comp_homologyπ (n + 2) (n + 1)))
        ((chains M).homologyIsCokernel (n + 2) (n + 1) (by simp))) _ h
    refine ⟨w, ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((chains M).toCycles_i (n + 2) (n + 1))) w).symm.trans
        (congrArg ((chains M).iCycles (n + 1)).hom hw)).trans (iCycles_complexCycle z)⟩
  · show ((chains M).homologyπ (n + 1)).hom (complexCycle z) = 0
    refine (congrArg ((chains M).homologyπ (n + 1)).hom (iCycles_injective
      (a₂ := ((chains M).toCycles (n + 2) (n + 1)).hom w) ?_)).trans
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((chains M).toCycles_comp_homologyπ (n + 2) (n + 1))) w)
    exact (iCycles_complexCycle z).trans (hw.symm.trans (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom ((chains M).toCycles_i (n + 2) (n + 1))) w).symm)

/-- Classes are natural. -/
theorem homolMap_classOf (f : M ⟶ N) (z : cycles M n) :
    homolMap f (n + 1) (classOf M n z) = classOf N n (cyclesMap f n z) := by
  let F := (alternatingFaceMapComplex _).map f
  show (HomologicalComplex.homologyMap F (n + 1)).hom
      (((chains M).homologyπ (n + 1)).hom (complexCycle z)) =
    ((chains N).homologyπ (n + 1)).hom (complexCycle (cyclesMap f n z))
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyπ_naturality F (n + 1))) (complexCycle z)).trans ?_
  refine congrArg ((chains N).homologyπ (n + 1)).hom (iCycles_injective ?_)
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i F (n + 1))) (complexCycle z)).trans ?_
  exact (congrArg (F.f (n + 1)).hom (iCycles_complexCycle z)).trans
    (iCycles_complexCycle (cyclesMap f n z)).symm

end StableMappingClass.RationalLoop
