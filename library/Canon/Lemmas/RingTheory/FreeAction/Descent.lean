import Canon.Lemmas.RingTheory.FreeAction.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Module.Projective

/-!
# Descent of semilinear actions along a free action of a finite group

Let a finite group `G` act freely on a commutative ring `B` with invariants `A`, and let it act on a
`B`-module `M` semilinearly, `g • (b • m) = (g • b) • (g • m)`. Then `M` is the base change of the
`A`-module of its fixed points, which is finite, projective, or finitely presented when `M` is.

## Main results

* `Algebra.IsInvariant.fixedSubmodule`: the fixed points, as an `A`-module.
* `Algebra.IsInvariant.bijective_liftBaseChange_fixedSubmodule`: their base change is the module.
* `Algebra.IsInvariant.finite_fixedSubmodule`, `Algebra.IsInvariant.projective_fixedSubmodule`.
-/

open TensorProduct

namespace Algebra.IsInvariant

variable (A B G M : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [DistribMulAction G M] [SMulDistribClass G B M]

/-- The fixed points of a semilinear action, as a module over the invariant ring. -/
def fixedSubmodule : Submodule A M where
  toAddSubmonoid := (FixedPoints.addSubgroup G M).toAddSubmonoid
  smul_mem' a m hm g := by
    rw [← algebraMap_smul B a m, smul_distrib_smul, smul_algebraMap, hm g]

variable {A B G M}

theorem mem_fixedSubmodule {m : M} : m ∈ fixedSubmodule A B G M ↔ ∀ g : G, g • m = m := Iff.rfl

variable (A B)

theorem sum_smul_mem_fixedSubmodule [Fintype G] (m : M) :
    ∑ g : G, g • m ∈ fixedSubmodule A B G M := fun h => by
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective h) _ _ fun _ => rfl

theorem sum_smul_smul_of_mem [Fintype G] {m : M} (hm : m ∈ fixedSubmodule A B G M) (b : B) :
    ∑ g : G, g • (b • m) = (∑ g : G, g • b) • m := by
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_distrib_smul, hm g]

variable [Finite G] [Algebra.IsInvariant A B G] [FaithfulSMul A B]
  (hfree : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B => g • b - b) = ⊤)

include hfree

/-- A module with a semilinear free action is the base change of its fixed points. -/
theorem bijective_liftBaseChange_fixedSubmodule :
    Function.Bijective ((fixedSubmodule A B G M).subtype.liftBaseChange B) := by
  classical
  cases nonempty_fintype G
  obtain ⟨s, h₁, h₀⟩ := exists_finset_sum_mul_smul hfree
  let inv : M →+ B ⊗[A] fixedSubmodule A B G M :=
    { toFun := fun m => ∑ p ∈ s,
        p.1 ⊗ₜ ⟨∑ g : G, g • (p.2 • m), sum_smul_mem_fixedSubmodule A B _⟩
      map_zero' := Finset.sum_eq_zero fun p _ => by
        convert TensorProduct.tmul_zero (fixedSubmodule A B G M) p.1 using 2
        exact Subtype.ext (by simp)
      map_add' := fun m m' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← TensorProduct.tmul_add]
        congr 1
        exact Subtype.ext (by simp [smul_add, Finset.sum_add_distrib]) }
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z => ?_, fun m => ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b n =>
      have hn (p : B × B) : (⟨∑ g : G, g • (p.2 • (b • (n : M))),
          sum_smul_mem_fixedSubmodule A B _⟩ : fixedSubmodule A B G M) =
          orbitSum A G (p.2 * b) • n := Subtype.ext <| by
        simp only [SetLike.val_smul, smul_smul]
        rw [sum_smul_smul_of_mem A B n.2, ← algebraMap_orbitSum A (p.2 * b), algebraMap_smul]
      change ∑ p ∈ s, p.1 ⊗ₜ _ = _
      simp only [LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, hn,
        ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, sum_orbitSum_smul_fst h₁ h₀]
  · change (fixedSubmodule A B G M).subtype.liftBaseChange B (∑ p ∈ s, p.1 ⊗ₜ _) = m
    simp only [map_sum, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, Finset.smul_sum,
      smul_distrib_smul, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_eq_single 1 fun g hg => by
      rw [← Finset.sum_smul, h₀ g hg, zero_smul]]
    simp [← Finset.sum_smul, h₁]

/-- The fixed points of a semilinear free action are a direct summand over the invariant ring. -/
theorem exists_retraction_fixedSubmodule :
    ∃ r : M →ₗ[A] fixedSubmodule A B G M, r ∘ₗ (fixedSubmodule A B G M).subtype = LinearMap.id := by
  cases nonempty_fintype G
  obtain ⟨c, hc⟩ := exists_orbitSum_eq_one A hfree
  have hc' : ∑ g : G, g • c = 1 := by rw [← algebraMap_orbitSum A, hc, map_one]
  refine ⟨{ toFun := fun m => ⟨∑ g : G, g • (c • m), sum_smul_mem_fixedSubmodule A B _⟩
            map_add' := fun m m' => Subtype.ext (by simp [smul_add, Finset.sum_add_distrib])
            map_smul' := fun a m => Subtype.ext ?_ }, LinearMap.ext fun n => Subtype.ext ?_⟩
  · simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => by
      rw [smul_comm c a m, ← algebraMap_smul B a, smul_distrib_smul, smul_algebraMap,
        algebraMap_smul]
  · simp [sum_smul_smul_of_mem A B n.2, hc']

/-- The fixed points of a semilinear free action on a finite module are finite. -/
theorem finite_fixedSubmodule [Module.Finite B M] :
    Module.Finite A (fixedSubmodule A B G M) := by
  have := finite_of_free A hfree
  have : Module.Finite A M := Module.Finite.trans B M
  obtain ⟨r, hr⟩ := exists_retraction_fixedSubmodule A B (M := M) hfree
  exact .of_surjective r fun n => ⟨n, LinearMap.congr_fun hr n⟩

/-- The fixed points of a semilinear free action on a projective module are projective. -/
theorem projective_fixedSubmodule [Module.Projective B M] :
    Module.Projective A (fixedSubmodule A B G M) := by
  have := projective_of_free A hfree
  classical
  obtain ⟨t, ht⟩ := (Module.projective_def' (R := B) (P := M)).1 inferInstance
  have : Module.Projective A (M →₀ B) :=
    .of_equiv' (finsuppLequivDFinsupp A (ι := M) (M := B)).symm
  have : Module.Projective A M := .of_split (t.restrictScalars A)
    ((Finsupp.linearCombination B _root_.id).restrictScalars A)
    (LinearMap.ext fun m => LinearMap.congr_fun ht m)
  obtain ⟨r, hr⟩ := exists_retraction_fixedSubmodule A B (M := M) hfree
  exact .of_split (fixedSubmodule A B G M).subtype r hr

end Algebra.IsInvariant
