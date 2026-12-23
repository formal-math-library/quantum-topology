/-
The linking scalar of the closures of stable pure braids: it is constant on the cosets of the
commutator subgroup.
-/
import Canon.Tangle.StableShortCircuit
import Canon.Lemmas.Tangle.LinkingScalar
import Canon.Lemmas.Braid.StablePure

/-!
# The linking scalar of the closures of stable pure braids

* `Braid.StablePureBraidGroup.exists_of_mem_commutator`: the commutator subgroup of the stable
  pure braid group is the union of the commutator subgroups of the pure braid groups.
* `TangleB.FT.linkingScalar_framedStableShortCircuitClosure_eq`: the linking scalar takes the
  same value on the closures of two stable pure braids whose quotient lies in the commutator
  subgroup.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace Braid

namespace StablePureBraidGroup

open PureBraidGroup

open scoped commutatorElement

/-- Two elements of the stable pure braid group whose quotient lies in the commutator subgroup
come from two pure braids on the same number of strands whose quotient lies in the commutator
subgroup of the pure braid group on that number of strands: a product of commutators in the
union is a product of commutators in one of the groups. -/
theorem exists_of_mem_commutator (m : ℕ) {x y : StablePureBraidGroup m}
    (h : x * y⁻¹ ∈ commutator (StablePureBraidGroup m)) :
    ∃ (k : ℕ) (β β' : ↥(PureBraidGroup ((2 * k + 1) * m))),
      of m k β = x ∧ of m k β' = y ∧
        β * β'⁻¹ ∈ commutator ↥(PureBraidGroup ((2 * k + 1) * m)) := by
  let K : ℕ → Subgroup (StablePureBraidGroup m) := fun k =>
    (commutator ↥(PureBraidGroup ((2 * k + 1) * m))).map (of m k)
  have hstab : ∀ {i j : ℕ} (hij : i ≤ j) (c : ↥(PureBraidGroup ((2 * i + 1) * m))),
      c ∈ commutator ↥(PureBraidGroup ((2 * i + 1) * m)) →
        stabilizationLE m hij c ∈ commutator ↥(PureBraidGroup ((2 * j + 1) * m)) := by
    intro i j hij c hc
    have h1 : stabilizationLE m hij c ∈
        (commutator ↥(PureBraidGroup ((2 * i + 1) * m))).map (stabilizationLE m hij) :=
      Subgroup.mem_map_of_mem _ hc
    rw [commutator_def, Subgroup.map_commutator] at h1
    exact Subgroup.commutator_mono le_top le_top h1
  have hdir : Directed (· ≤ ·) K := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨stabilizationLE m (le_max_left i j) c, hstab _ c hc, of_stabilizationLE m _ c⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨stabilizationLE m (le_max_right i j) c, hstab _ c hc, of_stabilizationLE m _ c⟩
  have hle : commutator (StablePureBraidGroup m) ≤ ⨆ k, K k := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    obtain ⟨k, a, b, rfl, rfl⟩ := exists_of_eq_of_eq g₁ g₂
    refine Subgroup.mem_iSup_of_mem k ⟨⁅a, b⁆, ?_, map_commutatorElement (of m k) a b⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  obtain ⟨k₀, c, hc, hc'⟩ := (Subgroup.mem_iSup_of_directed hdir).1 (hle h)
  obtain ⟨k₁, a, b, rfl, rfl⟩ := exists_of_eq_of_eq x y
  refine ⟨max k₀ k₁, stabilizationLE m (le_max_right k₀ k₁) a,
    stabilizationLE m (le_max_right k₀ k₁) b, of_stabilizationLE m _ a,
    of_stabilizationLE m _ b, ?_⟩
  have h2 : stabilizationLE m (le_max_right k₀ k₁) a *
      (stabilizationLE m (le_max_right k₀ k₁) b)⁻¹ =
      stabilizationLE m (le_max_left k₀ k₁) c := by
    apply of_injective m (max k₀ k₁)
    rw [map_mul, map_inv, of_stabilizationLE, of_stabilizationLE, of_stabilizationLE]
    exact hc'.symm
  rw [h2]
  exact hstab _ c hc

end StablePureBraidGroup

end Braid

namespace TangleB

namespace FT

open RibbonCat TensorCat

/-- The closures of two stable pure braids whose quotient lies in the commutator subgroup have
the same linking scalar. -/
theorem linkingScalar_framedStableShortCircuitClosure_eq {x y : Braid.StablePureBraidGroup 2}
    (h : x * y⁻¹ ∈ commutator (Braid.StablePureBraidGroup 2)) :
    linkingScalar (framedStableShortCircuitClosure 2 x) =
      linkingScalar (framedStableShortCircuitClosure 2 y) := by
  obtain ⟨k, β, β', rfl, rfl, hc⟩ := Braid.StablePureBraidGroup.exists_of_mem_commutator 2 h
  let c := Pivotal.zigzagCups (of (List.replicate 2 true)) (of (List.replicate 2 true))ᘁ k
  let d := Pivotal.zigzagCaps (of (List.replicate 2 true)) (of (List.replicate 2 true))ᘁ k
  have e : mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
      (c ≫
        colouredBraid (shortCircuitWord 2 k) (length_shortCircuitWord 2 k) β ≫
        d) =
      mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
        (c ≫
        colouredBraid (shortCircuitWord 2 k) (length_shortCircuitWord 2 k) β' ≫
        d) := by
    refine (mat_comp isRibbon_linking linkingFamily (u := [true, true])
      (v := shortCircuitWord 2 k) (w := [true, true]) _ _).trans
      (Eq.trans ?_ (mat_comp isRibbon_linking linkingFamily (u := [true, true])
        (v := shortCircuitWord 2 k) (w := [true, true]) _ _).symm)
    refine congrArg (mat isRibbon_linking linkingFamily (v := [true, true])
      (w := shortCircuitWord 2 k) c ≫ ·) ?_
    refine (mat_comp isRibbon_linking linkingFamily (u := shortCircuitWord 2 k)
      (v := shortCircuitWord 2 k) (w := [true, true]) _ _).trans
      (Eq.trans ?_ (mat_comp isRibbon_linking linkingFamily (u := shortCircuitWord 2 k)
        (v := shortCircuitWord 2 k) (w := [true, true]) _ _).symm)
    exact congrArg (· ≫ mat isRibbon_linking linkingFamily (v := shortCircuitWord 2 k)
      (w := [true, true]) d)
      (mat_colouredBraid_eq_of_mem_commutator _ _ hc)
  exact congrArg linkingEntry e

end FT

end TangleB
