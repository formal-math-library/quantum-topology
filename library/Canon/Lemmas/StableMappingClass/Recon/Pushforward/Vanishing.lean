/-
Classes which vanish on the sets of an open cover.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Classes vanishing on open sets

The restriction of a class to a subset is its pull-back along the inclusion.  It is computed
degree by degree; a class which vanishes on a subset has representatives which vanish there; and
the product of a class vanishing on `U` and one vanishing on `V` is zero when the open sets `U`
and `V` cover the space, in every degree.

## Main results

* `StableMappingClass.ComplexCohomology.pullback_apply`: the components of a pull-back.
* `ComplexCohomology.exists_rep_isVanishingOn`: representatives of classes vanishing on a set.
* `StableMappingClass.ComplexCohomology.mul_eq_zero_of_cover`: the product over a cover.
-/

open DirectSum AlgebraicTopology Set

universe u

noncomputable section

namespace StableMappingClass.ComplexCohomology

open _root_.ComplexCohomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The components of a pull-back are the pull-backs of the components. -/
theorem pullback_apply (f : C(X, Y)) (a : ComplexCohomology Y) (k : ℕ) :
    pullback f a k = singularCohomologyB.map ℂ ℂ k f (a k) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
  | of l b =>
    rw [pullback, singularCohomologyRingMap_of]
    by_cases h : l = k
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]

/-- The restriction of a class to the empty set is zero. -/
theorem pullback_restrict_eq_zero_of_eq_empty {U : Set X} (hU : U = ∅)
    (a : ComplexCohomology X) : pullback ((ContinuousMap.id X).restrict U) a = 0 := by
  subst hU
  refine DirectSum.ext_component ℂ fun k => ?_
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
    (pullback ((ContinuousMap.id X).restrict ∅) a k)
  have h0 : φ = 0 := Subtype.ext (funext fun σ => absurd
    (SingularSimplex.toMap σ (Classical.arbitrary _)).2 (Set.notMem_empty _))
  rw [← DirectSum.apply_eq_component, ← hφ, h0, map_zero]
  exact singularCohomologyB.mk_zero

/-- A homogeneous class vanishing on a subset has a representative vanishing there. -/
theorem exists_rep_isVanishingOn {U : Set X} {k : ℕ} {c : singularCohomologyB ℂ X ℂ k}
    (h : singularCohomologyB.map ℂ ℂ k ((ContinuousMap.id X).restrict U) c = 0) :
    ∃ φ : singularCocyclesB ℂ X ℂ k, Submodule.Quotient.mk φ = c ∧ IsVanishingOn φ.1 U := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rw [singularCohomologyB.map_mk] at h
  have h' : singularCochainMap ℂ ℂ k ((ContinuousMap.id X).restrict U) φ.1 ∈
      singularCoboundariesB ℂ U ℂ k := singularCohomologyB.mk_eq_zero_iff.1 h
  cases k with
  | zero =>
    exact ⟨φ, rfl, mem_relativeCochains_iff_isVanishingOn.1
      (mem_relativeCochains_iff_restrict_eq_zero.2 (mem_singularCoboundaries_zero_iff.1 h'))⟩
  | succ n =>
    obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 h'
    let η := singularCochainExtend ℂ ℂ n ((ContinuousMap.id X).restrict U) ζ
    refine ⟨φ - ⟨singularCoboundary ℂ X ℂ n η,
      mem_singularCocycles.2 (singularCoboundary_singularCoboundary _ _)⟩, ?_,
      (mem_relativeCochains_iff_isVanishingOn (R := ℂ)).1
        (mem_relativeCochains_iff_restrict_eq_zero.2 ?_)⟩
    · refine (Submodule.Quotient.eq _).2 ?_
      rw [sub_sub_cancel_left]
      exact Submodule.neg_mem _ ⟨η, rfl⟩
    · rw [Submodule.coe_sub, map_sub, singularCochainMap_singularCoboundary,
        singularCochainMap_singularCochainExtend n _ (restrict_id_injective U), hζ, sub_self]

/-- **The product over a cover.**  If the open sets `U` and `V` cover the space, the product of a
class vanishing on `U` and a class vanishing on `V` is zero. -/
theorem mul_eq_zero_of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) {a b : ComplexCohomology X}
    (ha : pullback ((ContinuousMap.id X).restrict U) a = 0)
    (hb : pullback ((ContinuousMap.id X).restrict V) b = 0) : a * b = 0 := by
  classical
  rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hai := pullback_apply ((ContinuousMap.id X).restrict U) a i
  have hbj := pullback_apply ((ContinuousMap.id X).restrict V) b j
  rw [ha, DirectSum.zero_apply] at hai
  rw [hb, DirectSum.zero_apply] at hbj
  obtain ⟨φ, hφ, hφU⟩ := exists_rep_isVanishingOn hai.symm
  obtain ⟨ψ, hψ, hψV⟩ := exists_rep_isVanishingOn hbj.symm
  rw [← hφ, ← hψ]
  refine (DirectSum.of_mul_of _ _).trans ?_
  refine (congrArg (DirectSum.of _ _) ?_).trans (map_zero _)
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  obtain ⟨χ, hχ, θ, -, hθ⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo (R := ℂ)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (cochainCup_mem_relativeCochains_inf (LinearMap.mul ℂ ℂ)
      (mem_relativeCochains_iff_isVanishingOn.2 hφU)
      (mem_relativeCochains_iff_isVanishingOn.2 hψV))
    (mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℂ ℂ) φ.2 ψ.2))
  have hχ0 : χ = 0 := funext fun σ =>
    mem_relativeCochains_iff_forall.1 hχ.1 σ fun t => hcov ▸ Set.mem_univ _
  rw [hχ0, zero_sub] at hθ
  change cochainCup (LinearMap.mul ℂ ℂ) i j φ.1 ψ.1 ∈ singularCoboundariesB ℂ X ℂ (i + j)
  revert θ hθ
  generalize cochainCup (LinearMap.mul ℂ ℂ) i j φ.1 ψ.1 = ξ
  revert ξ
  generalize i + j = n
  intro ξ θ hθ
  cases n with
  | zero =>
    change 0 = -ξ at hθ
    rw [eq_comm, neg_eq_zero] at hθ
    rw [hθ]
    exact Submodule.zero_mem _
  | succ m =>
    change singularCoboundary ℂ X ℂ m θ = -ξ at hθ
    exact ⟨-θ, by rw [map_neg, hθ, neg_neg]⟩

end StableMappingClass.ComplexCohomology
