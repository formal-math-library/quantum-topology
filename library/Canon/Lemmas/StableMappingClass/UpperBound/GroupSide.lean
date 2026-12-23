import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.GroupCompletion.Cohomology
import Canon.Lemmas.StableMappingClass.UpperBound.Injective

/-!
# From a space with the homology of a classifying space to the cohomology of the group

## Main results

* `StableMappingClass.subsingleton_π₀_of_isHomologyInjectiveIn`: a space injective in homology
  of degree zero into one with one vertex has one component.
* `StableMappingClass.rank_groupCohomology_le`: the rank of the cohomology of the group is at
  most that of the space.
* `StableMappingClass.subsingleton_barSSet_zero`: the classifying space of a group has one vertex.
-/

universe u

open CategoryTheory Simplicial Opposite StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass

variable {k : Type u} [Field k]

/-- A space injective in homology of degree zero into a space with one vertex has one
component. -/
theorem subsingleton_π₀_of_isHomologyInjectiveIn {Q P : SSet.{u}} {f : Q ⟶ P}
    (hf : IsHomologyInjectiveIn k 0 f) (hP : Subsingleton (P _⦋0⦌)) :
    Subsingleton (SSet.π₀ Q) := by
  classical
  refine ⟨fun a b => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
  by_contra hvw
  obtain ⟨e, he⟩ := hf (Finsupp.single v 1 - Finsupp.single w 1) trivial 0 (by
    simp only [map_sub, chainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_zero]
    rw [hP.elim (f.app _ v) (f.app _ w), sub_self])
  have hb : ∀ e' : Chains k Q 1,
      Finsupp.mapDomain SSet.π₀.mk (chainBoundary 0 e') = 0 := fun e' => by
    induction e' using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Finsupp.mapDomain_add, hx, hy, add_zero]
    | single x r =>
      have hd : chainBoundary (k := k) 0 (Finsupp.single x r) =
          Finsupp.single (Q.δ 0 x) r - Finsupp.single (Q.δ 1 x) r := by
        simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      rw [hd, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        SSet.π₀.sound (SSet.Edge.mk (x₀ := Q.δ 1 x) (x₁ := Q.δ 0 x) x rfl rfl), sub_self]
  have h := congrArg (Finsupp.mapDomain SSet.π₀.mk) he
  rw [hb] at h
  have h' := DFunLike.congr_fun (Finsupp.mapDomain_sub.symm.trans h) (SSet.π₀.mk v)
  simp [Finsupp.mapDomain_single, Ne.symm hvw] at h'

/-- **A space with the homology of the classifying space of a group has cohomology at least as
large as the group.** -/
theorem rank_groupCohomology_le {G : Type u} [Group G] {Q : SSet.{u}} {f : Q ⟶ barSSet G}
    (hf : IsHomologyIso k f) (n : ℕ) :
    Module.rank k (groupCohomology (Rep.trivial k G k) n) ≤
      Module.rank k (cohomology k Q n) :=
  LinearMap.rank_le_of_injective (cohomologyMap k f n ∘ₗ barClass G k n)
    ((hf.bijective_cohomologyMap n).injective.comp (bijective_barClass n).injective)

/-- The classifying space of a group has one vertex. -/
theorem subsingleton_barSSet_zero (G : Type u) [Group G] : Subsingleton ((barSSet G) _⦋0⦌) :=
  ⟨fun g h => Subtype.ext (funext fun i => funext fun j => by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    exact (BarSimplex.self (n := 0) g i).trans (BarSimplex.self (n := 0) h i).symm)⟩

end StableMappingClass
