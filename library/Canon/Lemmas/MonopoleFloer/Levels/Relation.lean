/-
Isomorphisms of homologies given by relations between the cycles of each degree.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyRelation
import Canon.Lemmas.MonopoleFloer.Complex.AllDegrees
import Canon.Lemmas.MonopoleFloer.Levels.Chains

/-!
# Relations in each degree

A linear relation between the cycles of each degree of two complexes with levels gives an
isomorphism of the homologies with their actions, if boundaries belong to boundaries only and all
classes take part.

## Main results

* `MonopoleFloer.LevelComplex.action_filter`: the action on a homogeneous part.
* `MonopoleFloer.LevelComplex.mem_range_iff_filter`: boundaries and their homogeneous parts.
* `MonopoleFloer.LevelComplex.nonempty_polynomialHomology_equiv_of_relation`
-/

open Finsupp HeegaardFloer
open scoped Polynomial

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K : LevelComplex N R}

/-- The action commutes with taking homogeneous parts. -/
theorem action_filter (K : LevelComplex N R) (j : ZMod N) (x : K.Generator →₀ R) :
    K.action (x.filter fun y => K.degree y = j) =
      (K.action x).filter fun y => K.degree y = j - 2 := by
  induction x using Finsupp.induction_linear with
  | zero => rw [filter_zero, map_zero, filter_zero]
  | add x y hx hy => rw [filter_add, map_add, hx, hy, map_add, filter_add]
  | single x r =>
    have h1 : K.action (single x r) ∈ supported R R {y | K.degree y = K.degree x - 2} := by
      rw [← mul_one r, ← smul_eq_mul, ← smul_single, map_smul]
      exact Submodule.smul_mem _ _ (K.action_mem x)
    by_cases h : K.degree x = j
    · rw [filter_single_of_pos (fun y => K.degree y = j) h, (filter_eq_self_iff _ _).2]
      exact fun y hy => h ▸ h1 (mem_support_iff.2 hy)
    · rw [filter_single_of_neg (fun y => K.degree y = j) h, map_zero, eq_comm, filter_eq_zero_iff]
      intro y hy
      by_contra hy0
      have h2 : K.degree y = K.degree x - 2 := h1 (mem_support_iff.2 hy0)
      exact h (sub_left_injective (h2.symm.trans hy))

/-- A chain is a boundary if and only if its homogeneous parts are boundaries. -/
theorem mem_range_iff_filter {x : K.Generator →₀ R} : x ∈ LinearMap.range K.differential ↔
    ∀ j, x.filter (fun y => K.degree y = j) ∈ LinearMap.range K.differential := by
  refine ⟨?_, fun h => sum_filter K.degree x ▸ sum_mem fun j _ => h j⟩
  rintro ⟨y, rfl⟩ j
  refine ⟨y.filter fun z => K.degree z = j + 1, ?_⟩
  rw [differential_filter, add_sub_cancel_right]

/-- The homogeneous parts of a cycle are cycles. -/
theorem filter_mem_cycles {x : K.Generator →₀ R} (h : K.differential x = 0) (k : ℤ) :
    x.filter (fun y => K.degree y = k) ∈ K.cycles k :=
  ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, differential_filter, h, filter_zero],
    K.filter_mem_chains k x⟩

/-- Members of homogeneous relations with given homogeneous parts. -/
private theorem exists_relation {C K : LevelComplex N R}
    {Γ : ZMod N → Submodule R ((C.Generator →₀ R) × (K.Generator →₀ R))}
    (hΓ : ∀ k : ℤ, ∀ p ∈ Γ k, p.1 ∈ C.chains k ∧ p.2 ∈ K.chains k) (s : Finset (ZMod N))
    {q : ZMod N → (C.Generator →₀ R) × (K.Generator →₀ R)} (hq : ∀ j, q j ∈ Γ j) (j : ZMod N) :
    ((∑ i ∈ s, q i).1.filter fun y => C.degree y = j,
      (∑ i ∈ s, q i).2.filter fun y => K.degree y = j) ∈ Γ j := by
  have h {L : LevelComplex N R} {i : ZMod N} (hij : i ≠ j) {x : L.Generator →₀ R} {k : ℤ}
      (hk : (k : ZMod N) = i) (hx : x ∈ L.chains k) : x.filter (fun y => L.degree y = j) = 0 :=
    (filter_eq_zero_iff _ _).2 fun y hy => by_contra fun h0 => hij <| by
      rw [← hk, ← hy]
      exact (hx (mem_support_iff.2 h0)).symm
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Prod.fst_zero, Prod.snd_zero, filter_zero, filter_zero]
    exact zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Prod.fst_add, Prod.snd_add, filter_add, filter_add, ← Prod.mk_add_mk]
    refine add_mem ?_ ih
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
    have hqi := hΓ k (q i) (hk ▸ hq i)
    obtain rfl | hij := eq_or_ne i j
    · subst hk
      rw [filter_eq_self hqi.1, filter_eq_self hqi.2]
      exact hq _
    · rw [h hij hk hqi.1, h hij hk hqi.2]
      exact zero_mem _

/-- **Relations between the cycles of each degree** give an isomorphism of the homologies with their
actions, if boundaries are related to boundaries only, and if all classes have members that are
related to cycles of the other side. -/
theorem nonempty_polynomialHomology_equiv_of_relation {C K : LevelComplex N R}
    (Γ : ZMod N → Submodule R ((C.Generator →₀ R) × (K.Generator →₀ R)))
    (hΓ : ∀ k : ℤ, ∀ p ∈ Γ k, p.1 ∈ C.cycles k ∧ p.2 ∈ K.cycles k)
    (hr : ∀ k : ℤ, ∀ p ∈ Γ k,
      p.1 ∈ LinearMap.range C.differential ↔ p.2 ∈ LinearMap.range K.differential)
    (hU : ∀ k : ℤ, ∀ p ∈ Γ k, (C.action p.1, K.action p.2) ∈ Γ (k - 2 : ℤ))
    (h₁ : ∀ k : ℤ, ∀ x ∈ C.cycles k, ∃ p ∈ Γ k, p.1 - x ∈ LinearMap.range C.differential)
    (h₂ : ∀ k : ℤ, ∀ y ∈ K.cycles k, ∃ p ∈ Γ k, p.2 - y ∈ LinearMap.range K.differential) :
    Nonempty (polynomialHomology C.action C.differential ≃ₗ[R[X]]
      polynomialHomology K.action K.differential) := by
  let Δ : Submodule R ((C.Generator →₀ R) × (K.Generator →₀ R)) :=
    { carrier := {p | ∀ j, (p.1.filter fun y => C.degree y = j,
        p.2.filter fun y => K.degree y = j) ∈ Γ j}
      add_mem' := fun {p q} hp hq j => by
        rw [Prod.fst_add, Prod.snd_add, filter_add, filter_add, ← Prod.mk_add_mk]
        exact add_mem (hp j) (hq j)
      zero_mem' := fun j => by
        rw [Prod.fst_zero, Prod.snd_zero, filter_zero, filter_zero]
        exact zero_mem _
      smul_mem' := fun r p hp j => by
        rw [Prod.smul_fst, Prod.smul_snd, filter_smul, filter_smul, ← Prod.smul_mk]
        exact (Γ j).smul_mem r (hp j) }
  have hΓ' (k : ℤ) (p) (hp : p ∈ Γ k) := (hΓ k p hp).imp And.right And.right
  refine FloerAnalysis.PolynomialHomology.nonempty_equiv_of_relation
    (LinearMap.ext C.action_differential) (LinearMap.ext K.action_differential) Δ
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp j => ?_) (fun x hx => ?_)
    fun y hy => ?_
  · rw [← sum_filter C.degree p.1, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    exact (hΓ k _ (hp k)).1.1
  · rw [← sum_filter K.degree p.2, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    exact (hΓ k _ (hp k)).2.1
  · rw [mem_range_iff_filter, mem_range_iff_filter]
    refine forall_congr' fun j => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    exact hr k _ (hp k)
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    have h := hU (k + 2) _ (hp (k + 2 : ℤ))
    rw [action_filter, action_filter] at h
    simpa using h
  · choose q hq hq' using fun j : ZMod N => show ∃ p ∈ Γ j,
        p.1 - x.filter (fun y => C.degree y = j) ∈ LinearMap.range C.differential by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
      exact h₁ k _ (filter_mem_cycles hx k)
    refine ⟨∑ j ∈ x.support.image C.degree, q j, exists_relation hΓ' _ hq, ?_⟩
    have h := sum_mem fun j (_ : j ∈ x.support.image C.degree) => hq' j
    rwa [Finset.sum_sub_distrib, ← Prod.fst_sum, sum_filter] at h
  · choose q hq hq' using fun j : ZMod N => show ∃ p ∈ Γ j,
        p.2 - y.filter (fun y => K.degree y = j) ∈ LinearMap.range K.differential by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
      exact h₂ k _ (filter_mem_cycles hy k)
    refine ⟨∑ j ∈ y.support.image K.degree, q j, exists_relation hΓ' _ hq, ?_⟩
    have h := sum_mem fun j (_ : j ∈ y.support.image K.degree) => hq' j
    rwa [Finset.sum_sub_distrib, ← Prod.snd_sum, sum_filter] at h

end MonopoleFloer.LevelComplex
