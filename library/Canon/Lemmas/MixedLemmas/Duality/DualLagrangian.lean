/-
A Lagrangian with duals in an even symmetric form gives a hyperbolic basis.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Hyperbolic bases

Let `B` be an even symmetric bilinear form, `l₁, …, l_m` elements on which it vanishes and
`d₁, …, d_m` elements dual to them.  The `d_j` can be changed by multiples of the `l_i` such that
`B` vanishes on them too.  If the module is torsion free of rank `2m`, then the `l_i` and `d_j` form
a basis.

## Main results

* `MixedLemmas.exists_isotropic_dual`: isotropic duals.
* `MixedLemmas.top_le_span_of_dual`: they span.
-/

open Module Set

namespace MixedLemmas

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] {B : LinearMap.BilinForm R H}
  {m : ℕ} {l d : Fin m → H} (hB : B.IsSymm) (hll : ∀ i j, B (l i) (l j) = 0)
  (hld : ∀ i j, B (l i) (d j) = if i = j then 1 else 0)

include hB hll hld

/-- **Isotropic duals.**  Elements dual to a Lagrangian of an even symmetric form can be changed by
elements of the Lagrangian such that the form vanishes on them. -/
theorem exists_isotropic_dual (he : ∀ x, Even (B x x)) :
    ∃ d' : Fin m → H, (∀ i j, B (d' i) (d' j) = 0) ∧
      ∀ i j, B (l i) (d' j) = if i = j then 1 else 0 := by
  choose q hq using fun i => he (d i)
  let c : Fin m → Fin m → R := fun i j => if i < j then B (d i) (d j) else if i = j then q i else 0
  have hc : ∀ i j, c i j + c j i = B (d i) (d j) := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [c, h, h.not_gt, h.ne']
    · simp [c, hq]
    · simp [c, h, h.not_gt, h.ne', hB.eq (d i) (d j)]
  have hdl : ∀ i j, B (d i) (l j) = if i = j then 1 else 0 := fun i j => by
    rw [← hB.eq, hld]
    simp [eq_comm]
  refine ⟨fun j => d j - ∑ i, c i j • l i, fun i j => ?_, fun i j => ?_⟩
  · simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hll, hld, hdl, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
      sub_zero]
    rw [← hc i j]
    ring
  · simp [hll, hld]

/-- **A basis.**  A Lagrangian and isotropic duals span a torsion-free module of twice their
rank. -/
theorem top_le_span_of_dual [IsDomain R] [IsTorsionFree R H] (hr : Module.rank R H = 2 * m)
    (hdd : ∀ i j, B (d i) (d j) = 0) : ⊤ ≤ Submodule.span R (range (Sum.elim l d)) := by
  have hdl : ∀ i j, B (d i) (l j) = if i = j then 1 else 0 := fun i j => by
    rw [← hB.eq, hld]
    simp [eq_comm]
  rintro x -
  let y := x - ∑ i, B x (d i) • l i - ∑ i, B x (l i) • d i
  have hyl : ∀ j, B y (l j) = 0 := fun j => by simp [y, hll, hdl]
  have hyd : ∀ j, B y (d j) = 0 := fun j => by simp [y, hdd, hld]
  have hy : y = 0 := by
    by_contra hy
    have hli : LinearIndependent R (Sum.elim (fun _ : Unit => y) (Sum.elim l d)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton] at hg
      have h1 : ∀ j, g (.inr (.inr j)) = 0 := fun j => by
        have := congrArg (fun z => B z (l j)) hg
        simpa [hyl, hll, hdl] using this
      have h2 : ∀ j, g (.inr (.inl j)) = 0 := fun j => by
        have := congrArg (fun z => B z (d j)) hg
        simpa [hyd, hdd, hld] using this
      simp only [h1, h2, zero_smul, Finset.sum_const_zero, add_zero, smul_eq_zero, hy,
        or_false] at hg
      rintro (u | i | i)
      · exact hg
      · exact h2 i
      · exact h1 i
    have h := hli.cardinal_lift_le_rank
    rw [hr] at h
    have : 1 + (m + m) ≤ 2 * m := by
      simp only [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
        Cardinal.lift_natCast, Cardinal.lift_mul, Cardinal.lift_ofNat] at h
      exact_mod_cast h
    omega
  have hx : x = ∑ i, B x (d i) • l i + ∑ i, B x (l i) • d i := by
    rw [← sub_eq_zero, ← sub_sub]
    exact hy
  rw [hx]
  exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
    (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))

end MixedLemmas
