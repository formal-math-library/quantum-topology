import Canon.Lemmas.Subfactor.JonesTowerBasis

/-!
# Fixed points of a group in an algebraic Jones tower

A group acts by star-automorphisms of the ambient algebra of an algebraic Jones tower, preserving
the levels, the Jones projections and the trace. If `T 1` has a dual basis over `T 0` made of
fixed elements, then the fixed points of the levels, with the same projections and the same
trace, again form an algebraic Jones tower.

## Main definitions

* `SmallIndexSubfactors.fixedPoints γ`: the fixed star-subalgebra.

## Main results

* `SmallIndexSubfactors.isAlgebraicJonesTower_fixed`
-/

open Subfactor

namespace SmallIndexSubfactors

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {G : Type*} [Group G]

/-- The star-subalgebra of the points fixed by an action of a group by star-automorphisms. -/
def fixedPoints (γ : G →* (B ≃⋆ₐ[ℂ] B)) : StarSubalgebra ℂ B where
  carrier := {x | ∀ g, γ g x = x}
  mul_mem' := fun hx hy g => by rw [map_mul, hx g, hy g]
  one_mem' := fun g => map_one _
  add_mem' := fun hx hy g => by rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero _
  algebraMap_mem' := fun c g => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  star_mem' := fun hx g => by rw [map_star, hx g]

/-- A point is fixed when every element of the group fixes it. -/
theorem mem_fixedPoints {γ : G →* (B ≃⋆ₐ[ℂ] B)} {x : B} :
    x ∈ fixedPoints γ ↔ ∀ g, γ g x = x :=
  Iff.rfl

/-- Every element of a level times the Jones projection below is an element of the level below
times that projection. -/
theorem exists_mul_e_eq {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {w : B} (hw : w ∈ T (k + 2)) :
    ∃ z ∈ T (k + 1), w * e (k + 1) = z * e (k + 1) := by
  obtain ⟨m, x, y, hx, hy, rfl⟩ := h.exists_sum_mul_e_mul_eq k hw
  choose y' hy' _ hye using fun i => h.e_mul_mul_e k (y i) (hy i)
  refine ⟨∑ i, x i * y' i, sum_mem fun i _ => mul_mem (hx i) (h.mono k (hy' i)), ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (x i), mul_assoc (x i), mul_assoc (x i), hye i]

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {γ : G →* (B ≃⋆ₐ[ℂ] B)}
  (h : IsAlgebraicJonesTower T e tr) (hT : ∀ g k, ∀ x ∈ T k, γ g x ∈ T k)
  (he : ∀ g k, γ g (e k) = e k) (htr : ∀ g x, tr (γ g x) = tr x)
  {ι : Type*} [Fintype ι] {a b : ι → B} (ha : ∀ i, a i ∈ T 1 ⊓ fixedPoints γ)
  (hb : ∀ i, b i ∈ T 1 ⊓ fixedPoints γ) (hab : ∑ i, a i * e 1 * b i = 1)

include h he ha hb hab in
/-- A dual basis of fixed elements at the first level gives one at every level. -/
theorem exists_fixed_basis (k : ℕ) : ∃ a' b' : ι → B,
    (∀ i, a' i ∈ T (k + 1) ⊓ fixedPoints γ) ∧ (∀ i, b' i ∈ T (k + 1) ⊓ fixedPoints γ) ∧
      ∑ i, a' i * e (k + 1) * b' i = 1 := by
  induction k with
  | zero => exact ⟨a, b, ha, hb, hab⟩
  | succ k ih =>
    obtain ⟨a', b', ha', hb', hab'⟩ := ih
    have heF : e (k + 1) ∈ fixedPoints γ := mem_fixedPoints.2 fun g => he g (k + 1)
    refine ⟨fun i => a' i * e (k + 1), fun i => (tr (e 1))⁻¹ • (e (k + 1) * b' i),
      fun i => ⟨?_, mul_mem (ha' i).2 heF⟩, fun i => ⟨?_, ?_⟩, ?_⟩
    · exact mul_mem (h.mono _ (ha' i).1) (h.e_mem k)
    · exact (T (k + 2)).smul_mem (mul_mem (h.e_mem k) (h.mono _ (hb' i).1)) _
    · exact (fixedPoints γ).smul_mem (mul_mem heF (hb' i).2) _
    · calc ∑ i, a' i * e (k + 1) * e (k + 2) * ((tr (e 1))⁻¹ • (e (k + 1) * b' i))
          = (tr (e 1))⁻¹ • ∑ i, a' i * (e (k + 1) * e (k + 2) * e (k + 1)) * b' i := by
            simp only [mul_smul_comm, Finset.smul_sum, mul_assoc]
        _ = 1 := by
            simp only [h.e_mul_e_succ_mul_e k, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum,
              smul_smul, inv_mul_cancel₀ h.tau_ne_zero, one_smul, hab']

include h hT he htr ha hb hab in
/-- **The fixed points of the levels form an algebraic Jones tower.** -/
theorem isAlgebraicJonesTower_fixed :
    IsAlgebraicJonesTower (fun k => T k ⊓ fixedPoints γ) e tr := by
  refine ⟨fun k => inf_le_inf_right _ (h.mono k), h.tr_one,
    fun k x hx y hy => h.tr_mul_comm k x hx.1 y hy.1,
    fun k x hx => h.tr_star_mul_self_pos k x hx.1, h.e_zero, h.e_isStarProjection,
    fun k x hx => ?_, fun k => le_antisymm ?_ ?_, fun k x hx => h.markov k x hx.1⟩
  · obtain ⟨y, hy, hytr, hye⟩ := h.e_mul_mul_e k x hx.1
    refine ⟨y, ⟨hy, fun g => h.eq_of_tr_mul_eq (hT g k y hy) hy fun z hz => ?_⟩,
      fun z hz => hytr z hz.1, hye⟩
    have hz' : γ g (γ g⁻¹ z) = z := by
      rw [← StarAlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, StarAlgEquiv.one_apply]
    calc tr (γ g y * z) = tr (γ g (y * γ g⁻¹ z)) := by rw [map_mul (γ g), hz']
      _ = tr (x * γ g⁻¹ z) := by rw [htr, hytr _ (hT _ k z hz)]
      _ = tr (γ g (x * γ g⁻¹ z)) := (htr _ _).symm
      _ = tr (y * z) := by rw [map_mul (γ g), hz', hx.2 g, hytr z hz]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨mul_mem (mul_mem (h.mono _ hx.1) (h.e_mem k)) (h.mono _ hy.1),
      mul_mem (mul_mem hx.2 (mem_fixedPoints.2 fun g => he g (k + 1))) hy.2⟩
  · intro w hw
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_fixed_basis h he ha hb hab k
    choose z hz hze using fun i => exists_mul_e_eq h k (mul_mem hw.1 (h.mono _ (ha' i).1))
    have hzF : ∀ i, z i ∈ fixedPoints γ := fun i g => by
      refine sub_eq_zero.1 (h.eq_zero_of_mul_e k (sub_mem (hT g _ _ (hz i)) (hz i)) ?_)
      have e1 := congrArg (γ g) (hze i)
      rw [map_mul, map_mul, map_mul, he, hw.2 g, (ha' i).2 g] at e1
      rw [sub_mul, ← e1, hze i, sub_self]
    have e1 : w = ∑ i, z i * e (k + 1) * b' i :=
      calc w = w * ∑ i, a' i * e (k + 1) * b' i := by rw [hab', mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← mul_assoc, hze i]
    rw [e1]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span ⟨z i, ⟨hz i, hzF i⟩, b' i, hb' i, rfl⟩

end SmallIndexSubfactors
