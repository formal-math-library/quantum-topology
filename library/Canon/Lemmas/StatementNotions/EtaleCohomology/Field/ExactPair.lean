/-
Operators on a complex of abelian groups, exact against each other.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-!
# The generator and the trace of a finite cyclic group

Let a finite cyclic group with generator `g` act on a complex of abelian groups. If the identity of
every term is a trace, then `g - 1` and the trace `∑ σ` are exact against each other on every term,
and so, by induction, on the cocycles of each degree up to which the complex is exact.

## Main results

* `EtaleCohomology.exact_sub_sum`, `EtaleCohomology.exact_sum_sub`: the terms.
* `EtaleCohomology.exists_cocycle_of_exact`: the cocycles.
-/

namespace StatementNotions.EtaleCohomology

/-- If two operators on a complex of abelian groups are exact against each other in every degree
and on the cocycles of degree `0`, then so they are on the cocycles of each degree up to which the
complex is exact. -/
theorem exists_cocycle_of_exact {A : ℕ → Type*} [∀ i, AddCommGroup (A i)]
    {d : ∀ i, A i →+ A (i + 1)} {u v : ∀ i, AddMonoid.End (A i)}
    (hdu : ∀ i x, d i (u i x) = u (i + 1) (d i x)) (hdv : ∀ i x, d i (v i x) = v (i + 1) (d i x))
    (huv : ∀ i, Function.Exact (u i) (v i)) (hvu : ∀ i, Function.Exact (v i) (u i))
    (hu : ∀ x, d 0 x = 0 → v 0 x = 0 → ∃ y, d 0 y = 0 ∧ u 0 y = x)
    (hv : ∀ x, d 0 x = 0 → u 0 x = 0 → ∃ y, d 0 y = 0 ∧ v 0 y = x) {n : ℕ}
    (hd : ∀ i < n, Function.Exact (d i) (d (i + 1))) :
    ∀ x, d n x = 0 → v n x = 0 → ∃ y, d n y = 0 ∧ u n y = x := by
  induction n generalizing u v with
  | zero => exact hu
  | succ n ih =>
    intro x hx hvx
    obtain ⟨b, rfl⟩ := (hd n n.lt_succ_self x).1 hx
    obtain ⟨c, hc, hcb⟩ := ih hdv hdu hvu huv hv hu (fun i hi => hd i (hi.trans n.lt_succ_self))
      (v n b) (by rw [hdv, hvx]) ((hvu n _).2 ⟨b, rfl⟩)
    obtain ⟨y, hy⟩ := (huv n (b - c)).1 (by rw [map_sub, hcb, sub_self])
    exact ⟨d n y, (hd n n.lt_succ_self _).2 ⟨y, rfl⟩, by rw [← hdu, hy, map_sub, hc, sub_zero]⟩

section Higman

variable {G A : Type*} [Group G] [Fintype G] [AddCommGroup A] {ρ : G →* AddMonoid.End A}
  {g : G} {θ : A →+ A}

/-- A sum over a finite cyclic group. -/
theorem sum_eq_sum_range {M : Type*} [AddCommMonoid M] (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (f : G → M) : ∑ σ, f σ = ∑ i ∈ Finset.range (orderOf g), f (g ^ i) := by
  classical
  rw [← IsCyclic.image_range_orderOf hg, Finset.sum_image fun i hi j hj h =>
    pow_injOn_Iio_orderOf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h]

/-- What a generator fixes is invariant. -/
theorem apply_eq_of_mem_zpowers (hg : ∀ σ, σ ∈ Subgroup.zpowers g) {x : A} (hx : ρ g x = x)
    (σ : G) : ρ σ x = x := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg σ)
  rw [map_pow, AddMonoid.End.coe_pow]
  exact Function.IsFixedPt.iterate hx n

/-- If the identity is a trace, then the invariants of a finite cyclic group are the traces. -/
theorem exact_sum_sub (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hθ : ∀ x, ∑ σ, ρ σ (θ (ρ σ⁻¹ x)) = x) :
    Function.Exact (∑ σ, ρ σ : AddMonoid.End A) (ρ g - 1 : AddMonoid.End A) := fun x => by
  refine ⟨fun hx => ⟨θ x, ?_⟩, ?_⟩
  · have := hθ x
    simp only [apply_eq_of_mem_zpowers hg (sub_eq_zero.1 hx)] at this
    exact (AddMonoidHom.finsetSum_apply _ _ _).trans this
  · rintro ⟨y, rfl⟩
    change ((ρ g - 1) * ∑ σ, ρ σ) y = 0
    rw [sub_mul, one_mul, Finset.mul_sum, Fintype.sum_equiv (Equiv.mulLeft g) (fun σ => ρ g * ρ σ) ρ
      fun σ => (map_mul ρ g σ).symm, sub_self]
    rfl

/-- If the identity is a trace, then the elements of trace `0` of a finite cyclic group with
generator `g` are the values of `g - 1`. -/
theorem exact_sub_sum (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hθ : ∀ x, ∑ σ, ρ σ (θ (ρ σ⁻¹ x)) = x) :
    Function.Exact (ρ g - 1 : AddMonoid.End A) (∑ σ, ρ σ : AddMonoid.End A) := fun x => by
  refine ⟨fun hx => ?_, ?_⟩
  · let F : ℕ → A := fun i => ∑ k ∈ Finset.range i, ρ (g ^ k) x
    let φ : A → ℕ → A := fun y i => ρ (g ^ i) (θ (ρ (g ^ i)⁻¹ y))
    have hF : ∀ i, ρ g (F i) = F (i + 1) - x := fun i => by
      simp only [F, Finset.sum_range_succ', map_sum, pow_succ', map_mul]
      simp
    have hF0 : F (orderOf g) = F 0 := (sum_eq_sum_range hg fun σ => ρ σ x).symm.trans
      ((AddMonoidHom.finsetSum_apply _ _ _).symm.trans hx)
    have h1 : ρ g (∑ i ∈ Finset.range (orderOf g), φ (F i) i) =
        ∑ i ∈ Finset.range (orderOf g), φ (F (i + 1) - x) (i + 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ρ (g ^ (i + 1))⁻¹ (ρ g (F i)) = ρ (g ^ i)⁻¹ (F i) := by
        change (ρ (g ^ (i + 1))⁻¹ * ρ g) (F i) = _
        rw [← map_mul, pow_succ', mul_inv_rev, inv_mul_cancel_right]
      simp only [φ]
      rw [← hF, h2, pow_succ', map_mul]
      rfl
    have h2 := (Finset.sum_range_succ' (fun i => φ (F i - x) i) (orderOf g)).symm.trans
      (Finset.sum_range_succ (fun i => φ (F i - x) i) (orderOf g))
    have h3 : φ (F (orderOf g) - x) (orderOf g) = φ (F 0 - x) 0 := by
      simp only [φ, hF0, pow_orderOf_eq_one, pow_zero]
    rw [h3, add_left_inj] at h2
    have h4 : ∑ i ∈ Finset.range (orderOf g), φ (F i - x) i =
        ∑ i ∈ Finset.range (orderOf g), φ (F i) i - x := by
      conv_rhs => rw [← hθ x, sum_eq_sum_range hg, ← Finset.sum_sub_distrib]
      simp only [φ, map_sub]
    refine ⟨-∑ i ∈ Finset.range (orderOf g), φ (F i) i, ?_⟩
    change ρ g (-_) - -_ = x
    rw [map_neg, h1, h2, h4]
    abel
  · rintro ⟨y, rfl⟩
    change ((∑ σ, ρ σ) * (ρ g - 1)) y = 0
    rw [mul_sub, mul_one, Finset.sum_mul, Fintype.sum_equiv (Equiv.mulRight g)
      (fun σ => ρ σ * ρ g) ρ fun σ => (map_mul ρ σ g).symm, sub_self]
    rfl

end Higman

end StatementNotions.EtaleCohomology
