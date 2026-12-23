/-
Orbit sums over the Weyl group from characters with invariant multiplicities.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.RootSystem.Alcove
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Orbit sums over the Weyl group

Let `C` be a Cartan datum of finite type, and `m ν μ` a family of multiplicities, for dominant
weights `ν`, such as the dimensions of the weight spaces of modules of highest weight `ν`:
invariant under the Weyl group in `μ`, with `m ν ν = 1` and all weights `μ` of `ν` below `ν`.
For a function `e` on the weight lattice with values in a field of characteristic zero, the
sums `∑ μ, m ν μ * e μ` over all dominant `ν` determine the orbit sums `∑ w, e (w μ)` of `e`
over the Weyl group (`IsFiniteType.finsum_weylGroup_eq_of_forall_finsum_eq`): the sum for `ν`
is a combination of the orbit sums of the dominant weights below `ν`, in which the orbit sum of
`ν` has a nonzero coefficient, and every weight is conjugate to a dominant one.

Two dominant weights that are conjugate under the Weyl group are equal
(`IsFiniteType.apply_eq_of_isDominant`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- Two dominant weights of a datum of finite type that are conjugate under the Weyl group are
equal. -/
theorem IsFiniteType.apply_eq_of_isDominant (hC : C.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {x : I → ℤ} (hx : C.IsDominant x)
    (hwx : C.IsDominant (w x)) : w x = x := by
  obtain ⟨μ, hμ, h1⟩ := hC.weylLowers x hx w hw
  obtain ⟨μ', hμ', h2⟩ := hC.weylLowers (w x) hwx w⁻¹ (inv_mem hw)
  have h3 : w⁻¹ (w x) = x := w.symm_apply_apply x
  have h4 : C.toWeight (μ + μ') = C.toWeight 0 := by
    rw [toWeight_add, toWeight_zero]
    rw [h3, h1] at h2
    linear_combination h2
  have h5 : μ + μ' = 0 := hC.toWeight_injective h4
  have hμ0 : μ = 0 := by
    funext i
    have h6 := hμ i
    have h7 := hμ' i
    have h8 := congrFun h5 i
    simp only [Pi.add_apply, Pi.zero_apply] at h6 h7 h8
    simp only [Pi.zero_apply]
    omega
  rw [h1, hμ0, toWeight_zero, sub_zero]

omit [Fintype I] in
/-- The orbit sum of a function on the weight lattice over the Weyl group is invariant under the
Weyl group. -/
theorem finsum_weylGroup_apply {M : Type*} [AddCommMonoid M] (e : (I → ℤ) → M)
    {w₀ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw₀ : w₀ ∈ C.weylGroup) (μ : I → ℤ) :
    ∑ᶠ w : C.weylGroup, e (w.1 (w₀ μ)) = ∑ᶠ w : C.weylGroup, e (w.1 μ) :=
  finsum_comp_equiv (Equiv.mulRight (⟨w₀, hw₀⟩ : C.weylGroup))
    (f := fun w : C.weylGroup => e (w.1 μ))

/-- **Orbit sums from characters.**  Let `m ν μ` be multiplicities of the weights `μ` for the
dominant weights `ν` of a datum of finite type: finitely many for each `ν`, invariant under the
Weyl group, with `m ν ν = 1` and `μ` below `ν` whenever `m ν μ ≠ 0`.  If two functions `e`, `e'`
on the weight lattice with values in a field of characteristic zero have the same sums
`∑ μ, m ν μ * e μ` for all dominant `ν`, then they have the same orbit sums over the Weyl
group. -/
theorem IsFiniteType.finsum_weylGroup_eq_of_forall_finsum_eq {k : Type*} [Field k] [CharZero k]
    (hC : C.IsFiniteType) (m : (I → ℤ) → (I → ℤ) → ℕ)
    (hfin : ∀ ν, C.IsDominant ν → {μ | m ν μ ≠ 0}.Finite)
    (hinv : ∀ ν, C.IsDominant ν → ∀ w ∈ C.weylGroup, ∀ μ, m ν (w μ) = m ν μ)
    (hself : ∀ ν, C.IsDominant ν → m ν ν = 1)
    (hle : ∀ ν, C.IsDominant ν → ∀ μ, m ν μ ≠ 0 → ∃ β : I → ℤ, 0 ≤ β ∧ μ = ν - C.toWeight β)
    (e e' : (I → ℤ) → k)
    (h : ∀ ν, C.IsDominant ν → ∑ᶠ μ, (m ν μ : k) * e μ = ∑ᶠ μ, (m ν μ : k) * e' μ)
    (μ : I → ℤ) :
    ∑ᶠ w : C.weylGroup, e (w.1 μ) = ∑ᶠ w : C.weylGroup, e' (w.1 μ) := by
  classical
  have := hC.finite_weylGroup
  have := Fintype.ofFinite C.weylGroup
  -- the sum for `ν`, multiplied by the order of the Weyl group, in terms of orbit sums
  have hΦ : ∀ (f : (I → ℤ) → k) (ν : I → ℤ) (hν : C.IsDominant ν),
      ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * ∑ᶠ w : C.weylGroup, f (w.1 μ) =
        (Fintype.card C.weylGroup : k) * ∑ᶠ μ, (m ν μ : k) * f μ := by
    intro f ν hν
    have hsupp : ∑ᶠ μ, (m ν μ : k) * f μ = ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * f μ := by
      refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h0
      refine hμ ?_
      show (m ν μ : k) * f μ = 0
      rw [h0, Nat.cast_zero, zero_mul]
    have key : ∀ w : C.weylGroup, ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * f (w.1 μ) =
        ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * f μ := fun w =>
      Finset.sum_equiv w.1.toEquiv (fun μ => by
        rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        show m ν μ ≠ 0 ↔ m ν (w.1 μ) ≠ 0
        rw [hinv ν hν w.1 w.2 μ])
        (fun μ _ => by rw [show w.1.toEquiv μ = w.1 μ from rfl, hinv ν hν w.1 w.2 μ])
    calc ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * ∑ᶠ w : C.weylGroup, f (w.1 μ)
        = ∑ μ ∈ (hfin ν hν).toFinset, ∑ w : C.weylGroup, (m ν μ : k) * f (w.1 μ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
      _ = ∑ w : C.weylGroup, ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * f (w.1 μ) :=
          Finset.sum_comm
      _ = ∑ _w : C.weylGroup, ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) * f μ :=
          Finset.sum_congr rfl fun w _ => key w
      _ = (Fintype.card C.weylGroup : k) * ∑ᶠ μ, (m ν μ : k) * f μ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsupp]
  have hρ : ∀ i, 0 < C.toWeight C.twoRho i := fun i => by
    rw [hC.toWeight_twoRho_apply]
    norm_num
  have hρ0 : (0 : I → ℤ) ≤ C.twoRho := fun i => le_trans zero_le_one (hC.one_le_twoRho i)
  -- induction on the height of the dominant weight
  have main : ∀ (n : ℕ) (ν : I → ℤ), C.IsDominant ν → (C.form C.twoRho ν).toNat = n →
      ∑ᶠ w : C.weylGroup, e (w.1 ν) = ∑ᶠ w : C.weylGroup, e' (w.1 ν) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hν hn
      have h1 := hΦ e ν hν
      have h2 := hΦ e' ν hν
      rw [h ν hν, ← h2] at h1
      have h3 : ∑ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) *
          (∑ᶠ w : C.weylGroup, e (w.1 μ) - ∑ᶠ w : C.weylGroup, e' (w.1 μ)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr h1
      have h4 : ∀ μ ∈ (hfin ν hν).toFinset, (m ν μ : k) *
          (∑ᶠ w : C.weylGroup, e (w.1 μ) - ∑ᶠ w : C.weylGroup, e' (w.1 μ)) =
          if ∃ w ∈ C.weylGroup, w μ = ν then (m ν μ : k) *
            (∑ᶠ w : C.weylGroup, e (w.1 ν) - ∑ᶠ w : C.weylGroup, e' (w.1 ν)) else 0 := by
        intro μ hμ
        split_ifs with hex
        · obtain ⟨w, hw, rfl⟩ := hex
          rw [finsum_weylGroup_apply e hw, finsum_weylGroup_apply e' hw]
        · obtain ⟨w, hw, hdom⟩ := hC.exists_weylGroup_apply_nonneg μ
          have hm : m ν (w μ) ≠ 0 := by
            rw [hinv ν hν w hw]
            exact (Set.Finite.mem_toFinset _).mp hμ
          obtain ⟨β, hβ, hβeq⟩ := hle ν hν (w μ) hm
          have hβ0 : β ≠ 0 := by
            rintro rfl
            exact hex ⟨w, hw, by rw [hβeq, toWeight_zero, sub_zero]⟩
          have hpos := C.form_pos hβ hβ0 hρ
          have hnonneg : 0 ≤ C.form C.twoRho (w μ) := C.form_nonneg hρ0 hdom
          have hform : C.form C.twoRho (w μ) =
              C.form C.twoRho ν - C.form β (C.toWeight C.twoRho) := by
            rw [hβeq, form_sub_right, C.form_toWeight_comm C.twoRho β]
          have hlt : (C.form C.twoRho (w μ)).toNat < n := by omega
          have h5 := ih _ hlt (w μ) hdom rfl
          rw [finsum_weylGroup_apply e hw, finsum_weylGroup_apply e' hw] at h5
          rw [h5, sub_self, mul_zero]
      rw [Finset.sum_congr rfl h4, ← Finset.sum_filter, ← Finset.sum_mul] at h3
      have hK : ∑ μ ∈ (hfin ν hν).toFinset with ∃ w ∈ C.weylGroup, w μ = ν, (m ν μ : k) ≠ 0 := by
        rw [← Nat.cast_sum]
        refine Nat.cast_ne_zero.mpr (ne_of_gt (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨ν, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, 1, one_mem _, rfl⟩, ?_⟩))
        · show m ν ν ≠ 0
          rw [hself ν hν]
          exact one_ne_zero
        · rw [hself ν hν]
          exact one_pos
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hK)
  obtain ⟨w, hw, hdom⟩ := hC.exists_weylGroup_apply_nonneg μ
  rw [← finsum_weylGroup_apply e hw μ, ← finsum_weylGroup_apply e' hw μ]
  exact main _ (w μ) hdom rfl

end CartanDatum

end QuantumGroup
