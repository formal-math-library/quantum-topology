/-
The values of the quantum link invariants at the value one of the variable, and the unknot
coloured by the modules of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.QuantumInvariant.Sl2QuantumDim
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.UnknotValue

/-!
# The classical limit of the values of the quantum link invariants

Over the field of rational functions, with the variable `X` for the parameter `s = v ^ (1 / D)`,
every value of the quantum invariant of a coloured framed link
(`QuantumInvariant.IsLinkValue`) takes at `X = 1` the product of the dimensions of the modules
that colour the components.

## Main results

* `QuantumInvariant.IsLinkValue.eval_one`: for a Cartan datum of finite type, the value at
  `X = 1` is the product over the components of the numbers of basis vectors of the blocks of
  their colours, in the sum of highest weight modules in which the value is computed.
* `QuantumInvariant.IsLinkValue.eval_one_typeA_one`: for quantum `sl₂` the value at `X = 1` is
  the product of the `wt c + 1`.
* `QuantumInvariant.isLinkValue_unknot_typeA_one_colour`: the unknot with the framing `0`
  coloured by the module `V_k` of quantum `sl₂` has the value `[k + 1]`.
-/

open QuantumGroup CartanDatum

open scoped Manifold

namespace QuantumInvariant

section Limit

variable {F : Type*} [Field F] [CharZero F]

/-- **The classical limit of the quantum link invariants.**  Over the rational functions, with
the variable for the parameter `s`, a value of the quantum invariant of a coloured framed link
is computed in a sum of highest weight modules containing the colours, and its value at `X = 1`
is the product over the components of the numbers of basis vectors of the blocks of their
colours: the product of the dimensions of the modules `V_(wt c)`. -/
theorem IsLinkValue.eval_one {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (z : RatFunc F)
    (h : IsLinkValue C (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) L wt z) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc F) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ C.index)
        (RootDatum.rootLattice C) →ₐ[RatFunc F] Matrix (Fin N) (Fin N) (RatFunc F))
      (col : Fin N → I → ℤ),
      IsLinkValue.IsHighestWeightSum C (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
        col ∧ (∀ c, ∃ a, col a = wt c) ∧
        RatFunc.eval (RingHom.id F) 1 z = ∏ c, (Fintype.card {a // col a = wt c} : F) := by
  classical
  obtain ⟨-, n, w, e, ⟨f, L₀, hf, -, he, -⟩, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩ := h
  refine ⟨N, ρ, col, hρ, hcol, ?_⟩
  have hinj : Function.Injective e := by
    intro c c' hcc
    rw [he c, he c'] at hcc
    have h1 : (Braid.strandPerm w).SameCycle (f c) (f c') := Quotient.exact hcc
    obtain ⟨c₀, -, huniq⟩ := hf.1 (f c')
    exact (huniq c h1).trans (huniq c' (Equiv.Perm.SameCycle.refl _ _)).symm
  have hsurj : Function.Surjective e := by
    intro k
    obtain ⟨k, rfl⟩ := Quotient.exists_rep k
    obtain ⟨c, hc, -⟩ := hf.1 k
    exact ⟨c, (he c).trans (Quotient.sound hc)⟩
  rw [eval_one_braidValue hρ hw₀ w _ fun _ μ => by
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _]
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).prod_comp]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hr : ∀ b : Fin N, RatFunc.eval (RingHom.id F) 1
      (if ∃ c', e c' = Equiv.ofBijective e ⟨hinj, hsurj⟩ c ∧ wt c' = col b then
        (1 : RatFunc F) else 0) = if col b = wt c then (1 : F) else 0 := by
    intro b
    by_cases hb : col b = wt c
    · rw [if_pos ⟨c, rfl, hb.symm⟩, if_pos hb, RatFunc.eval_one]
    · rw [if_neg, if_neg hb, RatFunc.eval_zero]
      rintro ⟨c', hc', hw⟩
      exact hb ((hinj hc') ▸ hw.symm)
  rw [Finset.sum_congr rfl fun b _ => hr b, Finset.sum_boole, Fintype.card_subtype]

/-- **The classical limit for `sl₂`.**  Over the rational functions, with the variable for the
parameter `s`, every value of the quantum invariant of a framed link whose components are
coloured by the modules `V_(wt c)` of quantum `sl₂` takes at `X = 1` the value
`∏ c, (wt c + 1)`, the product of the dimensions of the modules. -/
theorem IsLinkValue.eval_one_typeA_one {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → Fin 1 → ℤ) (z : RatFunc F)
    (h : IsLinkValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) L wt z) :
    RatFunc.eval (RingHom.id F) 1 z = ∏ c, ((wt c 0 : F) + 1) := by
  obtain ⟨N, ρ, col, hρ, hcol, hz⟩ := IsLinkValue.eval_one (typeA 1) L wt z h
  rw [hz]
  refine Finset.prod_congr rfl fun c _ => ?_
  obtain ⟨a, ha⟩ := hcol c
  have hcard := hρ.card_sl2 not_isOfFinOrder_ratFuncX a
  have h0 : 0 ≤ col a 0 :=
    hρ.nonneg (pow_index_typeA_one_pow_ne_one not_isOfFinOrder_ratFuncX) a 0
  rw [ha] at hcard h0
  rw [hcard, Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg h0]

end Limit

/-- The unknot with the framing `0` coloured by the module `V_k` of quantum `sl₂`, of dimension
`k + 1`, has the value `v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k` with `v = s ^ 2`: the quantum
integer `[k + 1]`, the quantum dimension of the module. -/
theorem isLinkValue_unknot_typeA_one_colour {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) (k : ℕ) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => (k : ℤ))
      (∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K)) := by
  classical
  obtain ⟨N, ρ, col, hρ, hrange, -⟩ := exists_isHighestWeightSum_sl2_range s hs (k + 1)
  have hmem : (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ Set.range col := by
    rw [hrange]
    exact ⟨Int.natCast_nonneg k, by push_cast; omega⟩
  obtain ⟨a, ha⟩ := hmem
  refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, N, ρ, col, hρ, fun _ => ⟨a, ha⟩, w₀, hw₀, ?_⟩
  rw [braidValue_nil_one]
  have h1 := hρ.sum_K_neg_twoRho_sl2 hs a
  rw [ha] at h1
  simp only [Int.toNat_natCast] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : (fun _ => (k : ℤ) : Fin 1 → ℤ) = col b
  · rw [if_pos hb, if_pos ⟨0, rfl, hb⟩, one_mul]
  · rw [if_neg hb, if_neg, zero_mul]
    rintro ⟨c, -, hc⟩
    exact hb hc

end QuantumInvariant
