import Canon.Other.Proofs.Lemmas.Category.Fusion.IntegerDimension.PseudoUnitary
import Canon.Other.Proofs.Lemmas.Category.Fusion.Pivotalization.FPDim
import Canon.Other.Proofs.Lemmas.NumberTheory.InverseSqrtSum

/-!
# Weakly integral fusion categories of given rank have bounded dimension

In a spherical fusion category of integer dimension `D` the multiplicities `m W` of the unit in
the simple objects `W` of the centre give `∑ m W / √(k W) = 1`, with natural numbers
`k W = (D / fpDim W) ^ 2`, at most rank many terms, and `k W = D ^ 2` at the unit. Hence `D` is
bounded by the rank. Pivotalization removes the assumption of a spherical structure.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v u

/-- An integer dimension is a positive natural number. -/
theorem exists_nat_fpDimCategory_eq (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
    (h : IsWeaklyIntegralFusion k C) : ∃ N : ℕ, 0 < N ∧ fpDimCategory k C = N := by
  obtain ⟨n, hn⟩ := h
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have hpos : 0 < fpDimCategory k C := lt_of_lt_of_le
    (Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨SimpleClass.mk (unitClass k C).rep⟩, inferInstance⟩))
    (simpleRank_le_fpDimCategory k)
  rw [hn, Int.cast_pos] at hpos
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  exact ⟨N, by exact_mod_cast hpos, by rw [hn]; norm_cast⟩

/-- A spherical fusion category of integer dimension and of rank at most `T` has dimension at most
`B`, if `B` bounds the natural numbers whose inverse square roots, at most `T` of them, add up
to `1`. -/
theorem fpDimCategory_le_of_spherical {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
    [PivotalCategory C] [IsSpherical C] {T B : ℕ}
    (hB : ∀ l : Multiset ℕ, Multiset.card l ≤ T → (∀ n ∈ l, 0 < n) →
      (l.map fun n : ℕ => (√(n : ℝ))⁻¹).sum = 1 → ∀ n ∈ l, n ≤ B)
    (hT : simpleRank C ≤ T) (h : IsWeaklyIntegralFusion k C) : fpDimCategory k C ≤ B := by
  classical
  obtain ⟨N, hNpos, hN⟩ := exists_nat_fpDimCategory_eq k h
  have hF := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero
    (globalDim_ne_zero_of_charZero k (C := C))
  have hFin := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  have := simple_unit k (C := C)
  have := simple_unit k (C := DrinfeldCenter C)
  choose kW hk using exists_fpDim_sq_mul_eq k hN
  set m : SimpleClass (DrinfeldCenter C) → ℕ := fun W => finrank k (𝟙_ C ⟶ W.rep.1)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hd : ∀ W : SimpleClass (DrinfeldCenter C), 0 < fpDim k W.rep := fun W =>
    one_pos.trans_le (one_le_fpDim_of_simple k W.rep)
  have hsqrt : ∀ W, (√(kW W : ℝ))⁻¹ = fpDim k W.rep / N := fun W => by
    rw [inv_eq_iff_eq_inv, inv_div, Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _)
      (div_nonneg hNR.le (hd W).le), div_pow, ← hk W,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (hd W).ne')]
  let l : Multiset ℕ := Finset.univ.val.bind fun W => Multiset.replicate (m W) (kW W)
  have hcard : Multiset.card l ≤ T := by
    refine le_trans ?_ hT
    rw [← DrinfeldCenter.sum_finrank_unit_sq k, Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_replicate, ← Finset.sum_eq_multiset_sum]
    exact Finset.sum_le_sum fun W _ => Nat.le_self_pow two_ne_zero _
  have hpos : ∀ n ∈ l, 0 < n := fun n hn => by
    obtain ⟨W, -, hW⟩ := Multiset.mem_bind.1 hn
    rw [Multiset.eq_of_mem_replicate hW]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := hk W
    rw [h0, Nat.cast_zero, mul_zero] at this
    exact pow_ne_zero 2 hNR.ne' this.symm
  have hsum : (l.map fun n : ℕ => (√(n : ℝ))⁻¹).sum = 1 := by
    rw [Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, hsqrt,
      ← Finset.sum_eq_multiset_sum, mul_div_assoc', ← Finset.sum_div]
    rw [DrinfeldCenter.sum_finrank_mul_fpDim, hN, fpDim_unit, mul_one, div_self hNR.ne']
  obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ (DrinfeldCenter C))
  set u := SimpleClass.mk (𝟙_ (DrinfeldCenter C))
  have hu : fpDim k u.rep = 1 := (fpDim_congr k e).trans (fpDim_unit k)
  have hmu : m u ≠ 0 := fun h0 => by
    have h1 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 0 :=
      (HomFinrank.finrank_hom_congr (Iso.refl _) ((DrinfeldCenter.forget C).mapIso e).symm).trans h0
    exact one_ne_zero (IsFusionCategory.finrank_end_unit.symm.trans h1)
  have hmem : kW u ∈ l := Multiset.mem_bind.2
    ⟨u, Finset.mem_univ u, Multiset.mem_replicate.2 ⟨hmu, rfl⟩⟩
  have hle : (kW u : ℝ) ≤ B := Nat.cast_le.2 (hB l hcard hpos hsum _ hmem)
  have hku := hk u
  rw [hu, one_pow, one_mul] at hku
  rw [hN]
  refine le_trans ?_ (hku ▸ hle)
  exact le_self_pow₀ (Nat.one_le_cast.2 hNpos) two_ne_zero

/-- For each rank there is a bound on the Frobenius–Perron dimension of a weakly integral fusion
category of that rank. -/
theorem exists_bound_fpDimCategory (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (r : ℕ) :
    ∃ B : ℝ, ∀ C : FusionCat.{w, v, u} k, simpleRank C.carrier = r →
      IsWeaklyIntegralFusion k C.carrier → fpDimCategory k C.carrier ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_of_sum_inv_sqrt_eq (2 * r) 1 one_pos
  refine ⟨(B : ℝ) / 2, fun C hr hw => ?_⟩
  rw [le_div_iff₀ two_pos, mul_comm, ← Pivotalization.fpDimCategory_eq (k := k) (C := C.carrier)]
  obtain ⟨n, hn⟩ := hw
  exact fpDimCategory_le_of_spherical hB (by rw [Pivotalization.simpleRank_eq, hr])
    ⟨2 * n, by rw [Pivotalization.fpDimCategory_eq, hn]; push_cast; rfl⟩

end Canon
