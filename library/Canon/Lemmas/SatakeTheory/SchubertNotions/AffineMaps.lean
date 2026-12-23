/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SemidirectWeights
import Canon.Lemmas.SatakeTheory.SchubertNotions.FixedPoints

/-!
# The Satake category of the group of affine maps of the line

The group of the affine maps `z ↦ t z + x` of the line is its own Borel subgroup, and not reductive.
Its arcs fix the point of `t⁻¹`, so there is an object `IC_l` with `l = -1` of the Satake category,
though `l` is not dominant.  It is no sum of objects `IC_m` with `m` dominant, as the lattices of the
loops in their orbits lie in `Λ₀`.

## Main results

* `SatakeTheory.AffineMaps.exists_not_isSumOfIntersectionCohomology`: the object that is no sum.
-/

noncomputable section

open HopfAlgebra.SemidirectWeights HopfAlgebra LanglandsStatement AlgebraicGeometry WithConv
open scoped TensorProduct

namespace SatakeTheory.AffineMaps

variable (k : Type) [Field k]

/-- The functions on the group of the affine maps of the line. -/
abbrev Functions := CoordRing k fun _ : Fin 1 => 1

/-- The affine maps `z ↦ t z + x` of the line, as the matrices with lower row `0, 1`. -/
def standard : MatrixRealisation k (Functions k) where
  count := 1
  size _ := 2
  coeff _ := ![![tpow 1, x 0], ![0, 1]]
  isComatrix _ := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, comul_tpow, comul_x, add_comm, Algebra.TensorProduct.one_def]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [counit_tpow, counit_x]
  generates := by
    suffices h : ∀ S : Subalgebra k (Functions k), tpow 1 ∈ S → tpow (-1) ∈ S → x 0 ∈ S →
        S = ⊤ from h _
      (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2
        ⟨0, Or.inl rfl⟩⟩⟩))
      (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2
        ⟨0, Or.inr (antipode_tpow 1).symm⟩⟩⟩))
      (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2
        ⟨1, Or.inl rfl⟩⟩⟩))
    intro S h1 h2 h3
    have hp : ∀ n : ℕ, (tpow n : Functions k) ∈ S ∧ (tpow (-n : ℤ) : Functions k) ∈ S := fun n => by
      induction n with
      | zero => simp [tpow_zero, S.one_mem]
      | succ n ih =>
        rw [Nat.cast_succ, neg_add, tpow_add, tpow_add]
        exact ⟨S.mul_mem ih.1 h1, S.mul_mem ih.2 h2⟩
    rw [eq_top_iff, ← adjoin_eq_top (k := k) (w := fun _ : Fin 1 => 1)]
    refine Algebra.adjoin_le ?_
    rintro _ (⟨m, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
      exacts [(hp n).1, (hp n).2]
    · obtain rfl := Subsingleton.elim i 0
      exact h3

variable [IsAlgClosed k] [CharZero k]

/-- The group as its own Borel subgroup. -/
abbrev borel : BorelTorus k (Functions k) ℤ :=
  borelTorus k fun _ => one_ne_zero

/-- The dominant cocharacters are the non-negative ones. -/
theorem isDominant_iff (l : ℤ →+ ℤ) : (borel k).IsDominant l ↔ 0 ≤ l 1 := by
  rw [BorelTorus.IsDominant, positiveRoots_eq]
  simp

/-- The loop `t^l`. -/
theorem loopPoint_apply (l : ℤ →+ ℤ) :
    ((borel k).loopPoint l).val.ofConv (tpow 1) = HahnSeries.single (l 1) 1 ∧
      ((borel k).loopPoint l).val.ofConv (x 0) = 0 := by
  constructor
  · change LaurentPolynomial.toLaurentSeriesAlgHom k (AddMonoidAlgebra.mapDomainBialgHom k l
      (torusAlgHom k (fun _ : Fin 1 => 1) (tpow 1))) = _
    rw [torusAlgHom_tpow]
    refine (congrArg (LaurentPolynomial.toLaurentSeriesAlgHom k)
      (AddMonoidAlgebra.mapDomain_single (f := l))).trans ?_
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def,
      map_one, one_mul]
    rfl
  · change LaurentPolynomial.toLaurentSeriesAlgHom k (AddMonoidAlgebra.mapDomainBialgHom k l
      (torusAlgHom k (fun _ : Fin 1 => 1) (x 0))) = _
    rw [torusAlgHom_x, map_zero, map_zero]

omit [IsAlgClosed k] [CharZero k] in
/-- Two loops with the same values on `t` and `x` are equal. -/
theorem loop_ext {g g' : LoopGroup k (Functions k) k}
    (h : g.val.ofConv (tpow 1) = g'.val.ofConv (tpow 1)) (h' : g.val.ofConv (x 0) = g'.val.ofConv (x 0)) :
    g = g' :=
  Units.ext (WithConv.ofConv_injective (algHom_ext h fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact h'))

/-- The arcs fix the point of `t^l` when `l` is not positive. -/
theorem exists_arc_mul {l : ℤ →+ ℤ} (hl : l 1 ≤ 0) (h : ArcGroup k (Functions k) k) :
    ∃ h', ArcGroup.toLoopGroup k (Functions k) k h * (borel k).loopPoint l =
      (borel k).loopPoint l * ArcGroup.toLoopGroup k (Functions k) k h' := by
  let f := h.val.ofConv
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hl)
  refine ⟨Points.ofAlgHom k _ (lift (Units.map (f : Functions k →* PowerSeries k) tUnit)
    fun _ => PowerSeries.X ^ n * f (x 0)), loop_ext k ?_ ?_⟩
  · rw [Units.val_mul, Units.val_mul, mul_apply_tpow, mul_apply_tpow, mul_comm]
    refine congrArg (_ * ·) (congrArg (LaurentSeries.ofPowerSeriesAlgHom k k) ?_)
    exact ((lift_tpow _ _ 1).trans (by rw [zpow_one]; rfl)).symm
  · rw [Units.val_mul, Units.val_mul, mul_apply_x, mul_apply_x, (loopPoint_apply k l).2, mul_zero,
      add_zero, zero_add, (loopPoint_apply k l).1]
    change LaurentSeries.ofPowerSeriesAlgHom k k (f (x 0)) = HahnSeries.single (l 1) 1 *
      LaurentSeries.ofPowerSeriesAlgHom k k (lift _ _ (x 0))
    rw [lift_x, map_mul, show LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X ^ n) =
      HahnSeries.single (n : ℤ) 1 from HahnSeries.ofPowerSeries_X_pow n, ← mul_assoc,
      HahnSeries.single_mul_single, show l 1 + n = 0 by omega, mul_one]
    exact (one_mul _).symm

/-- The matrices of the loops in the orbit of `t^l` are integral when `l` is not negative. -/
theorem coeff_matrix_eq_zero {l : ℤ →+ ℤ} (hl : 0 ≤ l 1) {g : LoopGroup k (Functions k) k}
    (hg : loopQuotientPoint k (Functions k) (CommAlgCat.of k k) g ∈ (borel k).arcOrbit l)
    (a b : Fin 2) {i : ℤ} (hi : i < 0) : ((standard k).matrix g (0 : Fin 1) a b).coeff i = 0 := by
  suffices h : ∃ f, LaurentSeries.ofPowerSeriesAlgHom k k f = (standard k).matrix g (0 : Fin 1) a b by
    obtain ⟨f, hf⟩ := h
    rw [← hf]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos hi)
  obtain ⟨h, hh⟩ := hg
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hh
  rw [eq_inv_mul_iff_mul_eq] at hc
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hl
  have h1 := loopPoint_apply k l
  have hX : HahnSeries.single (l 1) (1 : k) =
      LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X ^ n) :=
    (congrArg (HahnSeries.single · 1) hn).trans (HahnSeries.ofPowerSeries_X_pow n).symm
  have ht : g.val.ofConv (tpow 1) = LaurentSeries.ofPowerSeriesAlgHom k k
      (h.val.ofConv (tpow 1) * PowerSeries.X ^ n * c.val.ofConv (tpow 1)) := by
    rw [← hc, Units.val_mul, Units.val_mul, mul_apply_tpow, mul_apply_tpow, h1.1, hX, map_mul,
      map_mul]
    rfl
  have hx : g.val.ofConv (x 0) = LaurentSeries.ofPowerSeriesAlgHom k k
      (h.val.ofConv (x 0) + h.val.ofConv (tpow 1) * PowerSeries.X ^ n * c.val.ofConv (x 0)) := by
    rw [← hc, Units.val_mul, Units.val_mul, mul_apply_x, mul_apply_x, mul_apply_tpow, h1.1, h1.2,
      hX, mul_zero, add_zero, map_add, map_mul, map_mul]
    rfl
  fin_cases a <;> fin_cases b
  exacts [⟨_, ht.symm⟩, ⟨_, hx.symm⟩, ⟨0, (map_zero _).trans (map_zero g.val.ofConv).symm⟩,
    ⟨1, (map_one _).trans (map_one g.val.ofConv).symm⟩]

/-- The lattices of the loops with integral matrices are smaller than that of `t⁻¹`. -/
theorem finrank_window_lt {l : ℤ →+ ℤ} (hl : l 1 = -1) {n : ℕ} (hn : 1 ≤ n)
    {g : LoopGroup k (Functions k) k}
    (hg : ∀ a b i, i < 0 → ((standard k).matrix g (0 : Fin 1) a b).coeff i = 0) :
    Module.finrank k ((standard k).window n g (0 : Fin 1)) <
      Module.finrank k ((standard k).window n ((borel k).loopPoint l) (0 : Fin 1)) := by
  let W : Submodule k ((standard k).Slots (0 : Fin 1) n → k) :=
    ⨅ p : {p : (standard k).Slots (0 : Fin 1) n // p.down.2.1 < n}, LinearMap.ker (LinearMap.proj p.1)
  have hgW : (standard k).window n g (0 : Fin 1) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, i⟩, rfl⟩
    refine Submodule.mem_iInf _ |>.2 fun p => hg _ _ _ ?_
    have := p.2
    omega
  refine (Submodule.finrank_mono hgW).trans_lt (Submodule.finrank_lt_finrank_of_lt ?_)
  have h0 : ∀ s : Fin (2 * n), n ≤ s.1 + 1 →
      Pi.single (⟨((0 : Fin 2), s)⟩ : (standard k).Slots (0 : Fin 1) n) 1 ∈
        (standard k).window n ((borel k).loopPoint l) (0 : Fin 1) := fun s hs => by
    refine Submodule.subset_span ⟨((0 : Fin 2), s.1 + 1 - n), funext fun ⟨a, s'⟩ => ?_⟩
    rw [Pi.single_apply]
    fin_cases a
    · change (((borel k).loopPoint l).val.ofConv (tpow 1)).coeff
        ((s'.1 : ℤ) - n - (s.1 + 1 - n : ℕ)) = _
      rw [(loopPoint_apply k l).1, hl]
      by_cases h : s' = s
      · refine Eq.trans ?_ (if_pos (congrArg (fun s => ULift.up ((0 : Fin 2), s)) h)).symm
        rw [h, show (s.1 : ℤ) - n - (s.1 + 1 - n : ℕ) = -1 by omega]
        exact HahnSeries.coeff_single_same _ _
      · have := Fin.val_ne_of_ne h
        rw [if_neg fun e => h (congrArg (fun p => p.down.2) e)]
        exact HahnSeries.coeff_single_of_ne (by omega)
    · change (((borel k).loopPoint l).val.ofConv 0).coeff _ = _
      rw [map_zero, HahnSeries.coeff_zero,
        if_neg fun e => absurd (congrArg (fun p => p.down.1) e) (by decide : (1 : Fin 2) ≠ 0)]
  have h1 : ∀ s : Fin (2 * n), n ≤ s.1 →
      Pi.single (⟨((1 : Fin 2), s)⟩ : (standard k).Slots (0 : Fin 1) n) 1 ∈
        (standard k).window n ((borel k).loopPoint l) (0 : Fin 1) := fun s hs => by
    refine Submodule.subset_span ⟨((1 : Fin 2), s.1 - n), funext fun ⟨a, s'⟩ => ?_⟩
    rw [Pi.single_apply]
    fin_cases a
    · change (((borel k).loopPoint l).val.ofConv (x 0)).coeff _ = _
      rw [(loopPoint_apply k l).2, HahnSeries.coeff_zero,
        if_neg fun e => absurd (congrArg (fun p => p.down.1) e) (by decide : (0 : Fin 2) ≠ 1)]
    · change (((borel k).loopPoint l).val.ofConv 1).coeff ((s'.1 : ℤ) - n - (s.1 - n : ℕ)) = _
      rw [map_one]
      by_cases h : s' = s
      · refine Eq.trans ?_ (if_pos (congrArg (fun s => ULift.up ((1 : Fin 2), s)) h)).symm
        rw [h, show (s.1 : ℤ) - n - (s.1 - n : ℕ) = 0 by omega]
        exact HahnSeries.coeff_single_same _ _
      · have := Fin.val_ne_of_ne h
        rw [if_neg fun e => h (congrArg (fun p => p.down.2) e)]
        exact HahnSeries.coeff_single_of_ne (by omega)
  refine lt_of_le_of_ne (fun v hv => ?_) fun h => ?_
  · have hv' : ∀ p : (standard k).Slots (0 : Fin 1) n, p.down.2.1 < n → v p = 0 := fun p hp =>
      (Submodule.mem_iInf _).1 hv ⟨p, hp⟩
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hp : p.down.2.1 < n
    · rw [hv' p hp, Pi.single_zero]
      exact Submodule.zero_mem _
    · rw [show Pi.single p (v p) = v p • Pi.single p (1 : k) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨a, s⟩ := p
      fin_cases a
      exacts [h0 s (by simp only at hp; omega), h1 s (by simp only at hp; omega)]
  · have hmem : Pi.single (⟨((0 : Fin 2), ⟨n - 1, by omega⟩)⟩ : (standard k).Slots (0 : Fin 1) n)
        (1 : k) ∈ W := h ▸ h0 _ (by simp only; omega)
    have := (Submodule.mem_iInf _).1 hmem ⟨⟨((0 : Fin 2), ⟨n - 1, by omega⟩)⟩, by simp only; omega⟩
    simp at this

/-- **The object `IC_l` with `l = -1` is no sum of objects `IC_m` with `m` dominant.** -/
theorem exists_not_isSumOfIntersectionCohomology :
    ∃ A : (standard k).SatakeCategory (borel k),
      (standard k).IsIntersectionCohomologySystem (borel k) (-AddMonoidHom.id ℤ) A ∧
        ¬ (standard k).IsSumOfIntersectionCohomology (borel k) A := by
  let l : ℤ →+ ℤ := -AddMonoidHom.id ℤ
  have hl : l 1 = -1 := rfl
  have hfix := exists_arc_mul k (l := l) (by omega)
  obtain ⟨A, hA⟩ := exists_isIntersectionCohomologySystem_of_fixed (standard k) (borel k) hfix
  refine ⟨A, hA, not_isSumOfIntersectionCohomology (N := 1) (standard k) (borel k) hfix hA
    fun m hm n hn => ?_⟩
  exact loopClosedPoint_notMem_closure (standard k) (j := (0 : Fin 1)) fun g hg =>
    (finrank_window_lt k hl hn fun a b i hi =>
      coeff_matrix_eq_zero k ((isDominant_iff k m).1 hm) hg.2 a b hi).ne

end SatakeTheory.AffineMaps

end
