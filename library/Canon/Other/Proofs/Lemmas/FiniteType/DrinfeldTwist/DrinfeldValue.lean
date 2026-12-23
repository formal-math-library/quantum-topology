import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.QuasiHopf
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Linearised
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal

/-!
# The value of a Drinfeld series at an invariant tensor is a hexagon pair

The chords between strands go to the placements of a symmetric invariant tensor `t`, which
satisfy the infinitesimal braid relations. So the relations of a Drinfeld series in completed
horizontal chord diagrams become those of `Φ(ℏt₁₂, ℏt₂₃)` with `exp (ℏt/2)`; the first hexagon is
the mirror image of the second by skew symmetry.

## Main statements

* `Canon.FiniteType.IsDrinfeldSeries.exists_isHexagonPair`: the hexagon pair.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower GradedCompletion HorizontalChordAlgebra

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}
  {m n : ℕ}

namespace EnvelopingPower

/-- The ends of a placed tensor exchanged, for a symmetric tensor. -/
theorem placeTwo_symm (ht : IsQuasitriangularTensor t) {i j : Fin n} (hij : i ≠ j) :
    placeTwo (k := k) i j t = placeTwo j i t := by
  conv_lhs => rw [← ht.symm, placeTwo_comm_apply hij]

/-- An invariant tensor in two legs is an invariant element. -/
theorem isInvariant_placeTwo_zero_one (ht : IsQuasitriangularTensor t) :
    IsInvariant (placeTwo (k := k) (0 : Fin 2) 1 t) := fun x ↦ by
  have key : ∀ s : g ⊗[k] g, (leg (k := k) (0 : Fin 2) x + leg 1 x) * placeTwo 0 1 s -
      placeTwo 0 1 s * (leg 0 x + leg 1 x) = placeTwo 0 1 ⁅x, s⁆ := fun s ↦ by
    induction s with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, lie_add, ← ha, ← hb, mul_add, add_mul]
      abel
    | tmul y z =>
      simp only [TensorProduct.LieModule.lie_tmul_right, map_add, placeTwo_tmul, LieHom.map_lie,
        LieRing.of_associative_ring_bracket]
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
      rw [← mul_assoc (leg 1 x) (leg 0 y), (commute_leg (show (1 : Fin 2) ≠ 0 by decide) x y).eq,
        mul_assoc, (commute_leg (show (1 : Fin 2) ≠ 0 by decide) z x).eq]
      abel
  rw [Fin.sum_univ_two]
  exact sub_eq_zero.1 (by rw [key, ht.invariant, map_zero])

/-- The map of legs that places two legs at `i` and `j`. -/
abbrev placing (i j : Fin n) : Fin n → Option (Fin 2) :=
  fun l ↦ if l = i then some 0 else if l = j then some 1 else none

/-- Placing a tensor in two legs is a map of legs. -/
theorem legMap_placing {i j : Fin n} (hij : i ≠ j) (s : g ⊗[k] g) :
    legMap (placing i j) (placeTwo (k := k) 0 1 s) = placeTwo i j s := by
  induction s with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [placeTwo_tmul, placeTwo_tmul, map_mul, legMap_apply_leg, legMap_apply_leg,
      show Finset.univ.filter (fun l ↦ placing i j l = some 0) = {i} by
        ext l; simp only [placing, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]; split_ifs <;> simp_all,
      show Finset.univ.filter (fun l ↦ placing i j l = some 1) = {j} by
        ext l; simp only [placing, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]; split_ifs <;> simp_all,
      Finset.sum_singleton, Finset.sum_singleton]

/-- Placements of an invariant tensor are invariant. -/
theorem isInvariant_placeTwo_of_ne (ht : IsQuasitriangularTensor t) {i j : Fin n} (hij : i ≠ j) :
    IsInvariant (placeTwo (k := k) i j t) :=
  legMap_placing hij t ▸ (isInvariant_placeTwo_zero_one ht).legMap _

/-- A placed invariant tensor commutes with the sum of its two legs. -/
theorem commute_placeTwo_leg_add (ht : IsQuasitriangularTensor t) {i j : Fin n} (hij : i ≠ j)
    (x : g) : Commute (placeTwo i j t) (leg (k := k) i x + leg j x) := by
  have e : ∑ l ∈ ({i, j} : Finset (Fin n)), leg (k := k) l x = leg i x + leg j x :=
    Finset.sum_pair hij
  rw [← legMap_placing hij t, ← e]
  refine ((isInvariant_placeTwo_zero_one ht).commute_sum_leg _ _ (fun l hl ↦ ?_) x).symm
  simp only [placing, Finset.mem_insert, Finset.mem_singleton] at hl ⊢
  split_ifs at hl with h₁ h₂ <;> simp_all

/-- A placed tensor commutes with the other legs. -/
theorem commute_placeTwo_leg {i j l : Fin n} (hil : i ≠ l) (hjl : j ≠ l) (s : g ⊗[k] g) (x : g) :
    Commute (placeTwo i j s) (leg (k := k) l x) := by
  induction s with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul y z => exact (commute_leg hil y x).mul_left (commute_leg hjl z x)

/-- The placements of an invariant tensor satisfy the infinitesimal braid relations. -/
theorem isInfinitesimalBraidFamily_placements (ht : IsQuasitriangularTensor t) (n : ℕ) :
    IsInfinitesimalBraidFamily fun i j : Fin n ↦ if i = j then 0 else placeTwo (k := k) i j t where
  symm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp only [if_neg h, if_neg h.symm, placeTwo_symm ht h]
  diag i := if_pos rfl
  disjoint {i j a b} hij hab hia hib hja hjb := by
    simp only [if_neg hij, if_neg hab]
    suffices h : ∀ s, Commute (placeTwo (k := k) i j t) (placeTwo a b s) from h t
    intro s
    induction s with
    | zero => simp
    | add c d hc hd => rw [map_add]; exact hc.add_right hd
    | tmul x y =>
      exact (commute_placeTwo_leg hia hja t x).mul_right (commute_placeTwo_leg hib hjb t y)
  fourTerm {i j l} hij hil hjl := by
    simp only [if_neg hij, if_neg hil, if_neg hjl]
    suffices h : ∀ s, Commute (placeTwo (k := k) i j t) (placeTwo i l s + placeTwo j l s) from h t
    intro s
    induction s with
    | zero => simp
    | add a b ha hb => simpa [add_add_add_comm] using ha.add_right hb
    | tmul x y =>
      rw [placeTwo_tmul, placeTwo_tmul, ← add_mul]
      exact (commute_placeTwo_leg_add ht hij x).mul_right (commute_placeTwo_leg hil hjl t y)

/-- The value of a horizontal chord diagram at an invariant tensor. -/
def chordValue (ht : IsQuasitriangularTensor t) :
    HorizontalChordAlgebra k n →ₐ[k] EnvelopingPower k g n :=
  HorizontalChordAlgebra.lift _ (isInfinitesimalBraidFamily_placements ht n)

theorem chordValue_chord (ht : IsQuasitriangularTensor t) (i j : Fin n) :
    chordValue ht (chord i j : HorizontalChordAlgebra k n) =
      if i = j then 0 else placeTwo i j t :=
  lift_chord _ _ i j

/-- Values of horizontal diagrams are invariant. -/
theorem isInvariant_chordValue (ht : IsQuasitriangularTensor t)
    (a : HorizontalChordAlgebra k n) : IsInvariant (chordValue ht a) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (InfinitesimalBraidRel k n) a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro x
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | grade1 p =>
    obtain ⟨i, j⟩ := p
    change IsInvariant (chordValue ht (chord i j))
    rw [chordValue_chord]
    split_ifs with h
    · exact fun x ↦ Commute.zero_right _
    · exact isInvariant_placeTwo_of_ne ht h
  | mul a b ha hb => exact fun x ↦ by simpa using (ha x).mul_right (hb x)
  | add a b ha hb => exact fun x ↦ by simpa using (ha x).add_right (hb x)

/-- Values commute with the strand maps. -/
theorem chordValue_strandMap (ht : IsQuasitriangularTensor t) (f : Fin n → Option (Fin m))
    (a : HorizontalChordAlgebra k m) :
    chordValue ht (strandMap f a) = legMap f (chordValue ht a) := by
  refine AlgHom.congr_fun (φ₁ := (chordValue ht).comp (strandMap f))
    (φ₂ := (legMap f).comp (chordValue ht)) (HorizontalChordAlgebra.algHom_ext fun i j ↦ ?_) a
  simp only [AlgHom.comp_apply, strandMap_chord, chordValue_chord, blockChord]
  rcases eq_or_ne i j with rfl | hij
  · simp
  simp only [if_neg hij, map_sum, chordValue_chord]
  suffices h : ∀ s, (∑ a with f a = some i, ∑ b with f b = some j,
      if a = b then 0 else placeTwo (k := k) a b s) = legMap f (placeTwo i j s) from h t
  intro s
  induction s with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  | tmul x y =>
    rw [placeTwo_tmul, map_mul, legMap_apply_leg, legMap_apply_leg, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [if_neg, placeTwo_tmul]
    rintro rfl
    exact hij (Option.some_injective _
      ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2))

/-- The value of a completed horizontal diagram, the degree becoming the power of `ℏ`. -/
def chordSeriesValue (ht : IsQuasitriangularTensor t) :
    gradedCompletion (degree k n) →+* PowerSeries (EnvelopingPower k g n) where
  toFun x := PowerSeries.mk fun N ↦ chordValue ht (component N x)
  map_one' := PowerSeries.ext fun N ↦ by
    rw [PowerSeries.coeff_mk, component_one, PowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := PowerSeries.ext fun N ↦ by
    simp [component_mul, PowerSeries.coeff_mul]
  map_zero' := PowerSeries.ext fun N ↦ by simp
  map_add' x y := PowerSeries.ext fun N ↦ by simp

theorem coeff_chordSeriesValue (ht : IsQuasitriangularTensor t)
    (x : gradedCompletion (degree k n)) (N : ℕ) :
    PowerSeries.coeff N (chordSeriesValue ht x) = chordValue ht (component N x) :=
  PowerSeries.coeff_mk N fun N ↦ chordValue ht (component N x)

/-- Values of completed diagrams commute with the strand maps. -/
theorem chordSeriesValue_strandMapSeries (ht : IsQuasitriangularTensor t)
    (f : Fin n → Option (Fin m)) (x : gradedCompletion (degree k m)) :
    chordSeriesValue ht (strandMapSeries f x) = legMapSeries f (chordSeriesValue ht x) :=
  PowerSeries.ext fun N ↦ by
    rw [coeff_chordSeriesValue, coeff_legMapSeries, coeff_chordSeriesValue, strandMapSeries,
      component_map, chordValue_strandMap]

/-- The value of `exp (y/2)` for `y` of degree one. -/
theorem chordSeriesValue_expHalf [Algebra ℚ k] (ht : IsQuasitriangularTensor t)
    (y : gradedCompletion (degree k n)) (hy : component 0 y = 0) (a : HorizontalChordAlgebra k n)
    (ha : ∀ N, component N y = if N = 1 then a else 0) :
    chordSeriesValue ht (expHalf y hy) = BraidedPair.expOf (k := k) (chordValue ht a) := by
  have hp : ∀ l N, component N ((algebraMap ℚ k (1 / 2) • y) ^ l) =
      if N = l then algebraMap ℚ k (1 / 2) ^ l • a ^ l else 0 := fun l ↦ by
    induction l with
    | zero => intro N; simp [component_one]
    | succ l ih =>
      intro N
      rw [pow_succ, component_mul]
      simp only [ih, map_smul, ha]
      rcases eq_or_ne N (l + 1) with rfl | hN
      · rw [if_pos rfl, Finset.sum_eq_single (l, 1)]
        · simp only [if_pos, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ, mul_comm]
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          have : p.1 ≠ l := fun h ↦ hne (Prod.ext h (by omega))
          simp [this]
        · simp
      · rw [if_neg hN]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases h : p.1 = l
        · simp [show p.2 ≠ 1 by omega]
        · simp [h]
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_chordSeriesValue, expHalf, GradedCompletion.exp, component_evalSeries,
    Finset.sum_eq_single N (fun l _ hl ↦ by rw [hp, if_neg (Ne.symm hl), smul_zero]) (by simp),
    hp, if_pos rfl, BraidedPair.expOf, PowerSeries.coeff_mk, PowerSeries.coeff_exp, map_smul,
    map_smul, map_pow, smul_smul, ← map_pow, ← map_mul]
  congr 2
  ring

end EnvelopingPower

variable [Algebra ℚ k]

/-- `exp (ℏt/2)` in other legs. -/
theorem legMapSeries_halfExp (f : Fin n → Option (Fin 2)) (s : g ⊗[k] g) :
    legMapSeries f (halfExp s) =
      BraidedPair.expOf (k := k) (legMap f (placeTwo 0 1 s)) :=
  BraidedPair.map_halfExp f s

/-- `exp (ℏt/2)` is fixed by exchanging the legs. -/
theorem legMapSeries_swap_halfExp (ht : IsQuasitriangularTensor t) :
    legMapSeries ![some 1, some 0] (halfExp t) = halfExp t := by
  have e : legMap ![some (1 : Fin 2), some 0] (placeTwo (k := k) 0 1 t) = placeTwo 0 1 t := by
    rw [show (![some (1 : Fin 2), some 0] : Fin 2 → _) = placing 1 0 by decide,
      legMap_placing (by decide), placeTwo_symm ht (by decide)]
  rw [legMapSeries_halfExp, e]
  rfl

/-- The value of a Drinfeld series at a symmetric invariant tensor, with `exp (ℏt/2)`, is a
hexagon pair. -/
theorem IsDrinfeldSeries.exists_isHexagonPair {Φ : FreeSeries k (Fin 2)} (h : IsDrinfeldSeries Φ)
    (ht : IsQuasitriangularTensor t) :
    ∃ (E : (PowerSeries (EnvelopingPower k g 2))ˣ) (Φt : (PowerSeries (EnvelopingPower k g 3))ˣ),
      E.val = halfExp t ∧ Φt.val = associatorAt t Φ ∧ IsHexagonPair E Φt ∧
        legMapSeries ![some 2, some 1, some 0] Φt.val = Φt⁻¹.val := by
  let v : gradedCompletion (degree k 3) →+* PowerSeries (EnvelopingPower k g 3) :=
    chordSeriesValue ht
  have hΦ : v (onThreeStrands Φ) = associatorAt t Φ := PowerSeries.ext fun N ↦ by
    rw [coeff_chordSeriesValue, component_onThreeStrands, associatorAt, PowerSeries.coeff_mk]
    refine AlgHom.congr_fun (φ₁ := (chordValue ht).comp (FreeAlgebra.lift k _)) ?_ _
    refine FreeAlgebra.hom_ext (funext fun i ↦ ?_)
    fin_cases i <;> simp [chordValue_chord]
  let Φt : (PowerSeries (EnvelopingPower k g 3))ˣ :=
    ⟨associatorAt t Φ, legMapSeries ![some 2, some 1, some 0] (associatorAt t Φ),
      by rw [← hΦ, ← chordSeriesValue_strandMapSeries, ← map_mul, h.skew, map_one],
      by rw [← hΦ, ← chordSeriesValue_strandMapSeries, ← map_mul, h.2.2.1, map_one]⟩
  have hE₀ : PowerSeries.coeff 0 (halfExp t) = 1 := by simp [halfExp]
  let E : (PowerSeries (EnvelopingPower k g 2))ˣ :=
    (PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hE₀]; exact isUnit_one) :
        IsUnit (halfExp t)).unit
  have hEv : E.val = halfExp t := IsUnit.unit_spec _
  have hE : ∀ (f : Fin 3 → Option (Fin 2)) (y : gradedCompletion (degree k 3))
      (hy : component 0 y = 0) (a : HorizontalChordAlgebra k 3)
      (_ : ∀ N, component N y = if N = 1 then a else 0)
      (_ : legMap f (placeTwo (k := k) 0 1 t) = chordValue ht a),
      v (expHalf y hy) = legMapSeries f E.val := fun f y hy a ha e ↦ by
    rw [hEv, legMapSeries_halfExp, e]
    exact chordSeriesValue_expHalf ht y hy a ha
  have hl := BraidedPair.legMap_placeTwo (k := k) t
  have hR13 : v (expHalf (chordSeries 0 2) (by simp [chordSeries])) =
      legMapSeries ![some 0, none, some 1] E.val :=
    hE _ _ _ (chord 0 2) (fun N ↦ by simp [chordSeries, component_of])
      (by rw [hl.2.2.1, chordValue_chord, if_neg (by decide)])
  have hR12 : v (expHalf (chordSeries 0 1) (by simp [chordSeries])) =
      legMapSeries ![some 0, some 1, none] E.val :=
    hE _ _ _ (chord 0 1) (fun N ↦ by simp [chordSeries, component_of])
      (by rw [hl.2.2.2.1, chordValue_chord, if_neg (by decide)])
  have hR2 : v (expHalf (chordSeries 0 1 + chordSeries 0 2) (by simp [chordSeries])) =
      legMapSeries ![some 0, some 1, some 1] E.val :=
    hE _ _ _ (chord 0 1 + chord 0 2)
      (fun N ↦ by simp [chordSeries, component_of]; split_ifs <;> simp_all)
      (by rw [hl.1, map_add, chordValue_chord, chordValue_chord, if_neg (by decide),
        if_neg (by decide)]; exact add_comm _ _)
  have hhex : legMapSeries ![some 2, some 0, some 1] Φt.val *
      legMapSeries ![some 0, some 1, some 1] E.val * Φt.val =
      legMapSeries ![some 0, none, some 1] E.val * legMapSeries ![some 1, some 0, some 2] Φt.val *
        legMapSeries ![some 0, some 1, none] E.val := by
    have e := congrArg v h.hexagon
    simpa only [hexagonLeft, hexagonRight, map_mul, hR2, hR13, hR12, v,
      chordSeriesValue_strandMapSeries, hΦ] using e
  have hsw : legUnit ![some (1 : Fin 2), some 0] E = E :=
    Units.ext (by rw [coe_legUnit, hEv, legMapSeries_swap_halfExp ht])
  have hskew : legUnit ![some 2, some 1, some 0] Φt = Φt⁻¹ := Units.ext rfl
  refine ⟨E, Φt, hEv, rfl, ?_, rfl⟩
  refine
    { invariant := fun N ↦ ?_
      coeff_zero := ?_
      counit := fun i ↦ ?_
      pentagon := ?_
      hexagon := hhex
      invariant_rMatrix := fun N ↦ ?_
      coeff_zero_rMatrix := hEv ▸ hE₀
      counit_rMatrix := fun i ↦ ?_
      hexagon_first := ?_ }
  · change IsInvariant (PowerSeries.coeff N (associatorAt t Φ))
    rw [← hΦ, coeff_chordSeriesValue]
    exact isInvariant_chordValue ht _
  · change PowerSeries.coeff 0 (associatorAt t Φ) = 1
    rw [associatorAt, PowerSeries.coeff_mk, h.isGroupLike.1, map_one]
  · change legMapSeries _ (associatorAt t Φ) = 1
    rw [← hΦ, ← chordSeriesValue_strandMapSeries, deleteStrand_onThreeStrands h i, map_one]
  · change legMapSeries _ (associatorAt t Φ) * legMapSeries _ (associatorAt t Φ) *
        legMapSeries _ (associatorAt t Φ) =
      legMapSeries _ (associatorAt t Φ) * legMapSeries _ (associatorAt t Φ)
    simp only [← hΦ, v, ← chordSeriesValue_strandMapSeries, ← map_mul]
    exact congrArg (chordSeriesValue ht) h.pentagon
  · rw [hEv, halfExp, PowerSeries.coeff_mk]
    exact fun x ↦ ((isInvariant_placeTwo_zero_one ht x).pow_right N).smul_right _
  · rw [hEv, legMapSeries_halfExp]
    have h0 : legMap ![some i] (placeTwo (k := k) (0 : Fin 2) 1 t) = 0 := by
      have : ∀ s : g ⊗[k] g, legMap ![some i] (placeTwo (k := k) (0 : Fin 2) 1 s) = 0 := fun s ↦ by
        induction s with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb, add_zero]
        | tmul x y =>
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simp [legMap, legFibre_apply]
          · simp [legMap, legFibre_apply]
      exact this t
    rw [h0]
    refine PowerSeries.ext fun N ↦ ?_
    rw [BraidedPair.expOf, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases N with _ | N <;> simp
  · have e : legUnit ![some 2, some 0, some 1] Φt * legUnit ![some 0, some 1, some 1] E * Φt =
        legUnit ![some 0, none, some 1] E * legUnit ![some 1, some 0, some 2] Φt *
          legUnit ![some 0, some 1, none] E := Units.ext hhex
    have e' := congrArg (legUnit ![some (2 : Fin 3), some 1, some 0]) e
    have hs : ∀ {f f' : Fin 3 → Option (Fin 2)},
        (∀ j, (f j).bind ![some (1 : Fin 2), some 0] = f' j) → legUnit f' E = legUnit f E :=
      fun {f f'} hf ↦ by rw [← legUnit_legUnit hf, hsw]
    simp only [map_mul, legUnit_legUnit (f' := ![some 1, some 0, some 2])
        (f := ![some (2 : Fin 3), some 0, some 1]) (h := ![some (2 : Fin 3), some 1, some 0])
        (by decide),
      legUnit_legUnit (f' := ![some 2, some 0, some 1])
        (f := ![some (1 : Fin 3), some 0, some 2]) (h := ![some (2 : Fin 3), some 1, some 0])
        (by decide),
      legUnit_legUnit (f' := ![some 1, some 1, some 0])
        (f := ![some (0 : Fin 2), some 1, some 1]) (h := ![some (2 : Fin 3), some 1, some 0])
        (by decide),
      legUnit_legUnit (f' := ![some 1, none, some 0])
        (f := ![some (0 : Fin 2), none, some 1]) (h := ![some (2 : Fin 3), some 1, some 0])
        (by decide),
      legUnit_legUnit (f' := ![none, some 1, some 0])
        (f := ![some (0 : Fin 2), some 1, none]) (h := ![some (2 : Fin 3), some 1, some 0])
        (by decide), hskew,
      hs (f := ![some 0, some 0, some 1]) (f' := ![some 1, some 1, some 0]) (by decide),
      hs (f := ![some 0, none, some 1]) (f' := ![some 1, none, some 0]) (by decide),
      hs (f := ![none, some 0, some 1]) (f' := ![none, some 1, some 0]) (by decide)] at e'
    have f₁ : legUnit ![some (1 : Fin 3), some 2, some 0] Φt =
        (legUnit ![some 1, some 0, some 2] Φt)⁻¹ := by
      rw [← map_inv, ← hskew, legUnit_legUnit (f' := ![some 1, some 2, some 0]) (by decide)]
    have f₂ : legUnit ![some (2 : Fin 3), some 0, some 1] Φt =
        (legUnit ![some 0, some 2, some 1] Φt)⁻¹ := by
      rw [← map_inv, ← hskew, legUnit_legUnit (f' := ![some 2, some 0, some 1]) (by decide)]
    rw [f₁, ← f₂]
    generalize legUnit ![some 1, some 0, some 2] Φt = A at e' ⊢
    generalize legUnit ![some 0, some 0, some 1] E = X at e' ⊢
    generalize legUnit ![some 0, none, some 1] E = Y at e' ⊢
    generalize legUnit ![none, some 0, some 1] E = Z at e' ⊢
    generalize legUnit ![some 2, some 0, some 1] Φt = B at e' ⊢
    calc X = A⁻¹ * (A * X * Φt⁻¹) * Φt := by group
      _ = A⁻¹ * (Y * B * Z) * Φt := by rw [e']
      _ = _ := by group

end Canon.FiniteType

end
