import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.RegularSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PoleCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SeriesRows

/-!
# Sections over a chart as fractions

A chart of a curve that contains a point is the locus where a function with a pole at the point and
no other pole does not vanish, with the point.  The sections over the chart are the sections on the
curve without the point, divided by powers of this function, that have no pole.  So their Taylor
coefficients at the point come from the coefficients of the sections with poles of bounded order.

## Main definitions

* `SatakeTheory.CoarseFunctor.stageCoeffs`: the coefficients of fractions with a fixed denominator.

## Main results

* `SatakeTheory.CoarseFunctor.exists_pow_mul_mem_regularExpansions`: functions as fractions.
* `SatakeTheory.CoarseFunctor.exists_unit_iSup_stageCoeffs`: sections as fractions.
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands ClassicalLanglands.CurveBridge
open CurveField HopfAlgebra LaurentSeries TensorProduct
open PowerSeries (mk)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Series

variable {k R : Type*} [Field k] [CommRing R]

theorem coeff_single_mul (n : ℕ) (x : R⸨X⸩) (m : ℤ) :
    (HahnSeries.single (n : ℤ) 1 * x).coeff m = x.coeff (m - n) := by
  have := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := x) (a := m - n) (b := (n : ℤ))
  rwa [one_mul, sub_add_cancel] at this

/-- Series with a pole of order at most `n`. -/
theorem single_mul_eq_ofPowerSeries {n : ℕ} {x : R⸨X⸩} (hx : ∀ m < (-n : ℤ), x.coeff m = 0) :
    HahnSeries.single (n : ℤ) 1 * x =
      HahnSeries.ofPowerSeries ℤ R (mk fun i => x.coeff ((i : ℤ) - n)) := by
  refine HahnSeries.ext (funext fun m => ?_)
  rw [coeff_single_mul, PowerSeries.coeff_coe]
  split_ifs with hm
  · exact hx _ (by omega)
  · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hm)]

/-- A series with a pole as a power series. -/
theorem exists_unit_of_order {s : k⸨X⸩} (hs : s ≠ 0) {m : ℕ}
    (hm : s.order = -m) : ∃ u : (PowerSeries k)ˣ,
      HahnSeries.single (m : ℤ) 1 * s = HahnSeries.ofPowerSeries ℤ k (u⁻¹ : (PowerSeries k)ˣ) := by
  have h : IsUnit s.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      powerSeriesPart_coeff, Int.natCast_zero, add_zero]
    exact isUnit_iff_ne_zero.2 (HahnSeries.coeff_order_eq_zero.not.2 hs)
  refine ⟨h.unit⁻¹, ?_⟩
  rw [inv_inv, IsUnit.unit_spec, ofPowerSeries_powerSeriesPart, hm, neg_neg]

end Series

section Fractions

variable {k H R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {B S : Subalgebra k k⸨X⸩} {s : k⸨X⸩} (hs : s ∈ B) (h : ∀ b ∈ S, ∃ l : ℕ, s ^ l * b ∈ B)

include hs h

/-- Functions on a principal open subset are fractions. -/
theorem exists_pow_mul_mem_functionsOver {f : R⸨X⸩} (hf : f ∈ functionsOver R S) :
    ∃ l : ℕ, mapSeries (Algebra.ofId k R) s ^ l * f ∈ functionsOver R B := by
  have hs' : mapSeries (Algebra.ofId k R) s ∈ functionsOver R B :=
    Algebra.subset_adjoin ⟨s, hs, rfl⟩
  rw [mem_functionsOver] at hf
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨l, hl⟩ := h b hb
    exact ⟨l, by rw [← map_pow, ← map_mul]; exact Algebra.subset_adjoin ⟨_, hl, rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨l', hl'⟩ := hy
    refine ⟨l + l', ?_⟩
    rw [mul_add]
    exact add_mem (by rw [add_comm l, pow_add, mul_assoc]; exact mul_mem (pow_mem hs' _) hl)
      (by rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hs' _) hl')
  | smul r x _ hx =>
    obtain ⟨l, hl⟩ := hx
    exact ⟨l, by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hl r⟩

/-- **Sections over a principal open subset** are fractions of sections. -/
theorem mem_span_latticeOf_iff (hs₁ : s⁻¹ ∈ S) (hs₀ : s ≠ 0) {d : ℕ}
    {c : Fin d → Fin d → H} {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)}
    {v : Fin d → R⸨X⸩} :
    v ∈ Submodule.span (functionsOver R S) (latticeOf k c T : Set (Fin d → R⸨X⸩)) ↔
      ∃ l : ℕ, mapSeries (Algebra.ofId k R) s ^ l • v ∈ latticeOf k c T := by
  have hs' : mapSeries (Algebra.ofId k R) s ∈ functionsOver R B :=
    Algebra.subset_adjoin ⟨s, hs, rfl⟩
  have hsmul {f : R⸨X⸩} (hf : f ∈ functionsOver R B) {w : Fin d → R⸨X⸩}
      (hw : w ∈ latticeOf k c T) : f • w ∈ latticeOf k c T :=
    (latticeOf k c T).smul_mem (⟨f, hf⟩ : functionsOver R B) hw
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | mem x hx => exact ⟨0, by simpa using hx⟩
    | add x y _ _ hx hy =>
      obtain ⟨l, hl⟩ := hx
      obtain ⟨l', hl'⟩ := hy
      refine ⟨l + l', ?_⟩
      rw [smul_add]
      exact add_mem (by rw [add_comm l, pow_add, mul_smul]; exact hsmul (pow_mem hs' _) hl)
        (by rw [pow_add, mul_smul]; exact hsmul (pow_mem hs' _) hl')
    | smul f x _ hx =>
      obtain ⟨l, hl⟩ := hx
      obtain ⟨l', hl'⟩ := exists_pow_mul_mem_functionsOver hs h f.2
      refine ⟨l' + l, ?_⟩
      have : mapSeries (Algebra.ofId k R) s ^ (l' + l) • f • x =
          (mapSeries (Algebra.ofId k R) s ^ l' * f) • mapSeries (Algebra.ofId k R) s ^ l • x := by
        rw [Subalgebra.smul_def, smul_smul, smul_smul]
        ring_nf
      rw [this]
      exact hsmul hl' hl
  · rintro ⟨l, hl⟩
    have h1 : mapSeries (Algebra.ofId k R) s⁻¹ * mapSeries (Algebra.ofId k R) s = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hs₀, map_one]
    have hv : v = (⟨_, pow_mem (Algebra.subset_adjoin ⟨_, hs₁, rfl⟩ :
        mapSeries (Algebra.ofId k R) s⁻¹ ∈ functionsOver R S) l⟩ : functionsOver R S) •
          mapSeries (Algebra.ofId k R) s ^ l • v := by
      rw [Subalgebra.smul_def, smul_smul, ← mul_pow, h1, one_pow, one_smul]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hl)

variable {d : ℕ} {c : Fin d → Fin d → H} {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)}

variable (c T) in
omit hs h in
/-- The coefficients of the sections with poles of order at most `n` at the point, from the lowest
one on. -/
def stageCoeffs (n : ℕ) : Submodule R (Fin d × ℕ → R) :=
  (sectionCoeffs c T n).map (LinearMap.funLeft R R fun q : Fin d × ℕ => (q.1, (q.2 : ℤ) - n))

omit hs h in
theorem mem_map_stageCoeffs_iff {n : ℕ} {U U' : PowerSeries R} (hU : U' * U = 1) {g : R⸨X⸩}
    (hg : HahnSeries.single (n : ℤ) 1 * g = HahnSeries.ofPowerSeries ℤ R U')
    {e : Fin d × ℕ → R} : e ∈ (stageCoeffs c T n).map (rowMap R (seriesRow U)) ↔
      ∃ v : Fin d → R⸨X⸩, g • v ∈ latticeOf k c T ∧ (∀ i, ∀ m < 0, (v i).coeff m = 0) ∧
        ∀ q, (v q.1).coeff q.2 = e q := by
  have hU₁ : HahnSeries.ofPowerSeries ℤ R U * HahnSeries.ofPowerSeries ℤ R U' = 1 := by
    rw [← map_mul, mul_comm, hU, map_one]
  constructor
  · rintro ⟨_, ⟨f, ⟨w, hw, hw', hf⟩, rfl⟩, rfl⟩
    have h₁ (i) := single_mul_eq_ofPowerSeries (hw' i)
    refine ⟨fun i => HahnSeries.ofPowerSeries ℤ R U * (HahnSeries.single (n : ℤ) 1 * w i), ?_, ?_,
      ?_⟩
    · convert hw using 1
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm g, ← mul_assoc, ← mul_assoc, mul_assoc _ g,
        mul_comm g, hg, hU₁, one_mul]
    · intro i m hm
      beta_reduce
      rw [h₁, ← map_mul, PowerSeries.coeff_coe, if_pos hm]
    · intro q
      beta_reduce
      rw [h₁, ← map_mul, HahnSeries.ofPowerSeries_apply_coeff, rowMap_seriesRow]
      simp only [LinearMap.funLeft_apply, ← hf]
  · rintro ⟨v, hv, hv', he⟩
    have h₁ (i) : v i = HahnSeries.ofPowerSeries ℤ R (mk fun l => (v i).coeff l) := by
      have := single_mul_eq_ofPowerSeries (n := 0) (x := v i) (by simpa using hv' i)
      simpa using this
    have h₂ (i) : HahnSeries.single (n : ℤ) 1 * (g • v) i =
        HahnSeries.ofPowerSeries ℤ R (U' * mk fun l => (v i).coeff l) := by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hg, map_mul, ← h₁]
    have h₃ (i) (m : ℤ) (hm : m < -n) : ((g • v) i).coeff m = 0 := by
      rw [← add_sub_cancel_right m (n : ℤ), ← coeff_single_mul, h₂, PowerSeries.coeff_coe,
        if_pos (by omega)]
    refine ⟨_, ⟨fun q => ((g • v) q.1).coeff q.2, ⟨_, hv, h₃, fun _ => rfl⟩, rfl⟩,
      funext fun p => ?_⟩
    rw [rowMap_seriesRow, ← he, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), map_mul]
    refine congrArg (HahnSeries.coeff · (p.2 : ℤ)) ?_
    simp only [LinearMap.funLeft_apply]
    rw [← single_mul_eq_ofPowerSeries (h₃ p.1), h₂, ← map_mul, ← mul_assoc, mul_comm U, hU, one_mul,
      ← h₁]

/-- **Sections over a chart as fractions**: `s` has no zero on the chart without the point and a
pole of order `m` at the point. -/
theorem iSup_stageCoeffs (hs₁ : s⁻¹ ∈ S) {m : ℕ} {u : (PowerSeries k)ˣ}
    (hu : HahnSeries.single (m : ℤ) 1 * s = HahnSeries.ofPowerSeries ℤ k (u⁻¹ : (PowerSeries k)ˣ))
    (N : ℕ) :
    Monotone (fun j => (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
      (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ))))) ∧
    ⨆ j, (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
      (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ)))) =
        (regularSections S c T).map (taylorCoeff R d) := by
  have hs₀ : s ≠ 0 := by
    rintro rfl
    refine (u⁻¹).ne_zero (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)
    rw [← hu, mul_zero, map_zero]
  have hs' : mapSeries (Algebra.ofId k R) s ∈ functionsOver R B :=
    Algebra.subset_adjoin ⟨s, hs, rfl⟩
  have hsmul {f : R⸨X⸩} (hf : f ∈ functionsOver R B) {w : Fin d → R⸨X⸩}
      (hw : w ∈ latticeOf k c T) : f • w ∈ latticeOf k c T :=
    (latticeOf k c T).smul_mem (⟨f, hf⟩ : functionsOver R B) hw
  have hmap (y : PowerSeries k) : mapSeries (Algebra.ofId k R) (HahnSeries.ofPowerSeries ℤ k y) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.map (algebraMap k R) y) := by
    refine HahnSeries.ext (funext fun i => ?_)
    rw [coeff_mapSeries, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero _
    · rfl
  have hg (j : ℕ) : HahnSeries.single ((m * j : ℕ) : ℤ) 1 * mapSeries (Algebra.ofId k R) s ^ j =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.map (algebraMap k R)
        ((u ^ j)⁻¹ : (PowerSeries k)ˣ)) := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, map_pow, map_pow, ← hmap, ← hu, map_mul, mul_pow]
    refine congrArg (· * _) ?_
    rw [← HahnSeries.ofPowerSeries_X_pow, ← HahnSeries.ofPowerSeries_X_pow, hmap]
    simp only [map_pow, PowerSeries.map_X, pow_mul]
  have key (j : ℕ) {e} := mem_map_stageCoeffs_iff (c := c) (T := T) (e := e) (by
    rw [← map_mul, Units.inv_mul, map_one]) (hg (N + j))
  have hmono : Monotone fun j => (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
      (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ)))) := by
    refine monotone_nat_of_le_succ fun j e he => ?_
    obtain ⟨v, hv, h'⟩ := (key j).1 he
    refine (key (j + 1)).2 ⟨v, ?_, h'⟩
    rw [← add_assoc, pow_succ', mul_smul]
    exact hsmul hs' hv
  refine ⟨hmono, Submodule.ext fun e => ?_⟩
  rw [Submodule.mem_iSup_of_directed _ hmono.directed_le]
  constructor
  · rintro ⟨j, he⟩
    obtain ⟨v, hv, h'⟩ := (key j).1 he
    exact ⟨v, ⟨h'.1, (mem_span_latticeOf_iff hs h hs₁ hs₀).2 ⟨_, hv⟩⟩, funext h'.2⟩
  · rintro ⟨v, ⟨h₀, hv⟩, rfl⟩
    obtain ⟨l, hl⟩ := (mem_span_latticeOf_iff hs h hs₁ hs₀).1 hv
    refine ⟨l, (key l).2 ⟨v, ?_, h₀, fun _ => rfl⟩⟩
    rw [pow_add, mul_smul]
    exact hsmul (pow_mem hs' N) hl

end Fractions

section Pole

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- Expansions of functions that are regular at the closed points of a set. -/
theorem laurentExpansion_mem_regularExpansions {W : Set X.left} {f : X.left.functionField}
    (hf : letI := functionFieldAlgebra X.hom
      ∀ p : closedPoints X.left, p.1 ∈ W → 0 ≤ ord (toPlace X.hom p) f) :
    ht.laurentExpansion f ∈ regularExpansions ht W := by
  let _ := functionFieldAlgebra X.hom
  refine (mem_regularExpansions ht).2 ⟨f, fun p hp => ?_, rfl⟩
  rcases eq_genericPoint_or_isClosed X.hom p with h' | hcl
  · exact mem_range_algebraMap_stalk_genericPoint h' f
  · exact (mem_toPlace_ring_iff X.hom ⟨p, hcl⟩ f).1 (mem_ring_of_ord_nonneg _ (hf ⟨p, hcl⟩ hp))

/-- **The functions on the non-vanishing locus** of a function with one pole are fractions of
functions with this pole only. -/
theorem exists_pow_mul_mem_regularExpansions {U : X.left.Opens} {s : X.left.functionField}
    (hs₀ : s ≠ 0) (hs : letI := functionFieldAlgebra X.hom
      ∀ p : closedPoints X.left, p.1 ≠ ratPointImage x →
        0 ≤ ord (toPlace X.hom p) s ∧ (p.1 ∈ U ↔ ord (toPlace X.hom p) s = 0)) :
    ht.laurentExpansion s ∈ regularExpansions ht {ratPointImage x}ᶜ ∧
      (ht.laurentExpansion s)⁻¹ ∈ regularExpansions ht (U \ {ratPointImage x}) ∧
      ∀ b ∈ regularExpansions ht (U \ {ratPointImage x}), ∃ l : ℕ,
        ht.laurentExpansion s ^ l * b ∈ regularExpansions ht {ratPointImage x}ᶜ := by
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  refine ⟨laurentExpansion_mem_regularExpansions ht fun p hp => (hs p hp).1, ?_, fun b hb => ?_⟩
  · rw [← map_inv₀]
    refine laurentExpansion_mem_regularExpansions ht fun p hp => ?_
    rw [ord_inv, ((hs p hp.2).2.1 hp.1), neg_zero]
  · obtain ⟨f, hf, rfl⟩ := (mem_regularExpansions ht).1 hb
    rcases eq_or_ne f 0 with rfl | hf0
    · exact ⟨0, by simp⟩
    have hfin := finite_setOf_ord_ne_zero (k := k) f
    refine ⟨∑ Q ∈ hfin.toFinset, (ord Q f).natAbs, ?_⟩
    rw [← map_pow, ← map_mul]
    refine laurentExpansion_mem_regularExpansions ht fun p hp => ?_
    rw [ord_mul _ (pow_ne_zero _ hs₀) hf0, ord_pow]
    by_cases hpU : p.1 ∈ U
    · rw [((hs p hp).2.1 hpU), mul_zero, zero_add]
      exact (mem_ring_iff _ hf0).1 ((mem_toPlace_ring_iff X.hom p f).2 (hf p.1 ⟨hpU, hp⟩))
    · have h₁ := (hs p hp).1
      have h₂ : ord (toPlace X.hom p) s ≠ 0 := fun h => hpU ((hs p hp).2.2 h)
      have h₃ : -((∑ Q ∈ hfin.toFinset, (ord Q f).natAbs : ℕ) : ℤ) ≤ ord (toPlace X.hom p) f := by
        by_cases h : ord (toPlace X.hom p) f = 0
        · omega
        · have := Finset.single_le_sum (f := fun Q => (ord Q f).natAbs) (fun _ _ => Nat.zero_le _)
            (hfin.mem_toFinset.2 h)
          omega
      have h₄ := mul_le_mul_of_nonneg_left (show 1 ≤ ord (toPlace X.hom p) s by omega)
        (Int.natCast_nonneg (∑ Q ∈ hfin.toFinset, (ord Q f).natAbs))
      linarith

/-- **Sections over a chart that contains the point** are fractions: the denominators are the powers
of a function that has a pole at the point and whose zeros are the complement of the chart. -/
theorem exists_unit_iSup_stageCoeffs {U : X.left.Opens} {s : X.left.functionField} {m : ℕ}
    (hs₀ : s ≠ 0) (hs : letI := functionFieldAlgebra X.hom
      ord (toPlace X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩) s = -m ∧
        ∀ p : closedPoints X.left, p.1 ≠ ratPointImage x →
          0 ≤ ord (toPlace X.hom p) s ∧ (p.1 ∈ U ↔ ord (toPlace X.hom p) s = 0)) :
    ∃ u : (PowerSeries k)ˣ, HahnSeries.single (m : ℤ) 1 * ht.laurentExpansion s =
        HahnSeries.ofPowerSeries ℤ k (u⁻¹ : (PowerSeries k)ˣ) ∧
      ∀ {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {d : ℕ}
        (c : Fin d → Fin d → H)
        (T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ))
          (R⸨X⸩ ⊗[k] H)) (N : ℕ),
        Monotone (fun j => (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
          (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ))))) ∧
        ⨆ j, (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
          (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ)))) =
            (regularSections (regularExpansions ht (U \ {ratPointImage x})) c T).map
              (taylorCoeff R d) := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨u, hu⟩ := exists_unit_of_order ((map_ne_zero ht.laurentExpansion).2 hs₀) (m := m)
    (by rw [ht.order_laurentExpansion hs₀]; exact (ord_toPlace X.hom _ _).trans hs.1)
  obtain ⟨h₁, h₂, h₃⟩ := exists_pow_mul_mem_regularExpansions ht hs₀ hs.2
  exact ⟨u, hu, fun c T N => iSup_stageCoeffs h₁ h₃ h₂ hu N⟩

end Pole

end SatakeTheory.CoarseFunctor
