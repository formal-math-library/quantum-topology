/-
Families of Laurent series and the families of loops they give.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Coinvariants
import Canon.Lemmas.ConformalBlock.Sugawara.Loops
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Families

/-!
# Families of Laurent series

A family of Laurent series is one of class `C^n` when its coefficients are and its order is bounded
below.  On a smooth module such a family gives a loop which moves every vector in a family of
finite type, and the derivative of the family gives the derivative of that loop.

## Main definitions

* `FarTopology.ConformalBlocks.IsSeriesFamily`: families of Laurent series of class `C^n`.

## Main results

* `FarTopology.ConformalBlocks.IsSeriesFamily.mul`: products.
* `FarTopology.ConformalBlocks.IsSeriesFamily.exists_lineDeriv`: the derivative.
* `FarTopology.ConformalBlocks.tupleAction_mem_finiteFamilies`: families of loops.
* `FarTopology.ConformalBlocks.hasWeakLineDerivAt_tupleAction`: their derivatives.
-/

noncomputable section

open Function LieAlgebra CFT
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.instAlgebra

namespace FarTopology.ConformalBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}

/-- A family of Laurent series with coefficients of class `C^n` on `J` and bounded order. -/
def IsSeriesFamily (n : WithTop ℕ∞) (J : Set P) (c : P → LaurentSeries ℂ) : Prop :=
  (∀ k : ℤ, ContDiffOn ℝ n (fun t => (c t).coeff k) J) ∧
    ∃ b : ℤ, ∀ t, ∀ k < b, (c t).coeff k = 0

namespace IsSeriesFamily

variable {c d : P → LaurentSeries ℂ}

/-- A fixed series is a family. -/
theorem const (f : LaurentSeries ℂ) : IsSeriesFamily n J fun _ : P => f :=
  ⟨fun _ => contDiffOn_const, f.order, fun _ _ hk => HahnSeries.coeff_eq_zero_of_lt_order hk⟩

/-- Sums of families. -/
theorem add (hc : IsSeriesFamily n J c) (hd : IsSeriesFamily n J d) :
    IsSeriesFamily n J fun t => c t + d t := by
  obtain ⟨b, hb⟩ := hc.2
  obtain ⟨b', hb'⟩ := hd.2
  exact ⟨fun k => by simpa only [HahnSeries.coeff_add] using (hc.1 k).add (hd.1 k), min b b',
    fun t k hk => by simp [hb t k (by omega), hb' t k (by omega)]⟩

/-- Multiples of families by functions. -/
theorem funSmul {g : P → ℂ} (hg : ContDiffOn ℝ n g J) (hc : IsSeriesFamily n J c) :
    IsSeriesFamily n J fun t => g t • c t := by
  obtain ⟨b, hb⟩ := hc.2
  exact ⟨fun k => by simpa only [HahnSeries.coeff_smul, smul_eq_mul] using hg.mul (hc.1 k), b,
    fun t k hk => by simp [hb t k hk]⟩

/-- A coefficient of a product is a finite sum. -/
theorem coeff_mul_eq_sum {f h : LaurentSeries ℂ} {a b : ℤ} (hf : ∀ k < a, f.coeff k = 0)
    (hh : ∀ k < b, h.coeff k = 0) (k : ℤ) :
    (f * h).coeff k = ∑ j ∈ Finset.Icc a (k - b), f.coeff j * h.coeff (k - j) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) (fun p hp hne => ?_) (fun p hp _ q hq _ e => ?_)
    (fun j hj hne => ⟨(j, k - j), ?_, hne, rfl⟩) (fun p hp _ => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    have ha : a ≤ p.1 := not_lt.1 fun hlt => left_ne_zero_of_mul hne (hf _ hlt)
    have hb : b ≤ p.2 := not_lt.1 fun hlt => right_ne_zero_of_mul hne (hh _ hlt)
    rw [Finset.mem_Icc]
    omega
  · exact Prod.ext e (by
      have h1 := (Finset.mem_antidiagonal.1 hp).2.2
      have h2 := (Finset.mem_antidiagonal.1 hq).2.2
      omega)
  · exact Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by simp⟩
  · rw [show k - p.1 = p.2 by have := (Finset.mem_antidiagonal.1 hp).2.2; omega]

/-- **Products of families are families.** -/
theorem mul (hc : IsSeriesFamily n J c) (hd : IsSeriesFamily n J d) :
    IsSeriesFamily n J fun t => c t * d t := by
  obtain ⟨a, ha⟩ := hc.2
  obtain ⟨b, hb⟩ := hd.2
  refine ⟨fun k => ?_, a + b, fun t k hk => ?_⟩
  · simp only [coeff_mul_eq_sum (ha _) (hb _)]
    exact ContDiffOn.sum fun j _ => (hc.1 j).mul (hd.1 _)
  · rw [coeff_mul_eq_sum (ha t) (hb t), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The Euler derivatives of a family. -/
theorem euler (hc : IsSeriesFamily n J c) :
    IsSeriesFamily n J fun t => LaurentSeries.eulerDerivation ℂ (c t) := by
  obtain ⟨b, hb⟩ := hc.2
  refine ⟨fun k => ?_, b, fun t k hk => ?_⟩
  · simp only [LaurentSeries.coeff_eulerDerivation]
    exact contDiffOn_const.mul (hc.1 k)
  · rw [LaurentSeries.coeff_eulerDerivation, hb t k hk, mul_zero]

/-- **The derivative of a family along a line.** -/
theorem exists_lineDeriv (hc : IsSeriesFamily n J c) (hJ : IsOpen J) (hn : n + 1 ≤ n) (e : P) :
    ∃ c' : P → LaurentSeries ℂ, IsSeriesFamily n J c' ∧
      ∀ k, ∀ t ∈ J, HasLineDerivAt ℝ (fun s => (c s).coeff k) ((c' t).coeff k) t e := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨b, hb⟩ := hc.2
  let c' : P → LaurentSeries ℂ := fun t => HahnSeries.ofSuppBddBelow
    (fun k => if k < b then 0 else fderiv ℝ (fun s => (c s).coeff k) t e)
    ⟨b, fun k hk => not_lt.1 fun hlt => hk (if_pos hlt)⟩
  have hc' : ∀ t k, (c' t).coeff k = if k < b then 0 else fderiv ℝ (fun s => (c s).coeff k) t e :=
    fun t k => rfl
  refine ⟨c', ⟨fun k => ?_, b, fun t k hk => by rw [hc', if_pos hk]⟩, fun k t ht => ?_⟩
  · simp only [hc']
    split_ifs
    · exact contDiffOn_const
    · exact ((hc.1 k).fderiv_of_isOpen hJ hn).clm_apply contDiffOn_const
  · rw [hc']
    split_ifs with hk
    · simpa [HasLineDerivAt, hb _ k hk] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · exact (((hc.1 k).differentiableOn hn0).differentiableAt
        (hJ.mem_nhds ht)).hasFDerivAt.hasLineDerivAt e

end IsSeriesFamily

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)}

omit [Fintype ι] in
/-- **A family of loops at one point moves vectors in families of finite type.** -/
theorem loopMap_mem_finiteFamilies (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i)) (i : ι)
    {c : P → LaurentSeries ℂ} (hc : IsSeriesFamily n J c) (x : g) (u : ⨂[ℂ] i, H i) :
    (fun t => loopMap ρ i (c t) x u) ∈ finiteFamilies (⨂[ℂ] i, H i) n J := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    obtain ⟨N, hN⟩ := hρ i (v i)
    obtain ⟨b, hb⟩ := hc.2
    have h : (fun t => loopMap ρ i (c t) x (r • PiTensorProduct.tprod ℂ v)) =
        ∑ k ∈ Finset.Icc b N, fun t => (c t).coeff k •
          (r • PiTensorProduct.tprod ℂ (update v i (AffineLaurent.modeMap (ρ i) k x (v i)))) := by
      funext t
      rw [Finset.sum_apply, map_smul, loopMap_apply, factorMap_tprod,
        AffineLaurent.loop_apply_eq_sum (ρ i) (fun d hd => hN d x hd) (hb t) (hi := N) (by omega),
        MultilinearMap.map_update_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MultilinearMap.map_update_smul, smul_comm]
    rw [h]
    exact sum_mem fun k _ => smul_mem_finiteFamilies (hc.1 k) _
  | add a b ha hb => simpa only [map_add] using! add_mem ha hb

omit [Fintype ι] in
/-- The derivative of a family of loops at one point. -/
theorem hasWeakLineDerivAt_loopMap (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i)) (i : ι)
    {c c' : P → LaurentSeries ℂ} (hc : IsSeriesFamily n J c) (hc' : IsSeriesFamily n J c')
    {t e : P} (hd : ∀ k, HasLineDerivAt ℝ (fun s => (c s).coeff k) ((c' t).coeff k) t e)
    (x : g) (u : ⨂[ℂ] i, H i) :
    HasWeakLineDerivAt (fun s => loopMap ρ i (c s) x u) (loopMap ρ i (c' t) x u) t e := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    obtain ⟨N, hN⟩ := hρ i (v i)
    obtain ⟨b, hb⟩ := hc.2
    obtain ⟨b', hb'⟩ := hc'.2
    have h : ∀ d : LaurentSeries ℂ, (∀ k < min b b', d.coeff k = 0) →
        loopMap ρ i d x (r • PiTensorProduct.tprod ℂ v) = ∑ k ∈ Finset.Icc (min b b') N, d.coeff k •
          (r • PiTensorProduct.tprod ℂ (update v i (AffineLaurent.modeMap (ρ i) k x (v i)))) := by
      intro d hd'
      rw [map_smul, loopMap_apply, factorMap_tprod,
        AffineLaurent.loop_apply_eq_sum (ρ i) (fun d hd => hN d x hd) hd' (hi := N) (by omega),
        MultilinearMap.map_update_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MultilinearMap.map_update_smul, smul_comm]
    intro φ
    have e1 : (fun s => φ (loopMap ρ i (c s) x (r • PiTensorProduct.tprod ℂ v))) = fun s =>
        ∑ k ∈ Finset.Icc (min b b') N, (c s).coeff k *
          φ (r • PiTensorProduct.tprod ℂ (update v i (AffineLaurent.modeMap (ρ i) k x (v i)))) :=
      funext fun s => by
        rw [h (c s) fun k hk => hb s k (by omega), map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    rw [e1, h (c' t) fun k hk => hb' t k (by omega), map_sum]
    simp only [HasLineDerivAt, map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.mul_const (hd k) _
  | add a b ha hb => simpa only [map_add] using! ha.add hb

/-- **A family of tuples of loops moves vectors in families of finite type.** -/
theorem tupleAction_mem_finiteFamilies (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    {c : P → ι → LaurentSeries ℂ} (hc : ∀ i, IsSeriesFamily n J fun t => c t i) (x : g)
    (u : ⨂[ℂ] i, H i) :
    (fun t => tupleAction ρ (c t) x u) ∈ finiteFamilies (⨂[ℂ] i, H i) n J := by
  have h : (fun t => tupleAction ρ (c t) x u) = ∑ i, fun t => loopMap ρ i (c t i) x u :=
    funext fun t => by rw [tupleAction_apply, LinearMap.sum_apply, Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => loopMap_mem_finiteFamilies hρ i (hc i) x u

/-- **The derivative of a family of tuples of loops.** -/
theorem hasWeakLineDerivAt_tupleAction (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    {c c' : P → ι → LaurentSeries ℂ} (hc : ∀ i, IsSeriesFamily n J fun t => c t i)
    (hc' : ∀ i, IsSeriesFamily n J fun t => c' t i) {t e : P}
    (hd : ∀ i k, HasLineDerivAt ℝ (fun s => (c s i).coeff k) ((c' t i).coeff k) t e)
    (x : g) (u : ⨂[ℂ] i, H i) :
    HasWeakLineDerivAt (fun s => tupleAction ρ (c s) x u) (tupleAction ρ (c' t) x u) t e := by
  intro φ
  simp only [tupleAction_apply, LinearMap.sum_apply, map_sum, HasLineDerivAt]
  exact HasDerivAt.fun_sum fun i _ =>
    hasWeakLineDerivAt_loopMap hρ i (hc i) (hc' i) (hd i) x u φ

end FarTopology.ConformalBlocks

end
