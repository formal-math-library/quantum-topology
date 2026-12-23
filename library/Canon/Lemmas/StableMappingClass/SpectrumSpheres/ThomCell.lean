import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ThomModel
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Equiv

/-!
# The cell of the Thom space over the lines not in a hyperplane

In the model over the lines of `ℂ^{k+1}` the points with line not in `ℂ^k` and vector of length
less than one form a cell, with coordinates the affine coordinates of the line and the coordinates
of the vector other than the last.  It is star-shaped, and punctured it is a sphere up to homotopy.

## Main results

* `StableMappingClass.puncturedEquivSphere`: a punctured star-shaped open set is a sphere.
* `StableMappingClass.cellRead`: the coordinates read off a point of the cell.
* `StableMappingClass.exists_cellHomeomorph`: the cell.
-/

noncomputable section

namespace StableMappingClass

open Set Metric
open scoped InnerProductSpace ComplexConjugate unitInterval

section Star

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- A star-shaped neighbourhood of zero without zero is a sphere up to homotopy. -/
def puncturedEquivSphere (hs : StarConvex ℝ 0 s) {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ s) :
    ContinuousMap.HomotopyEquiv {x // x ∈ s ∧ x ≠ 0} (sphere (0 : E) 1) where
  toFun := ⟨fun x => ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2.2)])⟩,
    ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2.2).smul
      continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun y => ⟨ε • y.1, hball (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg hε.le])),
      smul_ne_zero hε.ne' (ne_of_mem_sphere y.2 one_ne_zero)⟩, by fun_prop⟩
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    have hc : ∀ (t : I) (x : {x // x ∈ s ∧ x ≠ 0}),
        0 < (1 - (t : ℝ)) + t * (ε * ‖x.1‖⁻¹) := fun t x => by
      have h : 0 < ε * ‖x.1‖⁻¹ := mul_pos hε (inv_pos.2 (norm_pos_iff.2 x.2.2))
      nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 h.le]
    refine
      { toFun := fun p => ⟨((1 - (p.1 : ℝ)) + p.1 * (ε * ‖p.2.1‖⁻¹)) • p.2.1, ?_,
          smul_ne_zero (hc p.1 p.2).ne' p.2.2.2⟩
        continuous_toFun := ?_
        map_zero_left := fun x => Subtype.ext (by simp)
        map_one_left := fun x => Subtype.ext (by simp [smul_smul]) }
    · by_cases h1 : (1 - (p.1 : ℝ)) + p.1 * (ε * ‖p.2.1‖⁻¹) ≤ 1
      · exact hs.smul_mem p.2.2.1 (hc p.1 p.2).le h1
      · refine hball (mem_closedBall_zero_iff.2 ?_)
        rw [norm_smul, Real.norm_of_nonneg (hc p.1 p.2).le]
        have hn : 0 < ‖p.2.1‖ := norm_pos_iff.2 p.2.2.2
        have h2 : 1 ≤ ε * ‖p.2.1‖⁻¹ := le_of_not_gt fun h => h1 (by nlinarith [p.1.2.1, p.1.2.2])
        calc ((1 - (p.1 : ℝ)) + p.1 * (ε * ‖p.2.1‖⁻¹)) * ‖p.2.1‖
            ≤ (ε * ‖p.2.1‖⁻¹) * ‖p.2.1‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hn.le
              nlinarith [p.1.2.1, p.1.2.2]
          _ = ε := by rw [mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]
    · refine Continuous.subtype_mk
        (Continuous.smul ?_ (continuous_subtype_val.comp continuous_snd)) _
      have ht : Continuous fun p : I × {x // x ∈ s ∧ x ≠ 0} => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact (continuous_const.sub ht).add (ht.mul (continuous_const.mul
        ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p =>
          norm_ne_zero_iff.2 p.2.2.2)))
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.cast (ContinuousMap.Homotopy.refl _) rfl
      (ContinuousMap.ext fun y => Subtype.ext ?_)⟩
    show ‖ε • y.1‖⁻¹ • ε • y.1 = y.1
    rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, Real.norm_of_nonneg hε.le, mul_one, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul]

end Star

/-- The coordinates of the cell. -/
abbrev CellIndex (M k : ℕ) : Type :=
  {j : Fin M // (j : ℕ) < k} ⊕ {j : Fin M // (j : ℕ) ≠ k}

/-- The space of the cell coordinates. -/
abbrev CellSpace (M k : ℕ) : Type :=
  EuclideanSpace ℂ (CellIndex M k)

variable {M k : ℕ}

/-- The cell has real dimension twice `k + M - 1`. -/
theorem finrank_cellSpace (hk : k < M) :
    Module.finrank ℝ (CellSpace M k) = 2 * (k + (M - 1)) := by
  rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_sum]
  congr 2
  · refine (Fintype.card_congr ⟨fun j : {j : Fin M // (j : ℕ) < k} => (⟨j.1, j.2⟩ : Fin k),
      fun i => ⟨⟨i, i.2.trans hk⟩, i.2⟩, fun j => rfl, fun i => rfl⟩).trans (Fintype.card_fin k)
  · rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg (M - ·) (Fintype.card_eq_one_iff.2
      ⟨⟨⟨k, hk⟩, rfl⟩, fun j => Subtype.ext (Fin.ext j.2)⟩)

/-- The line vector of cell coordinates. -/
def cellLine (x : CellSpace M k) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun j =>
    if h : (j : ℕ) < k then x (.inl ⟨j, h⟩) else if (j : ℕ) = k then 1 else 0

/-- The orthogonal vector of cell coordinates. -/
def cellVector (x : CellSpace M k) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun j =>
    if h : (j : ℕ) ≠ k then x (.inr ⟨j, h⟩)
      else -∑ i : {i : Fin M // (i : ℕ) < k}, conj (x (.inl i)) * x (.inr ⟨i.1, i.2.ne⟩)

/-- The line vector is continuous. -/
theorem continuous_cellLine : Continuous (cellLine (M := M) (k := k)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  split_ifs <;> fun_prop

/-- The orthogonal vector is continuous. -/
theorem continuous_cellVector : Continuous (cellVector (M := M) (k := k)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  split_ifs <;> fun_prop

/-- The coordinate `k` of the line vector is one. -/
theorem cellLine_apply (hk : k < M) (x : CellSpace M k) : cellLine x ⟨k, hk⟩ = 1 := by
  simp [cellLine]

/-- The two vectors are orthogonal. -/
theorem inner_cellLine_cellVector (hk : k < M) (x : CellSpace M k) :
    ⟪cellLine x, cellVector x⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin M => (j : ℕ) < k)]
  rw [Finset.sum_eq_single (⟨⟨k, hk⟩, lt_irrefl k⟩ : {j : Fin M // ¬(j : ℕ) < k})
    (fun j _ hj => by
      have : (j.1 : ℕ) ≠ k := fun h => hj (Subtype.ext (Fin.ext h))
      simp [cellLine, RCLike.inner_apply, j.2, this]) fun h => absurd (Finset.mem_univ _) h]
  have hne : ∀ i : {i : Fin M // (i : ℕ) < k}, (i.1 : ℕ) ≠ k := fun i => i.2.ne
  rw [show ⟪cellLine x ⟨k, hk⟩, cellVector x ⟨k, hk⟩⟫_ℂ =
    -∑ i : {i : Fin M // (i : ℕ) < k}, conj (x (.inl i)) * x (.inr ⟨i.1, hne i⟩) by
      simp [RCLike.inner_apply, cellLine_apply hk, cellVector]]
  rw [← sub_eq_add_neg, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, cellLine, cellVector, i.2, hne i, mul_comm]

/-- The cell coordinates with orthogonal vector of length less than one. -/
def cellSet (M k : ℕ) : Set (CellSpace M k) :=
  {x | ‖cellVector x‖ < 1}

/-- They form an open set. -/
theorem isOpen_cellSet : IsOpen (cellSet M k) :=
  isOpen_lt continuous_cellVector.norm continuous_const

/-- It contains zero. -/
theorem zero_mem_cellSet : (0 : CellSpace M k) ∈ cellSet M k := by
  have h : cellVector (0 : CellSpace M k) = 0 := PiLp.ext fun j => by simp [cellVector]
  show ‖_‖ < 1
  rw [h, norm_zero]
  exact one_pos

/-- It is star-shaped. -/
theorem starConvex_cellSet : StarConvex ℝ 0 (cellSet M k) :=
  starConvex_zero_iff.2 fun x hx t ht0 ht1 => by
    refine lt_of_le_of_lt ?_ (show ‖cellVector x‖ < 1 from hx)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases h : (j : ℕ) ≠ k
    · simp only [cellVector, dif_pos h, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    · have e : cellVector (t • x) j = (t * t) • cellVector x j := by
        simp only [cellVector, dif_neg h, PiLp.smul_apply, Complex.real_smul, smul_neg,
          Finset.mul_sum, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
      rw [e, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 ht0)]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ ht1 ht0 ht1)

/-- The centre of the cell. -/
def cellPoint (hk : k < M) : thomModel M (k + 1) :=
  ⟨cornerMap M (EuclideanSpace.single ⟨k, hk⟩ 1, 0), _,
    ⟨by simp, inner_zero_right _, fun j hj => by
      simp [show j ≠ ⟨k, hk⟩ from fun h => by subst h; simp at hj],
    .inl (by simp)⟩, rfl⟩

/-- The cell. -/
def cellCarrier (hk : k < M) : Set (thomModel M (k + 1)) :=
  {x | x.1.1 ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0}

/-- The cell is open. -/
theorem isOpen_cellCarrier (hk : k < M) : IsOpen (cellCarrier hk) :=
  isOpen_ne_fun (((continuous_apply (⟨k, hk⟩ : Fin M)).comp
    ((continuous_apply (⟨k, hk⟩ : Fin M)).comp
      (continuous_fst.comp continuous_subtype_val)))) continuous_const

/-- The centre lies in the cell. -/
theorem cellPoint_mem (hk : k < M) : cellPoint hk ∈ cellCarrier hk := by
  simp [cellCarrier, cellPoint, cornerMap]

/-- The line vector is not zero. -/
theorem cellLine_ne_zero (hk : k < M) (x : CellSpace M k) : cellLine x ≠ 0 := fun h => by
  have := cellLine_apply hk x
  rw [h] at this
  exact one_ne_zero (this.symm : (1 : ℂ) = 0)

/-- The line vector divided by its length. -/
def cellUnitLine (x : CellSpace M k) : EuclideanSpace ℂ (Fin M) :=
  ((‖cellLine x‖⁻¹ : ℝ) : ℂ) • cellLine x

/-- It has length one. -/
theorem norm_cellUnitLine (hk : k < M) (x : CellSpace M k) : ‖cellUnitLine x‖ = 1 := by
  simp only [cellUnitLine, norm_smul, Complex.norm_real, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (cellLine_ne_zero hk x))

/-- The corner map does not collapse a vector shorter than one. -/
theorem one_sub_normSq_ne_zero {v : EuclideanSpace ℂ (Fin M)} (hv : ‖v‖ < 1) :
    ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by nlinarith [norm_nonneg v])

/-- The cell coordinates read off a point of the target. -/
def cellRead (hk : k < M) (y : ThomTarget M) : CellSpace M k :=
  WithLp.toLp 2
    (Sum.elim (fun i => y.1 i.1 ⟨k, hk⟩ / y.1 ⟨k, hk⟩ ⟨k, hk⟩) fun j => y.2 j.1 / ∑ i, y.1 i i)

/-- At a point of the cell the coordinates read off give back the line and the vector. -/
theorem cellRead_cornerMap (hk : k < M) {p : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M)}
    (hp : p ∈ thomParam M (k + 1)) (hne : (cornerMap M p).1 ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0) :
    ‖p.2‖ < 1 ∧ ‖p.1‖ = 1 ∧ ∑ i, (cornerMap M p).1 i i ≠ 0 ∧
      cellLine (cellRead hk (cornerMap M p)) = (p.1 ⟨k, hk⟩)⁻¹ • p.1 ∧
        cellVector (cellRead hk (cornerMap M p)) = p.2 := by
  let K : Fin M := ⟨k, hk⟩
  have hv : ‖p.2‖ < 1 := lt_of_le_of_ne hp.1 fun h => hne (by rw [cornerMap_eq_zero h]; rfl)
  have hu : ‖p.1‖ = 1 := hp.2.2.2.resolve_right fun h => hv.ne h.2
  have hsum : ∑ i, (cornerMap M p).1 i i = ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_cornerMap_fst, hu, one_pow, mul_one]
  have hK : p.1 K ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
  have hl : ∀ i : {i : Fin M // (i : ℕ) < k},
      cellRead hk (cornerMap M p) (.inl i) = (p.1 K)⁻¹ * p.1 i.1 := fun i => by
    show _ * (p.1 i.1 * conj (p.1 K)) / (_ * (p.1 K * conj (p.1 K))) = _
    have := one_sub_normSq_ne_zero hv
    have := (map_ne_zero conj).2 hK
    field_simp
  have hr : ∀ j : {j : Fin M // (j : ℕ) ≠ k}, cellRead hk (cornerMap M p) (.inr j) = p.2 j.1 :=
      fun j => by
    show (((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) • p.2) j.1 / _ = _
    rw [hsum, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (one_sub_normSq_ne_zero hv)]
  refine ⟨hv, hu, hsum ▸ one_sub_normSq_ne_zero hv, PiLp.ext fun j => ?_, PiLp.ext fun j => ?_⟩
  · simp only [cellLine, PiLp.smul_apply, smul_eq_mul]
    split_ifs with h h'
    · exact hl ⟨j, h⟩
    · rw [show j = K from Fin.ext h', inv_mul_cancel₀ hK]
    · rw [hp.2.2.1 j (by omega), mul_zero]
  · simp only [cellVector]
    split_ifs with h
    · exact hr ⟨j, h⟩
    · obtain rfl : j = K := Fin.ext (not_not.1 h)
      simp only [hl, hr]
      have h0 := hp.2.1
      rw [PiLp.inner_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i : Fin M => (i : ℕ) < k),
        Finset.sum_eq_single (⟨K, lt_irrefl k⟩ : {j : Fin M // ¬(j : ℕ) < k})
          (fun i _ hi => by
            have h1 : (i.1 : ℕ) ≠ k := fun h => hi (Subtype.ext (Fin.ext h))
            have h2 := i.2
            simp [RCLike.inner_apply, hp.2.2.1 i.1 (by omega)])
          fun h => absurd (Finset.mem_univ _) h] at h0
      simp only [RCLike.inner_apply] at h0
      have hc := (map_ne_zero conj).2 hK
      rw [eq_comm, ← mul_right_inj' hc]
      simp only [mul_neg, Finset.mul_sum, map_mul, map_inv₀]
      rw [eq_neg_iff_add_eq_zero, ← h0, add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (mul_comm _ _)
      field_simp

/-- The coordinates read off the point of cell coordinates are those coordinates. -/
theorem cellRead_cornerMap_cellUnitLine (hk : k < M) {x : CellSpace M k}
    (hx : x ∈ cellSet M k) :
    cellRead hk (cornerMap M (cellUnitLine x, cellVector x)) = x := by
  let K : Fin M := ⟨k, hk⟩
  refine PiLp.ext fun i => ?_
  have hn : ((‖cellLine x‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (cellLine_ne_zero hk x)))
  rcases i with i | j
  · show _ * (cellUnitLine x i.1 * conj (cellUnitLine x K)) /
      (_ * (cellUnitLine x K * conj (cellUnitLine x K))) = x (.inl i)
    simp only [cellUnitLine, PiLp.smul_apply, smul_eq_mul, K, cellLine_apply hk x, mul_one,
      Complex.conj_ofReal]
    rw [show cellLine x i.1 = x (.inl i) from dif_pos i.2]
    rw [mul_div_mul_left _ _ (one_sub_normSq_ne_zero hx)]
    rw [mul_assoc, mul_left_comm, mul_div_cancel_right₀ _ (mul_ne_zero hn hn)]
  · show (((1 - ‖cellVector x‖ ^ 2 : ℝ) : ℂ) • cellVector x) j.1 /
      (∑ i, (cornerMap M (cellUnitLine x, cellVector x)).1 i i) = x (.inr j)
    rw [sum_cornerMap_fst, norm_cellUnitLine hk, one_pow, mul_one, PiLp.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ (one_sub_normSq_ne_zero hx)]
    exact dif_pos j.2

/-- **The cell is the star-shaped set**, its centre zero. -/
theorem exists_cellHomeomorph (hk : k < M) :
    ∃ e : cellCarrier hk ≃ₜ cellSet M k,
      e ⟨cellPoint hk, cellPoint_mem hk⟩ = ⟨0, zero_mem_cellSet⟩ := by
  let K : Fin M := ⟨k, hk⟩
  have hparam : ∀ x : cellSet M k,
      (cellUnitLine x.1, cellVector x.1) ∈ thomParam M (k + 1) := fun x =>
    ⟨le_of_lt x.2, by rw [cellUnitLine, inner_smul_left, inner_cellLine_cellVector hk, mul_zero],
      fun j hj => by
        simp [cellUnitLine, cellLine, show ¬(j : ℕ) < k by omega, show (j : ℕ) ≠ k by omega],
      .inl (norm_cellUnitLine hk x.1)⟩
  have hψmem : ∀ x : cellSet M k,
      (⟨_, _, hparam x, rfl⟩ : thomModel M (k + 1)) ∈ cellCarrier hk := fun x => by
    refine mul_ne_zero (one_sub_normSq_ne_zero x.2) ?_
    have h : cellUnitLine x.1 K ≠ 0 := by
      simp only [cellUnitLine, PiLp.smul_apply, smul_eq_mul, K, cellLine_apply hk x.1, mul_one,
        Complex.ofReal_ne_zero, ne_eq, inv_eq_zero, norm_eq_zero]
      exact cellLine_ne_zero hk x.1
    exact mul_ne_zero h ((map_ne_zero _).2 h)
  let ψ : C(cellSet M k, cellCarrier hk) :=
    ⟨fun x => ⟨⟨_, _, hparam x, rfl⟩, hψmem x⟩, (((map_continuous (cornerMap M)).comp
      (((Complex.continuous_ofReal.comp
        ((continuous_cellLine.comp continuous_subtype_val).norm.inv₀ fun x =>
          norm_ne_zero_iff.2 (cellLine_ne_zero hk x.1))).smul
        (continuous_cellLine.comp continuous_subtype_val)).prodMk
          (continuous_cellVector.comp continuous_subtype_val))).subtype_mk _).subtype_mk _⟩
  have hφmem : ∀ y : cellCarrier hk, cellRead hk y.1.1 ∈ cellSet M k := fun y => by
    obtain ⟨⟨_, p, hp, rfl⟩, hy⟩ := y
    show ‖cellVector (cellRead hk (cornerMap M p))‖ < 1
    rw [(cellRead_cornerMap hk hp hy).2.2.2.2]
    exact (cellRead_cornerMap hk hp hy).1
  have hφc : Continuous fun y : cellCarrier hk => cellRead hk y.1.1 := by
    have hy : Continuous fun y : cellCarrier hk => y.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have h1 : ∀ i j : Fin M, Continuous fun y : cellCarrier hk => y.1.1.1 i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp hy))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | j
    · exact (h1 i.1 K).div (h1 K K) fun y => y.2
    · refine ((PiLp.continuous_apply 2 _ j.1).comp (continuous_snd.comp hy)).div
        (continuous_finsetSum _ fun i _ => h1 i i) fun y => ?_
      obtain ⟨⟨_, p, hp, rfl⟩, hy⟩ := y
      exact (cellRead_cornerMap hk hp hy).2.2.1
  refine ⟨{ toFun := fun y => ⟨cellRead hk y.1.1, hφmem y⟩
            invFun := ψ
            left_inv := fun y => ?_
            right_inv := fun x => ?_
            continuous_toFun := hφc.subtype_mk _
            continuous_invFun := ψ.continuous }, ?_⟩
  · obtain ⟨⟨_, p, hp, rfl⟩, hy⟩ := y
    obtain ⟨hv, hu, -, hl, hc⟩ := cellRead_cornerMap hk hp hy
    refine Subtype.ext (Subtype.ext ?_)
    show cornerMap M (cellUnitLine (cellRead hk (cornerMap M p)),
      cellVector (cellRead hk (cornerMap M p))) = _
    simp only [cellUnitLine, hc, hl, smul_smul]
    refine cornerMap_smul ?_ p.1 p.2
    have hK : p.1 ⟨k, hk⟩ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hy)
    simp [norm_smul, hu, hK]
  · exact Subtype.ext (cellRead_cornerMap_cellUnitLine hk x.2)
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    rcases i with i | j
    · simp [cellRead, cellPoint, cornerMap,
        show i.1 ≠ (⟨k, hk⟩ : Fin M) from fun h => i.2.ne (congrArg Fin.val h)]
    · simp [cellRead, cellPoint, cornerMap]

end StableMappingClass
