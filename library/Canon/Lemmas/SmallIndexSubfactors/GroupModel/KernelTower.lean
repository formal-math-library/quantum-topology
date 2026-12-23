import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.TensorJonesTower
import Mathlib.Algebra.Star.Subalgebra

/-!
# The kernel tower of a finite set

Inside the infinite tensor power of `M_n(ℂ)` the algebras

`ℂ ⊆ D ⊆ M_n ⊆ M_n ⊗ D ⊆ M_n ⊗ M_n ⊆ ⋯`,

where `D` is the algebra of diagonal matrices, form a Jones tower of index `n`: the Jones
projections are alternately the projection onto the constant functions at one site and the
projection onto the diagonal of two neighbouring sites. The tower of a group–subgroup subfactor
with `[G : H] = n` is the fixed-point tower of this one amplified by the factor acted on.

## Main definitions

* `SmallIndexSubfactors.kernelLevel`: the levels.
* `SmallIndexSubfactors.kernelJones`: the Jones projections.

## Main results

* `SmallIndexSubfactors.isAlgebraicJonesTower_kernel`
-/

open TensorTower Subfactor

namespace SmallIndexSubfactors

variable {n : ℕ}

/-- The level `k` of the kernel tower: the full matrices on the sites before `k / 2`, and for odd
`k` also the diagonal matrices at the site `k / 2`. -/
noncomputable def kernelLevel (n k : ℕ) : StarSubalgebra ℂ (TensorTower n) :=
  if Even k then level n (k / 2)
  else level n (k / 2 + 1) ⊓
    StarSubalgebra.centralizer ℂ (Set.range fun i : Fin n => siteUnit (k / 2) i i)

/-- The projection onto the constant functions at the site `a`. -/
noncomputable def meanProj (n a : ℕ) : TensorTower n :=
  (n : ℂ)⁻¹ • ∑ i : Fin n, ∑ j : Fin n, siteUnit a i j

/-- The projection onto the diagonal of the sites `a` and `a + 1`. -/
noncomputable def diagProj (n a : ℕ) : TensorTower n :=
  ∑ i : Fin n, siteUnit a i i * siteUnit (a + 1) i i

/-- The Jones projections of the kernel tower, zero at the index `0`. -/
noncomputable def kernelJones (n k : ℕ) : TensorTower n :=
  if k = 0 then 0 else if Even k then diagProj n (k / 2 - 1) else meanProj n (k / 2)

/-- The even levels are full matrix algebras. -/
theorem kernelLevel_two_mul (l : ℕ) : kernelLevel n (2 * l) = level n l := by
  rw [kernelLevel, if_pos (even_two_mul l), Nat.mul_div_cancel_left l two_pos]

/-- An odd level consists of the elements of the next even level commuting with the diagonal
matrix units of the last site. -/
theorem mem_kernelLevel_odd {l : ℕ} {x : TensorTower n} :
    x ∈ kernelLevel n (2 * l + 1) ↔
      x ∈ level n (l + 1) ∧ ∀ i : Fin n, siteUnit l i i * x = x * siteUnit l i i := by
  rw [kernelLevel, if_neg (Nat.not_even_two_mul_add_one l), show (2 * l + 1) / 2 = l by omega]
  refine and_congr_right fun _ => ?_
  refine (StarSubalgebra.mem_centralizer_iff ℂ).trans
    ⟨fun h i => (h _ ⟨i, rfl⟩).1, fun h g hg => ?_⟩
  obtain ⟨i, rfl⟩ := hg
  exact ⟨h i, by rw [star_siteUnit]; exact h i⟩

/-- The Jones projection of odd index averages at one site. -/
theorem kernelJones_odd (l : ℕ) : kernelJones n (2 * l + 1) = meanProj n l := by
  rw [kernelJones, if_neg (by omega), if_neg (Nat.not_even_two_mul_add_one l),
    show (2 * l + 1) / 2 = l by omega]

/-- The Jones projection of even index restricts to a diagonal. -/
theorem kernelJones_even (l : ℕ) : kernelJones n (2 * l + 2) = diagProj n l := by
  rw [kernelJones, if_neg (by omega), if_pos ⟨l + 1, by ring⟩,
    show (2 * l + 2) / 2 - 1 = l by omega]

/-- The levels increase. -/
theorem kernelLevel_mono (k : ℕ) : kernelLevel n k ≤ kernelLevel n (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · intro x hx
    rw [kernelLevel_two_mul] at hx
    exact mem_kernelLevel_odd.2
      ⟨level_mono l hx, fun i => siteUnit_commute Finset.notMem_range_self i i hx⟩
  · intro x hx
    rw [show 2 * l + 1 + 1 = 2 * (l + 1) by ring, kernelLevel_two_mul]
    exact (mem_kernelLevel_odd.1 hx).1

/-- A diagonal matrix unit of the last site lies in the odd level. -/
theorem siteUnit_diag_mem (l : ℕ) (i : Fin n) :
    siteUnit l i i ∈ kernelLevel n (2 * l + 1) := by
  refine mem_kernelLevel_odd.2 ⟨loc_mono (by simp) (siteUnit_mem_loc l i i), fun j => ?_⟩
  rw [siteUnit_mul_siteUnit, siteUnit_mul_siteUnit]
  rcases eq_or_ne j i with rfl | h
  · rfl
  · rw [if_neg h, if_neg h.symm]

/-- An element of an odd level is a combination of the diagonal matrix units of the last site
with coefficients in the level below. -/
theorem exists_eq_sum_mul_diag {l : ℕ} {x : TensorTower n}
    (hx : x ∈ kernelLevel n (2 * l + 1)) :
    ∃ y : Fin n → TensorTower n,
      (∀ i, y i ∈ level n l) ∧ x = ∑ i, y i * siteUnit l i i := by
  obtain ⟨hx, hc⟩ := mem_kernelLevel_odd.1 hx
  obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit (Finset.self_mem_range_succ l)
    (show x ∈ loc n (Finset.range (l + 1)) from hx)
  have he : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  rw [he] at hy
  refine ⟨fun i => y i i, fun i => hy i i, ?_⟩
  set x := ∑ k, ∑ m, y k m * siteUnit l k m with hxdef
  have hcut : ∀ i, siteUnit l i i * x * siteUnit l i i = y i i * siteUnit l i i := fun i => by
    simp only [hxdef, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] <;>
      intros <;> simp_all [← mul_assoc, siteUnit_commute Finset.notMem_range_self _ _ (hy _ _),
        mul_assoc (y _ _), siteUnit_mul_siteUnit, eq_comm]
  calc x = x * ∑ i, siteUnit l i i * siteUnit l i i := by
        simp [siteUnit_mul_siteUnit, sum_siteUnit_diag]
    _ = ∑ i, y i i * siteUnit l i i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← hc, hcut]

/-- The averaging projection lies in the local algebra of its site. -/
theorem meanProj_mem_loc (a : ℕ) : meanProj n a ∈ loc n {a} :=
  (loc n {a}).smul_mem (sum_mem fun _ _ => sum_mem fun _ _ => siteUnit_mem_loc _ _ _) _

/-- Compressing a diagonal matrix unit by the averaging projection. -/
theorem meanProj_mul_siteUnit_mul_meanProj (a : ℕ) (i : Fin n) :
    meanProj n a * siteUnit a i i * meanProj n a = (n : ℂ)⁻¹ • meanProj n a := by
  simp only [meanProj, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul,
    siteUnit_mul_siteUnit, ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.smul_sum]
  rw [Finset.sum_comm]

/-- The averaging projection is a projection. -/
theorem isStarProjection_meanProj [NeZero n] (a : ℕ) : IsStarProjection (meanProj n a) := by
  refine ⟨?_, ?_⟩
  · have h : meanProj n a * meanProj n a = ∑ i, meanProj n a * siteUnit a i i * meanProj n a := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]
    rw [IsIdempotentElem, h]
    simp [meanProj_mul_siteUnit_mul_meanProj, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      NeZero.ne n]
  · rw [IsSelfAdjoint, meanProj, star_smul, star_inv₀, star_natCast, star_sum, Finset.sum_comm]
    simp [star_siteUnit]

/-- The diagonal projection is a projection. -/
theorem isStarProjection_diagProj (a : ℕ) : IsStarProjection (diagProj n a) := by
  have hc : ∀ i j : Fin n, siteUnit (a + 1) i i * siteUnit a j j =
      siteUnit a j j * siteUnit (a + 1) i i := fun i j =>
    siteUnit_commute_siteUnit (by omega) i i j j
  refine ⟨?_, ?_⟩
  · simp only [IsIdempotentElem, diagProj, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [mul_assoc, ← mul_assoc (siteUnit (a + 1) _ _), hc, mul_assoc, siteUnit_mul_siteUnit_same,
        ← mul_assoc, siteUnit_mul_siteUnit_same]
    · rw [mul_assoc, ← mul_assoc (siteUnit (a + 1) _ _), hc, mul_assoc, ← mul_assoc,
        siteUnit_mul_siteUnit, siteUnit_mul_siteUnit]
      simp [hj]
  · rw [IsSelfAdjoint, diagProj, star_sum]
    simp [star_mul, star_siteUnit, hc]

/-- Each Jones projection of positive index is a projection. -/
theorem isStarProjection_kernelJones [NeZero n] (k : ℕ) :
    IsStarProjection (kernelJones n (k + 1)) := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rw [kernelJones_odd]
    exact isStarProjection_meanProj l
  · rw [kernelJones_even]
    exact isStarProjection_diagProj l

/-- The diagonal part at a site of an element commutes with the diagonal matrix units there. -/
theorem siteUnit_mul_diagPart (a : ℕ) (i : Fin n) (x : TensorTower n) :
    siteUnit a i i * ∑ j, siteUnit a j j * x * siteUnit a j j =
        siteUnit a i i * x * siteUnit a i i ∧
      (∑ j, siteUnit a j j * x * siteUnit a j j) * siteUnit a i i =
        siteUnit a i i * x * siteUnit a i i := by
  constructor
  · simp [Finset.mul_sum, ← mul_assoc, siteUnit_mul_siteUnit, ite_mul]
  · simp [Finset.sum_mul, mul_assoc, siteUnit_mul_siteUnit, mul_ite]

variable [NeZero n]

/-- The averaging projection implements the expectation of an odd level onto the one below. -/
theorem exists_meanProj_mul_mul {l : ℕ} {x : TensorTower n}
    (hx : x ∈ kernelLevel n (2 * l + 1)) :
    ∃ y ∈ kernelLevel n (2 * l), (∀ z ∈ kernelLevel n (2 * l), tr (y * z) = tr (x * z)) ∧
      meanProj n l * x * meanProj n l = y * meanProj n l := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_diag hx
  refine ⟨(n : ℂ)⁻¹ • ∑ i, y i, ?_, fun z hz => ?_, ?_⟩
  · rw [kernelLevel_two_mul]
    exact (level n l).smul_mem (sum_mem fun i _ => hy i) _
  · rw [kernelLevel_two_mul] at hz
    simp only [smul_mul_assoc, map_smul, Finset.sum_mul, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← siteUnit_commute Finset.notMem_range_self i i (hy i), mul_assoc,
      tr_siteUnit_mul Finset.notMem_range_self i i (mul_mem (hy i) hz), if_pos rfl]
  · simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : meanProj n l * y i = y i * meanProj n l :=
      commute_of_mem_loc (Finset.disjoint_singleton_left.2 Finset.notMem_range_self)
        (meanProj_mem_loc l) (hy i)
    rw [← mul_assoc, hc, mul_assoc (y i), mul_assoc (y i), meanProj_mul_siteUnit_mul_meanProj,
      mul_smul_comm]

/-- The diagonal projection implements the expectation of an even level onto the one below. -/
theorem exists_diagProj_mul_mul {l : ℕ} {x : TensorTower n}
    (hx : x ∈ level n (l + 1)) :
    ∃ y ∈ kernelLevel n (2 * l + 1), (∀ z ∈ kernelLevel n (2 * l + 1), tr (y * z) = tr (x * z)) ∧
      diagProj n l * x * diagProj n l = y * diagProj n l := by
  have hE : ∀ i : Fin n, siteUnit l i i ∈ level n (l + 1) := fun i =>
    loc_mono (by simp) (siteUnit_mem_loc l i i)
  refine ⟨∑ i, siteUnit l i i * x * siteUnit l i i, mem_kernelLevel_odd.2
    ⟨sum_mem fun i _ => mul_mem (mul_mem (hE i) hx) (hE i), fun i => ?_⟩, fun z hz => ?_, ?_⟩
  · rw [(siteUnit_mul_diagPart l i x).1, (siteUnit_mul_diagPart l i x).2]
  · have hc := (mem_kernelLevel_odd.1 hz).2
    calc tr ((∑ i, siteUnit l i i * x * siteUnit l i i) * z)
        = ∑ i, tr (x * (z * siteUnit l i i)) := by
          simp only [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, hc, mul_assoc, tr_mul_comm, mul_assoc, mul_assoc,
            siteUnit_mul_siteUnit_same]
      _ = tr (x * z) := by
          rw [← map_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]
  · simp only [diagProj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (∑ _, _), (siteUnit_mul_diagPart l i x).2, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [mul_assoc (siteUnit l i i), siteUnit_commute (T := Finset.range (l + 1))
        Finset.notMem_range_self i i hx, ← mul_assoc (siteUnit l i i), mul_assoc _ _ (_ * _),
        ← mul_assoc (siteUnit (l + 1) i i), siteUnit_commute_siteUnit (by omega), mul_assoc _ _
        (siteUnit (l + 1) i i), siteUnit_mul_siteUnit_same, ← mul_assoc]
    · rw [mul_assoc (siteUnit l j j), siteUnit_commute (T := Finset.range (l + 1))
        Finset.notMem_range_self j j hx, ← mul_assoc (siteUnit l j j), mul_assoc _ _ (_ * _),
        ← mul_assoc (siteUnit (l + 1) j j), siteUnit_commute_siteUnit (by omega), mul_assoc _ _
        (siteUnit (l + 1) i i), siteUnit_mul_siteUnit_of_ne _ hj, mul_zero, mul_zero]

/-- The next even level is spanned by the products around an averaging projection. -/
theorem span_meanProj (l : ℕ) :
    Submodule.span ℂ {z : TensorTower n | ∃ x ∈ kernelLevel n (2 * l + 1),
      ∃ y ∈ kernelLevel n (2 * l + 1), z = x * meanProj n l * y} =
      (level n (l + 1)).toSubalgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
  · rintro z ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, StarSubalgebra.mem_toSubalgebra]
    exact mul_mem (mul_mem (mem_kernelLevel_odd.1 hx).1 (loc_mono (by simp) (meanProj_mem_loc l)))
      (mem_kernelLevel_odd.1 hy).1
  · obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit (Finset.self_mem_range_succ l)
      (show z ∈ loc n (Finset.range (l + 1)) from hz)
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self] at hy
    refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
    have e : y p q * siteUnit l p q =
        (n : ℂ) • (y p q * siteUnit l p p * meanProj n l * siteUnit l q q) := by
      simp [meanProj, Finset.mul_sum, Finset.sum_mul, mul_assoc, siteUnit_mul_siteUnit, mul_ite,
        smul_smul, NeZero.ne n]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mul_mem ?_ (siteUnit_diag_mem l p),
      _, siteUnit_diag_mem l q, rfl⟩)
    exact kernelLevel_mono _ (by rw [kernelLevel_two_mul]; exact hy p q)

omit [NeZero n] in
/-- The next odd level is spanned by the products around a diagonal projection. -/
theorem span_diagProj (l : ℕ) :
    Submodule.span ℂ {z : TensorTower n | ∃ x ∈ level n (l + 1), ∃ y ∈ level n (l + 1),
      z = x * diagProj n l * y} =
      (kernelLevel n (2 * (l + 1) + 1)).toSubalgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
  · rintro z ⟨x, hx, y, hy, rfl⟩
    have h : ∀ {w}, w ∈ level n (l + 1) → w ∈ kernelLevel n (2 * (l + 1) + 1) := fun hw =>
      kernelLevel_mono _ (by rwa [kernelLevel_two_mul])
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, StarSubalgebra.mem_toSubalgebra]
    refine mul_mem (mul_mem (h hx) (sum_mem fun i _ => mul_mem (h ?_) ?_)) (h hy)
    · exact loc_mono (by simp) (siteUnit_mem_loc l i i)
    · exact siteUnit_diag_mem _ i
  · obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_diag hz
    refine Submodule.sum_mem _ fun i _ => ?_
    have hc : ∀ k m j : Fin n, siteUnit (l + 1) j j * siteUnit l k m =
        siteUnit l k m * siteUnit (l + 1) j j := fun k m j =>
      siteUnit_commute_siteUnit (by omega) j j k m
    have e : y i * siteUnit (l + 1) i i =
        ∑ k, y i * siteUnit l k i * diagProj n l * siteUnit l i k := by
      simp [diagProj, Finset.mul_sum, Finset.sum_mul, mul_assoc, hc]
      simp [← mul_assoc (siteUnit l _ _), siteUnit_mul_siteUnit, ite_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, sum_siteUnit_diag]
    rw [e]
    have hS : ∀ a b : Fin n, siteUnit l a b ∈ level n (l + 1) := fun a b =>
      loc_mono (by simp) (siteUnit_mem_loc l a b)
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.subset_span ⟨_, mul_mem (hy i) (hS k i), _, hS i k, rfl⟩

/-- The Markov property at an averaging projection. -/
theorem tr_mul_meanProj {l : ℕ} {x : TensorTower n} (hx : x ∈ kernelLevel n (2 * l + 1)) :
    tr (x * meanProj n l) = (n : ℂ)⁻¹ * tr x := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_diag hx
  simp only [meanProj, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    map_sum, mul_assoc, siteUnit_mul_siteUnit, mul_ite, mul_zero]
  simp [← siteUnit_commute Finset.notMem_range_self _ _ (hy _), apply_ite,
    tr_siteUnit_mul Finset.notMem_range_self _ _ (hy _)]

/-- The Markov property at a diagonal projection. -/
theorem tr_mul_diagProj {l : ℕ} {x : TensorTower n} (hx : x ∈ level n (l + 1)) :
    tr (x * diagProj n l) = (n : ℂ)⁻¹ * tr x := by
  have hE : ∀ i : Fin n, x * siteUnit l i i ∈ level n (l + 1) := fun i =>
    mul_mem hx (loc_mono (by simp) (siteUnit_mem_loc l i i))
  calc tr (x * diagProj n l)
      = ∑ i, (n : ℂ)⁻¹ * tr (x * siteUnit l i i) := by
        simp only [diagProj, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← siteUnit_commute Finset.notMem_range_self i i (hE i),
          tr_siteUnit_mul Finset.notMem_range_self i i (hE i), if_pos rfl]
    _ = (n : ℂ)⁻¹ * tr x := by
        rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]

/-- The Markov property of the kernel tower. -/
theorem tr_mul_kernelJones (k : ℕ) {x : TensorTower n} (hx : x ∈ kernelLevel n (k + 1)) :
    tr (x * kernelJones n (k + 1)) = (n : ℂ)⁻¹ * tr x := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rw [kernelJones_odd]
    exact tr_mul_meanProj hx
  · rw [kernelJones_even]
    exact tr_mul_diagProj (by
      rwa [show 2 * l + 1 + 1 = 2 * (l + 1) by ring, kernelLevel_two_mul] at hx)

/-- The trace of the first Jones projection is the inverse of the index. -/
theorem tr_kernelJones_one : tr (kernelJones n 1) = (n : ℂ)⁻¹ := by
  simpa [TensorTower.tr_one] using tr_mul_kernelJones (n := n) 0 (one_mem _)

/-- **The kernel tower is a Jones tower.** The levels, the Jones projections and the normalised
trace satisfy the laws of the iterated basic construction. -/
theorem isAlgebraicJonesTower_kernel :
    IsAlgebraicJonesTower (kernelLevel n) (kernelJones n) tr := by
  refine ⟨kernelLevel_mono, TensorTower.tr_one, fun _ x _ y _ => tr_mul_comm x y,
    fun _ x _ hx => tr_star_mul_self_pos x hx, by simp [kernelJones],
    isStarProjection_kernelJones, fun k x hx => ?_, fun k => ?_, fun k x hx => ?_⟩
  · rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [kernelJones_odd]
      exact exists_meanProj_mul_mul hx
    · rw [kernelJones_even]
      rw [show 2 * l + 1 + 1 = 2 * (l + 1) by ring, kernelLevel_two_mul] at hx
      exact exists_diagProj_mul_mul hx
  · rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [kernelJones_odd, show 2 * l + 2 = 2 * (l + 1) by ring, kernelLevel_two_mul]
      exact span_meanProj l
    · rw [kernelJones_even, show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring,
        show 2 * l + 1 + 1 = 2 * (l + 1) by ring, kernelLevel_two_mul]
      exact span_diagProj l
  · rw [tr_mul_kernelJones k hx, tr_kernelJones_one]

end SmallIndexSubfactors
