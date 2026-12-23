import Canon.Lemmas.PerronFrobenius.FusionRing
import Mathlib.NumberTheory.Real.Irrational

/-!
# Fusion rings with the Haagerup fusion rules

Let `A` be a fusion ring whose basis consists of the six elements `1, a, a², r, a r, a² r`, where

`a³ = 1`, `r a = a² r`, `r² = 1 + (1 + a + a²) r`.

These are the fusion rules of the even part of a Haagerup subfactor. The basis is given as a
family `b` indexed by a type `ι` with a bijection `e : Fin 6 ≃ ι` such that `b (e j)` is the
`j`-th of the six elements.

* `ZPlusRingB.Haagerup.exists_equiv`: such a bijection exists as soon as the set of basis elements
  is `{1, a, a², r, a r, a² r}`, `a ≠ 1` and `a r ≠ r`.
* `ZPlusRingB.Haagerup.FPdim_a`, `ZPlusRingB.Haagerup.FPdim_r`,
  `ZPlusRingB.Haagerup.FPdimRing_eq`: the Frobenius–Perron dimensions are `1` for `a` and
  `(3 + √13) / 2` for `r`, and `6 + 9 (3 + √13) / 2` for the ring.
* `ZPlusRingB.Haagerup.repr_eq_of_mul_a_eq`, `ZPlusRingB.Haagerup.repr_eq_of_mul_r_eq`: an
  element that commutes with `a` has equal coordinates at `r, a r, a² r`, and one that commutes
  with `r` has equal coordinates at `a, a²`.
* `ZPlusRingB.Haagerup.false_of_ringHom_commute`: no fusion ring of the same Frobenius–Perron
  dimension maps to `A` by a ring homomorphism with non-negative matrix whose image commutes
  with `a` and `r`. This is the step that excludes a braided fusion category in the categorical
  Morita class of a fusion category with these fusion rules.

The file begins with three general facts on the coordinates of a product in a ring with a finite
basis.
-/

open Module

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- The coordinates of a product in terms of the coordinates of the left factor. -/
theorem repr_mul_eq_sum_left [Fintype ι] (b : Basis ι ℤ A) (x y : A) (k : ι) :
    b.repr (x * y) k = ∑ i, b.repr x i * b.repr (b i * y) k := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

/-- The coordinates of a product in terms of the coordinates of the right factor. -/
theorem repr_mul_eq_sum_right [Fintype ι] (b : Basis ι ℤ A) (x y : A) (k : ι) :
    b.repr (x * y) k = ∑ i, b.repr y i * b.repr (x * b i) k := by
  conv_lhs => rw [← b.sum_repr y]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

/-- In a ring with a finite basis whose products have coordinates `≥ 0`, a coordinate of the
product of two elements with coordinates `≥ 0` is at least the contribution of any one pair of
basis elements. -/
theorem repr_mul_repr_mul_le [Fintype ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b) {x y : A}
    (hx : ∀ i, 0 ≤ b.repr x i) (hy : ∀ i, 0 ≤ b.repr y i) (p q k : ι) :
    b.repr x p * b.repr y q * b.repr (b p * b q) k ≤ b.repr (x * y) k := by
  classical
  rw [repr_mul_eq_sum_left b x y k]
  have h1 : b.repr x p * b.repr (b p * y) k ≤ ∑ i, b.repr x i * b.repr (b i * y) k :=
    Finset.single_le_sum (f := fun i => b.repr x i * b.repr (b i * y) k)
      (fun i _ => mul_nonneg (hx i) (repr_mul_nonneg b hb (repr_basis_nonneg b i) hy k))
      (Finset.mem_univ p)
  refine le_trans ?_ h1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hx p)
  rw [repr_mul_eq_sum_right b (b p) y k]
  exact Finset.single_le_sum (f := fun i => b.repr y i * b.repr (b p * b i) k)
    (fun i _ => mul_nonneg (hy i) (hb p i k)) (Finset.mem_univ q)

namespace Haagerup

section Relations

variable {a r : A}

/-- From `a³ = 1`: the product `a (a a)` is `1`. -/
theorem a_mul_a_mul_a (ha3 : a ^ 3 = 1) : a * (a * a) = 1 := by
  rw [← ha3, pow_succ, pow_two, mul_assoc]

/-- From `a³ = 1`: three factors `a` on the left cancel. -/
theorem a_mul_a_mul_a_mul (ha3 : a ^ 3 = 1) (x : A) : a * (a * (a * x)) = x := by
  rw [← mul_assoc a a, ← mul_assoc, mul_assoc a a a, a_mul_a_mul_a ha3, one_mul]

/-- The relation `r a = a² r` with the square written out. -/
theorem r_mul_a (hra : r * a = a ^ 2 * r) : r * a = a * (a * r) := by
  rw [hra, pow_two, mul_assoc]

/-- The relation `r a = a² r` in front of a further factor. -/
theorem r_mul_a_mul (hra : r * a = a ^ 2 * r) (x : A) : r * (a * x) = a * (a * (r * x)) := by
  rw [← mul_assoc, r_mul_a hra, mul_assoc, mul_assoc]

/-- The relation `r² = 1 + (1 + a + a²) r` written out. -/
theorem r_mul_r (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) :
    r * r = 1 + r + a * r + a * (a * r) := by
  rw [← pow_two, hrr]
  noncomm_ring

end Relations

section Basis

variable {b : Basis ι ℤ A} {a r : A} (e : Fin 6 ≃ ι)
  (he : ∀ j, b (e j) = ![1, a, a ^ 2, r, a * r, a ^ 2 * r] j)

include he

/-- Right multiplication by `a` permutes the six basis elements:
`1 ↦ a ↦ a² ↦ 1` and `r ↦ a² r ↦ a r ↦ r`. -/
theorem basis_mul_a (ha3 : a ^ 3 = 1) (hra : r * a = a ^ 2 * r) (j : Fin 6) :
    b (e j) * a = b (e (![1, 2, 0, 5, 3, 4] j)) := by
  have h1 := a_mul_a_mul_a ha3
  have h2 := a_mul_a_mul_a_mul ha3
  have h3 := r_mul_a hra
  fin_cases j <;> simp [he, mul_assoc, pow_two, h1, h2, h3]

/-- Left multiplication by `a` permutes the six basis elements:
`1 ↦ a ↦ a² ↦ 1` and `r ↦ a r ↦ a² r ↦ r`. -/
theorem a_mul_basis (ha3 : a ^ 3 = 1) (j : Fin 6) :
    a * b (e j) = b (e (![1, 2, 0, 4, 5, 3] j)) := by
  have h1 := a_mul_a_mul_a ha3
  have h2 := a_mul_a_mul_a_mul ha3
  fin_cases j <;> simp [he, mul_assoc, pow_two, h1, h2]

/-- The products of the six basis elements with `r` on the right:
`1 r = r`, `a r = a r`, `a² r = a² r`, and `(aⁱ r) r = aⁱ + r + a r + a² r`. -/
theorem basis_mul_r (ha3 : a ^ 3 = 1) (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) (j : Fin 6) :
    b (e j) * r = ![b (e 3), b (e 4), b (e 5), b (e 0) + b (e 3) + b (e 4) + b (e 5),
      b (e 1) + b (e 3) + b (e 4) + b (e 5), b (e 2) + b (e 3) + b (e 4) + b (e 5)] j := by
  have h2 := a_mul_a_mul_a_mul ha3
  have h5 := r_mul_r hrr
  fin_cases j <;> simp [he, mul_assoc, pow_two, h2, h5, mul_add] <;> abel

/-- The products of the six basis elements with `r` on the left:
`r 1 = r`, `r a = a² r`, `r a² = a r`, `r r = 1 + r + a r + a² r`,
`r (a r) = a² + r + a r + a² r` and `r (a² r) = a + r + a r + a² r`. -/
theorem r_mul_basis (ha3 : a ^ 3 = 1) (hra : r * a = a ^ 2 * r)
    (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) (j : Fin 6) :
    r * b (e j) = ![b (e 3), b (e 5), b (e 4), b (e 0) + b (e 3) + b (e 4) + b (e 5),
      b (e 2) + b (e 3) + b (e 4) + b (e 5), b (e 1) + b (e 3) + b (e 4) + b (e 5)] j := by
  have h1 := a_mul_a_mul_a ha3
  have h2 := a_mul_a_mul_a_mul ha3
  have h3 := r_mul_a hra
  have h4 := r_mul_a_mul hra
  have h5 := r_mul_r hrr
  fin_cases j <;> simp [he, mul_assoc, pow_two, h1, h2, h3, h4, h5, mul_add] <;> abel

/-- An element that commutes with `a` has the same coordinate at `r`, at `a r` and at `a² r`. -/
theorem repr_eq_of_mul_a_eq (ha3 : a ^ 3 = 1) (hra : r * a = a ^ 2 * r) {x : A}
    (hx : x * a = a * x) :
    b.repr x (e 3) = b.repr x (e 4) ∧ b.repr x (e 4) = b.repr x (e 5) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e
  have h3 := congrArg (fun y => b.repr y (e 3)) hx
  have h4 := congrArg (fun y => b.repr y (e 4)) hx
  simp only [repr_mul_eq_sum_left b x a, repr_mul_eq_sum_right b a x, ← e.sum_comp,
    Fin.sum_univ_six, basis_mul_a e he ha3 hra, a_mul_basis e he ha3, Basis.repr_self,
    Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq] at h3 h4
  simp at h3 h4
  exact ⟨h4.symm.trans h3.symm, h3⟩

/-- An element that commutes with `r` has the same coordinate at `a` and at `a²`. -/
theorem repr_eq_of_mul_r_eq (ha3 : a ^ 3 = 1) (hra : r * a = a ^ 2 * r)
    (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) {x : A} (hx : x * r = r * x) :
    b.repr x (e 1) = b.repr x (e 2) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e
  have h4 := congrArg (fun y => b.repr y (e 4)) hx
  simp only [repr_mul_eq_sum_left b x r, repr_mul_eq_sum_right b r x, ← e.sum_comp,
    Fin.sum_univ_six, basis_mul_r e he ha3 hrr, r_mul_basis e he ha3 hra hrr] at h4
  simp at h4
  exact h4

end Basis

section FPdim

variable {b : Basis ι ℤ A} (hb : IsFusionRing b) {a r : A}

include hb

/-- In a fusion ring, a basis element `a` with `a³ = 1` has Frobenius–Perron dimension `1`. -/
theorem FPdim_a (ha3 : a ^ 3 = 1) (ha : a ∈ Set.range b) : FPdim b a = 1 := by
  obtain ⟨i, rfl⟩ := ha
  have h1 := FusionRing.one_le_FPdim_basis hb i
  have h3 : FPdim b (b i) ^ 3 = 1 := by
    have h := congrArg (FPdim b) ha3
    rw [FusionRing.FPdim_one hb, pow_succ, pow_two, FusionRing.FPdim_mul hb,
      FusionRing.FPdim_mul hb] at h
    rw [← h]
    ring
  exact (pow_eq_one_iff_of_nonneg (by linarith) (by norm_num)).1 h3

/-- In a fusion ring with a basis element `a` such that `a³ = 1`, an element `r` with
`r² = 1 + (1 + a + a²) r` has a Frobenius–Perron dimension `d` with `d² = 1 + 3 d`. -/
theorem FPdim_r_sq (ha3 : a ^ 3 = 1) (ha : a ∈ Set.range b)
    (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) : FPdim b r ^ 2 = 1 + 3 * FPdim b r := by
  have h := congrArg (FPdim b) hrr
  rw [pow_two, FusionRing.FPdim_mul hb, map_add, FusionRing.FPdim_one hb,
    FusionRing.FPdim_mul hb, map_add, map_add, FusionRing.FPdim_one hb, pow_two,
    FusionRing.FPdim_mul hb, FPdim_a hb ha3 ha] at h
  linarith

/-- In a fusion ring with a basis element `a` such that `a³ = 1`, a basis element `r` with
`r² = 1 + (1 + a + a²) r` has Frobenius–Perron dimension `(3 + √13) / 2`. -/
theorem FPdim_r (ha3 : a ^ 3 = 1) (ha : a ∈ Set.range b)
    (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) (hr : r ∈ Set.range b) :
    FPdim b r = (3 + √13) / 2 := by
  have h := FPdim_r_sq hb ha3 ha hrr
  obtain ⟨i, rfl⟩ := hr
  have h1 := FusionRing.one_le_FPdim_basis hb i
  have hs : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 13
  have h2 : (2 * FPdim b (b i) - 3 - √13) * (2 * FPdim b (b i) - 3 + √13) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · nlinarith

/-- **The Frobenius–Perron dimension of a fusion ring with the Haagerup fusion rules** is
`6 + 9 (3 + √13) / 2`: three basis elements have dimension `1` and three have dimension
`d = (3 + √13) / 2`, and `3 + 3 d² = 6 + 9 d`. -/
theorem FPdimRing_eq (ha3 : a ^ 3 = 1) (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) (e : Fin 6 ≃ ι)
    (he : ∀ j, b (e j) = ![1, a, a ^ 2, r, a * r, a ^ 2 * r] j) :
    FPdimRing b = 6 + 9 * ((3 + √13) / 2) := by
  have : Fintype ι := Fintype.ofEquiv _ e
  have hmem : ∀ j, ![1, a, a ^ 2, r, a * r, a ^ 2 * r] j ∈ Set.range b := fun j => ⟨e j, he j⟩
  have ha := FPdim_a hb ha3 (hmem 1)
  have hr2 := FPdim_r_sq hb ha3 (hmem 1) hrr
  rw [← FPdim_r hb ha3 (hmem 1) hrr (hmem 3), FPdimRing_eq_sum, ← e.sum_comp, Fin.sum_univ_six]
  simp only [he]
  simp [FusionRing.FPdim_mul hb, FusionRing.FPdim_one hb, ha, pow_two] at hr2 ⊢
  nlinarith

/-- In a fusion ring whose set of basis elements is `{1, a, a², r, a r, a² r}`, where `a³ = 1`,
`r² = 1 + (1 + a + a²) r`, `a ≠ 1` and `a r ≠ r`, the six elements are distinct, so they enumerate
the basis: the elements of the first three have dimension `1`, those of the last three do not,
and the elements of each triple differ by the hypotheses on `a`. -/
theorem exists_equiv (ha3 : a ^ 3 = 1) (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) (ha1 : a ≠ 1)
    (har : a * r ≠ r) (hrange : Set.range b = {1, a, a ^ 2, r, a * r, a ^ 2 * r}) :
    ∃ e : Fin 6 ≃ ι, ∀ j, b (e j) = ![1, a, a ^ 2, r, a * r, a ^ 2 * r] j := by
  set u : Fin 6 → A := ![1, a, a ^ 2, r, a * r, a ^ 2 * r] with hu
  have hmem : ∀ j, u j ∈ Set.range b := by
    intro j
    rw [hrange]
    fin_cases j <;> simp [u]
  have hFa := FPdim_a hb ha3 (hmem 1)
  have hFr := FPdim_r_sq hb ha3 (hmem 1) hrr
  have hFr1 : FPdim b r ≠ 1 := fun h => by
    rw [h] at hFr
    norm_num at hFr
  have hF : ∀ j, FPdim b (u j) = if j < 3 then 1 else FPdim b r := by
    intro j
    fin_cases j <;> simp [u, FusionRing.FPdim_mul hb, FusionRing.FPdim_one hb, hFa, pow_two]
  have h3 := a_mul_a_mul_a ha3
  have h3' := a_mul_a_mul_a_mul ha3
  have h01 : (1 : A) ≠ a := fun h => ha1 h.symm
  have h02 : (1 : A) ≠ a ^ 2 := fun h => ha1 (by
    calc a = a * 1 := (mul_one a).symm
      _ = a * a ^ 2 := by rw [← h]
      _ = 1 := by rw [pow_two, h3])
  have h12 : a ≠ a ^ 2 := fun h => ha1 (by
    have h' : a * a = a := by rw [← pow_two, ← h]
    have h'' : a * (a * a) = a := by rw [h', h']
    exact h''.symm.trans h3)
  have h34 : r ≠ a * r := fun h => har h.symm
  have h35 : r ≠ a ^ 2 * r := fun h => har (by
    calc a * r = a * (a ^ 2 * r) := by rw [← h]
      _ = r := by rw [pow_two, mul_assoc, h3'])
  have h45 : a * r ≠ a ^ 2 * r := fun h => har (by
    calc a * r = a * (a * (a * (a * r))) := by rw [h3']
      _ = a * (a * (a ^ 2 * r)) := by rw [pow_two, mul_assoc]
      _ = a * (a * (a * r)) := by rw [← h]
      _ = r := h3' r)
  have hlt : ∀ i j : Fin 6, i < j → u i ≠ u j := by
    intro i j hij h
    have hFij := congrArg (FPdim b) h
    rw [hF, hF] at hFij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h01 h | exact h02 h | exact h12 h | exact h34 h | exact h35 h | exact h45 h
      | exact hFr1 (by simpa using hFij.symm)
  have hinj : Function.Injective u := fun i j h => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hlt i j h' h
    · exact hlt j i h' h.symm
  choose g hg using hmem
  have hginj : Function.Injective g := fun i j h => hinj (by rw [← hg, ← hg, h])
  have hgsurj : Function.Surjective g := by
    intro k
    have hk : b k ∈ ({1, a, a ^ 2, r, a * r, a ^ 2 * r} : Set A) := hrange ▸ Set.mem_range_self k
    obtain ⟨j, hj⟩ : ∃ j, u j = b k := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with h | h | h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩, ⟨5, h.symm⟩]
    exact ⟨j, b.injective (by rw [hg, hj])⟩
  exact ⟨Equiv.ofBijective g ⟨hginj, hgsurj⟩, fun j => hg j⟩

/-- **No central homomorphism onto the Haagerup fusion rules.** Let `A` be a fusion ring with
basis `1, a, a², r, a r, a² r` subject to `a³ = 1`, `r a = a² r`, `r² = 1 + (1 + a + a²) r`.
There is no fusion ring `A'` of the same Frobenius–Perron dimension with a ring homomorphism
`f : A' → A` whose matrix has entries `≥ 0` and whose image commutes with `a` and with `r`.

Indeed the image of a basis element of `A'` is `c₀ + c₁ (a + a²) + c₃ (1 + a + a²) r`. If `c₃ = 0`
for all of them, the dimensions of the basis elements of `A'` are integers, and so is the
dimension of `A'`, whereas that of `A` is irrational. Otherwise the square of an image with
`c₃ ≠ 0` contains `a`, so every basis element of `A` occurs in the image of one of `A'`, and the
formula for the images of the regular elements gives `∑ᵢ c₁(f bᵢ') FPdim bᵢ' = FPdim a = 1`,
while each non-zero term is at least `2`. -/
theorem false_of_ringHom_commute {ι' A' : Type*} [Ring A'] {b' : Basis ι' ℤ A'}
    (hb' : IsFusionRing b') (ha3 : a ^ 3 = 1) (hra : r * a = a ^ 2 * r)
    (hrr : r ^ 2 = 1 + (1 + a + a ^ 2) * r) (e : Fin 6 ≃ ι)
    (he : ∀ j, b (e j) = ![1, a, a ^ 2, r, a * r, a ^ 2 * r] j) (f : A' →+* A)
    (hf : ∀ i j, 0 ≤ b.repr (f (b' i)) j) (hfa : ∀ x, f x * a = a * f x)
    (hfr : ∀ x, f x * r = r * f x) (hdim : FPdimRing b' = FPdimRing b) : False := by
  classical
  have := hb'.2.2
  cases nonempty_fintype ι'
  have : Fintype ι := Fintype.ofEquiv _ e
  have hZ := FusionRing.isZPlusBasis hb
  have hT := isTransitive_of_isFusionRing b hb
  have hne := FusionRing.nonempty hb
  have hmem : ∀ j, ![1, a, a ^ 2, r, a * r, a ^ 2 * r] j ∈ Set.range b := fun j => ⟨e j, he j⟩
  have hFa := FPdim_a hb ha3 (hmem 1)
  have hFr := FPdim_r hb ha3 (hmem 1) hrr (hmem 3)
  have hs0 := Real.sqrt_nonneg 13
  have hFP : ∀ x : A, FPdim b x = b.repr x (e 0) + b.repr x (e 1) + b.repr x (e 2) +
      (b.repr x (e 3) + b.repr x (e 4) + b.repr x (e 5)) * ((3 + √13) / 2) := by
    intro x
    have h := sum_repr_mul_map b (FPdimHom b hZ hT) x
    rw [← e.sum_comp, Fin.sum_univ_six] at h
    have hv : ∀ j, FPdimHom b hZ hT (b (e j)) =
        ![1, 1, 1, (3 + √13) / 2, (3 + √13) / 2, (3 + √13) / 2] j := by
      intro j
      change FPdim b (b (e j)) = _
      rw [he]
      fin_cases j <;>
        simp [FusionRing.FPdim_mul hb, FusionRing.FPdim_one hb, hFa, hFr, pow_two]
    simp only [hv] at h
    change _ = FPdim b x at h
    rw [← h]
    simp
    ring
  have hmap : ∀ y, FPdim b (f y) = FPdim b' y :=
    FPdim_map b' (FusionRing.isZPlusBasis hb') (isTransitive_of_isFusionRing b' hb') b hZ hT f hf
  have hc345 := fun i => repr_eq_of_mul_a_eq e he ha3 hra (hfa (b' i))
  have hc12 := fun i => repr_eq_of_mul_r_eq e he ha3 hra hrr (hfr (b' i))
  by_cases h : ∀ i, b.repr (f (b' i)) (e 3) = 0
  · have hint : ∀ i, FPdim b' (b' i) = ((b.repr (f (b' i)) (e 0) + b.repr (f (b' i)) (e 1) +
        b.repr (f (b' i)) (e 2) : ℤ) : ℝ) := by
      intro i
      rw [← hmap, hFP, ← (hc345 i).2, ← (hc345 i).1, h i]
      push_cast
      ring
    have hR : FPdimRing b' = ((∑ i, (b.repr (f (b' i)) (e 0) + b.repr (f (b' i)) (e 1) +
        b.repr (f (b' i)) (e 2)) ^ 2 : ℤ) : ℝ) := by
      rw [FPdimRing_eq_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hint i, Int.cast_pow]
    rw [hdim, FPdimRing_eq hb ha3 hrr e he] at hR
    have hirr : Irrational (√13) := by
      simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 13 by decide)
    refine hirr ⟨(2 * (∑ i, (b.repr (f (b' i)) (e 0) + b.repr (f (b' i)) (e 1) +
        b.repr (f (b' i)) (e 2)) ^ 2 : ℤ) - 39) / 9, ?_⟩
    push_cast at hR ⊢
    linarith
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have hc3 : 1 ≤ b.repr (f (b' i)) (e 3) := by
      have := hf i (e 3)
      omega
    have hc4 : b.repr (f (b' i)) (e 4) = b.repr (f (b' i)) (e 3) := (hc345 i).1.symm
    have h43 : b.repr (b (e 4) * b (e 3)) (e 1) = 1 := by
      have h4 := basis_mul_r e he ha3 hrr 4
      rw [show b (e 3) = r by simpa using he 3, h4]
      simp
    have hzz : 1 ≤ b.repr (f (b' i) * f (b' i)) (e 1) := by
      have h1 := repr_mul_repr_mul_le b hZ (hf i) (hf i) (e 4) (e 3) (e 1)
      rw [h43, hc4, mul_one] at h1
      nlinarith
    obtain ⟨m, hm⟩ : ∃ m, b.repr (f (b' m)) (e 1) ≠ 0 := by
      by_contra hcon
      have h0 : b.repr (f (b' i) * f (b' i)) (e 1) = 0 := by
        rw [← map_mul, ← b'.sum_repr (b' i * b' i), map_sum, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_zsmul, map_zsmul, Finsupp.smul_apply, not_not.1 (not_exists.1 hcon m),
          smul_zero]
      omega
    obtain ⟨i₀, hi₀⟩ := hb'.2.1
    have h00 : b.repr (f (b' i₀)) (e 0) ≠ 0 := by
      rw [hi₀, map_one, ← show b (e 0) = 1 by simpa using he 0]
      simp
    have hsurj : ∀ j, ∃ i', b.repr (f (b' i')) j ≠ 0 := by
      intro j
      obtain ⟨j, rfl⟩ := e.surjective j
      fin_cases j
      · exact ⟨i₀, h00⟩
      · exact ⟨m, hm⟩
      · exact ⟨m, fun h => hm ((hc12 m).trans h)⟩
      · exact ⟨i, hi⟩
      · exact ⟨i, fun h => hi ((hc345 i).1.trans h)⟩
      · exact ⟨i, fun h => hi (((hc345 i).1.trans (hc345 i).2).trans h)⟩
    have hsum := FusionRing.map_FPdim_basis hb' hb f hf hsurj (e 1)
    have hpos := FusionRing.one_le_FPdimRing hb
    rw [hdim, div_self (by linarith), one_mul, show b (e 1) = a by simpa using he 1, hFa]
      at hsum
    have hle := Finset.single_le_sum (f := fun i' => (b.repr (f (b' i')) (e 1) : ℝ) *
      FPdim b' (b' i')) (fun i' _ => mul_nonneg (by exact_mod_cast hf i' (e 1))
        (by linarith [FusionRing.one_le_FPdim_basis hb' i'])) (Finset.mem_univ m)
    have hm1 : (1 : ℝ) ≤ b.repr (f (b' m)) (e 1) := by
      have := hf m (e 1)
      exact_mod_cast (by omega : 1 ≤ b.repr (f (b' m)) (e 1))
    have hFm : (2 : ℝ) * b.repr (f (b' m)) (e 1) ≤ FPdim b' (b' m) := by
      rw [← hmap, hFP, ← hc12 m]
      have h0 : (0 : ℝ) ≤ b.repr (f (b' m)) (e 0) := by exact_mod_cast hf m (e 0)
      have h3 : (0 : ℝ) ≤ b.repr (f (b' m)) (e 3) := by exact_mod_cast hf m (e 3)
      have h4 : (0 : ℝ) ≤ b.repr (f (b' m)) (e 4) := by exact_mod_cast hf m (e 4)
      have h5 : (0 : ℝ) ≤ b.repr (f (b' m)) (e 5) := by exact_mod_cast hf m (e 5)
      have hd : (0 : ℝ) ≤ (3 + √13) / 2 := by positivity
      nlinarith [mul_nonneg (add_nonneg (add_nonneg h3 h4) h5) hd]
    rw [hsum] at hle
    nlinarith

end FPdim

end Haagerup

end ZPlusRingB
