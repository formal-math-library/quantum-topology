/-
The powers of the curves of slope `(1, m)` in the skein module of the solid torus, and bases
obtained from a basis by a triangular change.
-/
import Canon.Lemmas.Skein.SolidTorus
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Powers of twisted longitudes in the solid torus

In the skein algebra of the torus the curve of slope `(1, m)` is the longitude `(1, 0)` with `m`
twists.  Its powers are combinations of the threaded elements `(j, j m)_T`, by the product-to-sum
formula, and in the skein module of the solid torus the class of `(j, j m)_T` is a unit times
the `j`-th power of the core plus lower powers.  So the class of the `k`-th power of `(1, m)_T`
is a unit times the class of the `k`-th power of `(1, 0)_T` plus a combination of the classes of
the lower powers.

A family of vectors obtained from a basis indexed by `Fin n` by such a triangular change, with
units on the diagonal, is again a basis.

## Main results

* `Skein.threaded_one_pow_sub_mem`: `(1, m)_T ^ (k + 1) - (k + 1, (k + 1) m)_T` is a combination
  of the `(j, j m)_T` with `j ≤ k`.
* `Skein.exists_unit_solidTorusClass_pow_sub_mem_coreSpan`: the class of `(1, m)_T ^ (k + 1)` in
  the solid torus.
* `Skein.exists_apply_solidTorusClass_pow_eq`: the same for the images under a linear map, as
  a sum.
* `Skein.exists_basis_of_triangular`: a triangular change of a basis with units on the diagonal
  gives a basis.
-/

namespace Skein

open QuantumTorus

section Twist

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The product-to-sum formula for the curve of slope `(1, m)` and the threaded element
`(j, j m)_T` on the same line:
`(1, m)_T (j, j m)_T = (j + 1, (j + 1) m)_T + (j - 1, (j - 1) m)_T`. -/
theorem threaded_one_mul_threaded_multiple (m j : ℤ) :
    threaded A detForm (1, m) * threaded A detForm (j, j * m) =
      threaded A detForm (j + 1, (j + 1) * m) + threaded A detForm (j - 1, (j - 1) * m) := by
  have h := threaded_pair_mul R A 1 m j (j * m)
  have e0 : (1 : ℤ) * (j * m) - m * j = 0 := by ring
  have e1 : threaded A detForm (1 + j, m + j * m) = threaded A detForm (j + 1, (j + 1) * m) := by
    congr 2 <;> ring
  have e2 : threaded A detForm (1 - j, m - j * m) = threaded A detForm (j - 1, (j - 1) * m) := by
    rw [← threaded_pair_neg]
    congr 2 <;> ring
  rw [e0, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul, e1, e2] at h
  exact h

/-- The span of the threaded elements `(j, j m)_T` with `0 ≤ j ≤ n`. -/
noncomputable def slopeSpan (m : ℤ) (n : ℕ) :
    Submodule R (symmetricSubalgebra (R := R) A detForm) :=
  Submodule.span R ((fun j : ℕ => threaded A detForm ((j : ℤ), (j : ℤ) * m)) '' Set.Iic n)

/-- The spans of the `(j, j m)_T`, `j ≤ n`, increase with `n`. -/
theorem slopeSpan_mono (m : ℤ) {n n' : ℕ} (h : n ≤ n') : slopeSpan R A m n ≤ slopeSpan R A m n' :=
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

/-- The threaded element `(j, j m)_T` lies in the span of these elements up to `n ≥ j`. -/
theorem threaded_mem_slopeSpan (m : ℤ) {j n : ℕ} (h : j ≤ n) :
    threaded A detForm ((j : ℤ), (j : ℤ) * m) ∈ slopeSpan R A m n :=
  Submodule.subset_span ⟨j, h, rfl⟩

/-- Multiplying by the curve of slope `(1, m)` raises the span of the `(j, j m)_T`, `j ≤ n`, into
the span of those with `j ≤ n + 1`. -/
theorem threaded_one_mul_mem_slopeSpan (m : ℤ) {n : ℕ}
    {x : symmetricSubalgebra (R := R) A detForm} (hx : x ∈ slopeSpan R A m n) :
    threaded A detForm (1, m) * x ∈ slopeSpan R A m (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j ≤ n := hj
    rw [threaded_one_mul_threaded_multiple]
    refine Submodule.add_mem _ ?_ ?_
    · have h := threaded_mem_slopeSpan R A m (j := j + 1) (n := n + 1) (by omega)
      push_cast at h
      exact h
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · have e : threaded A detForm (((0 : ℕ) : ℤ) - 1, (((0 : ℕ) : ℤ) - 1) * m) =
            threaded A detForm (((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ) * m) := by
          rw [← threaded_pair_neg]
          congr 2
          push_cast
          ring
        rw [e]
        exact threaded_mem_slopeSpan R A m (by omega)
      · have e : threaded A detForm ((j : ℤ) - 1, ((j : ℤ) - 1) * m) =
            threaded A detForm (((j - 1 : ℕ) : ℤ), ((j - 1 : ℕ) : ℤ) * m) := by
          congr 2 <;> push_cast [Nat.cast_sub hpos] <;> ring
        rw [e]
        exact threaded_mem_slopeSpan R A m (by omega)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- **Powers of a twisted longitude.**  The `(k + 1)`-st power of the curve of slope `(1, m)` is
the threaded element `(k + 1, (k + 1) m)_T` plus a combination of the `(j, j m)_T` with
`j ≤ k`. -/
theorem threaded_one_pow_sub_mem (m : ℤ) (k : ℕ) :
    threaded A detForm (1, m) ^ (k + 1) -
        threaded A detForm (((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ) * m) ∈ slopeSpan R A m k := by
  induction k with
  | zero =>
    have e : threaded A detForm (((0 + 1 : ℕ) : ℤ), ((0 + 1 : ℕ) : ℤ) * m) =
        threaded A detForm (1, m) := by
      congr 2
      push_cast
      ring
    rw [e, zero_add, pow_one, sub_self]
    exact zero_mem _
  | succ k ih =>
    have h1 := threaded_one_mul_mem_slopeSpan R A m ih
    have hrec := threaded_one_mul_threaded_multiple R A m ((k + 1 : ℕ) : ℤ)
    have e1 : threaded A detForm (((k + 1 : ℕ) : ℤ) + 1, (((k + 1 : ℕ) : ℤ) + 1) * m) =
        threaded A detForm (((k + 1 + 1 : ℕ) : ℤ), ((k + 1 + 1 : ℕ) : ℤ) * m) := by
      congr 2
    have e2 : threaded A detForm (((k + 1 : ℕ) : ℤ) - 1, (((k + 1 : ℕ) : ℤ) - 1) * m) =
        threaded A detForm ((k : ℤ), (k : ℤ) * m) := by
      congr 2 <;> push_cast <;> ring
    rw [e1, e2] at hrec
    have key : threaded A detForm (1, m) ^ (k + 1 + 1) -
        threaded A detForm (((k + 1 + 1 : ℕ) : ℤ), ((k + 1 + 1 : ℕ) : ℤ) * m) =
        threaded A detForm (1, m) * (threaded A detForm (1, m) ^ (k + 1) -
          threaded A detForm (((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ) * m)) +
          threaded A detForm ((k : ℤ), (k : ℤ) * m) := by
      rw [mul_sub, hrec, ← pow_succ']
      abel
    rw [key]
    exact Submodule.add_mem _ h1 (threaded_mem_slopeSpan R A m (by omega))

/-- The classes in the solid torus of the combinations of the `(j, j m)_T`, `j ≤ n`, are
combinations of the powers of the core up to the `n`-th. -/
theorem solidTorusClass_mem_coreSpan_of_mem_slopeSpan (m : ℤ) {n : ℕ}
    {x : symmetricSubalgebra (R := R) A detForm} (hx : x ∈ slopeSpan R A m n) :
    solidTorusClass R A x ∈ coreSpan R A n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact coreSpan_mono R A hj (solidTorusClass_mem_coreSpan_nat R A j _)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- **The class of a power of a twisted longitude in the solid torus.**  The class of the
`(k + 1)`-st power of the curve of slope `(1, m)` is a unit times the `(k + 1)`-st power of the
core, plus a combination of the powers of the core up to the `k`-th. -/
theorem exists_unit_solidTorusClass_pow_sub_mem_coreSpan (m : ℤ) (k : ℕ) :
    ∃ u : Rˣ, solidTorusClass R A (threaded A detForm (1, m) ^ (k + 1)) -
        (u : R) • solidTorusClass R A (threaded A detForm (1, 0) ^ (k + 1)) ∈ coreSpan R A k := by
  refine ⟨(-A⁻¹ ^ 3) ^ (((k + 1 : ℕ) : ℤ) * m) * A ^ (-((k : ℤ) * (((k + 1 : ℕ) : ℤ) * m))), ?_⟩
  have h1 := solidTorusClass_mem_coreSpan_of_mem_slopeSpan R A m (threaded_one_pow_sub_mem R A m k)
  have h2 := solidTorusClass_sub_mem_coreSpan R A k (((k + 1 : ℕ) : ℤ) * m)
  rw [map_sub] at h1
  have h3 := Submodule.add_mem _ h1 h2
  rwa [sub_add_sub_cancel] at h3

/-- **The image of a power of a twisted longitude.**  For a linear map `Ψ` out of the skein
module of the solid torus, the image of the class of the `k`-th power of the curve of slope
`(1, m)` is a unit times the image of the class of the `k`-th power of the longitude `(1, 0)`,
plus a combination of the images of the classes of its lower powers. -/
theorem exists_apply_solidTorusClass_pow_eq {N : Type*} [AddCommGroup N] [Module R N]
    (Ψ : SolidTorusSkein R A →ₗ[R] N) (m : ℤ) (k : ℕ) :
    ∃ (u : Rˣ) (c : ℕ → R), Ψ (solidTorusClass R A (threaded A detForm (1, m) ^ k)) =
      (u : R) • Ψ (solidTorusClass R A (threaded A detForm (1, 0) ^ k)) +
        ∑ i ∈ Finset.range k, c i • Ψ (solidTorusClass R A (threaded A detForm (1, 0) ^ i)) := by
  rcases k with _ | k
  · exact ⟨1, 0, by simp⟩
  obtain ⟨u, hu⟩ := exists_unit_solidTorusClass_pow_sub_mem_coreSpan R A m k
  have himg : (fun j : ℕ => solidTorusClass R A (threaded A detForm (1, 0) ^ j)) '' Set.Iic k =
      Set.range fun i : Fin (k + 1) =>
        solidTorusClass R A (threaded A detForm (1, 0) ^ (i : ℕ)) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.le_of_lt_succ i.2, rfl⟩
  rw [coreSpan, himg, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c', hc'⟩ := hu
  refine ⟨u, fun i => if h : i < k + 1 then c' ⟨i, h⟩ else 0, ?_⟩
  have h1 := congrArg Ψ hc'
  rw [map_sub, map_smul, map_sum] at h1
  rw [Finset.sum_range, ← sub_eq_iff_eq_add', ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  simp only [dif_pos i.2]

end Twist

section Triangular

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]

/-- **A triangular change of a basis.**  Let `b₀` be a basis indexed by `Fin n`, the restriction
of a sequence `w`, and `v` a family such that `v k` is a unit times `w k` plus a combination of
the `w i` with `i < k`.  Then `v` is a basis. -/
theorem exists_basis_of_triangular {n : ℕ} (b₀ : Module.Basis (Fin n) R N) (w : ℕ → N)
    (hw : ∀ k : Fin n, b₀ k = w k) (v : Fin n → N) (u : Fin n → Rˣ) (c : Fin n → ℕ → R)
    (hv : ∀ k : Fin n, v k = (u k : R) • w k + ∑ i ∈ Finset.range k, c k i • w i) :
    ∃ b : Module.Basis (Fin n) R N, ∀ k, b k = v k := by
  classical
  -- the coordinates of the lower terms
  have hlow : ∀ (k j : Fin n) (i : ℕ), i < (k : ℕ) →
      b₀.repr (w i) j = if (j : ℕ) = i then 1 else 0 := by
    intro k j i hi
    have hin : i < n := hi.trans k.2
    have e : w i = b₀ ⟨i, hin⟩ := (hw ⟨i, hin⟩).symm
    rw [e, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Fin.ext_iff, eq_comm]
  have hrepr : ∀ k j : Fin n, b₀.repr (v k) j =
      (u k : R) * (if j = k then 1 else 0) +
        ∑ i ∈ Finset.range k, c k i * (if (j : ℕ) = i then 1 else 0) := by
    intro k j
    rw [hv k, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, ← hw k, Module.Basis.repr_self, Finsupp.single_apply]
    congr 1
    · simp only [smul_eq_mul, eq_comm]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hlow k j i (Finset.mem_range.1 hi)]
  have htri : (b₀.toMatrix v).IsUpperTriangular := by
    intro j k hkj
    have hkj' : (k : ℕ) < (j : ℕ) := hkj
    have hne : j ≠ k := fun h => by rw [h] at hkj'; exact lt_irrefl _ hkj'
    rw [Module.Basis.toMatrix_apply, hrepr, if_neg hne, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [if_neg (by omega), mul_zero]
  have hdiag : ∀ k : Fin n, b₀.toMatrix v k k = (u k : R) := by
    intro k
    rw [Module.Basis.toMatrix_apply, hrepr, if_pos rfl, mul_one]
    have : ∑ i ∈ Finset.range k, c k i * (if (k : ℕ) = i then (1 : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [if_neg (by omega), mul_zero]
    rw [this, add_zero]
  have hdet : IsUnit (b₀.det v) := by
    rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular htri]
    simp only [hdiag]
    exact ⟨∏ k, u k, by simp⟩
  obtain ⟨hli, hsp⟩ := b₀.is_basis_iff_det.2 hdet
  exact ⟨Module.Basis.mk hli hsp.ge, fun k => Module.Basis.mk_apply hli hsp.ge k⟩

end Triangular

end Skein
