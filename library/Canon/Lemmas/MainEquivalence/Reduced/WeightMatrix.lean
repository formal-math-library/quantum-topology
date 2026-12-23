import Canon.MainEquivalence.BorelForm

/-!
# Matrices of points in coordinates by weights

A representation in coordinates by weights gives each point of a split reductive group a matrix. The
matrix of a product of positive root points is unitriangular for the heights of the weights.

## Main definition

* `HopfAlgebra.CellDatum.pointMatrix`

## Main results

* `HopfAlgebra.CellDatum.eq_add_nsmul_root_of_coeff_ne_zero`: the entries of a root point.
* `HopfAlgebra.CellDatum.pointMatrix_apply_of_le`
-/

noncomputable section

universe u

open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H : Type u} {R ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [CommRing R] [Algebra k R] {n : ℕ}

/-- The matrix of a point in coordinates of a representation. -/
def pointMatrix (c : Fin n → Fin n → H) (g : Points k H R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.of c).map g.val.ofConv

/-- The matrix of a product. -/
theorem pointMatrix_mul {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (g h : Points k H R) : pointMatrix c (g * h) = pointMatrix c g * pointMatrix c h :=
  map_comatrix_convMul hc g.val h.val

/-- The matrix of the unit. -/
theorem pointMatrix_one {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) :
    pointMatrix c (1 : Points k H R) = 1 :=
  map_comatrix_convOne hc

variable (D : CellDatum k H ι X Y) {c : Fin n → Fin n → H} {χ : Fin n → X}
  (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)

include hχ in
/-- The matrix of a torus point is diagonal. -/
theorem pointMatrix_tor (t : Multiplicative X →* R) :
    pointMatrix c (D.tor t) = Matrix.diagonal fun p ↦ t (ofAdd (χ p)) := by
  ext p q
  change AddMonoidAlgebra.lift k R X t (D.torus (c p q)) = _
  rw [hχ, Matrix.diagonal_apply]
  split_ifs
  · rw [AddMonoidAlgebra.lift_single, one_smul]
  · rw [map_zero]

include hχ in
/-- The entries of a root point are polynomials in the parameter whose exponents are the
differences of the weights. -/
theorem eq_add_nsmul_root_of_coeff_ne_zero (hc : FDComod.IsComatrix (k := k) c) {i : ι}
    {p q : Fin n} {m : ℕ} (h : (D.root i (c p q)).coeff m ≠ 0) :
    χ p = χ q + m • D.P.root i := by
  have h1 := congrArg (fun g ↦ (pointMatrix c g p q).coeff m)
    (mul_inv_eq_iff_eq_mul.1 (D.isRootHom i).2.2)
  have h2 := D.pointMatrix_tor hχ (universalTorusPoint k X)
  rw [tor] at h2
  simp only [pointMatrix_mul hc, h2, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  have h3 (r : Polynomial (AddMonoidAlgebra k X)) : pointMatrix c (rootPoint (D.root i) r) p q =
      ((D.root i (c p q)).map (algebraMap k (AddMonoidAlgebra k X))).comp r := by
    rw [Polynomial.comp, Polynomial.eval₂_map]
    rfl
  have h4 (y : X) : universalTorusPoint k X (ofAdd y) =
    Polynomial.C (AddMonoidAlgebra.single y 1) := rfl
  rw [h3, h3, h4, h4, h4, Polynomial.comp_X, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map] at h1
  simp only [AddMonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self,
    RingHom.coe_id, CompTriple.comp_eq, AddMonoidAlgebra.single_mul_single, one_mul, add_zero,
    AddMonoidAlgebra.single_pow, one_pow, zero_add, mul_one] at h1
  rw [Finsupp.single_left_injective h (congrArg AddMonoidAlgebra.coeff h1), add_comm]

include hχ in
/-- **Positive root points are unitriangular** for the heights of the weights. -/
theorem pointMatrix_apply_of_le {R : Type u} [CommRing R] [Algebra k R]
    (hc : FDComod.IsComatrix (k := k) c) {S : Set ι} {r : Y} (hr : ∀ i ∈ S, 0 < D.P.root' i r)
    {u : Points k H R} (hu : u ∈ D.rootSubgroup S) {p q : Fin n}
    (h : D.P.toLinearMap (χ p) r ≤ D.P.toLinearMap (χ q) r) :
    pointMatrix c u p q = (1 : Matrix (Fin n) (Fin n) R) p q := by
  have gen (i : ι) (hi : i ∈ S) (s : R) (p q : Fin n)
      (h : D.P.toLinearMap (χ p) r ≤ D.P.toLinearMap (χ q) r) :
      pointMatrix c (D.x i s) p q = (1 : Matrix (Fin n) (Fin n) R) p q := by
    have h0 : D.root i (c p q) = Polynomial.C ((D.root i (c p q)).coeff 0) := by
      ext m
      rw [Polynomial.coeff_C]
      split_ifs with hm
      · rw [hm]
      · by_contra hn
        have h1 := congrArg (fun y ↦ D.P.toLinearMap y r)
          (D.eq_add_nsmul_root_of_coeff_ne_zero hχ hc hn)
        simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply] at h1
        have h2 : 0 < m • D.P.toLinearMap (D.P.root i) r := nsmul_pos (hr i hi) hm
        omega
    have h1 : pointMatrix c (D.x i s) p q = pointMatrix c (D.x i (0 : R)) p q := by
      change Polynomial.aeval s (D.root i (c p q)) = Polynomial.aeval 0 (D.root i (c p q))
      rw [h0, Polynomial.aeval_C, Polynomial.aeval_C]
    rw [h1, x_zero, pointMatrix_one hc]
  induction hu using Subgroup.closure_induction'' generalizing p q with
  | mem g h' => obtain ⟨i, hi, s, rfl⟩ := h'; exact gen i hi s p q h
  | inv_mem g h' => obtain ⟨i, hi, s, rfl⟩ := h'; rw [x_inv]; exact gen i hi _ p q h
  | one => rw [pointMatrix_one hc]
  | mul g g' _ _ hg hg' =>
    have h1 (l : Fin n) : pointMatrix c g p l * pointMatrix c g' l q =
        pointMatrix c g p l * (1 : Matrix (Fin n) (Fin n) R) l q := by
      rcases le_or_gt (D.P.toLinearMap (χ l) r) (D.P.toLinearMap (χ q) r) with hl | hl
      · rw [hg' hl]
      · have hpl : p ≠ l := by
          rintro rfl
          exact hl.not_ge h
        rw [hg (h.trans hl.le), Matrix.one_apply_ne hpl, zero_mul, zero_mul]
    rw [← hg h, pointMatrix_mul hc, Matrix.mul_apply, Finset.sum_congr rfl fun l _ ↦ h1 l,
      ← Matrix.mul_apply, Matrix.mul_one]

end HopfAlgebra.CellDatum

end
