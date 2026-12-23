/-
Matrices of Laurent series over a chart of lattices.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.LatticeFunctor
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan
import Canon.Lemmas.LanglandsStatement.Satake.WindowEquations

/-!
# Frames of the lattices of a chart

Lattices between `tᴺ k⟦t⟧ⁿ` and `t⁻ᴺ k⟦t⟧ⁿ` are given on a chart by the row spans of a matrix `M`
with the identity in some columns, with entries in an algebra `R`. For a lattice `c k⟦t⟧ⁿ` on the
chart there are matrices `C` and `D` over `R((t))`, linear in the entries of `M`, whose values at
the point of the lattice are `c` and its inverse, and whose columns and rows take their values at
the point of any other lattice of this kind in this lattice and in its dual.

## Main results

* `SatakeTheory.exists_columnFrame`, `exists_rowFrame`.
-/

noncomputable section

open Matrix LaurentSeries

namespace SatakeTheory

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R] {n N : ℕ}

/-- The Laurent vector with given coefficients in the window. -/
def seriesVec (N : ℕ) (y : Fin n × Fin (2 * N) → R) (i : Fin n) : LaurentSeries R :=
  ∑ s : Fin (2 * N), HahnSeries.single ((s : ℤ) - N) (y (i, s))

/-- The value at a point of a Laurent vector. -/
theorem map_seriesVec (x : R →ₐ[k] k) (y : Fin n × Fin (2 * N) → R) (i : Fin n) :
    mapCoeffAlgHom x (seriesVec N y i) = windowVec N (fun p ↦ x (y p)) i := by
  refine HahnSeries.ext (funext fun m ↦ ?_)
  simp only [seriesVec, windowVec, LinearMap.coe_mk, AddHom.coe_mk, map_sum, HahnSeries.coeff_sum,
    coeff_mapCoeffAlgHom, HahnSeries.coeff_single]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp

/-- The value at a point of a constant series. -/
theorem map_constantSeries (x : R →ₐ[k] k) (f : LaurentSeries k) :
    mapCoeffAlgHom x (mapCoeffAlgHom (Algebra.ofId k R) f) = f :=
  HahnSeries.ext (funext fun m ↦ by simp [Algebra.ofId_apply])

/-- A vector in the span of the rows of a matrix with the identity in some columns. -/
theorem eq_sum_of_mem_span_row {ι : Type*} {m : ℕ} {J : Fin m → ι} {M : Matrix (Fin m) ι k}
    (hM : M.submatrix id J = 1) {w : ι → k} (hw : w ∈ Submodule.span k (Set.range M.row)) (i : ι) :
    w i = ∑ a, w (J a) * M a i := by
  by_cases hi : i ∈ Set.range J
  · obtain ⟨b, rfl⟩ := hi
    have hone (a : Fin m) : M a (J b) = if a = b then 1 else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun hM a) b
    simp [hone]
  · exact (Grassmannian.mem_span_row_iff hM).1 hw i hi

variable {c c' : Matrix (Fin n) (Fin n) (LaurentSeries k)} (h : c' * c = 1)
  (hc : ∀ i j, c i j ∈ degreeGE (-N : ℤ)) (hc' : ∀ i j, c' i j ∈ degreeGE (-N : ℤ))
  {d : ℕ} {M : Matrix (Fin d) (Fin n × Fin (2 * N)) R} {J : Fin d → Fin n × Fin (2 * N)}
  (hJ : M.submatrix id J = 1)

include hc hJ in
/-- The columns of a lattice move with it. -/
theorem exists_columnFrame : ∃ C : Matrix (Fin n) (Fin n) (LaurentSeries R), ∀ x : R →ₐ[k] k,
    (Submodule.span k (Set.range (M.map x).row) =
        Submodule.span k (Set.range (truncatedColumn N c)) → C.map (mapCoeffAlgHom x) = c) ∧
    ∀ a a' : Matrix (Fin n) (Fin n) (LaurentSeries k), a * a' = 1 → a' * a = 1 →
      (∀ i j, a i j ∈ degreeGE (-N : ℤ)) → (∀ i j, a' i j ∈ degreeGE (-N : ℤ)) →
      Submodule.span k (Set.range (M.map x).row) =
        Submodule.span k (Set.range (truncatedColumn N a)) →
      ∀ i j, (a' * C.map (mapCoeffAlgHom x)) i j ∈ degreeGE 0 := by
  let y (b : Fin n) : Fin n × Fin (2 * N) → k := truncate N fun i ↦ c i b
  have hx (x : R →ₐ[k] k) : (M.map x).submatrix id J = 1 := by
    rw [Matrix.submatrix_map, hJ, Matrix.map_one _ (map_zero x) (map_one x)]
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) (LaurentSeries R), ∀ (x : R →ₐ[k] k) (b : Fin n),
      (fun i ↦ C.map (mapCoeffAlgHom x) i b) = ((fun i ↦ c i b) - windowVec N (y b)) +
        windowVec N fun p ↦ ∑ a, y b (J a) * M.map x a p := by
    refine ⟨Matrix.of fun i b ↦ mapCoeffAlgHom (Algebra.ofId k R) (c i b - windowVec N (y b) i) +
      seriesVec N (fun p ↦ ∑ a, algebraMap k R (y b (J a)) * M a p) i, fun x b ↦ funext fun i ↦ ?_⟩
    rw [Matrix.map_apply, Matrix.of_apply, map_add, map_constantSeries, map_seriesVec]
    simp
  refine ⟨C, fun x ↦ ⟨fun hM ↦ ?_, fun a a' ha ha' hpa hpa' hM i b ↦ ?_⟩⟩
  · ext1 i b
    have hy : (fun p ↦ ∑ a, y b (J a) * M.map x a p) = y b := funext fun p ↦ by
      refine (eq_sum_of_mem_span_row (hx x) (hM ▸ Submodule.subset_span ⟨(b, 0), ?_⟩) p).symm
      funext p
      simp [truncatedColumn, y, truncate]
    have := congrFun (hC x b) i
    rw [hy, sub_add_cancel] at this
    exact this
  · change (a' *ᵥ fun i ↦ C.map (mapCoeffAlgHom x) i b) i ∈ _
    rw [hC x b, Matrix.mulVec_add]
    refine add_mem (mulVec_mem_bound hpa' (q := 0) (p := N) (by omega)
      (sub_windowVec_truncate_mem fun i ↦ hc i b) i) ?_
    refine (mem_span_truncatedColumns_iff ha ha' hpa hpa').1 (hM ▸ ?_) i
    have : (fun p ↦ ∑ a, y b (J a) * M.map x a p) = ∑ a, y b (J a) • (M.map x).row a :=
      funext fun p ↦ by simp [Matrix.row]
    rw [this]
    exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

include h hc hc' hJ in
/-- The rows of the inverse matrix move with the dual lattice. -/
theorem exists_rowFrame : ∃ D : Matrix (Fin n) (Fin n) (LaurentSeries R), ∀ x : R →ₐ[k] k,
    (Submodule.span k (Set.range (M.map x).row) =
        Submodule.span k (Set.range (truncatedColumn N c)) → D.map (mapCoeffAlgHom x) = c') ∧
    ∀ a : Matrix (Fin n) (Fin n) (LaurentSeries k), (∀ i j, a i j ∈ degreeGE (-N : ℤ)) →
      Submodule.span k (Set.range (M.map x).row) =
        Submodule.span k (Set.range (truncatedColumn N a)) →
      ∀ i j, (D.map (mapCoeffAlgHom x) * a) i j ∈ degreeGE 0 := by
  let z (r : Fin n) : Fin n × Fin (2 * N) → k := truncate N (c' r)
  let rev (p : Fin n × Fin (2 * N)) : Fin n × Fin (2 * N) := (p.1, p.2.rev)
  have hrev (p) : rev (rev p) = p := by simp [rev]
  have hx (x : R →ₐ[k] k) : (M.map x).submatrix id J = 1 := by
    rw [Matrix.submatrix_map, hJ, Matrix.map_one _ (map_zero x) (map_one x)]
  -- the corrected coefficients
  let w (r : Fin n) (p : Fin n × Fin (2 * N)) : R := algebraMap k R (z r p) -
    ∑ a, if rev p = J a then ∑ q, M a q * algebraMap k R (z r (rev q)) else 0
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin n) (LaurentSeries R), ∀ (x : R →ₐ[k] k) (r : Fin n),
      D.map (mapCoeffAlgHom x) r = (c' r - windowVec N (z r)) + windowVec N fun p ↦ x (w r p) := by
    refine ⟨Matrix.of fun r i ↦ mapCoeffAlgHom (Algebra.ofId k R) (c' r i - windowVec N (z r) i) +
      seriesVec N (w r) i, fun x r ↦ funext fun i ↦ ?_⟩
    rw [Matrix.map_apply, Matrix.of_apply, map_add, map_constantSeries, map_seriesVec]
    simp
  have hw (x : R →ₐ[k] k) (r : Fin n) (p) : x (w r p) = z r p -
      ∑ a, if rev p = J a then ∑ q, M.map x a q * z r (rev q) else 0 := by
    simp only [w, map_sub, map_sum, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      apply_ite x, map_mul, map_zero, Matrix.map_apply]
  have htail (r : Fin n) : c' r - windowVec N (z r) ∈ bound (N : ℤ) :=
    sub_windowVec_truncate_mem fun i ↦ hc' r i
  refine ⟨D, fun x ↦ ⟨fun hM ↦ ?_, fun a ha hM r j ↦ ?_⟩⟩
  · have hz (r : Fin n) : cᵀ *ᵥ windowVec N (z r) ∈ bound 0 := by
      have h1 : cᵀ *ᵥ windowVec N (z r) = cᵀ *ᵥ c' r - cᵀ *ᵥ (c' r - windowVec N (z r)) := by
        rw [← Matrix.mulVec_sub, sub_sub_cancel]
      rw [h1]
      refine sub_mem (fun i ↦ ?_)
        (mulVec_mem_bound (fun i j ↦ hc j i) (p := N) (by omega) (htail r))
      rw [Matrix.mulVec_transpose]
      have h2 : (c' r ᵥ* c) i = (1 : Matrix (Fin n) (Fin n) (LaurentSeries k)) r i := by
        rw [← h]
        rfl
      rw [h2, Matrix.one_apply]
      split_ifs
      · exact fun m hm ↦ HahnSeries.coeff_one.trans (if_neg (by omega))
      · exact zero_mem _
    ext1 r i
    have hy : (fun p ↦ x (w r p)) = z r := funext fun p ↦ by
      rw [hw, sub_eq_self]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have h3 := Grassmannian.dotProduct_eq_zero_span_iff.2
        (forall_dotProduct_truncatedColumns_iff.2 (hz r))
      rw [show Submodule.span k (Set.range (Matrix.row (truncatedColumn N c))) = _ from
        hM.symm] at h3
      rw [Grassmannian.dotProduct_eq_zero_span_iff.1 h3 a, ite_self]
    have := congrFun (hD x r) i
    rw [hy, sub_add_cancel] at this
    exact this
  · have h1 : (aᵀ *ᵥ D.map (mapCoeffAlgHom x) r) j ∈ degreeGE 0 := by
      rw [hD x r, Matrix.mulVec_add]
      refine add_mem (mulVec_mem_bound (fun i j ↦ ha j i) (q := 0) (p := N) (by omega) (htail r) j)
        (forall_dotProduct_truncatedColumns_iff.1 ?_ j)
      refine Grassmannian.dotProduct_eq_zero_span_iff.1 ?_
      rw [show Submodule.span k (Set.range (Matrix.row (truncatedColumn N a))) = _ from hM.symm]
      refine Grassmannian.dotProduct_eq_zero_span_iff.2 fun b ↦ ?_
      have hone (a : Fin d) : x (M b (J a)) = if b = a then 1 else 0 := by
        simpa [Matrix.one_apply] using congrFun (congrFun (hx x) b) a
      change ∑ p, M.map x b p * x (w r (rev p)) = 0
      simp only [hw, hrev]
      generalize hS : (fun a ↦ ∑ q, M.map x a q * z r (rev q)) = S
      have hS' (a : Fin d) : ∑ q, M.map x a q * z r (rev q) = S a := congrFun hS a
      simp only [hS', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp [hone]
    rwa [Matrix.mulVec_transpose] at h1

end SatakeTheory

end
