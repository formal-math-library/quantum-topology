import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates of an eigenline

If the eigenspace of a matrix is a line over a ring `H`, it stays one over a flat extension.  So a
semilinear automorphism that conjugates the matrix moves the coordinates of an eigenvector by a
common factor.

## Main results

* `StatementNotions.GenusOne.exists_mul_eq_of_eigenvector`: eigenvectors and semilinear automorphisms.
-/

open TensorProduct
open scoped Matrix

namespace StatementNotions.GenusOne

variable {R S H ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [CommRing H]
  [Algebra R H] [Fintype ι] [DecidableEq ι]

/-- If the eigenspace of a matrix is a line, it is one over a flat extension. -/
theorem mul_eq_mul_of_eigenvector {c : Matrix ι ι R} {h : ι → H} {t : H}
    (hc : ∀ l : ι → H, c.map (algebraMap R H) *ᵥ l = t • l → ∀ i j, l i * h j = l j * h i)
    {m : ι → S ⊗[R] H}
    (hm : c.map (algebraMap R (S ⊗[R] H)) *ᵥ m = ((1 : S) ⊗ₜ[R] t) • m) (i j : ι) :
    m i * 1 ⊗ₜ h j = m j * 1 ⊗ₜ h i := by
  let f : (ι → H) →ₗ[R] ι → H :=
    ((c.map (algebraMap R H)).mulVecLin - LinearMap.lsmul H (ι → H) t).restrictScalars R
  let g : (ι → H) →ₗ[R] H := LinearMap.mulRight R (h j) ∘ₗ LinearMap.proj i -
    LinearMap.mulRight R (h i) ∘ₗ LinearMap.proj j
  let e := piRight R S S fun _ : ι => H
  have hf (x : S ⊗[R] (ι → H)) : e (f.lTensor S x) =
      c.map (algebraMap R (S ⊗[R] H)) *ᵥ e x - ((1 : S) ⊗ₜ[R] t) • e x := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]; abel
    | tmul s l =>
      ext a
      simp [e, f, Matrix.mulVec, dotProduct, tmul_sub, tmul_sum, ← Algebra.smul_def, smul_tmul']
  have hg (x : S ⊗[R] (ι → H)) : g.lTensor S x = e x i * 1 ⊗ₜ h j - e x j * 1 ⊗ₜ h i := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, Pi.add_apply, Pi.add_apply]; ring
    | tmul s l => simp [e, g]
  have h0 : f.lTensor S (e.symm m) = 0 := e.injective <| by simp [hf, hm]
  obtain ⟨x, hx⟩ := (Module.Flat.lTensor_exact S f.exact_subtype_ker_map _).1 h0
  have h1 := hg (e.symm m)
  have h2 : g ∘ₗ (LinearMap.ker f).subtype = 0 := by
    ext l
    exact sub_eq_zero.2 (hc _ (sub_eq_zero.1 l.2) i j)
  rwa [e.apply_symm_apply, ← hx, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h2,
    LinearMap.lTensor_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h1

/-- A semilinear automorphism that conjugates a matrix by `y` moves an eigenvector `h` by `y` and a
common factor, if its eigenspace is a line. -/
theorem exists_mul_eq_of_eigenvector {c : Matrix ι ι R} {h : ι → H} {t : H}
    (hc : ∀ l : ι → H, c.map (algebraMap R H) *ᵥ l = t • l → ∀ i j, l i * h j = l j * h i)
    (hh : c.map (algebraMap R H) *ᵥ h = t • h) {ψ : S ≃+* S} {κ : S ⊗[R] H ≃+* S ⊗[R] H}
    (hκ : ∀ s, κ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) (ht : κ (1 ⊗ₜ t) = 1 ⊗ₜ t) {y y' : Matrix ι ι S}
    (hyy : y' * y = 1)
    (hy : c.map (algebraMap R S) * y = y * c.map fun r => ψ (algebraMap R S r)) :
    ∃ h' : ι → S ⊗[R] H, (∀ i, h' i = ∑ l, y' i l ⊗ₜ h l) ∧
      Ideal.span (Set.range h') = Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i) ∧
      ∀ i j, κ (1 ⊗ₜ h i) * h' j = κ (1 ⊗ₜ h j) * h' i := by
  let a := algebraMap S (S ⊗[R] H)
  let C := c.map (algebraMap R (S ⊗[R] H))
  let v : ι → S ⊗[R] H := fun i => 1 ⊗ₜ h i
  have hspan (A : Matrix ι ι S) (w : ι → S ⊗[R] H) :
      Ideal.span (Set.range (A.map a *ᵥ w)) ≤ Ideal.span (Set.range w) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact sum_mem fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  have hv : y.map a *ᵥ y'.map a *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, mul_eq_one_comm.1 hyy]
    simp
  let m := y.map a *ᵥ (κ ∘ v)
  have hm : C *ᵥ m = ((1 : S) ⊗ₜ[R] t) • m := by
    have h1 : C *ᵥ v = ((1 : S) ⊗ₜ[R] t) • v := by
      ext i
      have h2 := congr_arg (TensorProduct.mk R S H 1) (congr_fun hh i)
      simpa [Matrix.mulVec, dotProduct, C, v, tmul_sum, Algebra.algebraMap_eq_smul_one, smul_tmul']
        using h2
    have h2 : C * y.map a = y.map a * C.map κ := by
      have h3 := congr_arg (fun A : Matrix ι ι S => A.map a) hy
      simp only [Matrix.map_mul] at h3
      convert h3 using 2
      · rfl
      · ext i j
        exact hκ _
    have h3 : C.map κ *ᵥ (κ ∘ v) = ((1 : S) ⊗ₜ[R] t) • (κ ∘ v) := by
      ext i
      exact (κ.toRingHom.map_mulVec _ v i).symm.trans (by simp [h1, ht])
    rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul]
  have hm' : y'.map a *ᵥ m = κ ∘ v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hyy]
    simp
  refine ⟨y'.map a *ᵥ v, fun i => ?_, (hspan _ _).antisymm ?_, fun i j => ?_⟩
  · simp [Matrix.mulVec, dotProduct, a, v]
  · conv_lhs => rw [← hv]
    exact hspan _ _
  · have h1 := mul_eq_mul_of_eigenvector hc hm
    change (κ ∘ v) i * _ = (κ ∘ v) j * _
    rw [← hm']
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    linear_combination y'.map a i l * y'.map a j k * h1 l k

end StatementNotions.GenusOne
