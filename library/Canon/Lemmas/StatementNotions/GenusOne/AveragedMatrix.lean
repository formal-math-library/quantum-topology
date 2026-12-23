/-
Averages of matrices of functions over a group of points.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix

/-!
# Averages of matrices of functions

Let a linear form on the functions of an affine group be the average over a group `Γ` of points. The
average over `Γ` of the conjugates of a matrix of functions is equivariant for `Γ`, and it has the
linear invariants of the matrix that are constant on `Γ`.

## Main results

* `StatementNotions.GenusOne.exists_averaged_matrix`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs TensorProduct WithConv

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {N : ℕ} {c : Fin N → Fin N → H}

/-- A linear form on matrices applied to a matrix of values. -/
theorem apply_map_eq {A : Type*} [AddCommGroup A] [Module ℂ A]
    (l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin N) (Fin N) A) (f : A →ₗ[ℂ] ℂ) :
    l (M.map f) = f (∑ i, ∑ j, l (Matrix.single i j 1) • M i j) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (M.map f)]
  simp only [map_sum, map_smul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **The average of a matrix of functions** over a group of points: it is equivariant, and it has
the linear invariants that are constant on the group. -/
theorem exists_averaged_matrix (hc : FDComod.IsComatrix (k := ℂ) c) {Γ : Subgroup (Points ℂ H ℂ)}
    {ω : WithConv (H →ₗ[ℂ] ℂ)} (h1 : ω.ofConv 1 = 1)
    (h0 : ∀ a : H, (∀ n ∈ Γ, n.hom a = 0) → ω.ofConv a = 0)
    (hω : ∀ n ∈ Γ, toConv n.hom.toLinearMap * ω = ω) (E : Matrix (Fin N) (Fin N) H) :
    ∃ B : Matrix (Fin N) (Fin N) H,
      (∀ m ∈ Γ, ∀ x : Points ℂ H ℂ, B.map (m * x * m⁻¹).hom =
        pointMatrix c m * B.map x.hom * pointMatrix c m⁻¹) ∧
      ∀ (x : Points ℂ H ℂ) (l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) (z : ℂ),
        (∀ n ∈ Γ, l (pointMatrix c n * E.map (n⁻¹ * x * n).hom * pointMatrix c n⁻¹) = z) →
          l (B.map x.hom) = z := by
  let u : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeLeft
  let v : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeRight
  let M := pointMatrix c v * E.map (v⁻¹ * u * v).hom * pointMatrix c v⁻¹
  let ψ (x : Points ℂ H ℂ) : H ⊗[ℂ] H →ₐ[ℂ] H :=
    Algebra.TensorProduct.productMap ((Algebra.ofId ℂ H).comp x.hom) (AlgHom.id ℂ H)
  let B : Matrix (Fin N) (Fin N) H := M.map fun a => TensorProduct.rid ℂ H (ω.ofConv.lTensor H a)
  have hB (x : Points ℂ H ℂ) (a : H ⊗[ℂ] H) :
      x.hom (TensorProduct.rid ℂ H (ω.ofConv.lTensor H a)) = ω.ofConv (ψ x a) := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [ψ, Algebra.ofId_apply, mul_comm, Algebra.algebraMap_eq_smul_one]
  have hM (x n : Points ℂ H ℂ) : M.map (n.hom.comp (ψ x)) =
      pointMatrix c n * E.map (n⁻¹ * x * n).hom * pointMatrix c n⁻¹ := by
    have hu : Points.map (n.hom.comp (ψ x)) u = x := Points.ext fun a => by
      simp [u, ψ, Algebra.ofId_apply]
    have hv : Points.map (n.hom.comp (ψ x)) v = n := Points.ext fun a => by simp [v, ψ]
    have h2 : Points.map (n.hom.comp (ψ x)) (v⁻¹ * u * v) = n⁻¹ * x * n := by
      rw [map_mul, map_mul, map_inv, hu, hv]
    have h3 : Points.map (n.hom.comp (ψ x)) v⁻¹ = n⁻¹ := by rw [map_inv, hv]
    rw [← h2, ← h3, pointMatrix_map, ← congrArg (pointMatrix c) hv, pointMatrix_map]
    simp only [M, Matrix.map_mul]
    rfl
  -- the value of a linear form at the average
  have key (x : Points ℂ H ℂ) (l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) : ∃ a : H,
      l (B.map x.hom) = ω.ofConv a ∧ ∀ n : Points ℂ H ℂ, n.hom a =
        l (pointMatrix c n * E.map (n⁻¹ * x * n).hom * pointMatrix c n⁻¹) := by
    refine ⟨ψ x (∑ i, ∑ j, l (Matrix.single i j 1) • M i j), ?_, fun n => ?_⟩
    · rw [← hB]
      exact apply_map_eq l M
        (x.hom.toLinearMap ∘ₗ (TensorProduct.rid ℂ H).toLinearMap ∘ₗ ω.ofConv.lTensor H)
    · rw [← hM]
      exact (apply_map_eq l M (n.hom.comp (ψ x)).toLinearMap).symm
  refine ⟨B, fun m hm x => ?_, fun x l z h => ?_⟩
  · ext i j
    let e : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j
    let e' : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ := e ∘ₗ
      LinearMap.mulRight ℂ (pointMatrix c m⁻¹) ∘ₗ LinearMap.mulLeft ℂ (pointMatrix c m)
    obtain ⟨a, ha, ha'⟩ := key (m * x * m⁻¹) e
    obtain ⟨b, hb, hb'⟩ := key x e'
    change e (B.map (m * x * m⁻¹).hom) = e' (B.map x.hom)
    -- the translate of `a` by `m`
    let t : H →ₗ[ℂ] H := (TensorProduct.lid ℂ H).toLinearMap ∘ₗ
      m.hom.toLinearMap.rTensor H ∘ₗ Coalgebra.comul
    have ht (f : H →ₗ[ℂ] ℂ) : (toConv m.hom.toLinearMap * toConv f).ofConv a = f (t a) := by
      rw [LinearMap.convMul_apply]
      change _ = f (TensorProduct.lid ℂ H (m.hom.toLinearMap.rTensor H (Coalgebra.comul a)))
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v => simp
    have h2 : ω.ofConv a = ω.ofConv (t a) := by
      rw [← ht]
      exact (congrArg (fun f : WithConv (H →ₗ[ℂ] ℂ) => f.ofConv a) (hω m hm)).symm
    rw [ha, hb, h2, ← sub_eq_zero, ← map_sub]
    refine h0 _ fun n hn => ?_
    rw [map_sub, sub_eq_zero, hb']
    refine (ht n.hom.toLinearMap).symm.trans ?_
    change (m * n).hom a = _
    rw [ha']
    change (pointMatrix c (m * n) * E.map ((m * n)⁻¹ * (m * x * m⁻¹) * (m * n)).hom *
      pointMatrix c (m * n)⁻¹) i j = (pointMatrix c m * (pointMatrix c n *
        E.map (n⁻¹ * x * n).hom * pointMatrix c n⁻¹) * pointMatrix c m⁻¹) i j
    rw [mul_inv_rev, pointMatrix_mul hc, pointMatrix_mul hc,
      show n⁻¹ * m⁻¹ * (m * x * m⁻¹) * (m * n) = n⁻¹ * x * n by group]
    simp only [Matrix.mul_assoc]
  · obtain ⟨a, ha, ha'⟩ := key x l
    have h2 := h0 (a - algebraMap ℂ H z) fun n hn => by
      rw [map_sub, ha', h n hn, AlgHom.commutes]
      exact sub_self z
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, sub_eq_zero] at h2
    rw [ha, h2, smul_eq_mul, mul_one]

end StatementNotions.GenusOne

end
