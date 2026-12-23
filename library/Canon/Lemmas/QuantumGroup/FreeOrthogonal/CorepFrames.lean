import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Power
import Canon.QuantumGroup.Corepresentation

/-!
# Corepresentation matrices over arbitrary finite index sets

A unitary matrix over the algebra of a compact matrix quantum group is a corepresentation matrix
when the comultiplication sends it to the product of its two legs.  Tensor powers of the
fundamental matrix, block sums, Kronecker products and compressions along intertwining frames
are such matrices, and those indexed by `Fin m` are corepresentations.
-/

namespace FreeOrth

open Matrix CStarMinTensor
open scoped Kronecker

universe u

variable {n : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- A unitary matrix which the comultiplication sends to the product of its two legs. -/
structure IsCorepMat {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι G.carrier) :
    Prop where
  unitary : v ∈ _root_.unitary (Matrix ι ι G.carrier)
  comul_eq : v.map G.comul = v.map (inl G.carrier G.carrier) * v.map (inr G.carrier G.carrier)

variable {G} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The entries of the comultiplication of a corepresentation matrix. -/
theorem IsCorepMat.comul_apply {v : Matrix ι ι G.carrier} (hv : IsCorepMat G v) (i j : ι) :
    G.comul (v i j) = ∑ k, tmul (v i k) (v k j) := by
  have h := congrFun (congrFun hv.comul_eq i) j
  simpa [Matrix.mul_apply, inl_mul_inr] using h

/-- A matrix with the comultiplication of a corepresentation is a corepresentation matrix. -/
theorem IsCorepMat.of_comul {v : Matrix ι ι G.carrier}
    (hu : v ∈ _root_.unitary (Matrix ι ι G.carrier))
    (h : ∀ i j, G.comul (v i j) = ∑ k, tmul (v i k) (v k j)) : IsCorepMat G v :=
  ⟨hu, by ext i j; simp [Matrix.mul_apply, inl_mul_inr, h i j]⟩

/-- The fundamental matrix is a corepresentation matrix. -/
theorem IsCorepMat.fund : IsCorepMat G G.fund :=
  .of_comul G.fund_mem_unitary G.comul_fund

/-- The corepresentation of a corepresentation matrix indexed by `Fin m`. -/
def IsCorepMat.toUnitaryCorep {m : ℕ} {v : Matrix (Fin m) (Fin m) G.carrier}
    (hv : IsCorepMat G v) : UnitaryCorep G where
  dim := m
  mat := v
  mat_mem_unitary := hv.unitary
  comul_mat := hv.comul_apply

/-- The identity matrix is a corepresentation matrix. -/
theorem IsCorepMat.one : IsCorepMat G (1 : Matrix ι ι G.carrier) :=
  ⟨one_mem _, by simp [Matrix.map_one]⟩

/-- Renumbering the indices of a corepresentation matrix. -/
theorem IsCorepMat.submatrix {v : Matrix ι ι G.carrier} (hv : IsCorepMat G v) (e : κ ≃ ι) :
    IsCorepMat G (v.submatrix e e) := by
  have hu := Unitary.mem_iff.1 hv.unitary
  rw [star_eq_conjTranspose] at hu
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, hu.1,
      submatrix_one_equiv]
  · rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, hu.2,
      submatrix_one_equiv]
  · rw [← submatrix_map, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv, hv.comul_eq]

/-- Kronecker products of corepresentation matrices are corepresentation matrices. -/
theorem IsCorepMat.kronecker {v : Matrix ι ι G.carrier} {w : Matrix κ κ G.carrier}
    (hv : IsCorepMat G v) (hw : IsCorepMat G w) : IsCorepMat G (v ⊗ₖ w) := by
  refine .of_comul (kronecker_mem_unitary hv.unitary hw.unitary) fun i j => ?_
  simp only [kroneckerMap_apply, map_mul, hv.comul_apply, hw.comul_apply, Finset.sum_mul_sum,
    tmul_mul_tmul, Fintype.sum_prod_type]

/-- The tensor powers of the fundamental matrix are corepresentation matrices. -/
theorem IsCorepMat.wordPow (k : ℕ) : IsCorepMat G (FreeOrth.wordPow G.fund k) := by
  induction k with
  | zero => rw [wordPow_zero]; exact .one
  | succ k ih =>
    rw [wordPow_add]
    refine (ih.kronecker ?_).submatrix _
    have e : FreeOrth.wordPow G.fund 1 = G.fund.submatrix (Equiv.funUnique (Fin 1) (Fin n))
        (Equiv.funUnique (Fin 1) (Fin n)) := by
      ext I J
      exact wordPow_one_apply _ I J
    rw [e]
    exact IsCorepMat.fund.submatrix _

/-- Block sums of corepresentation matrices are corepresentation matrices. -/
theorem IsCorepMat.blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {σ : o → Type*}
    [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] {v : ∀ a, Matrix (σ a) (σ a) G.carrier}
    (hv : ∀ a, IsCorepMat G (v a)) : IsCorepMat G (Matrix.blockDiagonal' v) := by
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun a => (Unitary.mem_iff.1 (hv a).unitary).1)
  · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun a => (Unitary.mem_iff.1 (hv a).unitary).2)
  · rw [blockDiagonal'_map _ _ (map_zero _), blockDiagonal'_map _ _ (map_zero _),
      blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_mul]
    exact congrArg _ (funext fun a => (hv a).comul_eq)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- An algebra morphism fixes scalar matrices. -/
theorem map_scalarMat {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {F : Type*} [FunLike F B B'] [AlgHomClass F ℂ B B'] (φ : F) (T : Matrix κ ι ℂ) :
    (scalarMat B T).map φ = scalarMat B' T := by
  ext i j
  exact AlgHomClass.commutes φ _

/-- The compression of a corepresentation matrix along an isometry whose range projection
intertwines is a corepresentation matrix, and the isometry intertwines it. -/
theorem IsCorepMat.compress {w : Matrix κ κ G.carrier} (hw : IsCorepMat G w) {V : Matrix κ ι ℂ}
    (hV : Vᴴ * V = 1) (hP : V * Vᴴ ∈ intertwiners w w) :
    IsCorepMat G (FreeOrth.compress V w) ∧ V ∈ intertwiners (FreeOrth.compress V w) w := by
  obtain ⟨hu, hint⟩ := compress_mem hw.unitary hV hP
  refine ⟨⟨hu, ?_⟩, hint⟩
  have hr : scalarMat _ V * (FreeOrth.compress V w).map (inr G.carrier G.carrier) =
      w.map (inr G.carrier G.carrier) * scalarMat _ V := by
    have h := congrArg (fun M : Matrix κ ι G.carrier => M.map (inr G.carrier G.carrier))
      (mem_intertwiners.1 hint)
    simpa only [Matrix.map_mul, map_scalarMat] using h
  calc (FreeOrth.compress V w).map G.comul
      = scalarMat _ Vᴴ * (w.map (inl G.carrier G.carrier) * w.map (inr G.carrier G.carrier)) *
          scalarMat _ V := by
        rw [FreeOrth.compress, Matrix.map_mul, Matrix.map_mul, map_scalarMat, map_scalarMat,
          hw.comul_eq]
    _ = scalarMat _ Vᴴ * w.map (inl G.carrier G.carrier) * scalarMat _ V *
          (FreeOrth.compress V w).map (inr G.carrier G.carrier) := by
        simp only [Matrix.mul_assoc, ← hr]
    _ = (FreeOrth.compress V w).map (inl G.carrier G.carrier) *
          (FreeOrth.compress V w).map (inr G.carrier G.carrier) := by
        congr 1
        rw [FreeOrth.compress, Matrix.map_mul, Matrix.map_mul, map_scalarMat, map_scalarMat]

end FreeOrth
