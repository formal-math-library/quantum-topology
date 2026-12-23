/-
The representations of the quantum group at one vertex on the vector spaces of all vertices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVector
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Gauge

/-!
# The coefficient matrices of the quantum group at a vertex

At the vertex `w` the quantum group of `GL_(d w)` acts on the space of `w` by the vector
representation and trivially on those of the other vertices.  The coefficients of these
representations and of their duals form an exchange family, and through their tensor product the
generators act on a matrix `M` from `r` to `c` by quantum change of basis.

* `QuantumGroup.QuiverFrobenius.vertexRep`, `dualVertexRep`: the representations.
* `QuantumGroup.QuiverFrobenius.isExchangeFamily_coeff`: the exchange family.
* `QuantumGroup.QuiverFrobenius.vertexRep_E_one`, and the like: the values on a matrix.
-/

noncomputable section

open Matrix Coalgebra
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

/-- The trivial representation on a free module. -/
def scalarRep (H : Type*) [Ring H] [Bialgebra ℂ H] (m : Type*) [Fintype m] [DecidableEq m] :
    H →ₐ[ℂ] Matrix m m ℂ :=
  (Algebra.ofId ℂ (Matrix m m ℂ)).comp (Bialgebra.counitAlgHom ℂ H)

theorem scalarRep_apply {H : Type*} [Ring H] [Bialgebra ℂ H] {m : Type*} [Fintype m]
    [DecidableEq m] (h : H) : scalarRep H m h = Coalgebra.counit (R := ℂ) h • 1 := by
  simp [scalarRep, Algebra.algebraMap_eq_smul_one]

theorem rowCoeff_scalarRep {H : Type*} [Ring H] [Bialgebra ℂ H] (A : Type*) [Ring A]
    [Algebra ℂ A] (m : Type*) [Fintype m] [DecidableEq m] :
    (rowCoeff A (scalarRep H m) : Matrix m m (WithConv (H →ₗ[ℂ] A))) = 1 := by
  refine Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun h => ?_)
  simp [rowCoeff_apply, scalarRep_apply, Matrix.one_apply,
    eq_comm (a := j)]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

theorem colCoeff_scalarRep {H : Type*} [Ring H] [Bialgebra ℂ H] (A : Type*) [Ring A]
    [Algebra ℂ A] (m : Type*) [Fintype m] [DecidableEq m] :
    (colCoeff A (scalarRep H m) : Matrix m m (WithConv (H →ₗ[ℂ] A))) = 1 := by
  refine Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun h => ?_)
  simp [colCoeff_apply, scalarRep_apply, Matrix.one_apply]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

variable {V : Type*} [DecidableEq V] (d : V → ℕ) (q : ℂˣ) (w r : V)

section Extend

variable {H : Type*} [Ring H] [Bialgebra ℂ H]

/-- A representation on the space at `w` gives one on the space at `r`, trivial if `r ≠ w`. -/
def extendRep (ρ : H →ₐ[ℂ] Matrix (Fin (d w)) (Fin (d w)) ℂ) :
    H →ₐ[ℂ] Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  if h : r = w then (reindexAlgEquiv ℂ ℂ (finCongr (congrArg d h.symm))).toAlgHom.comp ρ
  else scalarRep _ _

variable {ρ σ : H →ₐ[ℂ] Matrix (Fin (d w)) (Fin (d w)) ℂ}

theorem extendRep_self : extendRep d w w ρ = ρ := by
  ext h i j
  simp [extendRep]

variable {w r} in
theorem extendRep_ne (h : r ≠ w) : extendRep d w r ρ = scalarRep _ _ := dif_neg h

theorem extendRep_apply_map {K : Type*} [Ring K] [Bialgebra ℂ K] (f : K →ₐc[ℂ] H)
    {τ : K →ₐ[ℂ] Matrix (Fin (d w)) (Fin (d w)) ℂ} (h : ∀ x, ρ (f x) = τ x) (x : K) :
    extendRep d w r ρ (f x) = extendRep d w r τ x := by
  by_cases hr : r = w
  · subst hr
    rw [extendRep_self, extendRep_self, h]
  · rw [extendRep_ne d hr, extendRep_ne d hr, scalarRep_apply, scalarRep_apply,
      CoalgHomClass.counit_comp_apply]

/-- The coefficients of an exchange pair at `w`, extended to all vertices. -/
theorem isExchangeFamily_extendRep (A : Type*) [Ring A] [Algebra ℂ A] (hρ : IsExchangePair q ρ σ) :
    IsExchangeFamily d q (fun v => rowCoeff A (extendRep d w v ρ))
      (fun v => colCoeff A (extendRep d w v σ)) where
  mul_inv v := by
    by_cases h : v = w
    · subst h
      rw [extendRep_self, extendRep_self]
      refine rowCoeff_mul_colCoeff _ _ fun h i j => ?_
      simpa [vecMul, dotProduct, Fintype.sum_prod_type, pairVec] using
        congrFun (hρ.pairing h) (i, j)
    · rw [extendRep_ne d h, extendRep_ne d h, rowCoeff_scalarRep, colCoeff_scalarRep, mul_one]
  inv_mul v := by
    by_cases h : v = w
    · subst h
      rw [extendRep_self, extendRep_self]
      refine colCoeff_mul_rowCoeff _ _ fun h i j => ?_
      simpa [mulVec, dotProduct, Fintype.sum_prod_type, pairVec] using
        congrFun (hρ.copairing h) (i, j)
    · rw [extendRep_ne d h, extendRep_ne d h, rowCoeff_scalarRep, colCoeff_scalarRep, mul_one]
  exch_eq u v := by
    by_cases huv : u = v
    · subst huv
      by_cases h : u = w
      · subst h
        rw [vertexRMatrix_self, extendRep_self]
        exact rowCoeff_exchange _ _ hρ.intertwines
      · simp [legOne, legTwo, extendRep_ne d h, rowCoeff_scalarRep]
    · rw [vertexRMatrix_ne q d huv, Matrix.one_mul, Matrix.mul_one]
      by_cases h : u = w
      · subst h
        simp [legOne, legTwo, extendRep_ne d (Ne.symm huv), rowCoeff_scalarRep]
      · simp [legOne, legTwo, extendRep_ne d h, rowCoeff_scalarRep]

/-- Representations at two different vertices commute. -/
theorem commute_extendRep {K : Type*} [Ring K] [Bialgebra ℂ K] {u : V} (huw : u ≠ w)
    {τ : K →ₐ[ℂ] Matrix (Fin (d u)) (Fin (d u)) ℂ} (g : K) (h : H) :
    Commute (extendRep d u r τ g) (extendRep d w r ρ h) := by
  by_cases hr : r = u
  · rw [extendRep_ne d (w := w) (by rw [hr]; exact huw), scalarRep_apply]
    exact (Commute.one_right _).smul_right _
  · rw [extendRep_ne d hr, scalarRep_apply]
    exact (Commute.one_left _).smul_left _

end Extend

/-- Lusztig's quantum group of `GL_(d w)`. -/
abbrev VertexUq : Type _ := RestrictedUq (gl (d w)).latticeDatum ℂ q

/-- The representation of the quantum group at `w` on the space at `r`. -/
def vertexRep : VertexUq d q w →ₐ[ℂ] Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  extendRep d w r (vectorRep (d w) q)

/-- The representation of the quantum group at `w` on the dual of the space at `r`. -/
def dualVertexRep : VertexUq d q w →ₐ[ℂ] Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  extendRep d w r (dualVectorRep (d w) q)

theorem vertexRep_self : vertexRep d q w w = vectorRep (d w) q := extendRep_self d w

theorem dualVertexRep_self : dualVertexRep d q w w = dualVectorRep (d w) q := extendRep_self d w

variable {w r}

theorem vertexRep_ne (h : r ≠ w) : vertexRep d q w r = scalarRep _ _ := extendRep_ne d h

theorem dualVertexRep_ne (h : r ≠ w) : dualVertexRep d q w r = scalarRep _ _ := extendRep_ne d h

variable (w r)

theorem isExchangeFamily_coeff (A : Type*) [Ring A] [Algebra ℂ A] :
    IsExchangeFamily d q (fun v => rowCoeff A (vertexRep d q w v))
      (fun v => colCoeff A (dualVertexRep d q w v)) :=
  isExchangeFamily_extendRep d q w A (isExchangePair_vectorRep q)

section Values

variable {d q}

theorem vertexRep_K (μ : (Fin (d w) → ℤ) →+ ℤ) :
    vertexRep d q w r (RestrictedUq.K _ ℂ q μ) =
      diagonal fun i => if h : r = w then
        ((q ^ μ (Pi.single (Fin.cast (congrArg d h) i) 1) : ℂˣ) : ℂ) else 1 := by
  by_cases h : r = w
  · subst h
    simp [vertexRep_self, vectorRep_K, kMat]
  · simp [vertexRep_ne d q h, scalarRep_apply, h]

theorem dualVertexRep_K (μ : (Fin (d w) → ℤ) →+ ℤ) :
    dualVertexRep d q w r (RestrictedUq.K _ ℂ q μ) =
      diagonal fun i => if h : r = w then
        ((q ^ (-μ (Pi.single (Fin.cast (congrArg d h) i) 1)) : ℂˣ) : ℂ) else 1 := by
  by_cases h : r = w
  · subst h
    simp [dualVertexRep_self, dualVectorRep_K, kMat]
  · simp [dualVertexRep_ne d q h, scalarRep_apply, h]

theorem vertexRep_E_one (p : Fin (d w - 1)) (l i : Fin (d r)) :
    vertexRep d q w r (RestrictedUq.E _ ℂ q p 1) l i =
      if r = w ∧ (l : ℕ) = p ∧ (i : ℕ) = p + 1 then 1 else 0 := by
  by_cases h : r = w
  · subst h
    simp [vertexRep_self, vectorRep_E, eMat, single_apply, lowIdx, highIdx, Fin.ext_iff, eq_comm]
  · simp [vertexRep_ne d q h, scalarRep_apply, h, RestrictedUq.counit_E]

theorem vertexRep_F_one (p : Fin (d w - 1)) (l i : Fin (d r)) :
    vertexRep d q w r (RestrictedUq.F _ ℂ q p 1) l i =
      if r = w ∧ (l : ℕ) = p + 1 ∧ (i : ℕ) = p then 1 else 0 := by
  by_cases h : r = w
  · subst h
    simp [vertexRep_self, vectorRep_F, fMat, single_apply, lowIdx, highIdx, Fin.ext_iff, eq_comm]
  · simp [vertexRep_ne d q h, scalarRep_apply, h, RestrictedUq.counit_F]

theorem dualVertexRep_E_one (p : Fin (d w - 1)) (l i : Fin (d r)) :
    dualVertexRep d q w r (RestrictedUq.E _ ℂ q p 1) l i =
      if r = w ∧ (l : ℕ) = p + 1 ∧ (i : ℕ) = p then -(↑q⁻¹ : ℂ) else 0 := by
  by_cases h : r = w
  · subst h
    simp [dualVertexRep_self, dualVectorRep_E, single_apply, lowIdx, highIdx, Fin.ext_iff, eq_comm]
  · simp [dualVertexRep_ne d q h, scalarRep_apply, h, RestrictedUq.counit_E]

theorem dualVertexRep_F_one (p : Fin (d w - 1)) (l i : Fin (d r)) :
    dualVertexRep d q w r (RestrictedUq.F _ ℂ q p 1) l i =
      if r = w ∧ (l : ℕ) = p ∧ (i : ℕ) = p + 1 then -(q : ℂ) else 0 := by
  by_cases h : r = w
  · subst h
    simp [dualVertexRep_self, dualVectorRep_F, single_apply, lowIdx, highIdx, Fin.ext_iff, eq_comm]
  · simp [dualVertexRep_ne d q h, scalarRep_apply, h, RestrictedUq.counit_F]

theorem vertexRep_E_two (p : Fin (d w - 1)) (m : ℕ) :
    vertexRep d q w r (RestrictedUq.E _ ℂ q p (m + 2)) = 0 := by
  by_cases h : r = w
  · subst h
    simp [vertexRep_self, vectorRep_E_two]
  · simp [vertexRep_ne d q h, scalarRep_apply, RestrictedUq.counit_E]

theorem vertexRep_F_two (p : Fin (d w - 1)) (m : ℕ) :
    vertexRep d q w r (RestrictedUq.F _ ℂ q p (m + 2)) = 0 := by
  by_cases h : r = w
  · subst h
    simp [vertexRep_self, vectorRep_F_two]
  · simp [vertexRep_ne d q h, scalarRep_apply, RestrictedUq.counit_F]

theorem dualVertexRep_E_two (p : Fin (d w - 1)) (m : ℕ) :
    dualVertexRep d q w r (RestrictedUq.E _ ℂ q p (m + 2)) = 0 := by
  by_cases h : r = w
  · subst h
    simp [dualVertexRep_self, dualVectorRep_E_two]
  · simp [dualVertexRep_ne d q h, scalarRep_apply, RestrictedUq.counit_E]

theorem dualVertexRep_F_two (p : Fin (d w - 1)) (m : ℕ) :
    dualVertexRep d q w r (RestrictedUq.F _ ℂ q p (m + 2)) = 0 := by
  by_cases h : r = w
  · subst h
    simp [dualVertexRep_self, dualVectorRep_F_two]
  · simp [dualVertexRep_ne d q h, scalarRep_apply, RestrictedUq.counit_F]

end Values

end QuantumGroup.QuiverFrobenius

end
