/-
Elements fixed by the block homomorphisms commute with the other arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.IntertwineOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Psi

/-!
# Centrality across arrows

The braid relation of a matrix `P` below `P'` says `Λ⁺_r(f) P = P Λ⁺_c(f)` for the entries `f` of
`P'`, and `Λ⁻_r'(f) P' = P' Λ⁻_c'(f)` for those of `P`.  Both propagate to the subalgebras that
sets of arrows on one side generate, so an element of such a subalgebra that the homomorphisms
fix commutes with the matrix of the arrow.

* `QuantumGroup.QuiverFrobenius.apply_mem_of_gen_mem`: generators of the localised algebra up to
  inverse matrices.
* `QuantumGroup.QuiverFrobenius.commute_apply_of_gen`: centralisers.
* `QuantumGroup.QuiverFrobenius.commute_gen_of_lambdaHom_eq`: centrality across arrows.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- A subalgebra containing with the entries of an invertible matrix those of its inverse. -/
def IsInverseClosed (S : Subalgebra k A) : Prop :=
  ∀ (n : ℕ) (M M' : Matrix (Fin n) (Fin n) A), M * M' = 1 → M' * M = 1 →
    (∀ i j, M i j ∈ S) → ∀ i j, M' i j ∈ S

theorem isInverseClosed_centralizer (z : A) :
    IsInverseClosed (Subalgebra.centralizer k {z}) := fun n M M' h h' hM i j => by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact commute_inverse_entry h h' (fun a b => Subalgebra.mem_centralizer_iff k |>.1 (hM a b) g rfl)
    i j

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The elements `f` with `Λ f P = P Λ' f`. -/
def transportSubalgebra (Λ : A →ₐ[k] Matrix m m A) (Λ' : A →ₐ[k] Matrix n n A)
    (P : Matrix m n A) : Subalgebra k A where
  carrier := {f | Λ f * P = P * Λ' f}
  mul_mem' := by
    intro f g (hf : _ = _) (hg : _ = _)
    show _ = _
    rw [map_mul, map_mul, Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]
  add_mem' := by
    intro f g (hf : _ = _) (hg : _ = _)
    show _ = _
    rw [map_add, map_add, Matrix.add_mul, hf, hg, Matrix.mul_add]
  algebraMap_mem' r := by
    show _ = _
    simp [Algebra.algebraMap_eq_smul_one]

theorem isInverseClosed_transportSubalgebra (Λ : A →ₐ[k] Matrix m m A)
    (Λ' : A →ₐ[k] Matrix n n A) (P : Matrix m n A) :
    IsInverseClosed (transportSubalgebra Λ Λ' P) := fun N M M' h h' hM i j => by
  have hM : ∀ u w, Λ (M u w) * P = P * Λ' (M u w) := hM
  show Λ (M' i j) * P = P * Λ' (M' i j)
  calc Λ (M' i j) * P
      = ∑ u, Λ (M' i u) * (P * ∑ w, Λ' (M u w * M' w j)) := by
        simp only [← map_sum, ← Matrix.mul_apply, h, Matrix.one_apply]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
        simp
    _ = ∑ w, (∑ u, Λ (M' i u * M u w)) * (P * Λ' (M' w j)) := by
        simp only [map_mul, Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
        rw [← Matrix.mul_assoc P, ← hM u w]
        simp only [Matrix.mul_assoc]
    _ = P * Λ' (M' i j) := by
        simp only [← map_sum, ← Matrix.mul_apply, h', Matrix.one_apply]
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp

variable {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

theorem mul_entries_mem {S : Subalgebra k A} {a b c : Type*} [Fintype b] {X : Matrix a b A}
    {Y : Matrix b c A} (hX : ∀ i j, X i j ∈ S) (hY : ∀ i j, Y i j ∈ S) (i : a) (j : c) :
    (X * Y) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem fun u _ => mul_mem (hX i u) (hY u j)

theorem one_add_smul_entries_mem {S : Subalgebra k A} {a : Type*} [DecidableEq a] (c : k)
    {X : Matrix a a A} (hX : ∀ i j, X i j ∈ S) (i j : a) : (1 + c • X) i j ∈ S := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  refine add_mem ?_ (Subalgebra.smul_mem _ (hX i j) c)
  split_ifs
  exacts [one_mem _, zero_mem _]

variable [LinearOrder Q.I₁]

/-- An inverse-closed subalgebra containing the images of the generators contains the whole
image of the localised algebra. -/
theorem apply_mem_of_gen_mem (f : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] A)
    {S : Subalgebra k A} (hS : IsInverseClosed S)
    (hgen : ∀ x i j, f (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) ∈ S)
    (a : LocalizedQuantumQuiverAlgebra q Q d) : f a ∈ S := by
  have hfam := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).map f
  induction a using localizedInduction with
  | scalar r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | gen x i j => exact hgen x i j
  | sourceInv e i j =>
    refine hS _ _ _ (hfam.source_mul e) (hfam.mul_source e) (fun a b => ?_) i j
    unfold sourceFactor
    split_ifs with he
    · exact hgen (.inl e) a (Fin.cast (congrArg d he) b)
    · exact one_add_smul_entries_mem _
        (mul_entries_mem (fun a b => hgen (.inl e) a b) fun a b => hgen (.inr e) a b) a b
  | targetInv e i j =>
    refine hS _ _ _ (hfam.target_mul e) (hfam.mul_target e) (fun a b => ?_) i j
    unfold targetFactor
    split_ifs with he
    · exact hgen (.inr e) a (Fin.cast (congrArg d he.symm) b)
    · exact one_add_smul_entries_mem _
        (mul_entries_mem (fun a b => hgen (.inr e) a b) fun a b => hgen (.inl e) a b) a b
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

/-- An element commuting with the images of the generators commutes with every image. -/
theorem commute_apply_of_gen (f : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] A) {z : A}
    (h : ∀ x i j, Commute z (f (LocalizedQuantumQuiverAlgebra.gen q Q d x i j)))
    (a : LocalizedQuantumQuiverAlgebra q Q d) : Commute z (f a) := by
  refine Subalgebra.mem_centralizer_iff k |>.1 (apply_mem_of_gen_mem f
    (isInverseClosed_centralizer z) (fun x i j => ?_) a) z rfl
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  exact hg ▸ h x i j

section Braid

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {r c r' c' : V}
  {P : Matrix (Fin (d r)) (Fin (d c)) A} {P' : Matrix (Fin (d r')) (Fin (d c')) A}

/-- The entries of the upper matrix of a braid relation are transported along the lower one. -/
theorem IsBraidPair.mem_transport_true (h : IsBraidPair q d P P')
    {Λ : ∀ v, A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A}
    (hr : IsGauged (Λ r) (vertexFamily d r (glBlock q (d r) true) r')
      (vertexFamily d r (glBlock q⁻¹ (d r) true) c') P')
    (hc : IsGauged (Λ c) (vertexFamily d c (glBlock q (d c) true) r')
      (vertexFamily d c (glBlock q⁻¹ (d c) true) c') P') (i : Fin (d r')) (j : Fin (d c')) :
    P' i j ∈ transportSubalgebra (Λ r) (Λ c) P := by
  show Λ r (P' i j) * P = P * Λ c (P' i j)
  refine Matrix.ext fun a b => ?_
  have e := congrFun (congrFun h (a, i)) (b, j)
  simp only [Matrix.mul_apply (M := Λ r (P' i j)), Matrix.mul_apply (M := P),
    IsGauged.apply_true hr, IsGauged.apply_true hc]
  simp only [← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc (legOne P (d r')), Matrix.mul_assoc (legOne P (d r'))] at e
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simpa [legOne, legTwo, kroneckerMap_apply, Matrix.one_apply] using e

/-- The entries of the lower matrix of a braid relation are transported along the upper one. -/
theorem IsBraidPair.mem_transport_false (h : IsBraidPair q d P P')
    {Λ : ∀ v, A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A}
    (hr : IsGauged (Λ r') (vertexFamily d r' (glBlock q (d r') false) r)
      (vertexFamily d r' (glBlock q⁻¹ (d r') false) c) P)
    (hc : IsGauged (Λ c') (vertexFamily d c' (glBlock q (d c') false) r)
      (vertexFamily d c' (glBlock q⁻¹ (d c') false) c) P) (i : Fin (d r)) (j : Fin (d c)) :
    P i j ∈ transportSubalgebra (Λ r') (Λ c') P' := by
  show Λ r' (P i j) * P' = P' * Λ c' (P i j)
  refine Matrix.ext fun a b => ?_
  have h' : (vertexRMatrix q⁻¹ d r r' : Matrix _ _ A) * legOne P (d r') *
        (vertexRMatrix q d c r' : Matrix _ _ A) * legTwo (d c) P' =
      legTwo (d r) P' * ((vertexRMatrix q⁻¹ d r c' : Matrix _ _ A) * legOne P (d c') *
        (vertexRMatrix q d c c' : Matrix _ _ A)) := by
    calc _ = vertexRMatrix q⁻¹ d r r' * (legOne P (d r') * vertexRMatrix q d c r' *
          (legTwo (d c) P' * vertexRMatrix q⁻¹ d c c')) * vertexRMatrix q d c c' := by
          simp only [Matrix.mul_assoc, vertexRMatrix_inv_mul, Matrix.mul_one]
      _ = _ := by
          rw [← h]
          simp only [← Matrix.mul_assoc, vertexRMatrix_inv_mul, Matrix.one_mul]
  have e := congrFun (congrFun h' (i, a)) (j, b)
  simp only [Matrix.mul_apply (M := Λ r' (P i j)), Matrix.mul_apply (M := P'),
    IsGauged.apply_false hr, IsGauged.apply_false hc]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simpa [legOne, legTwo, kroneckerMap_apply, Matrix.one_apply] using e

end Braid

variable {k : Type*} [Field k] {q : kˣ} {p : Q.I₁ → Prop}

/-- The generators of an arrow are transported along those of a lower one. -/
theorem gen_mem_transport_true (x y : Q.I₁ ⊕ Q.I₁)
    (h : Sum.elim id id x < Sum.elim id id y) (a : Fin (d (Q.doubledSource y)))
    (b : Fin (d (Q.doubledTarget y))) :
    LocalizedQuantumQuiverAlgebra.gen q Q d y a b ∈
      transportSubalgebra (lambdaHom q Q d (Q.doubledSource x) true)
        (lambdaHom q Q d (Q.doubledTarget x) true) (LocalizedQuantumQuiverAlgebra.gen q Q d x) :=
  ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).braid x y h).mem_transport_true
    (Λ := fun v => lambdaHom q Q d v true) (isGauged_gaugeHom_gen _ y) (isGauged_gaugeHom_gen _ y)
    a b

/-- The generators of an arrow are transported along those of an upper one. -/
theorem gen_mem_transport_false (x y : Q.I₁ ⊕ Q.I₁)
    (h : Sum.elim id id y < Sum.elim id id x) (a : Fin (d (Q.doubledSource y)))
    (b : Fin (d (Q.doubledTarget y))) :
    LocalizedQuantumQuiverAlgebra.gen q Q d y a b ∈
      transportSubalgebra (lambdaHom q Q d (Q.doubledSource x) false)
        (lambdaHom q Q d (Q.doubledTarget x) false) (LocalizedQuantumQuiverAlgebra.gen q Q d x) :=
  ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).braid y x h).mem_transport_false
    (Λ := fun v => lambdaHom q Q d v false) (isGauged_gaugeHom_gen _ y) (isGauged_gaugeHom_gen _ y)
    a b

/-- **An element of the algebra of a set of arrows on one side of an arrow, fixed by the block
homomorphisms, commutes with the matrices of that arrow.** -/
theorem commute_gen_of_lambdaHom_eq (x : Q.I₁ ⊕ Q.I₁)
    (hside : (∀ e, p e → Sum.elim id id x < e) ∨ ∀ e, p e → e < Sum.elim id id x)
    (z : LocalizedQuantumQuiverAlgebra q (subquiver Q p) d)
    (hz : ∀ v σ, lambdaHom q Q d v σ (subquiverMap q Q d p z) =
      Matrix.scalarAlgHom (Fin (d v)) k (subquiverMap q Q d p z))
    (i : Fin (d (Q.doubledSource x))) (j : Fin (d (Q.doubledTarget x))) :
    Commute (subquiverMap q Q d p z) (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) := by
  set G := LocalizedQuantumQuiverAlgebra.gen q Q d
  have key : ∀ σ, subquiverMap q Q d p z ∈
      transportSubalgebra (lambdaHom q Q d (Q.doubledSource x) σ)
        (lambdaHom q Q d (Q.doubledTarget x) σ) (G x) →
      Commute (subquiverMap q Q d p z) (G x i j) := fun σ h => by
    have e : _ = _ := h
    rw [hz, hz] at e
    exact (Matrix.diagonal_mul _ (G x) i j).symm.trans
      ((congrFun (congrFun e i) j).trans (Matrix.mul_diagonal _ (G x) i j))
  rcases hside with hlt | hgt
  · refine key true (apply_mem_of_gen_mem (subquiverMap q Q d p)
      (isInverseClosed_transportSubalgebra _ _ _) (fun y a b => ?_) z)
    rcases y with e | e <;> rw [subquiverMap_gen]
    · exact gen_mem_transport_true x (.inl e.1) (hlt e.1 e.2) a b
    · exact gen_mem_transport_true x (.inr e.1) (hlt e.1 e.2) a b
  · refine key false (apply_mem_of_gen_mem (subquiverMap q Q d p)
      (isInverseClosed_transportSubalgebra _ _ _) (fun y a b => ?_) z)
    rcases y with e | e <;> rw [subquiverMap_gen]
    · exact gen_mem_transport_false x (.inl e.1) (hgt e.1 e.2) a b
    · exact gen_mem_transport_false x (.inr e.1) (hgt e.1 e.2) a b

end QuantumGroup.QuiverFrobenius

end
