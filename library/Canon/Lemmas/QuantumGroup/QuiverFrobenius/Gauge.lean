/-
Gauge transformations of the matrices of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GaugePairs
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom

/-!
# Gauge transformations of families satisfying the relations of `D_q(Mat(Q, d))`

An exchanged family `S` of invertible matrices, one at each vertex, whose entries commute with
those of a family `G`, carries every relation of `G` to `x ↦ S_r (G x) S_c⁻¹`.

* `QuantumGroup.QuiverFrobenius.IsExchangeFamily`: `R S₂ S₁ = S₁ S₂ R` for every pair of
  vertices.
* `QuantumGroup.QuiverFrobenius.gaugeFamily`: the transformed family.
* `QuantumGroup.QuiverFrobenius.IsLocalizedFamily.gauge`: it satisfies the relations.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

section Family

variable {V : Type*} [DecidableEq V] (d : V → ℕ)

/-- An invertible matrix at each vertex, with `R S₂ S₁ = S₁ S₂ R` for every pair of vertices. -/
structure IsExchangeFamily (q : kˣ) (S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B) : Prop where
  mul_inv : ∀ w, S w * S' w = 1
  inv_mul : ∀ w, S' w * S w = 1
  exch_eq : ∀ v w, vertexRMatrix q d v w * legTwo (d v) (S w) * legOne (S v) (d w) =
    legOne (S v) (d w) * legTwo (d v) (S w) * vertexRMatrix q d v w

variable {d} {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}

theorem IsExchangeFamily.exch (h : IsExchangeFamily d q S S') (v w : V) :
    Exch (vertexRMatrix q d v w) (vertexRMatrix q⁻¹ d v w) (S v) (S' v) (S w) (S' w) :=
  ⟨h.exch_eq v w, vertexRMatrix_mul_inv q d v w, vertexRMatrix_inv_mul q d v w, h.mul_inv v,
    h.inv_mul v, h.mul_inv w, h.inv_mul w⟩

theorem IsExchangeFamily.exch_self (h : IsExchangeFamily d q S S') (v : V) :
    Exch (rMat q (d v)) (rMat q⁻¹ (d v)) (S v) (S' v) (S v) (S' v) := by
  simpa only [vertexRMatrix_self] using h.exch v v

/-- The matrices at different vertices have commuting entries. -/
theorem IsExchangeFamily.commute (h : IsExchangeFamily d q S S') {v w : V} (hvw : v ≠ w)
    (i j : Fin (d v)) (a b : Fin (d w)) : Commute (S v i j) (S w a b) := by
  have e := h.exch_eq v w
  rw [vertexRMatrix_ne q d hvw, Matrix.one_mul, Matrix.mul_one] at e
  have := congrFun (congrFun e (i, a)) (j, b)
  rw [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at this
  exact this.symm

omit [DecidableEq V] [Algebra k B] in
theorem gauge_submatrix {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) (h : r = c) :
    (S r * P * S' c).submatrix id (Fin.cast (congrArg d h)) =
      S r * P.submatrix id (Fin.cast (congrArg d h)) * S' r := by
  subst h
  simp

omit [DecidableEq V] [Algebra k B] in
theorem gauge_submatrix' {r c : V} (P : Matrix (Fin (d c)) (Fin (d r)) B) (h : r = c) :
    (S c * P * S' r).submatrix (Fin.cast (congrArg d h)) id =
      S r * P.submatrix (Fin.cast (congrArg d h)) id * S' r := by
  subst h
  simp

theorem gauge_factor (hS : IsExchangeFamily d q S S') (a : k) {r c : V}
    (X : Matrix (Fin (d r)) (Fin (d c)) B) (Y : Matrix (Fin (d c)) (Fin (d r)) B) :
    1 + a • (S r * X * S' c * (S c * Y * S' r)) = S r * (1 + a • (X * Y)) * S' r := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS.mul_inv, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S' c), hS.inv_mul, Matrix.one_mul]

end Family

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The family `x ↦ S_r (G x) S'_c`. -/
def gaugeFamily (S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B) (G : Q.MatrixFamily d B) :
    Q.MatrixFamily d B :=
  fun x => S (Q.doubledSource x) * G x * S' (Q.doubledTarget x)

variable [DecidableEq Q.I₀] [LinearOrder Q.I₁] {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}
  {G : Q.MatrixFamily d B}

/-- A gauge transformation keeps the relations of `D_q(Mat(Q, d))`. -/
theorem IsQuiverFamily.gauge (h : IsQuiverFamily q G) (hS : IsExchangeFamily d q S S')
    (hG : ∀ x w i j a b, Commute (G x i j) (S w a b)) :
    IsQuiverFamily q (gaugeFamily S S' G) where
  loop e he := by
    have h₁ := gauge_submatrix (S := S) (S' := S') (G (.inl e)) he
    have h₂ := gauge_submatrix' (S := S) (S' := S') (G (.inr e)) he
    convert (h.loop e he).gauge (hS.exch_self (Q.s e)) (fun i j a b => hG (.inl e) _ _ _ a b)
      (fun i j a b => hG (.inr e) _ _ _ a b) using 1
    · exact h₁
    · exact h₂
  edge e he := (h.edge e he).gauge (hS.exch_self (Q.s e)) (hS.exch_self (Q.t e))
    (hS.commute he) (hG (.inl e) _) (hG (.inl e) _) (hG (.inr e) _) (hG (.inr e) _)
  braid x y hxy := (h.braid x y hxy).gauge hS.exch (hG x) (hG y)

variable {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

omit [LinearOrder Q.I₁] in
theorem sourceFactor_gauge (hS : IsExchangeFamily d q S S') (c : k) (G : Q.MatrixFamily d B)
    (e : Q.I₁) :
    sourceFactor c (gaugeFamily S S' G) e = S (Q.s e) * sourceFactor c G e * S' (Q.s e) := by
  unfold sourceFactor
  split_ifs with h
  · exact gauge_submatrix (G (.inl e)) h
  · exact gauge_factor hS c (G (.inl e)) (G (.inr e))

omit [LinearOrder Q.I₁] in
theorem targetFactor_gauge (hS : IsExchangeFamily d q S S') (c : k) (G : Q.MatrixFamily d B)
    (e : Q.I₁) :
    targetFactor c (gaugeFamily S S' G) e = S (Q.t e) * targetFactor c G e * S' (Q.t e) := by
  unfold targetFactor
  split_ifs with h
  · exact gauge_submatrix (r := Q.t e) (c := Q.s e) (G (.inr e)) h.symm
  · exact gauge_factor hS c (G (.inr e)) (G (.inl e))

/-- A gauge transformation keeps the relations of `D_q(Mat(Q, d))°`. -/
theorem IsLocalizedFamily.gauge (h : IsLocalizedFamily q G Gs Gt)
    (hS : IsExchangeFamily d q S S') (hG : ∀ x w i j a b, Commute (G x i j) (S w a b)) :
    IsLocalizedFamily q (gaugeFamily S S' G) (fun e => S (Q.s e) * Gs e * S' (Q.s e))
      (fun e => S (Q.t e) * Gt e * S' (Q.t e)) := by
  have key : ∀ (w : Q.I₀) (M M' : Matrix (Fin (d w)) (Fin (d w)) B), M * M' = 1 →
      S w * M * S' w * (S w * M' * S' w) = 1 := fun w M M' hM => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S' w), hS.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc M, hM,
      Matrix.one_mul, hS.mul_inv]
  refine ⟨h.toIsQuiverFamily.gauge hS hG, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [sourceFactor_gauge hS _ G]
    exact key _ _ _ (h.source_mul e)
  · rw [sourceFactor_gauge hS _ G]
    exact key _ _ _ (h.mul_source e)
  · rw [targetFactor_gauge hS _ G]
    exact key _ _ _ (h.target_mul e)
  · rw [targetFactor_gauge hS _ G]
    exact key _ _ _ (h.mul_target e)

end QuantumGroup.QuiverFrobenius
