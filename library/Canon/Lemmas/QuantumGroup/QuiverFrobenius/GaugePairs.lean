/-
Exchanged families act on the matrices of single relations.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Vertex

/-!
# Gauge transformations of single relations

Let `S`, `T` be exchanged with the R-matrices and let their entries commute with those of `X`,
`D`.  Then `S X T⁻¹`, `T D S⁻¹` satisfy the equations of an arrow if `X`, `D` do; likewise for
reflection equations and for the exchange between two arrows.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

section Tools

omit [Algebra k B]

theorem reassoc {l m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] {A : Matrix l m B}
    {C : Matrix m n B} {A' : Matrix l o B} {C' : Matrix o n B} (h : A * C = A' * C')
    (Z : Matrix n p B) : A * (C * Z) = A' * (C' * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

theorem reassoc₃ {l m m' n o o' p : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype o]
    [Fintype o'] {A : Matrix l m B} {C : Matrix m m' B} {E : Matrix m' n B} {A' : Matrix l o B}
    {C' : Matrix o o' B} {E' : Matrix o' n B} (h : A * C * E = A' * C' * E')
    (Z : Matrix n p B) : A * (C * (E * Z)) = A' * (C' * (E' * Z)) := by
  simp only [← Matrix.mul_assoc, h]

/-- An element commuting with the entries of an invertible matrix commutes with those of its
inverse. -/
theorem commute_inverse_entry {n : ℕ} {z : B} {S S' : Matrix (Fin n) (Fin n) B}
    (h₁ : S * S' = 1) (h₂ : S' * S = 1) (h : ∀ i j, Commute z (S i j)) (i j : Fin n) :
    Commute z (S' i j) := by
  have hz : Commute (Matrix.diagonal fun _ : Fin n => z) S := by
    ext a b
    simp [(h a b).eq]
  have := hz.units_inv_right (u := ⟨S, S', h₁, h₂⟩)
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, commute_iff_eq] using
    congrFun (congrFun this.eq i) j

theorem legTwo_mul_flipMat {n m m' : ℕ} (T : Matrix (Fin m') (Fin m) B) :
    legTwo n T * flipMat B n m = flipMat B n m' * legOne T n := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [flipMat, kroneckerMap_apply, Matrix.one_apply, ite_and]

theorem legOne_mul_flipMat {n n' m : ℕ} (S : Matrix (Fin n') (Fin n) B) :
    legOne S m * flipMat B n m = flipMat B n' m * legTwo m S := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [flipMat, kroneckerMap_apply, Matrix.one_apply, ite_and]

theorem submatrix_swap_mul₃ {n m : ℕ}
    (A C E : Matrix (Fin n × Fin m) (Fin n × Fin m) B) :
    (A * C * E).submatrix Prod.swap Prod.swap = A.submatrix Prod.swap Prod.swap *
      C.submatrix Prod.swap Prod.swap * E.submatrix Prod.swap Prod.swap := by
  rw [← Equiv.coe_prodComm, submatrix_mul_equiv, submatrix_mul_equiv]

end Tools

/-- `R₂₁ S₁ S₂ = S₂ S₁ R₂₁`, from `R S₂ S₁ = S₁ S₂ R`. -/
theorem Exch.exch_swap {n m : ℕ} {R R' : Matrix (Fin n × Fin m) (Fin n × Fin m) B}
    {T T' : Matrix (Fin n) (Fin n) B} {S S' : Matrix (Fin m) (Fin m) B}
    (h : Exch R R' T T' S S') :
    R.submatrix Prod.swap Prod.swap * legOne S n * legTwo m T =
      legTwo m T * legOne S n * R.submatrix Prod.swap Prod.swap := by
  have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.exch
  simpa only [submatrix_swap_mul₃, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
    using e

theorem Exch.inv_swap {n m : ℕ} {R R' : Matrix (Fin n × Fin m) (Fin n × Fin m) B}
    {T T' : Matrix (Fin n) (Fin n) B} {S S' : Matrix (Fin m) (Fin m) B}
    (h : Exch R R' T T' S S') :
    R.submatrix Prod.swap Prod.swap * legTwo m T' * legOne S' n =
      legOne S' n * legTwo m T' * R.submatrix Prod.swap Prod.swap := by
  have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.inv
  simpa only [submatrix_swap_mul₃, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
    using e

theorem Exch.inv_left_swap {n m : ℕ} {R R' : Matrix (Fin n × Fin m) (Fin n × Fin m) B}
    {T T' : Matrix (Fin n) (Fin n) B} {S S' : Matrix (Fin m) (Fin m) B}
    (h : Exch R R' T T' S S') :
    legTwo m T' * R.submatrix Prod.swap Prod.swap * legOne S n =
      legOne S n * R.submatrix Prod.swap Prod.swap * legTwo m T' := by
  have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.inv_left
  simpa only [submatrix_swap_mul₃, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
    using e

theorem Exch.conj_inv_swap {n m : ℕ} {R R' : Matrix (Fin n × Fin m) (Fin n × Fin m) B}
    {T T' : Matrix (Fin n) (Fin n) B} {S S' : Matrix (Fin m) (Fin m) B}
    (h : Exch R R' T T' S S') :
    legTwo m T' * legOne S' n * R'.submatrix Prod.swap Prod.swap =
      R'.submatrix Prod.swap Prod.swap * legOne S' n * legTwo m T' := by
  have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.conj_inv
  simpa only [submatrix_swap_mul₃, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
    using e

/-- The exchange `R X₂ X₁ = X₁ X₂ R₂₁` is kept by `X ↦ S X T'`. -/
theorem exchange_gauge {N M : ℕ} {X : Matrix (Fin N) (Fin M) B}
    {S S' : Matrix (Fin N) (Fin N) B} {T T' : Matrix (Fin M) (Fin M) B}
    (hX : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (hT : Exch (rMat q M) (rMat q⁻¹ M) T T' T T')
    (hST : ∀ i j a b, Commute (S i j) (T a b)) (hXS : ∀ i j a b, Commute (X i j) (S a b))
    (hXT : ∀ i j a b, Commute (X i j) (T a b)) :
    rMat q N * legTwo N (S * X * T') * legOne (S * X * T') M =
      legOne (S * X * T') N * legTwo M (S * X * T') * rMat21 q M := by
  have cXT' : ∀ i j a b, Commute (X i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hT.t_mul hT.t'_mul (hXT i j) a b
  have cST' : ∀ i j a b, Commute (S i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hT.t_mul hT.t'_mul (hST i j) a b
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc (leg_comm S T' cST'), reassoc (leg_comm S X fun i j a b => (hXS a b i j).symm),
    reassoc₃ hS.exch, reassoc (leg_comm X T' cXT'), reassoc₃ hX,
    show rMat21 q M * (legTwo M T' * legOne T' M) = legOne T' M * (legTwo M T' * rMat21 q M) from
      (Matrix.mul_assoc _ _ _).symm.trans (hT.inv_swap.trans (Matrix.mul_assoc _ _ _)),
    reassoc (leg_comm T' X fun i j a b => (cXT' a b i j).symm),
    reassoc (leg_comm X S hXS), reassoc (leg_comm T' S fun i j a b => (cST' a b i j).symm)]

/-- The equations of an arrow are kept by `X ↦ S X T'`, `D ↦ T D S'`. -/
theorem IsEdgePair.gauge {N M : ℕ} {X : Matrix (Fin N) (Fin M) B}
    {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
    {S S' : Matrix (Fin N) (Fin N) B} {T T' : Matrix (Fin M) (Fin M) B}
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (hT : Exch (rMat q M) (rMat q⁻¹ M) T T' T T')
    (hST : ∀ i j a b, Commute (S i j) (T a b)) (hXS : ∀ i j a b, Commute (X i j) (S a b))
    (hXT : ∀ i j a b, Commute (X i j) (T a b)) (hDS : ∀ i j a b, Commute (D i j) (S a b))
    (hDT : ∀ i j a b, Commute (D i j) (T a b)) :
    IsEdgePair q (S * X * T') (T * D * S') := by
  refine ⟨exchange_gauge h.xx hS hT hST hXS hXT,
    exchange_gauge h.dd hT hS (fun i j a b => (hST a b i j).symm) hDT hDS, ?_⟩
  have cXS' : ∀ i j a b, Commute (X i j) (S' a b) := fun i j a b =>
    commute_inverse_entry hS.t_mul hS.t'_mul (hXS i j) a b
  have cST' : ∀ i j a b, Commute (S i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hT.t_mul hT.t'_mul (hST i j) a b
  have cTS' : ∀ i j a b, Commute (T i j) (S' a b) := fun i j a b =>
    commute_inverse_entry hS.t_mul hS.t'_mul (fun u v => (hST u v i j).symm) a b
  have cT'S' : ∀ i j a b, Commute (T' i j) (S' a b) := fun i j a b =>
    commute_inverse_entry hS.t_mul hS.t'_mul (fun u v => (cST' u v i j).symm) a b
  have cDT' : ∀ i j a b, Commute (T' i j) (D a b) := fun i j a b =>
    (commute_inverse_entry hT.t_mul hT.t'_mul (hDT a b) i j).symm
  have h' : ∀ {p : Type} (Z : Matrix (Fin M × Fin N) p B),
      legTwo N D * (rMat q⁻¹ N * (legOne X N * Z)) =
        legOne X M * (rMat q M * (legTwo M D * Z)) + flipMat B N M * Z := fun Z => by
    have := congrArg (· * Z) h.dx
    simpa only [Matrix.mul_assoc, Matrix.add_mul] using this
  simp only [← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [(reassoc₃ hS.conj_left _).symm, reassoc (leg_comm S D fun i j a b => (hDS a b i j).symm),
    reassoc (leg_comm S T hST), reassoc (leg_comm X S' cXS'), h', Matrix.mul_add,
    Matrix.mul_add]
  congr 1
  · rw [reassoc (leg_comm X T hXT), leg_comm T' S' cT'S', reassoc (leg_comm T' D cDT'),
      (reassoc₃ hT.inv_left _).symm]
  · rw [reassoc (legTwo_mul_flipMat T), reassoc (legOne_mul_flipMat S),
      ← reassoc (leg_comm T S' cTS')]
    simp only [kronecker_one_mul, one_kronecker_mul, hT.t_mul, hS.s_mul, one_kronecker_one,
      Matrix.mul_one]

/-- A reflection-type equation is kept by `A ↦ S A T'`. -/
theorem reflection_gauge {N : ℕ} {A C : Matrix (Fin N) (Fin N) B}
    {E : Matrix (Fin N × Fin N) (Fin N × Fin N) B}
    (h : rMat21 q N * legOne A N * rMat q N * legTwo N C =
      legTwo N C * rMat21 q N * legOne A N * E)
    {S S' T T' : Matrix (Fin N) (Fin N) B} (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S')
    (hm : Exch (rMat q N) (rMat q⁻¹ N) T T' S S')
    (hE : E * legOne T' N * legTwo N T' = legTwo N T' * legOne T' N * E)
    (hAS : ∀ i j a b, Commute (A i j) (S a b)) (hCS : ∀ i j a b, Commute (C i j) (S a b))
    (hAT : ∀ i j a b, Commute (A i j) (T a b)) (hCT : ∀ i j a b, Commute (C i j) (T a b)) :
    rMat21 q N * legOne (S * A * T') N * rMat q N * legTwo N (S * C * T') =
      legTwo N (S * C * T') * rMat21 q N * legOne (S * A * T') N * E := by
  have cAT' : ∀ i j a b, Commute (A i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hm.t_mul hm.t'_mul (hAT i j) a b
  have cCT' : ∀ i j a b, Commute (T' i j) (C a b) := fun i j a b =>
    (commute_inverse_entry hm.t_mul hm.t'_mul (hCT a b) i j).symm
  have h' : ∀ {p : Type} (Z : Matrix (Fin N × Fin N) p B),
      (rMat21 q N : Matrix _ _ B) *
          (legOne A N * ((rMat q N : Matrix _ _ B) * (legTwo N C * Z))) =
        legTwo N C * (rMat21 q N * (legOne A N * (E * Z))) := fun Z => by
    have := congrArg (· * Z) h
    simpa only [Matrix.mul_assoc] using this
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc₃ hm.inv_left, ← reassoc (leg_comm A S hAS), ← reassoc (leg_comm T' C cCT'),
    reassoc₃ hS.exch_swap, h',
    show E * (legOne T' N * legTwo N T') = legTwo N T' * (legOne T' N * E) from
      (Matrix.mul_assoc _ _ _).symm.trans (hE.trans (Matrix.mul_assoc _ _ _)),
    ← reassoc (leg_comm A T' cAT'), ← reassoc (leg_comm S C fun i j a b => (hCS a b i j).symm),
    (reassoc₃ hm.inv_left_swap _).symm]

/-- The equations of a loop are kept by `A ↦ S A S'`, `D ↦ S D S'`. -/
theorem IsLoopPair.gauge {N : ℕ} {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D)
    {S S' : Matrix (Fin N) (Fin N) B} (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S')
    (hAS : ∀ i j a b, Commute (A i j) (S a b)) (hDS : ∀ i j a b, Commute (D i j) (S a b)) :
    IsLoopPair q (S * A * S') (S * D * S') := by
  refine ⟨reflection_gauge h.aa hS hS ?_ hAS hAS hAS hAS,
    reflection_gauge h.dd hS hS ?_ hDS hDS hDS hDS,
    reflection_gauge h.da hS hS ?_ hDS hAS hDS hAS⟩
  · exact hS.inv
  · exact hS.inv
  · exact hS.conj_inv_swap.symm

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The exchange between two arrows is kept by gauge transformations. -/
theorem IsBraidPair.gauge {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P')
    {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}
    (hS : ∀ v w, Exch (vertexRMatrix q d v w) (vertexRMatrix q⁻¹ d v w) (S v) (S' v) (S w) (S' w))
    (hPS : ∀ w i j a b, Commute (P i j) (S w a b))
    (hP'S : ∀ w i j a b, Commute (P' i j) (S w a b)) :
    IsBraidPair q d (S r * P * S' c) (S r' * P' * S' c') := by
  have cP : ∀ w i j a b, Commute (P i j) (S' w a b) := fun w i j a b =>
    commute_inverse_entry (hS w w).t_mul (hS w w).t'_mul (hPS w i j) a b
  have cP' : ∀ w i j a b, Commute (S' w a b) (P' i j) := fun w i j a b =>
    (commute_inverse_entry (hS w w).t_mul (hS w w).t'_mul (hP'S w i j) a b).symm
  unfold IsBraidPair at h ⊢
  have h' : ∀ {p : Type} (Z : Matrix (Fin (d c) × Fin (d c')) p B),
      vertexRMatrix q d r r' * (legTwo (d r) P' * (vertexRMatrix q⁻¹ d r c' *
        (legOne P (d c') * Z))) =
      legOne P (d r') * (vertexRMatrix q d c r' * (legTwo (d c) P' *
        (vertexRMatrix q⁻¹ d c c' * Z))) := fun Z => by
    have := congrArg (· * Z) h
    simpa only [Matrix.mul_assoc] using this
  simp only [← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [(reassoc₃ (hS r c').conj_left _).symm,
    reassoc (leg_comm (S r) P' fun i j a b => (hP'S r a b i j).symm),
    reassoc₃ (hS r r').exch, reassoc (leg_comm P (S' c') (cP c')), h',
    show vertexRMatrix q⁻¹ d c c' * (legTwo (d c) (S' c') * legOne (S' c) (d c')) =
        legOne (S' c) (d c') * (legTwo (d c) (S' c') * vertexRMatrix q⁻¹ d c c') from
      (Matrix.mul_assoc _ _ _).symm.trans ((hS c c').conj_inv.symm.trans (Matrix.mul_assoc _ _ _)),
    reassoc (leg_comm P (S r') (hPS r')),
    reassoc (leg_comm (S' c) P' fun i j a b => cP' c a b i j),
    (reassoc₃ (hS c r').inv_left _).symm]

end QuantumGroup.QuiverFrobenius
