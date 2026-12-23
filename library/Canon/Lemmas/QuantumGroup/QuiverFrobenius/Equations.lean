/-
The relations of quantum differential operators on quivers as matrix equations.
-/
import Canon.QuantumGroup.QuantumQuiver
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Kronecker

/-!
# The relations of `D_q(Mat(Q, d))` as matrix equations

A family of matrices satisfies the relations of `D_q(Mat(Q, d))` exactly when a short list of
matrix equations holds; such a family gives a homomorphism out of the algebra, and so does a family
with inverses of the moment map factors out of the localised algebra.

* `QuantumGroup.QuiverFrobenius.rMat`: the R-matrix with entries in an algebra.
* `QuantumGroup.QuiverFrobenius.IsEdgePair`, `IsLoopPair`, `IsBraidPair`: the equations of an
  arrow between different vertices, of a loop, and between two arrows.
* `QuantumGroup.QuiverFrobenius.IsQuiverFamily`, `IsLocalizedFamily`: those of a quiver.
* `QuantumGroup.QuiverFrobenius.quiverLift`, `localizedLift`: the universal properties.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {B C : Type*} [Ring B] [Algebra k B] [Ring C]
  [Algebra k C] (f : B →ₐ[k] C)

/-- The R-matrix of `gl_N` with entries in the algebra `B`. -/
abbrev rMat (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) B :=
  (glRMatrix q N).map (algebraMap k B)

/-- The flipped R-matrix `R₂₁` with entries in the algebra `B`. -/
abbrev rMat21 (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) B :=
  (rMat q N).submatrix Prod.swap Prod.swap

/-- The tensor `∑ E_ij ⊗ E_ji`. -/
def flipMat (B : Type*) [Ring B] (m n : ℕ) : Matrix (Fin m × Fin n) (Fin n × Fin m) B :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- The equations of the quantum Weyl algebra of an `N × M` matrix `X` and an `M × N` matrix
`D`. -/
structure IsEdgePair {N M : ℕ} (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) :
    Prop where
  xx : rMat q N * ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ X) * (X ⊗ₖ (1 : Matrix (Fin M) (Fin M) B)) =
    (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * ((1 : Matrix (Fin M) (Fin M) B) ⊗ₖ X) * rMat21 q M
  dd : rMat q M * ((1 : Matrix (Fin M) (Fin M) B) ⊗ₖ D) * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) =
    (D ⊗ₖ (1 : Matrix (Fin M) (Fin M) B)) * ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ D) * rMat21 q N
  dx : ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ D) * rMat q⁻¹ N *
      (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) =
    (X ⊗ₖ (1 : Matrix (Fin M) (Fin M) B)) * rMat q M * ((1 : Matrix (Fin M) (Fin M) B) ⊗ₖ D) +
      flipMat B N M

/-- The equations of the algebra of a loop on two `N × N` matrices. -/
structure IsLoopPair {N : ℕ} (A D : Matrix (Fin N) (Fin N) B) : Prop where
  aa : rMat21 q N * (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * rMat q N *
      ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ A) =
    ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ A) * rMat21 q N *
      (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * rMat q N
  dd : rMat21 q N * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * rMat q N *
      ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ D) =
    ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ D) * rMat21 q N *
      (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * rMat q N
  da : rMat21 q N * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * rMat q N *
      ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ A) =
    ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ A) * rMat21 q N *
      (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) * rMat21 q⁻¹ N

section Vertices

variable {V : Type*} [DecidableEq V] (d : V → ℕ)

/-- The braided exchange `R P'₂ R⁻¹ P₁ = P₁ R P'₂ R⁻¹` between the matrices of two arrows, that
of `P` the smaller. -/
def IsBraidPair {r c r' c' : V} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d r')) (Fin (d c')) B) : Prop :=
  vertexRMatrix q d r r' * ((1 : Matrix (Fin (d r)) (Fin (d r)) B) ⊗ₖ P') *
      (vertexRMatrix q⁻¹ d r c' * (P ⊗ₖ (1 : Matrix (Fin (d c')) (Fin (d c')) B))) =
    (P ⊗ₖ (1 : Matrix (Fin (d r')) (Fin (d r')) B)) * vertexRMatrix q d c r' *
      (((1 : Matrix (Fin (d c)) (Fin (d c)) B) ⊗ₖ P') * vertexRMatrix q⁻¹ d c c')

omit [Ring B] in
theorem entriesEq_forall {ι κ : Type*} (L R : Matrix ι κ B) :
    (∀ a b, EntriesEq L R a b → a = b) ↔ L = R :=
  ⟨fun h => Matrix.ext fun i j => h _ _ ⟨i, j, rfl, rfl⟩,
    fun h a b ⟨i, j, ha, hb⟩ => by rw [ha, hb, h]⟩

theorem edgeRelation_forall {N M : ℕ} (X : Matrix (Fin N) (Fin M) B)
    (D : Matrix (Fin M) (Fin N) B) :
    (∀ a b, EdgeRelation q X D a b → a = b) ↔ IsEdgePair q X D := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h a b hab => ?_⟩
  · exact (entriesEq_forall _ _).1 fun a b e => h a b (Or.inl e)
  · exact (entriesEq_forall _ _).1 fun a b e => h a b (Or.inr (Or.inl e))
  · exact (entriesEq_forall _ _).1 fun a b e => h a b (Or.inr (Or.inr e))
  · rcases hab with e | e | e
    exacts [(entriesEq_forall _ _).2 h.xx a b e, (entriesEq_forall _ _).2 h.dd a b e,
      (entriesEq_forall _ _).2 h.dx a b e]

theorem loopRelation_forall {N : ℕ} (A D : Matrix (Fin N) (Fin N) B) :
    (∀ a b, LoopRelation q A D a b → a = b) ↔ IsLoopPair q A D := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h a b hab => ?_⟩
  · exact (entriesEq_forall _ _).1 fun a b e => h a b (Or.inl e)
  · exact (entriesEq_forall _ _).1 fun a b e => h a b (Or.inr (Or.inl e))
  · exact (entriesEq_forall _ _).1 fun a b e => h a b (Or.inr (Or.inr e))
  · rcases hab with e | e | e
    exacts [(entriesEq_forall _ _).2 h.aa a b e, (entriesEq_forall _ _).2 h.dd a b e,
      (entriesEq_forall _ _).2 h.da a b e]

end Vertices

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- The matrix equations of `D_q(Mat(Q, d))`. -/
structure IsQuiverFamily (G : Q.MatrixFamily d B) : Prop where
  loop : ∀ e (h : Q.s e = Q.t e),
    IsLoopPair q ((G (.inl e)).submatrix id (Fin.cast (congrArg d h)))
      ((G (.inr e)).submatrix (Fin.cast (congrArg d h)) id)
  edge : ∀ e, Q.s e ≠ Q.t e → IsEdgePair q (G (.inl e)) (G (.inr e))
  braid : ∀ x y, Sum.elim id id x < Sum.elim id id y → IsBraidPair q d (G x) (G y)

theorem quiverRelation_forall (G : Q.MatrixFamily d B) :
    (∀ a b, QuiverRelation q G a b → a = b) ↔ IsQuiverFamily q G := by
  refine ⟨fun h => ⟨fun e he => ?_, fun e he => ?_, fun x y hxy => ?_⟩, fun h a b hab => ?_⟩
  · exact (loopRelation_forall q _ _).1 fun a b r => h a b (Or.inl ⟨e, he, r⟩)
  · exact (edgeRelation_forall q _ _).1 fun a b r => h a b (Or.inr (Or.inl ⟨e, he, r⟩))
  · exact (entriesEq_forall _ _).1 fun a b r => h a b (Or.inr (Or.inr ⟨x, y, hxy, r⟩))
  · rcases hab with ⟨e, he, r⟩ | ⟨e, he, r⟩ | ⟨x, y, hxy, r⟩
    exacts [(loopRelation_forall q _ _).2 (h.loop e he) a b r,
      (edgeRelation_forall q _ _).2 (h.edge e he) a b r,
      (entriesEq_forall _ _).2 (h.braid x y hxy) a b r]

/-- The equations of `D_q(Mat(Q, d))°`. -/
structure IsLocalizedFamily (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) : Prop
    extends IsQuiverFamily q G where
  source_mul : ∀ e, sourceFactor ((q : k) - ↑q⁻¹) G e * Gs e = 1
  mul_source : ∀ e, Gs e * sourceFactor ((q : k) - ↑q⁻¹) G e = 1
  target_mul : ∀ e, targetFactor ((q : k) - ↑q⁻¹) G e * Gt e = 1
  mul_target : ∀ e, Gt e * targetFactor ((q : k) - ↑q⁻¹) G e = 1

theorem localizedQuiverRelation_forall (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) :
    (∀ a b, LocalizedQuiverRelation q G Gs Gt a b → a = b) ↔ IsLocalizedFamily q G Gs Gt := by
  refine ⟨fun h => ⟨(quiverRelation_forall q G).1 fun a b r => h a b (Or.inl r),
    fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩, fun h a b hab => ?_⟩
  · exact (entriesEq_forall _ _).1 fun a b r => h a b (Or.inr ⟨e, Or.inl r⟩)
  · exact (entriesEq_forall _ _).1 fun a b r => h a b (Or.inr ⟨e, Or.inr (Or.inl r)⟩)
  · exact (entriesEq_forall _ _).1 fun a b r => h a b (Or.inr ⟨e, Or.inr (Or.inr (Or.inl r))⟩)
  · exact (entriesEq_forall _ _).1 fun a b r => h a b (Or.inr ⟨e, Or.inr (Or.inr (Or.inr r))⟩)
  · rcases hab with r | ⟨e, r | r | r | r⟩
    exacts [(quiverRelation_forall q G).2 h.toIsQuiverFamily a b r,
      (entriesEq_forall _ _).2 (h.source_mul e) a b r,
      (entriesEq_forall _ _).2 (h.mul_source e) a b r,
      (entriesEq_forall _ _).2 (h.target_mul e) a b r,
      (entriesEq_forall _ _).2 (h.mul_target e) a b r]

end QuantumGroup.QuiverFrobenius
