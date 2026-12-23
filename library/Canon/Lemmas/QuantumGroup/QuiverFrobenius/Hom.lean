/-
Homomorphisms out of quantum differential operators on quivers.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equations

/-!
# The universal properties of `D_q(Mat(Q, d))` and `D_q(Mat(Q, d))°`

* `QuantumGroup.QuiverFrobenius.genSourceInv`, `genTargetInv`: the inverse matrices of the moment
  map factors in `D_q(Mat(Q, d))°`.
* `QuantumGroup.QuiverFrobenius.quiverLift`, `localizedLift`: the homomorphisms of families
  satisfying the equations, with extensionality.
* `QuantumGroup.QuiverFrobenius.toLocalized`: the map `D_q(Mat(Q, d)) → D_q(Mat(Q, d))°`.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B C : Type*} [Ring B] [Algebra k B] [Ring C]
  [Algebra k C] (f : B →ₐ[k] C)

theorem map_one_matrix (n : Type*) [DecidableEq n] : (1 : Matrix n n B).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

omit [Algebra k B] [Algebra k C] in
theorem map_kronecker {F : Type*} [FunLike F B C] [RingHomClass F B C] (g : F) {l m n p : Type*}
    (X : Matrix l m B) (Y : Matrix n p B) : (X ⊗ₖ Y).map g = (X.map g) ⊗ₖ (Y.map g) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

theorem map_scalar {m n : Type*} (M : Matrix m n k) :
    (M.map (algebraMap k B)).map f = M.map (algebraMap k C) := by
  ext a b
  simp

theorem map_vertexRMatrix {V : Type*} [DecidableEq V] (d : V → ℕ) (v w : V) :
    (vertexRMatrix q d v w : Matrix _ _ B).map f = vertexRMatrix q d v w := by
  unfold vertexRMatrix
  split_ifs with h
  · rw [← Matrix.submatrix_map, map_scalar]
  · exact map_one_matrix f _

theorem map_flipMat (m n : ℕ) : (flipMat B m n).map f = flipMat C m n := by
  ext x y
  simp [flipMat, apply_ite f]

theorem entriesEq_map_iff {ι κ : Type*} {L R : Matrix ι κ B} :
    (∀ a b, EntriesEq L R a b → f a = f b) ↔ L.map f = R.map f :=
  ⟨fun h => Matrix.ext fun i j => h _ _ ⟨i, j, rfl, rfl⟩, fun h a b ⟨i, j, ha, hb⟩ => by
    subst ha hb; exact congrFun (congrFun h i) j⟩

theorem edgeRelation_map_iff {N M : ℕ} {X : Matrix (Fin N) (Fin M) B}
    {D : Matrix (Fin M) (Fin N) B} :
    (∀ a b, EdgeRelation q X D a b → f a = f b) ↔ IsEdgePair q (X.map f) (D.map f) := by
  have hΩ := map_flipMat f N M
  simp only [EdgeRelation, or_imp, forall_and, entriesEq_map_iff, Matrix.map_mul,
    Matrix.map_add _ (map_add f), map_kronecker, map_one_matrix, map_scalar,
    Matrix.submatrix_map]
  refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, c.trans (congrArg (_ + ·) hΩ)⟩,
    fun h => ⟨h.xx, h.dd, h.dx.trans (congrArg (_ + ·) hΩ.symm)⟩⟩

theorem loopRelation_map_iff {N : ℕ} {A D : Matrix (Fin N) (Fin N) B} :
    (∀ a b, LoopRelation q A D a b → f a = f b) ↔ IsLoopPair q (A.map f) (D.map f) := by
  simp only [LoopRelation, or_imp, forall_and, entriesEq_map_iff, Matrix.map_mul, map_kronecker,
    map_one_matrix, map_scalar, Matrix.submatrix_map]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.aa, h.dd, h.da⟩⟩

theorem braidRelation_map_iff {V : Type*} [DecidableEq V] {d : V → ℕ} {r c r' c' : V}
    {P : Matrix (Fin (d r)) (Fin (d c)) B} {P' : Matrix (Fin (d r')) (Fin (d c')) B} :
    (∀ a b, BraidRelation q d P P' a b → f a = f b) ↔ IsBraidPair q d (P.map f) (P'.map f) := by
  simp only [BraidRelation, IsBraidPair, entriesEq_map_iff, Matrix.map_mul, map_kronecker,
    map_one_matrix, map_vertexRMatrix]

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

theorem map_sourceFactor (c : k) (G : Q.MatrixFamily d B) (e : Q.I₁) :
    (sourceFactor c G e).map f = sourceFactor c (fun x => (G x).map f) e := by
  unfold sourceFactor
  split_ifs with h
  · rfl
  · simp only [Matrix.map_add _ (map_add f), Matrix.map_smul f c (map_smul f c), map_one_matrix]
    exact congrArg (1 + c • ·) Matrix.map_mul

theorem map_targetFactor (c : k) (G : Q.MatrixFamily d B) (e : Q.I₁) :
    (targetFactor c G e).map f = targetFactor c (fun x => (G x).map f) e := by
  unfold targetFactor
  split_ifs with h
  · rfl
  · simp only [Matrix.map_add _ (map_add f), Matrix.map_smul f c (map_smul f c), map_one_matrix]
    exact congrArg (1 + c • ·) Matrix.map_mul

variable [LinearOrder Q.I₁]

theorem quiverRelation_map_iff {G : Q.MatrixFamily d B} :
    (∀ a b, QuiverRelation q G a b → f a = f b) ↔ IsQuiverFamily q (fun x => (G x).map f) := by
  refine ⟨fun h => ⟨fun e he => ?_, fun e he => ?_, fun x y hxy => ?_⟩, fun h a b hab => ?_⟩
  · exact (loopRelation_map_iff f).1 fun a b r => h a b (Or.inl ⟨e, he, r⟩)
  · exact (edgeRelation_map_iff f).1 fun a b r => h a b (Or.inr (Or.inl ⟨e, he, r⟩))
  · exact (braidRelation_map_iff f).1 fun a b r => h a b (Or.inr (Or.inr ⟨x, y, hxy, r⟩))
  · rcases hab with ⟨e, he, r⟩ | ⟨e, he, r⟩ | ⟨x, y, hxy, r⟩
    · exact (loopRelation_map_iff f).2 (h.loop e he) a b r
    · exact (edgeRelation_map_iff f).2 (h.edge e he) a b r
    · exact (braidRelation_map_iff f).2 (h.braid x y hxy) a b r

theorem localizedQuiverRelation_map_iff {G : Q.MatrixFamily d B}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B} :
    (∀ a b, LocalizedQuiverRelation q G Gs Gt a b → f a = f b) ↔
      IsLocalizedFamily q (fun x => (G x).map f) (fun e => (Gs e).map f)
        (fun e => (Gt e).map f) := by
  refine ⟨fun h => ⟨(quiverRelation_map_iff f).1 fun a b r => h a b (Or.inl r), fun e => ?_,
    fun e => ?_, fun e => ?_, fun e => ?_⟩, fun h a b hab => ?_⟩
  · rw [← map_sourceFactor, ← Matrix.map_mul, (entriesEq_map_iff f).1 fun a b r =>
      h a b (Or.inr ⟨e, Or.inl r⟩), map_one_matrix]
  · rw [← map_sourceFactor, ← Matrix.map_mul, (entriesEq_map_iff f).1 fun a b r =>
      h a b (Or.inr ⟨e, Or.inr (Or.inl r)⟩), map_one_matrix]
  · rw [← map_targetFactor, ← Matrix.map_mul, (entriesEq_map_iff f).1 fun a b r =>
      h a b (Or.inr ⟨e, Or.inr (Or.inr (Or.inl r))⟩), map_one_matrix]
  · rw [← map_targetFactor, ← Matrix.map_mul, (entriesEq_map_iff f).1 fun a b r =>
      h a b (Or.inr ⟨e, Or.inr (Or.inr (Or.inr r))⟩), map_one_matrix]
  · rcases hab with r | ⟨e, r | r | r | r⟩
    · exact (quiverRelation_map_iff f).2 h.toIsQuiverFamily a b r
    · refine (entriesEq_map_iff f).2 ?_ a b r
      rw [Matrix.map_mul, map_sourceFactor, map_one_matrix, h.source_mul]
    · refine (entriesEq_map_iff f).2 ?_ a b r
      rw [Matrix.map_mul, map_sourceFactor, map_one_matrix, h.mul_source]
    · refine (entriesEq_map_iff f).2 ?_ a b r
      rw [Matrix.map_mul, map_targetFactor, map_one_matrix, h.target_mul]
    · refine (entriesEq_map_iff f).2 ?_ a b r
      rw [Matrix.map_mul, map_targetFactor, map_one_matrix, h.mul_target]

theorem IsQuiverFamily.map {G : Q.MatrixFamily d B} (h : IsQuiverFamily q G) :
    IsQuiverFamily q (fun x => (G x).map f) :=
  (quiverRelation_map_iff f).1 fun a b r => congrArg f ((quiverRelation_forall q G).2 h a b r)

theorem IsLocalizedFamily.map {G : Q.MatrixFamily d B}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}
    (h : IsLocalizedFamily q G Gs Gt) :
    IsLocalizedFamily q (fun x => (G x).map f) (fun e => (Gs e).map f)
      (fun e => (Gt e).map f) :=
  (localizedQuiverRelation_map_iff f).1 fun a b r =>
    congrArg f ((localizedQuiverRelation_forall q G Gs Gt).2 h a b r)

variable (q Q d)

/-- The inverse matrix of the factor at the source of an arrow in `D_q(Mat(Q, d))°`. -/
def genSourceInv (e : Q.I₁) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  Matrix.of fun i j => RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (.inr (.inl ⟨e, (i, j)⟩)))

/-- The inverse matrix of the factor at the target of an arrow in `D_q(Mat(Q, d))°`. -/
def genTargetInv (e : Q.I₁) :
    Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  Matrix.of fun i j => RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (.inr (.inr ⟨e, (i, j)⟩)))

variable {q Q d}

/-- The free matrices of `D_q(Mat(Q, d))`. -/
abbrev freeGen (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ) :
    Q.MatrixFamily d (FreeAlgebra k (Q.Entry d)) :=
  fun x => Matrix.of fun i j => FreeAlgebra.ι k ⟨x, (i, j)⟩

theorem isQuiverFamily_gen : IsQuiverFamily q (QuantumQuiverAlgebra.gen q Q d) :=
  (quiverRelation_map_iff (G := freeGen Q d) (RingQuot.mkAlgHom k _)).1
    fun _ _ r => RingQuot.mkAlgHom_rel k r

theorem isLocalizedFamily_gen :
    IsLocalizedFamily q (LocalizedQuantumQuiverAlgebra.gen q Q d) (genSourceInv q Q d)
      (genTargetInv q Q d) :=
  (localizedQuiverRelation_map_iff
    (G := fun x => Matrix.of fun i j => FreeAlgebra.ι k (.inl ⟨x, (i, j)⟩ : LocalizedEntry Q d))
    (Gs := fun e => Matrix.of fun i j =>
      FreeAlgebra.ι k (.inr (.inl ⟨e, (i, j)⟩) : LocalizedEntry Q d))
    (Gt := fun e => Matrix.of fun i j =>
      FreeAlgebra.ι k (.inr (.inr ⟨e, (i, j)⟩) : LocalizedEntry Q d))
    (RingQuot.mkAlgHom k _)).1 fun _ _ r => RingQuot.mkAlgHom_rel k r

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
theorem freeGen_map_lift (G : Q.MatrixFamily d B) :
    (fun x => (freeGen (k := k) Q d x).map
      (FreeAlgebra.lift k fun e : Q.Entry d => G e.1 e.2.1 e.2.2)) = G := by
  funext x
  ext i j
  simp [freeGen]

/-- The homomorphism out of `D_q(Mat(Q, d))` of a family satisfying its equations. -/
def quiverLift (G : Q.MatrixFamily d B) (h : IsQuiverFamily q G) :
    QuantumQuiverAlgebra q Q d →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun e => G e.1 e.2.1 e.2.2, fun a b r =>
    (quiverRelation_map_iff (G := freeGen Q d) _).2 (by rwa [freeGen_map_lift]) a b r⟩

@[simp]
theorem quiverLift_gen (G : Q.MatrixFamily d B) (h : IsQuiverFamily q G) (x i j) :
    quiverLift G h (QuantumQuiverAlgebra.gen q Q d x i j) = G x i j := by
  simp only [quiverLift, QuantumQuiverAlgebra.gen]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- The homomorphism out of `D_q(Mat(Q, d))°` of a family satisfying its equations. -/
def localizedLift (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B)
    (h : IsLocalizedFamily q G Gs Gt) : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim (fun e => G e.1 e.2.1 e.2.2)
      (Sum.elim (fun e => Gs e.1 e.2.1 e.2.2) fun e => Gt e.1 e.2.1 e.2.2)), fun a b r =>
    (localizedQuiverRelation_map_iff _).2 (by
      convert h using 1 <;> (funext x; ext i j; simp)) a b r⟩

variable (G : Q.MatrixFamily d B) {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

@[simp]
theorem localizedLift_gen (h : IsLocalizedFamily q G Gs Gt) (x i j) :
    localizedLift G Gs Gt h (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) = G x i j := by
  simp only [localizedLift, LocalizedQuantumQuiverAlgebra.gen]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp]
theorem localizedLift_genSourceInv (h : IsLocalizedFamily q G Gs Gt) (e i j) :
    localizedLift G Gs Gt h (genSourceInv q Q d e i j) = Gs e i j := by
  simp only [localizedLift, genSourceInv]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp]
theorem localizedLift_genTargetInv (h : IsLocalizedFamily q G Gs Gt) (e i j) :
    localizedLift G Gs Gt h (genTargetInv q Q d e i j) = Gt e i j := by
  simp only [localizedLift, genTargetInv]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Two homomorphisms out of `D_q(Mat(Q, d))°` that agree on the matrices of the arrows agree. -/
theorem localizedAlgHom_ext {φ ψ : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B}
    (h : ∀ x i j, φ (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
      ψ (LocalizedQuantumQuiverAlgebra.gen q Q d x i j)) : φ = ψ := by
  have hg : ∀ x, (LocalizedQuantumQuiverAlgebra.gen q Q d x).map φ =
      (LocalizedQuantumQuiverAlgebra.gen q Q d x).map ψ :=
    fun x => Matrix.ext fun i j => h x i j
  have hφ := isLocalizedFamily_gen.map φ (q := q) (Q := Q) (d := d)
  have hψ := isLocalizedFamily_gen.map ψ (q := q) (Q := Q) (d := d)
  simp only [hg] at hφ
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext ?_))
  rintro (⟨x, i, j⟩ | ⟨e, i, j⟩ | ⟨e, i, j⟩)
  · exact h x i j
  · have e' := left_inv_eq_right_inv (hφ.mul_source e) (hψ.source_mul e)
    exact congrFun (congrFun e' i) j
  · have e' := left_inv_eq_right_inv (hφ.mul_target e) (hψ.target_mul e)
    exact congrFun (congrFun e' i) j

variable (q Q d)

/-- The map `D_q(Mat(Q, d)) → D_q(Mat(Q, d))°`. -/
def toLocalized : QuantumQuiverAlgebra q Q d →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d :=
  quiverLift _ (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).toIsQuiverFamily

@[simp]
theorem toLocalized_gen (x i j) : toLocalized q Q d (QuantumQuiverAlgebra.gen q Q d x i j) =
    LocalizedQuantumQuiverAlgebra.gen q Q d x i j :=
  quiverLift_gen _ _ x i j

end QuantumGroup.QuiverFrobenius
