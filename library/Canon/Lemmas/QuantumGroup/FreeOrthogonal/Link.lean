import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLGraph
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.KronFin
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Kernel

/-!
# Linked presentations and related morphisms

A link between spaces of dimensions `m` and `m'` presents both as ranges of isometries into the
same finite sum of tensor powers, at two cup data, such that the two range projections are a
Temperley–Lieb pair block by block.  Two matrices between linked spaces are related when their
blocks in the presentations are pairs.  For equal parameters every matrix has at most one related
matrix, and relatedness respects composition, adjoints, linear combinations and tensor products:
this is the monoidal equivalence on morphisms.
-/

namespace FreeOrth

open Matrix

variable {n n' k l m m' p p' r r' : ℕ}

/-- A finite sum of pairs is a pair. -/
theorem TLPair.sum {D : CupData n} {D' : CupData n'} {α : Type*} (s : Finset α)
    {x : α → TMat n k l} {y : α → TMat n' k l} (h : ∀ a ∈ s, TLPair D D' (x a) (y a)) :
    TLPair D D' (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using TLPair.zero k l
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- Isometric presentations of two spaces in the same sum of tensor powers whose range
projections form Temperley–Lieb pairs. -/
structure Link (D : CupData n) (D' : CupData n') (m m' : ℕ) where
  /-- The index set of the sum of tensor powers. -/
  index : Type
  /-- The index set is finite. -/
  [fintype : Fintype index]
  /-- The number of tensor factors of each summand. -/
  len : index → ℕ
  /-- The blocks of the first isometry. -/
  left : ∀ a, Matrix (Fin (len a) → Fin n) (Fin m) ℂ
  /-- The blocks of the second isometry. -/
  right : ∀ a, Matrix (Fin (len a) → Fin n') (Fin m') ℂ
  left_isometry : ∑ a, (left a)ᴴ * left a = 1
  right_isometry : ∑ a, (right a)ᴴ * right a = 1
  pair : ∀ a b, TLPair D D' (left a * (left b)ᴴ) (right a * (right b)ᴴ)

/-- The index set of a link is finite. -/
instance {D : CupData n} {D' : CupData n'} (P : Link D D' m m') : Fintype P.index := P.fintype

namespace Link

variable {D : CupData n} {D' : CupData n'}

/-- Two matrices between linked spaces are related when all their blocks are pairs. -/
def Rel (P : Link D D' m m') (Q : Link D D' p p') (T : Matrix (Fin p) (Fin m) ℂ)
    (T' : Matrix (Fin p') (Fin m') ℂ) : Prop :=
  ∀ a b, TLPair D D' (Q.left a * T * (P.left b)ᴴ) (Q.right a * T' * (P.right b)ᴴ)

variable {P : Link D D' m m'} {Q : Link D D' p p'} {R : Link D D' r r'}

/-- The identities are related. -/
theorem Rel.one (P : Link D D' m m') : P.Rel P 1 1 := by
  intro a b
  simpa using P.pair a b

/-- Relatedness is additive. -/
theorem Rel.add {T S : Matrix (Fin p) (Fin m) ℂ} {T' S' : Matrix (Fin p') (Fin m') ℂ}
    (h : P.Rel Q T T') (h' : P.Rel Q S S') : P.Rel Q (T + S) (T' + S') := by
  intro a b
  simpa [Matrix.mul_add, Matrix.add_mul] using (h a b).add (h' a b)

/-- Relatedness is homogeneous. -/
theorem Rel.smul (z : ℂ) {T : Matrix (Fin p) (Fin m) ℂ} {T' : Matrix (Fin p') (Fin m') ℂ}
    (h : P.Rel Q T T') : P.Rel Q (z • T) (z • T') := by
  intro a b
  simpa [Matrix.mul_smul, Matrix.smul_mul] using (h a b).smul z

/-- Relatedness respects adjoints. -/
theorem Rel.adjoint {T : Matrix (Fin p) (Fin m) ℂ} {T' : Matrix (Fin p') (Fin m') ℂ}
    (h : P.Rel Q T T') : Q.Rel P Tᴴ T'ᴴ := by
  intro a b
  simpa [Matrix.mul_assoc] using (h b a).adjoint

/-- Relatedness respects composition. -/
theorem Rel.comp {T : Matrix (Fin p) (Fin m) ℂ} {T' : Matrix (Fin p') (Fin m') ℂ}
    {S : Matrix (Fin r) (Fin p) ℂ} {S' : Matrix (Fin r') (Fin p') ℂ}
    (h' : Q.Rel R S S') (h : P.Rel Q T T') : P.Rel R (S * T) (S' * T') := by
  intro a b
  have e : R.left a * (S * T) * (P.left b)ᴴ =
      ∑ c, (R.left a * S * (Q.left c)ᴴ) * (Q.left c * T * (P.left b)ᴴ) :=
    calc _ = R.left a * (S * (1 : Matrix (Fin p) (Fin p) ℂ) * T) * (P.left b)ᴴ := by
          rw [Matrix.mul_one]
      _ = _ := by
          rw [← Q.left_isometry]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  have e' : R.right a * (S' * T') * (P.right b)ᴴ =
      ∑ c, (R.right a * S' * (Q.right c)ᴴ) * (Q.right c * T' * (P.right b)ᴴ) :=
    calc _ = R.right a * (S' * (1 : Matrix (Fin p') (Fin p') ℂ) * T') * (P.right b)ᴴ := by
          rw [Matrix.mul_one]
      _ = _ := by
          rw [← Q.right_isometry]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [e, e']
  exact TLPair.sum _ fun c _ => (h' a c).comp (h c b)

/-- A matrix is recovered from its blocks. -/
theorem eq_sum_blocks (P : Link D D' m m') (Q : Link D D' p p')
    (T' : Matrix (Fin p') (Fin m') ℂ) :
    T' = ∑ a, ∑ b, (Q.right a)ᴴ * (Q.right a * T' * (P.right b)ᴴ) * P.right b :=
  calc T' = (∑ a, (Q.right a)ᴴ * Q.right a) * T' * (∑ b, (P.right b)ᴴ * P.right b) := by
        rw [Q.right_isometry, P.right_isometry, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
        exact Finset.sum_comm

/-- For equal parameters a matrix has at most one related matrix. -/
theorem Rel.unique (hβ : D.beta = D'.beta) {T : Matrix (Fin p) (Fin m) ℂ}
    {T' T'' : Matrix (Fin p') (Fin m') ℂ} (h : P.Rel Q T T') (h' : P.Rel Q T T'') : T' = T'' := by
  rw [eq_sum_blocks P Q T', eq_sum_blocks P Q T'']
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [(h a b).unique hβ (h' a b)]

/-- The link with the two sides exchanged. -/
def symm (P : Link D D' m m') : Link D' D m' m where
  index := P.index
  len := P.len
  left := P.right
  right := P.left
  left_isometry := P.right_isometry
  right_isometry := P.left_isometry
  pair a b := (P.pair a b).symm

/-- Relatedness in the exchanged links. -/
theorem Rel.symm {T : Matrix (Fin p) (Fin m) ℂ} {T' : Matrix (Fin p') (Fin m') ℂ}
    (h : P.Rel Q T T') : P.symm.Rel Q.symm T' T :=
  fun a b => (h a b).symm

/-- For equal parameters at most one matrix is related to a given one. -/
theorem Rel.unique_left (hβ : D.beta = D'.beta) {T S : Matrix (Fin p) (Fin m) ℂ}
    {T' : Matrix (Fin p') (Fin m') ℂ} (h : P.Rel Q T T') (h' : P.Rel Q S T') : T = S :=
  h.symm.unique hβ.symm h'.symm

/-- A matrix all whose blocks are Temperley–Lieb operators has a related matrix. -/
theorem exists_rel (P : Link D D' m m') (Q : Link D D' p p') (T : Matrix (Fin p) (Fin m) ℂ)
    (h : ∀ a b, Q.left a * T * (P.left b)ᴴ ∈ TL D (P.len b) (Q.len a)) :
    ∃ T', P.Rel Q T T' := by
  choose Y hY using fun a b => TLPair.exists_right D' (h a b)
  refine ⟨∑ a, ∑ b, (Q.right a)ᴴ * Y a b * P.right b, fun a b => ?_⟩
  have e : Q.left a * T * (P.left b)ᴴ =
      ∑ c, ∑ d, (Q.left a * (Q.left c)ᴴ) * (Q.left c * T * (P.left d)ᴴ) *
        (P.left d * (P.left b)ᴴ) :=
    calc _ = Q.left a * ((∑ c, (Q.left c)ᴴ * Q.left c) * T * (∑ d, (P.left d)ᴴ * P.left d)) *
          (P.left b)ᴴ := by
          rw [Q.left_isometry, P.left_isometry, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
          exact Finset.sum_comm
  have e' : Q.right a * (∑ c, ∑ d, (Q.right c)ᴴ * Y c d * P.right d) * (P.right b)ᴴ =
      ∑ c, ∑ d, (Q.right a * (Q.right c)ᴴ) * Y c d * (P.right d * (P.right b)ᴴ) := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
  rw [e, e']
  exact TLPair.sum _ fun c _ => TLPair.sum _ fun d _ =>
    ((Q.pair a c).comp (hY c d)).comp (P.pair d b)

/-- The right blocks of a related matrix are Temperley–Lieb operators. -/
theorem Rel.right_mem {T : Matrix (Fin p) (Fin m) ℂ} {T' : Matrix (Fin p') (Fin m') ℂ}
    (h : P.Rel Q T T') (a : Q.index) (b : P.index) :
    Q.right a * T' * (P.right b)ᴴ ∈ TL D' (P.len b) (Q.len a) :=
  (h a b).right_mem

/-- The tensor product of two links. -/
def tensor (P : Link D D' m m') (Q : Link D D' p p') : Link D D' (m * p) (m' * p') where
  index := P.index × Q.index
  len a := P.len a.1 + Q.len a.2
  left a := kronM (P.left a.1) (Q.left a.2)
  right a := kronM (P.right a.1) (Q.right a.2)
  left_isometry := by
    simp only [kronM_conjTranspose_mul]
    rw [Fintype.sum_prod_type]
    dsimp only
    have e := finKron_sum Finset.univ Finset.univ (fun a => (P.left a)ᴴ * P.left a)
      fun b => (Q.left b)ᴴ * Q.left b
    rw [P.left_isometry, Q.left_isometry, finKron_one_one] at e
    exact e.symm
  right_isometry := by
    simp only [kronM_conjTranspose_mul]
    rw [Fintype.sum_prod_type]
    dsimp only
    have e := finKron_sum Finset.univ Finset.univ (fun a => (P.right a)ᴴ * P.right a)
      fun b => (Q.right b)ᴴ * Q.right b
    rw [P.right_isometry, Q.right_isometry, finKron_one_one] at e
    exact e.symm
  pair a b := by
    rw [kronM_mul_conjTranspose, kronM_mul_conjTranspose]
    exact (P.pair a.1 b.1).tensor (Q.pair a.2 b.2)

/-- Relatedness respects tensor products. -/
theorem Rel.tensor {q q' : ℕ} {R : Link D D' r r'} {S : Link D D' q q'}
    {T : Matrix (Fin p) (Fin m) ℂ} {T' : Matrix (Fin p') (Fin m') ℂ}
    {U : Matrix (Fin q) (Fin r) ℂ} {U' : Matrix (Fin q') (Fin r') ℂ}
    (h : P.Rel Q T T') (h' : R.Rel S U U') :
    (P.tensor R).Rel (Q.tensor S) (finKron T U) (finKron T' U') := by
  intro a b
  have e := (h a.1 b.1).tensor (h' a.2 b.2)
  rw [← kronM_mul_conjTranspose, ← kronM_mul_conjTranspose, ← kronM_mul_finKron,
    ← kronM_mul_finKron] at e
  exact e

/-- The renumberings of triple tensor products are related. -/
theorem Rel.assoc (P : Link D D' m m') (Q : Link D D' p p') (R : Link D D' r r') :
    ((P.tensor Q).tensor R).Rel (P.tensor (Q.tensor R)) (castMat (R := ℂ) (Nat.mul_assoc m p r))
      (castMat (R := ℂ) (Nat.mul_assoc m' p' r')) := by
  rintro ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  have h := (((P.pair a a').tensor (Q.pair b b')).tensor (R.pair c c')).cast rfl
    (Nat.add_assoc (P.len a) (Q.len b) (R.len c))
  simp only [← kronM_mul_conjTranspose] at h
  change TLPair D D'
    (kronM (P.left a) (kronM (Q.left b) (R.left c)) * castMat (R := ℂ) (Nat.mul_assoc m p r) *
      (kronM (kronM (P.left a') (Q.left b')) (R.left c'))ᴴ)
    (kronM (P.right a) (kronM (Q.right b) (R.right c)) * castMat (R := ℂ) (Nat.mul_assoc m' p' r') *
      (kronM (kronM (P.right a') (Q.right b')) (R.right c'))ᴴ)
  rw [kronM_mul_castMat, kronM_mul_castMat]
  exact h

end Link

/-- Every presentation by Temperley–Lieb projections extends to a link. -/
theorem exists_link {D : CupData n} (D' : CupData n') (hβ : D.beta = D'.beta) {index : Type}
    [Fintype index] (len : index → ℕ) (left : ∀ a, Matrix (Fin (len a) → Fin n) (Fin m) ℂ)
    (iso : ∑ a, (left a)ᴴ * left a = 1)
    (mem : ∀ a b, left a * (left b)ᴴ ∈ TL D (len b) (len a)) :
    ∃ (m' : ℕ) (right : ∀ a, Matrix (Fin (len a) → Fin n') (Fin m') ℂ),
      (∑ a, (right a)ᴴ * right a = 1) ∧
        ∀ a b, TLPair D D' (left a * (left b)ᴴ) (right a * (right b)ᴴ) := by
  classical
  choose Y hY using fun a b => TLPair.exists_right D' (mem a b)
  have hadj : ∀ a b, (Y a b)ᴴ = Y b a := fun a b =>
    TLPair.unique hβ (by simpa using (hY a b).adjoint) (hY b a)
  have hmul : ∀ a b, ∑ c, Y a c * Y c b = Y a b := fun a b => by
    refine TLPair.unique hβ (x := ∑ c, (left a * (left c)ᴴ) * (left c * (left b)ᴴ))
      (TLPair.sum _ fun c _ => (hY a c).comp (hY c b)) ?_
    have e : ∑ c, (left a * (left c)ᴴ) * (left c * (left b)ᴴ) = left a * (left b)ᴴ :=
      calc _ = left a * (∑ c, (left c)ᴴ * left c) * (left b)ᴴ := by
            simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
        _ = _ := by rw [iso, Matrix.mul_one]
    rw [e]
    exact hY a b
  let M : Matrix (Σ a, Fin (len a) → Fin n') (Σ a, Fin (len a) → Fin n') ℂ :=
    Matrix.of fun x y => Y x.1 y.1 x.2 y.2
  have hM : Mᴴ = M := by
    ext x y
    simpa [M] using congrFun (congrFun (hadj y.1 x.1) x.2) y.2
  have hMM : M * M = M := by
    ext x y
    simpa [M, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply] using
      congrFun (congrFun (hmul x.1 y.1) x.2) y.2
  obtain ⟨d, W, q, hW, hXW, -, hker⟩ :=
    exists_kernel_of_isHermitian (X := 1 - M) (by simp [Matrix.IsHermitian, hM])
  have hMW : M * W = W := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hXW
    exact hXW.symm
  have hWM : W * Wᴴ * M = M := by
    refine Matrix.ext_of_mulVec_single fun y => ?_
    rw [← mulVec_mulVec]
    refine hker _ ?_
    rw [mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hMM, sub_self, zero_mulVec]
  have hWW : W * Wᴴ = M :=
    calc W * Wᴴ = (M * (W * Wᴴ))ᴴ := by
          rw [← Matrix.mul_assoc, hMW, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = W * Wᴴ * M := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM]
      _ = M := hWM
  refine ⟨d, fun a => Matrix.of fun I x => W ⟨a, I⟩ x, ?_, fun a b => ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply] using
      congrFun (congrFun hW i) j
  · have e : (Matrix.of fun I x => W ⟨a, I⟩ x) * (Matrix.of fun I x => W ⟨b, I⟩ x)ᴴ = Y a b := by
      ext I J
      simpa [M, Matrix.mul_apply] using congrFun (congrFun hWW ⟨a, I⟩) ⟨b, J⟩
    rw [e]
    exact hY a b

end FreeOrth
