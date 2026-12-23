import Canon.Lemmas.NgDGA.Graded
import Canon.Lemmas.NgDGA.Twist
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.NoncommRing

/-!
# The differential algebra of a twist

A twist `(φ, L, R)` of the cord algebra on `ι`, valid for a weight, gives a differential algebra
with generators `a` in degree `0`, `b`, `c`, `d` in degree `1` and `e`, `f` in degree `2`, with
`∂b = a - φ(a)`, `∂C = Â - L A`, `∂D = A - Â R`, `∂E = B̂ - C - L D` and `∂F = B - D - C R`.
For the twist of a braid with the scaling by `Λ` this is Ng's knot differential algebra.
-/

namespace NgDGA

open Matrix

/-- The generators of the differential algebra of a twist on `ι`. -/
inductive Gen (ι : Type*) where
  /-- A cord, of degree `0`. -/
  | a (p : OffDiag ι)
  /-- A generator `b`, of degree `1`. -/
  | b (p : OffDiag ι)
  /-- A generator `c`, of degree `1`. -/
  | c (i j : ι)
  /-- A generator `d`, of degree `1`. -/
  | d (i j : ι)
  /-- A generator `e`, of degree `2`. -/
  | e (i j : ι)
  /-- A generator `f`, of degree `2`. -/
  | f (i j : ι)
  deriving DecidableEq

/-- The degree of a generator. -/
def Gen.deg {ι : Type*} : Gen ι → ℕ
  | .a _ => 0
  | .b _ => 1
  | .c _ _ => 1
  | .d _ _ => 1
  | .e _ _ => 2
  | .f _ _ => 2

/-- There are finitely many generators on a finite index set. -/
instance {ι : Type*} [Finite ι] : Finite (Gen ι) :=
  Finite.of_injective
    (fun g : Gen ι => match g with
      | .a x => (0, x.1) | .b x => (1, x.1) | .c i j => (2, (i, j)) | .d i j => (3, (i, j))
      | .e i j => (4, (i, j)) | .f i j => ((5 : Fin 6), (i, j)))
    (by intro g h; cases g <;> cases h' : h <;> simp [Subtype.ext_iff])

/-- The algebra on all generators. -/
abbrev Alg (R : Type*) [CommRing R] (ι : Type*) : Type _ := FreeAlgebra R (Gen ι)

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The cord algebra sits inside the algebra on all generators as its part of degree zero. -/
noncomputable def incl : CordAlg R ι →ₐ[R] Alg R ι :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R (Gen.a p)

/-- The inclusion of a cord. -/
@[simp]
theorem incl_ι (p : OffDiag ι) :
    incl (FreeAlgebra.ι R p) = FreeAlgebra.ι R (Gen.a p) := by
  simp [incl]

/-- Elements of the cord algebra have degree zero. -/
theorem incl_mem_homog (x : CordAlg R ι) : incl x ∈ homog R Gen.deg 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap_mem_homog r
  | grade1 p => rw [incl_ι]; exact ι_mem_homog Gen.deg (Gen.a p)
  | mul a b ha hb => rw [map_mul]; simpa using mul_mem_homog ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- All entries of a matrix are homogeneous of degree `k`. -/
def MatHomog {X l m : Type*} (deg : X → ℕ) (k : ℕ) (M : Matrix l m (FreeAlgebra R X)) : Prop :=
  ∀ i j, M i j ∈ homog R deg k

section MatHomog

variable {X l m n : Type*} {deg : X → ℕ} {k k' : ℕ}

/-- Degrees add under matrix multiplication. -/
theorem MatHomog.mul [Fintype m] {M : Matrix l m (FreeAlgebra R X)}
    {N : Matrix m n (FreeAlgebra R X)} (hM : MatHomog deg k M) (hN : MatHomog deg k' N) :
    MatHomog deg (k + k') (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun x _ => mul_mem_homog (hM i x) (hN x j)

/-- Sums of homogeneous matrices. -/
theorem MatHomog.add {M N : Matrix l m (FreeAlgebra R X)} (hM : MatHomog deg k M)
    (hN : MatHomog deg k N) : MatHomog deg k (M + N) :=
  fun i j => add_mem (hM i j) (hN i j)

/-- Differences of homogeneous matrices. -/
theorem MatHomog.sub {M N : Matrix l m (FreeAlgebra R X)} (hM : MatHomog deg k M)
    (hN : MatHomog deg k N) : MatHomog deg k (M - N) :=
  fun i j => sub_mem (hM i j) (hN i j)

/-- The signed Leibniz rule for matrices, the left factor of degree `k`. -/
theorem signedDer_matrix_mul [Fintype m] {d : X → FreeAlgebra R X}
    {M : Matrix l m (FreeAlgebra R X)} (hM : MatHomog deg k M)
    (N : Matrix m n (FreeAlgebra R X)) :
    (M * N).map (signedDer deg d) =
      (-1 : R) ^ k • (M * N.map (signedDer deg d)) + M.map (signedDer deg d) * N := by
  ext i j
  simp [Matrix.mul_apply, map_sum, Finset.smul_sum, signedDer_mul_of_mem (hM i _),
    Finset.sum_add_distrib]

end MatHomog

/-- The image of a matrix of cords has degree zero. -/
theorem matHomog_incl (M : Matrix ι ι (CordAlg R ι)) :
    MatHomog Gen.deg 0 (M.map incl) :=
  fun i j => incl_mem_homog (M i j)

variable [DecidableEq ι]

/-- The cord matrix `A` in the algebra on all generators. -/
noncomputable def Weight.gA (w : Weight R ι) : Matrix ι ι (Alg R ι) :=
  w.mA.map incl

/-- The cord matrix `Â` in the algebra on all generators. -/
noncomputable def Weight.gH (w : Weight R ι) : Matrix ι ι (Alg R ι) :=
  w.mH.map incl

/-- The matrix `B`. -/
noncomputable def Weight.gB (w : Weight R ι) : Matrix ι ι (Alg R ι) :=
  weighted w.α 0 fun p => FreeAlgebra.ι R (Gen.b p)

/-- The matrix `B̂`. -/
noncomputable def Weight.gBH (w : Weight R ι) : Matrix ι ι (Alg R ι) :=
  weighted w.β 0 fun p => FreeAlgebra.ι R (Gen.b p)

/-- The matrix `C`. -/
noncomputable def gC : Matrix ι ι (Alg R ι) := fun i j => FreeAlgebra.ι R (Gen.c i j)

/-- The matrix `D`. -/
noncomputable def gD : Matrix ι ι (Alg R ι) := fun i j => FreeAlgebra.ι R (Gen.d i j)

/-- The matrix `E`. -/
noncomputable def gE : Matrix ι ι (Alg R ι) := fun i j => FreeAlgebra.ι R (Gen.e i j)

/-- The matrix `F`. -/
noncomputable def gF : Matrix ι ι (Alg R ι) := fun i j => FreeAlgebra.ι R (Gen.f i j)

variable [Fintype ι]

/-- The differential of a twist on the generators. -/
noncomputable def Twist.dGen (w : Weight R ι) (t : Twist R ι) : Gen ι → Alg R ι
  | .a _ => 0
  | .b p => incl (FreeAlgebra.ι R p - t.φ (FreeAlgebra.ι R p))
  | .c i j => (w.gH - t.L.map incl * w.gA : Matrix ι ι (Alg R ι)) i j
  | .d i j => (w.gA - w.gH * t.R'.map incl : Matrix ι ι (Alg R ι)) i j
  | .e i j => (w.gBH - gC - t.L.map incl * gD : Matrix ι ι (Alg R ι)) i j
  | .f i j => (w.gB - gD - gC * t.R'.map incl : Matrix ι ι (Alg R ι)) i j

/-- The differential of a twist. -/
noncomputable def Twist.diff (w : Weight R ι) (t : Twist R ι) : Alg R ι →ₗ[R] Alg R ι :=
  signedDer Gen.deg (t.dGen w)

variable {w : Weight R ι} {t : Twist R ι}

omit [Fintype ι] in
/-- The matrix `B` has degree one. -/
theorem matHomog_gB : MatHomog Gen.deg 1 w.gB := fun i j => by
  by_cases h : i = j
  · simp [Weight.gB, weighted, h]
  · simp only [Weight.gB, weighted, h, ↓reduceDIte]
    exact Submodule.smul_mem _ _ (ι_mem_homog Gen.deg (Gen.b ⟨(i, j), h⟩))

omit [Fintype ι] in
/-- The matrix `B̂` has degree one. -/
theorem matHomog_gBH : MatHomog Gen.deg 1 w.gBH := fun i j => by
  by_cases h : i = j
  · simp [Weight.gBH, weighted, h]
  · simp only [Weight.gBH, weighted, h, ↓reduceDIte]
    exact Submodule.smul_mem _ _ (ι_mem_homog Gen.deg (Gen.b ⟨(i, j), h⟩))

omit [DecidableEq ι] [Fintype ι] in
/-- The matrix `C` has degree one. -/
theorem matHomog_gC : MatHomog Gen.deg 1 (gC : Matrix ι ι (Alg R ι)) :=
  fun i j => ι_mem_homog Gen.deg (Gen.c i j)

omit [DecidableEq ι] [Fintype ι] in
/-- The matrix `D` has degree one. -/
theorem matHomog_gD : MatHomog Gen.deg 1 (gD : Matrix ι ι (Alg R ι)) :=
  fun i j => ι_mem_homog Gen.deg (Gen.d i j)

omit [Fintype ι] in
/-- The matrix `A` has degree zero. -/
theorem matHomog_gA : MatHomog Gen.deg 0 w.gA := matHomog_incl w.mA

omit [Fintype ι] in
/-- The matrix `Â` has degree zero. -/
theorem matHomog_gH : MatHomog Gen.deg 0 w.gH := matHomog_incl w.mH

/-- The differential takes its values one degree lower. -/
theorem Twist.dGen_mem_homog (x : Gen ι) : t.dGen w x ∈ homog R Gen.deg (x.deg - 1) := by
  cases x with
  | a p => exact zero_mem _
  | b p => exact incl_mem_homog (FreeAlgebra.ι R p - t.φ (FreeAlgebra.ι R p))
  | c i j =>
    have h : MatHomog Gen.deg (0 + 0) (t.L.map incl * w.gA) :=
      (matHomog_incl t.L).mul matHomog_gA
    rw [Nat.add_zero] at h
    simpa [Twist.dGen, Gen.deg] using (matHomog_gH.sub h) i j
  | d i j =>
    have h : MatHomog Gen.deg (0 + 0) (w.gH * t.R'.map incl) :=
      matHomog_gH.mul (matHomog_incl t.R')
    rw [Nat.add_zero] at h
    simpa [Twist.dGen, Gen.deg] using (matHomog_gA.sub h) i j
  | e i j =>
    have h : MatHomog Gen.deg (0 + 1) (t.L.map incl * gD) := (matHomog_incl t.L).mul matHomog_gD
    rw [Nat.zero_add] at h
    simpa [Twist.dGen, Gen.deg] using (((matHomog_gBH (w := w)).sub matHomog_gC).sub h) i j
  | f i j =>
    have h : MatHomog Gen.deg (1 + 0) (gC * t.R'.map incl) := matHomog_gC.mul (matHomog_incl t.R')
    rw [Nat.add_zero] at h
    simpa [Twist.dGen, Gen.deg] using (((matHomog_gB (w := w)).sub matHomog_gD).sub h) i j

/-- The differential vanishes on the cord algebra. -/
@[simp]
theorem Twist.diff_incl (x : CordAlg R ι) : t.diff w (incl x) = 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Twist.diff]
  | grade1 p => simp [Twist.diff, Twist.dGen]
  | mul a b ha hb =>
    simp only [Twist.diff] at ha hb ⊢
    rw [map_mul, signedDer_mul, ha, hb, mul_zero, zero_mul, add_zero]
  | add a b ha hb => simp [ha, hb]

/-- The differential vanishes on matrices of cords. -/
@[simp]
theorem Twist.map_diff_incl (M : Matrix ι ι (CordAlg R ι)) :
    (M.map incl).map (t.diff w) = 0 := by
  ext i j
  simp

/-- The differential passes a matrix of cords on the left. -/
theorem Twist.map_diff_incl_mul (M : Matrix ι ι (CordAlg R ι)) (N : Matrix ι ι (Alg R ι)) :
    (M.map incl * N).map (t.diff w) = M.map incl * N.map (t.diff w) := by
  have := t.map_diff_incl (w := w) M
  rw [Twist.diff] at this ⊢
  rw [signedDer_matrix_mul (matHomog_incl M), this]
  simp

/-- The differential passes a matrix of cords on the right of an odd matrix. -/
theorem Twist.map_diff_mul_incl {k : ℕ} {N : Matrix ι ι (Alg R ι)}
    (hN : MatHomog Gen.deg k N) (M : Matrix ι ι (CordAlg R ι)) :
    (N * M.map incl).map (t.diff w) = N.map (t.diff w) * M.map incl := by
  have := t.map_diff_incl (w := w) M
  rw [Twist.diff] at this ⊢
  rw [signedDer_matrix_mul hN, this]
  simp

/-- The differential of the matrix `B` is `A - φ(A)`. -/
theorem Twist.map_diff_gB : w.gB.map (t.diff w) = w.gA - (w.mA.map t.φ).map incl := by
  ext i j
  by_cases h : i = j <;>
    simp [Weight.gB, Weight.gA, Weight.mA, Twist.diff, Twist.dGen, weighted, h, smul_sub]

/-- The differential of the matrix `B̂` is `Â - φ(Â)`. -/
theorem Twist.map_diff_gBH : w.gBH.map (t.diff w) = w.gH - (w.mH.map t.φ).map incl := by
  ext i j
  by_cases h : i = j <;>
    simp [Weight.gBH, Weight.gH, Weight.mH, Twist.diff, Twist.dGen, weighted, h, smul_sub]

/-- The differential of the matrix `C`. -/
theorem Twist.map_diff_gC : gC.map (t.diff w) = w.gH - t.L.map incl * w.gA := by
  ext i j
  simp [gC, Twist.diff, Twist.dGen]

/-- The differential of the matrix `D`. -/
theorem Twist.map_diff_gD : gD.map (t.diff w) = w.gA - w.gH * t.R'.map incl := by
  ext i j
  simp [gD, Twist.diff, Twist.dGen]

/-- The differential of the matrix `E`. -/
theorem Twist.map_diff_gE :
    gE.map (t.diff w) = w.gBH - gC - t.L.map incl * gD := by
  ext i j
  simp [gE, Twist.diff, Twist.dGen]

/-- The differential of the matrix `F`. -/
theorem Twist.map_diff_gF :
    gF.map (t.diff w) = w.gB - gD - gC * t.R'.map incl := by
  ext i j
  simp [gF, Twist.diff, Twist.dGen]

/-- The differential of a valid twist squares to zero. -/
theorem Twist.diff_diff (ht : t.IsValid w) (x : Alg R ι) : t.diff w (t.diff w x) = 0 := by
  refine signedDer_signedDer (fun g => ?_) (fun g => ?_) x
  · rw [parity_of_mem_homog (t.dGen_mem_homog g)]
    cases g <;> simp [Gen.deg, Twist.dGen]
  · cases g with
    | a p => simp [Twist.dGen]
    | b p => exact t.diff_incl _
    | c i j =>
      have : (w.gH - t.L.map incl * w.gA).map (t.diff w) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Weight.gH, t.map_diff_incl, t.map_diff_incl_mul,
          Weight.gA, t.map_diff_incl]
        simp
      exact congrFun (congrFun this i) j
    | d i j =>
      have : (w.gA - w.gH * t.R'.map incl).map (t.diff w) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Weight.gA, t.map_diff_incl, Weight.gH,
          t.map_diff_incl_mul, t.map_diff_incl]
        simp
      exact congrFun (congrFun this i) j
    | e i j =>
      have : (w.gBH - gC - t.L.map incl * gD).map (t.diff w) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), t.map_diff_gBH,
          t.map_diff_gC, t.map_diff_incl_mul, t.map_diff_gD, ht.mapH, Weight.gA, Weight.gH,
          Matrix.map_mul, Matrix.map_mul]
        noncomm_ring
      exact congrFun (congrFun this i) j
    | f i j =>
      have : (w.gB - gD - gC * t.R'.map incl).map (t.diff w) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), t.map_diff_gB,
          t.map_diff_gD, t.map_diff_mul_incl matHomog_gC, t.map_diff_gC, ht.mapA, Weight.gA,
          Weight.gH, Matrix.map_mul, Matrix.map_mul]
        noncomm_ring
      exact congrFun (congrFun this i) j

end NgDGA
