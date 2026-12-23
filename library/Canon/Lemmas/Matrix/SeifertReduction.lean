/-
Removal of generators from the presentation of a module by a Seifert matrix.
-/
import Canon.RingTheory.ModuleOrder
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Restricting a Seifert matrix to a kernel

Let a module be presented by `t W - Wᵀ`, where the rows of the integer matrix `W` in a set `F`
are zero.  If the map to the `F` coordinates given by `Wᵀ` is onto on the vectors vanishing on `F`
and the columns of `K` are a basis of its kernel, with coordinates read at the places `o`, then
the module is presented by `t U - Uᵀ` for `U = Kᵀ W K`.

## Main result

* `Module.IsPresentationMatrix.seifert_restrict`.
-/

open Matrix

namespace Matrix

variable {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℤ} {F : Finset (Fin m)}
  {K : Matrix (Fin m) (Fin n) ℤ} {o : Fin n → Fin m}

/-- The complement of the kernel of the map to the coordinates in `F`: a matrix `S` supported in
the rows off `F` and off the places `o` and in the columns in `F`, and inverse to that map. -/
theorem exists_seifert_complement (hW : ∀ f ∈ F, ∀ q, W f q = 0) (hK : ∀ f ∈ F, ∀ a, K f a = 0)
    (hKo : ∀ a b, K (o a) b = if a = b then 1 else 0) (hWK : ∀ f ∈ F, ∀ a, (Wᵀ * K) f a = 0)
    (hinj : ∀ v : Fin m → ℤ, (∀ f ∈ F, v f = 0) → (∀ a, v (o a) = 0) →
      (∀ f ∈ F, (Wᵀ *ᵥ v) f = 0) → v = 0)
    (hsurj : ∀ y : Fin m → ℤ, ∃ v, (∀ f ∈ F, v f = 0) ∧ ∀ f ∈ F, (Wᵀ *ᵥ v) f = y f) :
    ∃ (S E : Matrix (Fin m) (Fin m) ℤ) (L : Matrix (Fin n) (Fin m) ℤ),
      Eᵀ = E ∧ E * W = W ∧ E * K = K ∧ L * E = L ∧ L * K = 1 ∧ S * E = 0 ∧
        (1 - E) * Wᵀ * K = 0 ∧ (1 - E) * Wᵀ * S = 1 - E ∧ K * L + S * Wᵀ = E := by
  choose v hv hv' using fun f : Fin m => hsurj (Pi.single f 1)
  set S : Matrix (Fin m) (Fin m) ℤ := of fun q f =>
    if f ∈ F then (v f - K *ᵥ fun a => v f (o a)) q else 0 with hS
  set E : Matrix (Fin m) (Fin m) ℤ := diagonal fun q => if q ∈ F then 0 else 1 with hE
  set L : Matrix (Fin n) (Fin m) ℤ := (1 : Matrix (Fin m) (Fin m) ℤ).submatrix o id with hL
  have ho : ∀ a, o a ∉ F := fun a h => by simpa [hKo] using hK _ h a
  have hEW : E * W = W := by
    ext q r
    by_cases h : q ∈ F <;> simp [hE, diagonal_mul, h, hW]
  have hEK : E * K = K := by
    ext q r
    by_cases h : q ∈ F <;> simp [hE, diagonal_mul, h, hK]
  have hES : E * S = S := by
    ext q f
    by_cases h : q ∈ F <;> by_cases h' : f ∈ F <;>
      simp [hE, hS, diagonal_mul, h, h', hv, mulVec, dotProduct, hK]
  have hLX : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℤ), L * X = X.submatrix o id :=
    fun X => Matrix.ext fun a r => by simp [hL, mul_apply, one_apply]
  have hLE : L * E = L := by
    ext a r
    by_cases h : o a = r
    · simp [hL, hE, mul_diagonal, ← h, ho]
    · simp [hL, hE, mul_diagonal, h]
  have hLK : L * K = 1 := by
    ext a b
    simp [hLX, hKo, one_apply]
  have hLS : L * S = 0 := by
    ext a f
    by_cases h : f ∈ F <;> simp [hLX, hS, h, mulVec, dotProduct, hKo]
  have hSE : S * E = 0 := by
    ext q f
    by_cases h : f ∈ F <;> simp [hE, hS, mul_diagonal, h]
  have hWK' : (1 - E) * Wᵀ * K = 0 := by
    ext q r
    by_cases h : q ∈ F <;>
      simp [hE, Matrix.sub_mul, Matrix.mul_assoc, diagonal_mul, h, hWK]
  have hWS : (1 - E) * Wᵀ * S = 1 - E := by
    ext q f
    by_cases h : q ∈ F
    · by_cases h' : f ∈ F
      · have h1 : (Wᵀ * S) q f = (Wᵀ *ᵥ (v f - K *ᵥ fun a => v f (o a))) q := by
          simp [hS, mul_apply, mulVec, dotProduct, h']
        rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_mulVec, hv' f q h] at h1
        have h2 : ((Wᵀ * K) *ᵥ fun a => v f (o a)) q = 0 := by
          simp [mulVec, dotProduct, hWK q h]
        rw [h2, sub_zero] at h1
        simp [hE, Matrix.sub_mul, Matrix.mul_assoc, diagonal_mul, h, h1, one_apply,
          Pi.single_apply, diagonal_apply]
      · have h1 : (Wᵀ * S) q f = 0 := by simp [hS, mul_apply, h']
        have h2 : q ≠ f := by rintro rfl; exact h' h
        simp [hE, Matrix.sub_mul, Matrix.mul_assoc, diagonal_mul, h, h1, h2]
    · simp [hE, Matrix.sub_mul, Matrix.mul_assoc, diagonal_mul, h, one_apply, diagonal_apply]
  have hWE : Wᵀ * E = Wᵀ := by
    conv_rhs => rw [← hEW, transpose_mul]
    simp [hE]
  refine ⟨S, E, L, diagonal_transpose _, hEW, hEK, hLE, hLK, hSE, hWK', hWS, ?_⟩
  set U := E - K * L - S * Wᵀ with hU
  suffices U = 0 by
    rw [hU, sub_sub, sub_eq_zero] at this
    exact this.symm
  have hEE : E * E = E := by
    rw [hE, diagonal_mul_diagonal]
    congr 1
    funext q
    split_ifs <;> simp
  have hEU : E * U = U := by
    rw [hU, Matrix.mul_sub, Matrix.mul_sub, hEE, ← Matrix.mul_assoc, hEK, ← Matrix.mul_assoc,
      hES]
  have hLU : L * U = 0 := by
    rw [hU, Matrix.mul_sub, Matrix.mul_sub, hLE, ← Matrix.mul_assoc, hLK, Matrix.one_mul,
      ← Matrix.mul_assoc, hLS, Matrix.zero_mul, sub_self, sub_zero]
  have hWU : (1 - E) * Wᵀ * U = 0 := by
    rw [hU, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc _ Wᵀ E, hWE,
      ← Matrix.mul_assoc _ K L, hWK', Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc _ S Wᵀ, hWS,
      sub_self]
  ext q r
  refine congrFun (hinj (fun s => U s r) (fun f hf => ?_) (fun a => ?_) fun f hf => ?_) q
  · have := congrFun (congrFun hEU f) r
    simpa [hE, diagonal_mul, hf] using this.symm
  · have := congrFun (congrFun hLU a) r
    simpa [hLX] using this
  · have h := congrFun (congrFun hWU f) r
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hE, Matrix.sub_apply, diagonal_mul,
      if_pos hf, zero_mul, sub_zero] at h
    simpa [mul_apply, mulVec, dotProduct] using h

end Matrix

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Restriction of a Seifert matrix to a kernel.**  Generators `F` whose rows of `W` are zero
can be removed together with a complement of the kernel of their columns. -/
theorem IsPresentationMatrix.seifert_restrict (t : Rˣ) {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℤ)
    (F : Finset (Fin m)) (K : Matrix (Fin m) (Fin n) ℤ) (o : Fin n → Fin m)
    (hW : ∀ f ∈ F, ∀ q, W f q = 0) (hK : ∀ f ∈ F, ∀ a, K f a = 0)
    (hKo : ∀ a b, K (o a) b = if a = b then 1 else 0) (hWK : ∀ f ∈ F, ∀ a, (Wᵀ * K) f a = 0)
    (hinj : ∀ v : Fin m → ℤ, (∀ f ∈ F, v f = 0) → (∀ a, v (o a) = 0) →
      (∀ f ∈ F, (Wᵀ *ᵥ v) f = 0) → v = 0)
    (hsurj : ∀ y : Fin m → ℤ, ∃ v, (∀ f ∈ F, v f = 0) ∧ ∀ f ∈ F, (Wᵀ *ᵥ v) f = y f)
    (hP : Module.IsPresentationMatrix R M
      ((t : R) • W.map Int.cast - Wᵀ.map Int.cast)) :
    Module.IsPresentationMatrix R M
      ((t : R) • (Kᵀ * W * K).map Int.cast - (Kᵀ * W * K)ᵀ.map Int.cast) := by
  obtain ⟨S, E, L, hEt, hEW, hEK, hLE, hLK, hSE, hWK', hWS, hsum⟩ :=
    exists_seifert_complement hW hK hKo hWK hinj hsurj
  -- consequences over the integers
  have hSW : S * W = 0 := by rw [← hEW, ← Matrix.mul_assoc, hSE, Matrix.zero_mul]
  have hWE : Wᵀ * E = Wᵀ := by
    conv_rhs => rw [← hEW, transpose_mul, hEt]
  have hKW : Kᵀ * W * (1 - E) = 0 := by
    have := congrArg Matrix.transpose hWK'
    simpa [transpose_mul, hEt, Matrix.mul_assoc] using this
  have hELt : E * Lᵀ = Lᵀ := by
    rw [← hEt, ← transpose_mul, hLE]
  have hSL : S * Lᵀ = 0 := by rw [← hELt, ← Matrix.mul_assoc, hSE, Matrix.zero_mul]
  -- the same identities over `R`
  set c : ℤ →+* R := Int.castRingHom R
  have cast_mul : ∀ {a b d : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (Y : Matrix (Fin b) (Fin d) ℤ),
      (X * Y).map c = X.map c * Y.map c := fun X Y => Matrix.map_mul
  set A : Matrix (Fin m) (Fin m) R := (t : R) • W.map c - (W.map c)ᵀ with hA
  set B : Matrix (Fin n) (Fin n) R := (K.map c)ᵀ * A * K.map c with hB
  have hB' : (t : R) • (Kᵀ * W * K).map Int.cast - (Kᵀ * W * K)ᵀ.map Int.cast = B := by
    show (t : R) • (Kᵀ * W * K).map c - (Kᵀ * W * K)ᵀ.map c = B
    rw [transpose_map, hB, hA]
    simp only [cast_mul, transpose_map, transpose_mul, transpose_transpose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hB']
  obtain ⟨p, hp, hker⟩ : IsPresentationMatrix R M A := by
    rw [hA, ← transpose_map]
    exact hP
  -- images of the integer identities
  set W' := W.map c
  set K' := K.map c
  set L' := L.map c
  set S' := S.map c
  set E' := E.map c
  have rSW : S' * W' = 0 := by rw [← cast_mul, hSW, Matrix.map_zero _ (map_zero c)]
  have rSL : S' * L'ᵀ = 0 := by
    rw [← transpose_map, ← cast_mul, hSL, Matrix.map_zero _ (map_zero c)]
  have rEW : E' * W' = W' := by rw [← cast_mul, hEW]
  have rWE : W'ᵀ * E' = W'ᵀ := by rw [← transpose_map, ← cast_mul, hWE]
  have rLK : L' * K' = 1 := by rw [← cast_mul, hLK, Matrix.map_one _ (map_zero c) (map_one c)]
  have r1E : (1 - E).map c = 1 - E' := by
    rw [Matrix.map_sub _ (map_sub c), Matrix.map_one _ (map_zero c) (map_one c)]
  have rKW : K'ᵀ * W' * (1 - E') = 0 := by
    rw [← transpose_map, ← cast_mul, ← r1E, ← cast_mul, hKW, Matrix.map_zero _ (map_zero c)]
  have rWS : (1 - E') * W'ᵀ * S' = 1 - E' := by
    rw [← transpose_map, ← r1E, ← cast_mul, ← cast_mul, hWS]
  have rsum : K' * L' + S' * W'ᵀ = E' := by
    rw [← transpose_map, ← cast_mul, ← cast_mul, ← Matrix.map_add _ (map_add c), hsum]
  have rEt : E'ᵀ = E' := by rw [← transpose_map, hEt]
  -- the quotient map to the small presentation
  set θ : Matrix (Fin n) (Fin m) R := K'ᵀ * (1 + A * S') with hθ
  have hθA : θ * A = B * L' := by
    have h1 : S' * A = K' * L' - E' := by
      rw [hA, Matrix.mul_sub, Matrix.mul_smul, rSW, smul_zero, zero_sub, ← rsum]
      abel
    have h2 : K'ᵀ * A * (1 - E') = 0 := by
      rw [Matrix.mul_assoc, hA, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub W'ᵀ,
        Matrix.mul_one, rWE, sub_self, sub_zero, Matrix.mul_smul, ← Matrix.mul_assoc, rKW,
        smul_zero]
    calc θ * A = K'ᵀ * A * (1 - E') + K'ᵀ * A * K' * L' := by
          rw [hθ, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc A, h1]
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
          abel
      _ = B * L' := by rw [h2, zero_add, hB]
  have hθL : θ * L'ᵀ = 1 := by
    rw [hθ, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc A, rSL,
      Matrix.mul_zero, add_zero, ← transpose_mul, rLK, transpose_one]
  obtain ⟨X, hX⟩ : ∃ X, 1 = L'ᵀ * θ + A * X := by
    set Y := 1 + A * S' with hY
    have h3 : (1 - E') * A * S' = -(1 - E') := by
      rw [hA, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul 1 E' W', Matrix.one_mul, rEW,
        sub_self, smul_zero, zero_sub, Matrix.neg_mul, rWS]
    have hEY : E' * Y = Y := by
      have h4 : (1 - E') * Y = 0 := by
        rw [hY, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h3, add_neg_cancel]
      rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h4
    have hAS : A * S'ᵀ = (t : R) • (W' * S'ᵀ) := by
      rw [hA, Matrix.sub_mul, Matrix.smul_mul, ← transpose_mul, rSW, transpose_zero, sub_zero]
    refine ⟨(↑t⁻¹ : R) • (S'ᵀ * Y) - S', ?_⟩
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc A, hAS, Matrix.smul_mul, smul_smul,
      Units.inv_mul, one_smul, hθ, ← Matrix.mul_assoc, ← transpose_mul, ← add_sub_assoc,
      ← Matrix.add_mul]
    have hE'' : (K' * L')ᵀ + W' * S'ᵀ = E' := by
      rw [← rEt, ← rsum, transpose_add, transpose_mul S', transpose_transpose]
    rw [hE'', hEY, hY, add_sub_cancel_right]
  have hmemA : ∀ u, p (A *ᵥ u) = 0 := fun u => by
    rw [← LinearMap.mem_ker, hker]
    exact ⟨u, rfl⟩
  refine ⟨p ∘ₗ L'ᵀ.mulVecLin, fun y => ?_, le_antisymm (fun z hz => ?_) ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    refine ⟨θ *ᵥ x, ?_⟩
    show p (L'ᵀ *ᵥ (θ *ᵥ x)) = p x
    conv_rhs => rw [← one_mulVec x, hX, add_mulVec, map_add, ← mulVec_mulVec x A X, hmemA,
      add_zero, ← mulVec_mulVec]
  · obtain ⟨u, hu⟩ : L'ᵀ *ᵥ z ∈ LinearMap.range A.mulVecLin := by
      rw [← hker]
      exact hz
    refine ⟨L' *ᵥ u, ?_⟩
    show B *ᵥ (L' *ᵥ u) = z
    rw [mulVec_mulVec, ← hθA, ← mulVec_mulVec, show A *ᵥ u = L'ᵀ *ᵥ z from hu, mulVec_mulVec,
      hθL, one_mulVec]
  · rintro _ ⟨x, rfl⟩
    show p (L'ᵀ *ᵥ (B *ᵥ x)) = 0
    have h5 : L'ᵀ * B = A * (K' - X * (A * K')) := by
      have h6 : B = θ * (A * K') := by
        rw [← Matrix.mul_assoc, hθA, Matrix.mul_assoc, rLK, Matrix.mul_one]
      rw [h6, ← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc A X, eq_sub_iff_add_eq,
        ← Matrix.add_mul, ← hX, Matrix.one_mul]
    rw [mulVec_mulVec, h5, ← mulVec_mulVec, hmemA]

end Module
