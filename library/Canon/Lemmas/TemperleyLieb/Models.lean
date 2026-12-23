import Canon.Skein.TemperleyLieb.Basic

/-!
# Relations and small models of the Temperley–Lieb algebra

The Temperley–Lieb algebra `TemperleyLieb R δ n` is presented by generators `e_i` and the relations
`e_i ^ 2 = δ e_i`, `e_i e_j e_i = e_i` for neighbours and `e_i e_j = e_j e_i` for distant indices.
This file records the first two relations, the homomorphism out of the algebra given by elements of
another algebra that satisfy all three, and four small homomorphisms used to compute in the algebra:

* `TemperleyLieb.Model.zeroChar`: the character `e_i ↦ 0`, on any number of strands;
* `TemperleyLieb.Model.loopChar`: the character `e_1 ↦ δ` on two strands;
* `TemperleyLieb.Model.planar`: the representation of the algebra on three strands by the matrices
  `e_1 ↦ [[δ, 1], [0, 0]]`, `e_2 ↦ [[0, 0], [1, δ]]`.

* `TemperleyLieb.Model.oneCup`: the representation of the algebra on four strands on the module
  with one cup, by three matrices of size three.

The two characters separate the elements `1` and `e_1` of the algebra on two strands, the
matrices of size two show that `e_2` is not a left multiple of `e_1` on three strands unless
`δ ^ 2 = 1`, and those of size three that `e_3 e_1 e_2` is not a multiple of `e_1 e_2` on four
strands.
-/

noncomputable section

namespace TemperleyLieb.Model

variable {R : Type*} [CommRing R]

/-- `e_i ^ 2 = δ e_i`. -/
theorem e_mul_self (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    e R δ n i * e R δ n i = δ • e R δ n i := by
  simpa only [map_mul, map_smul, e] using
    RingQuot.mkAlgHom_rel R (s := Rel R δ n) (Or.inl ⟨i, rfl, rfl⟩)

/-- `e_i e_j e_i = e_i` for neighbouring indices. -/
theorem e_mul_e_mul_e (δ : R) (n : ℕ) (i j : Fin (n - 1))
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e R δ n i * e R δ n j * e R δ n i = e R δ n i := by
  simpa only [map_mul, e] using
    RingQuot.mkAlgHom_rel R (s := Rel R δ n) (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩))

section Lift

variable {S : Type*} [Semiring S] [Algebra R S] (δ : R) (n : ℕ) (f : Fin (n - 1) → S)
  (h1 : ∀ i, f i * f i = δ • f i)
  (h2 : ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → f i * f j * f i = f i)
  (h3 : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → f i * f j = f j * f i)

/-- The homomorphism out of the Temperley–Lieb algebra that sends the generators `e_i` to elements
`f i` of an algebra satisfying the three families of relations. -/
def lift : TemperleyLieb R δ n →ₐ[R] S :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, map_smul, h1]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, h2 i j hij]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, h3 i j hij]⟩

/-- The homomorphism `lift` out of the Temperley–Lieb algebra sends the generator `e_i` to `f i`. -/
@[simp]
theorem lift_e (i : Fin (n - 1)) : lift δ n f h1 h2 h3 (e R δ n i) = f i := by
  simp only [lift, e, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

end Lift

/-- The character `e_i ↦ 0` of the Temperley–Lieb algebra. -/
def zeroChar (δ : R) (n : ℕ) : TemperleyLieb R δ n →ₐ[R] R :=
  lift δ n (fun _ => 0) (fun _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- The character `zeroChar` vanishes on every generator `e_i`. -/
@[simp]
theorem zeroChar_e (δ : R) (n : ℕ) (i : Fin (n - 1)) : zeroChar δ n (e R δ n i) = 0 :=
  lift_e ..

/-- The character `e_1 ↦ δ` of the Temperley–Lieb algebra on two strands. -/
def loopChar (δ : R) : TemperleyLieb R δ 2 →ₐ[R] R :=
  lift δ 2 (fun _ => δ) (fun _ => by simp) (fun i j hij => absurd hij (by omega))
    (fun i j hij => absurd hij (by omega))

/-- On two strands the character `loopChar` takes the value `δ` on the generator `e_1`. -/
@[simp]
theorem loopChar_e (δ : R) (i : Fin (2 - 1)) : loopChar δ (e R δ 2 i) = δ :=
  lift_e ..

/-- The matrices `[[δ, 1], [0, 0]]` (index `0`) and `[[0, 0], [1, δ]]` (index `1`). -/
def planarMatrix (δ : R) (i : Fin (3 - 1)) : Matrix (Fin 2) (Fin 2) R :=
  if (i : ℕ) = 0 then !![δ, 1; 0, 0] else !![0, 0; 1, δ]

/-- The representation `e_1 ↦ [[δ, 1], [0, 0]]`, `e_2 ↦ [[0, 0], [1, δ]]` of the Temperley–Lieb
algebra on three strands. -/
def planar (δ : R) : TemperleyLieb R δ 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  lift δ 3 (planarMatrix δ)
    (fun i => by
      obtain ⟨k, hk⟩ := i
      rcases k with _ | _ | k
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [planarMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [planarMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      · omega)
    (fun i j hij => by
      obtain ⟨k, hk⟩ := i
      obtain ⟨l, hl⟩ := j
      simp only at hij
      rcases k with _ | _ | k
      · rcases l with _ | _ | l
        · omega
        · ext a b
          fin_cases a <;> fin_cases b <;>
            simp [planarMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        · omega
      · rcases l with _ | _ | l
        · ext a b
          fin_cases a <;> fin_cases b <;>
            simp [planarMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        · omega
        · omega
      · omega)
    (fun i j hij => absurd hij (by omega))

/-- The representation `planar` sends the first generator `e_1` to the matrix `[[δ, 1], [0, 0]]`. -/
theorem planar_e_zero (δ : R) : planar δ (e R δ 3 ⟨0, by norm_num⟩) = !![δ, 1; 0, 0] :=
  lift_e ..

/-- The representation `planar` sends the second generator `e_2` to the matrix `[[0, 0], [1, δ]]`.
-/
theorem planar_e_one (δ : R) : planar δ (e R δ 3 ⟨1, by norm_num⟩) = !![0, 0; 1, δ] :=
  lift_e ..

/-- On three strands `e_2` is a left multiple of `e_1` only if `δ ^ 2 = 1`. -/
theorem sq_eq_one_of_e_one_eq_mul_e_zero {δ : R} {x : TemperleyLieb R δ 3}
    (h : e R δ 3 ⟨1, by norm_num⟩ = x * e R δ 3 ⟨0, by norm_num⟩) : δ ^ 2 = 1 := by
  have hm := congrArg (planar δ) h
  rw [map_mul, planar_e_zero, planar_e_one] at hm
  have h10 := congrFun (congrFun hm 1) 0
  have h11 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h10 h11
  rw [← h11] at h10
  rw [pow_two, ← h10]

/-- The matrices of `e_1`, `e_2`, `e_3` on the module of the algebra on four strands with one
cup, in the basis of the three cup diagrams. -/
def oneCupMatrix (δ : R) (i : Fin (4 - 1)) : Matrix (Fin 3) (Fin 3) R :=
  if (i : ℕ) = 0 then !![δ, 1, 0; 0, 0, 0; 0, 0, 0]
  else if (i : ℕ) = 1 then !![0, 0, 0; 1, δ, 1; 0, 0, 0]
  else !![0, 0, 0; 0, 0, 0; 0, 1, δ]

/-- The representation of the Temperley–Lieb algebra on four strands on the module with one cup:
`e_1 ↦ [[δ, 1, 0], 0, 0]`, `e_2 ↦ [0, [1, δ, 1], 0]`, `e_3 ↦ [0, 0, [0, 1, δ]]`. -/
def oneCup (δ : R) : TemperleyLieb R δ 4 →ₐ[R] Matrix (Fin 3) (Fin 3) R :=
  lift δ 4 (oneCupMatrix δ)
    (fun i => by
      obtain ⟨k, hk⟩ := i
      rcases k with _ | _ | _ | k
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three]
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
      · omega)
    (fun i j hij => by
      obtain ⟨k, hk⟩ := i
      obtain ⟨l, hl⟩ := j
      simp only at hij
      rcases k with _ | _ | _ | k <;> rcases l with _ | _ | _ | l <;>
        first
        | omega
        | (ext a b
           fin_cases a <;> fin_cases b <;>
             simp [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three]))
    (fun i j hij => by
      obtain ⟨k, hk⟩ := i
      obtain ⟨l, hl⟩ := j
      simp only at hij
      rcases k with _ | _ | _ | k <;> rcases l with _ | _ | _ | l <;>
        first
        | omega
        | (ext a b
           fin_cases a <;> fin_cases b <;>
             simp [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three]))

/-- On four strands, if `(a + b e_3) e_1 e_2 = 0` then `a = 0`: the element `e_3 e_1 e_2` is not
a multiple of `e_1 e_2`. -/
theorem eq_zero_of_smul_add_smul_mul_eq_zero {δ a b : R}
    (h : (a • (1 : TemperleyLieb R δ 4) + b • e R δ 4 ⟨2, by norm_num⟩) *
      (e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨1, by norm_num⟩) = 0) : a = 0 := by
  have hm := congrArg (oneCup δ) h
  rw [map_mul, map_mul, map_add, map_smul, map_smul, map_one, map_zero, oneCup, lift_e, lift_e,
    lift_e] at hm
  have h00 := congrFun (congrFun hm 0) 0
  simpa [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.one_apply] using h00

end TemperleyLieb.Model
