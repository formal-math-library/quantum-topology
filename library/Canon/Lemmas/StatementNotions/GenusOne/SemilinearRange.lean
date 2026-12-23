/-
Semilinear automorphisms of lattices that are images of natural endomorphisms.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseChange
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Semilinear automorphisms of images

A matrix that intertwines an action of an algebra on `V ⊗ D` with a twist of this action gives a
semilinear automorphism of `V ⊗ D`.  It keeps the image of an endomorphism that is a polynomial in a
matrix with which it commutes.

## Main statement

* `StatementNotions.GenusOne.exists_semilinear_range`
-/

open TensorProduct MulOpposite
open scoped Matrix

namespace StatementNotions.GenusOne

section Twist

variable {B ι : Type*} [Ring B] [Fintype ι] [DecidableEq ι] (θ : B ≃+* B) (T : (Matrix ι ι B)ˣ)
  (g : Bˣ)

/-- The semilinear automorphism of the vectors over `B` that an automorphism of `B`, a matrix and a
factor on the right define. -/
def twistVector : (ι → B) ≃+ (ι → B) where
  toFun v := op (g : B) • ((↑T⁻¹ : Matrix ι ι B) *ᵥ (θ ∘ v))
  invFun v := θ.symm ∘ ((T : Matrix ι ι B) *ᵥ (op (↑g⁻¹ : B) • v))
  left_inv v := by
    beta_reduce
    rw [smul_smul, ← op_mul, g.mul_inv, op_one, one_smul, Matrix.mulVec_mulVec, T.mul_inv,
      Matrix.one_mulVec]
    exact funext fun i => θ.symm_apply_apply (v i)
  right_inv v := by
    have h : θ ∘ θ.symm ∘ ((T : Matrix ι ι B) *ᵥ (op (↑g⁻¹ : B) • v)) =
      (T : Matrix ι ι B) *ᵥ (op (↑g⁻¹ : B) • v) := funext fun i => θ.apply_symm_apply _
    beta_reduce
    rw [h, Matrix.mulVec_mulVec, T.inv_mul, Matrix.one_mulVec, smul_smul, ← op_mul, g.inv_mul,
      op_one, one_smul]
  map_add' v w := by
    rw [show θ ∘ (v + w) = θ ∘ v + θ ∘ w from funext fun _ => map_add θ _ _, Matrix.mulVec_add,
      smul_add]

theorem twistVector_apply (v : ι → B) :
    twistVector θ T g v = op (g : B) • ((↑T⁻¹ : Matrix ι ι B) *ᵥ (θ ∘ v)) := rfl

variable {θ T g}

/-- Matrices that the matrix `T` intertwines with their twist commute with the automorphism. -/
theorem twistVector_mulVec {M M' : Matrix ι ι B} (h : T * M' = M.map θ * T) (v : ι → B) :
    twistVector θ T g (M *ᵥ v) = M' *ᵥ twistVector θ T g v := by
  have h1 : (↑T⁻¹ : Matrix ι ι B) * M.map θ = M' * (↑T⁻¹ : Matrix ι ι B) := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, T.mul_inv, mul_one]
  have h2 : θ ∘ (M *ᵥ v) = M.map θ *ᵥ (θ ∘ v) :=
    funext fun i => RingHom.map_mulVec (θ : B →+* B) M v i
  rw [twistVector_apply, h2, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul, twistVector_apply]

/-- Factors on the right that are twisted by `g`. -/
theorem twistVector_op_smul {e e' : B} (h : θ e * g = g * e') (v : ι → B) :
    twistVector θ T g (op e • v) = op e' • twistVector θ T g v := by
  have h1 : θ ∘ (op e • v) = op (θ e) • (θ ∘ v) := funext fun _ => map_mul θ _ _
  rw [twistVector_apply, h1, Matrix.mulVec_smul, smul_smul, ← op_mul, h, op_mul,
    ← smul_smul, twistVector_apply]

end Twist

variable {R S F D H ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [Ring F]
  [Algebra R F] [Ring D] [Algebra R D] [CommRing H] [Algebra R H] [Algebra H D]
  [IsScalarTower R H D] [Fintype ι] [DecidableEq ι]

omit [Module.Flat R S] in
/-- Central elements of an algebra stay central in an extension. -/
theorem commute_map_toAlgHom (c : S ⊗[R] H) (b : S ⊗[R] D) :
    Commute (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c) b := by
  induction c with
  | zero => simp
  | add c c' h h' => simpa using h.add_left h'
  | tmul s c =>
    induction b with
    | zero => simp
    | add b b' h h' => exact h.add_right h'
    | tmul s' d =>
      simp only [Commute, SemiconjBy, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, IsScalarTower.coe_toAlgHom', Algebra.commutes c d,
        AlgHom.coe_id, id_eq, mul_comm s s']

omit [Module.Flat R S] in
/-- Every matrix intertwines the central elements with their twists. -/
theorem mul_scalar_eq_map_mul {θ' : S ⊗[R] D ≃+* S ⊗[R] D} {κ : S ⊗[R] H ≃+* S ⊗[R] H}
    (hκ : ∀ c, θ' (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c) =
      Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c)) (c : S ⊗[R] H)
    {T : Matrix ι ι (S ⊗[R] D)} :
    T * Matrix.scalar ι
        (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c)) =
      (Matrix.scalar ι
        (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c)).map θ' * T := by
  have h1 : (Matrix.scalar ι
      (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c)).map θ' =
      Matrix.scalar ι
        (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c)) := by
    simp [Matrix.scalar_apply, Matrix.diagonal_map, hκ]
  rw [h1]
  exact (Matrix.scalar_commute _ (commute_map_toAlgHom _) _).eq.symm

/-- **The semilinear map of an image**: a matrix that intertwines an action on `V ⊗ D` with its
twist gives a semilinear automorphism of the image of a natural endomorphism of `V ⊗ D e`. -/
theorem exists_semilinear_range {N : Type*} [AddCommGroup N] [Module R N] [Module F N]
    [IsScalarTower R F N] [Module H N] [IsScalarTower R H N] {δ : F →ₐ[R] Matrix ι ι D}
    {X : Matrix ι ι D} {P : Polynomial H} {e : D} {j : N →ₗ[R] ι → D} (hj : Function.Injective j)
    (hjF : ∀ (a : F) n, j (a • n) = δ a *ᵥ j n) (hjH : ∀ (c : H) n, j (c • n) = c • j n)
    (hjN : ∀ v, v ∈ LinearMap.range j ↔ ∃ w, v = fun i => (Polynomial.aeval X P *ᵥ w) i * e)
    {θ : S ⊗[R] F ≃+* S ⊗[R] F} {θ' : S ⊗[R] D ≃+* S ⊗[R] D} {κ : S ⊗[R] H ≃+* S ⊗[R] H}
    (hκ : ∀ c, θ' (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c) =
      Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c))
    (hP : ∀ i, κ (1 ⊗ₜ P.coeff i) = 1 ⊗ₜ P.coeff i) {δ' : S ⊗[R] F →+* Matrix ι ι (S ⊗[R] D)}
    (hδ' : ∀ s a, δ' (s ⊗ₜ a) = (δ a).map fun d => s ⊗ₜ d) {T : (Matrix ι ι (S ⊗[R] D))ˣ}
    (hT : ∀ u, T * δ' (θ u) = (δ' u).map θ' * T)
    (hTX : T * X.map (fun d => (1 : S) ⊗ₜ[R] d) = (X.map fun d => θ' (1 ⊗ₜ d)) * T)
    {g : (S ⊗[R] D)ˣ} (hg : θ' (1 ⊗ₜ e) * ↑g = ↑g * ((1 : S) ⊗ₜ[R] e)) :
    ∃ σ : Extend R S N ≃+ Extend R S N, (∀ (u : S ⊗[R] F) n, σ (u • n) = θ u • σ n) ∧
      ∀ (c : S ⊗[R] H) n, σ (c • n) = κ c • σ n := by
  let m := Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D)
  -- the central elements
  have hmT (c : S ⊗[R] H) : T * Matrix.scalar ι (m (κ c)) = (Matrix.scalar ι (m c)).map θ' * T :=
    mul_scalar_eq_map_mul hκ c
  -- the natural endomorphism
  let Φ : Matrix ι ι D →+* Matrix ι ι (S ⊗[R] D) :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := D)).toRingHom.mapMatrix
  have hΦ : T * Φ (Polynomial.aeval X P) = (Φ (Polynomial.aeval X P)).map θ' * T := by
    let Φ' := (θ' : S ⊗[R] D →+* S ⊗[R] D).mapMatrix.comp Φ
    have h1 (n : ℕ) : SemiconjBy ↑T (Φ (P.coeff n • X ^ n)) (Φ' (P.coeff n • X ^ n)) := by
      rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
      refine .mul_right ?_ (.pow_right hTX n)
      have h2 : Φ (algebraMap H _ (P.coeff n)) = Matrix.scalar ι (m (1 ⊗ₜ P.coeff n)) := by
        simp [Φ, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map, m]
      have h3 := hmT (1 ⊗ₜ P.coeff n)
      rw [hP, ← h2] at h3
      exact h3
    change T * Φ (Polynomial.aeval X P) = Φ' (Polynomial.aeval X P) * T
    rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => h1 n
  let Q (w : ι → S ⊗[R] D) : ι → S ⊗[R] D :=
    op ((1 : S) ⊗ₜ[R] e) • (Φ (Polynomial.aeval X P) *ᵥ w)
  let s := twistVector θ' T g
  have hQ (w) : s (Q w) = Q (s w) := by
    rw [twistVector_op_smul hg, twistVector_mulVec hΦ]
  -- the lattice in the vectors
  let J : Extend R S N →+ ι → S ⊗[R] D :=
    ((TensorProduct.piRight R S S fun _ => D).toLinearMap ∘ₗ j.baseChange S).toAddMonoidHom
  have hJ (s : S) (n : N) : J (Extend.tmul R S s n) = fun i => s ⊗ₜ j n i := rfl
  have hJinj : Function.Injective J :=
    (TensorProduct.piRight R S S fun _ => D).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := S) j hj)
  have hQJ (s : S) (w : ι → D) (n : N) (h : j n = fun i => (Polynomial.aeval X P *ᵥ w) i * e) :
      J (Extend.tmul R S s n) = Q fun i => s ⊗ₜ w i := by
    ext i
    simp [hJ, h, Q, Φ, Matrix.mulVec, dotProduct, Finset.sum_mul, tmul_sum]
  have hQadd (w w') : Q (w + w') = Q w + Q w' := by simp only [Q, Matrix.mulVec_add, smul_add]
  have hJQ (x) : ∃ w, J x = Q w := by
    induction x using Extend.induction_on with
    | zero => exact ⟨0, by simp [Q]⟩
    | add x y hx hy =>
      obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro hx hy
      exact ⟨w + w', by rw [map_add, hw, hw', hQadd]⟩
    | tmul s n =>
      obtain ⟨w, hw⟩ := (hjN (j n)).1 ⟨n, rfl⟩
      exact ⟨_, hQJ s w n hw⟩
  have hQJ' (w) : ∃ x, J x = Q w := by
    obtain ⟨y, rfl⟩ := (TensorProduct.piRight R S S fun _ => D).surjective w
    induction y with
    | zero => exact ⟨0, by simp [Q]⟩
    | add y y' hy hy' =>
      obtain ⟨⟨x, hx⟩, x', hx'⟩ := And.intro hy hy'
      exact ⟨x + x', by rw [map_add, hx, hx', map_add, hQadd]⟩
    | tmul s w =>
      obtain ⟨n, hn⟩ := (hjN _).2 ⟨w, rfl⟩
      exact ⟨_, hQJ s w n hn⟩
  -- the automorphism
  have hex (x) : ∃ y, J y = s (J x) := by
    obtain ⟨w, hw⟩ := hJQ x
    rw [hw, hQ]
    exact hQJ' _
  choose σ hσ using hex
  have hbij : Function.Bijective σ := by
    refine ⟨fun x y h => hJinj (s.injective ?_), fun y => ?_⟩
    · rw [← hσ, ← hσ, h]
    · obtain ⟨w, hw⟩ := hJQ y
      obtain ⟨x, hx⟩ := hQJ' (s.symm w)
      exact ⟨x, hJinj (by rw [hσ, hx, hQ, s.apply_symm_apply, hw])⟩
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' σ fun x y => hJinj ?_) hbij, fun u n => hJinj ?_,
    fun c n => hJinj ?_⟩
  · rw [hσ, map_add, map_add, map_add, hσ, hσ]
  · have hJF (u : S ⊗[R] F) (x : Extend R S N) : J (u • x) = δ' u *ᵥ J x := by
      induction u with
      | zero => simp
      | add u u' h h' => rw [add_smul, map_add, map_add, h, h', Matrix.add_mulVec]
      | tmul s a =>
        induction x using Extend.induction_on with
        | zero => simp
        | add x y h h' => rw [smul_add, map_add, map_add, h, h', Matrix.mulVec_add]
        | tmul s' n =>
          ext i
          simp [Extend.tmul_smul_tmul, hJ, hδ', hjF, Matrix.mulVec, dotProduct, tmul_sum]
    change J (σ (u • n)) = J (θ u • σ n)
    rw [hσ, hJF, hJF, hσ]
    exact twistVector_mulVec (hT u) _
  · have hJH (c : S ⊗[R] H) (x : Extend R S N) : J (c • x) = Matrix.scalar ι (m c) *ᵥ J x := by
      induction c with
      | zero => simp
      | add c c' h h' => rw [add_smul, map_add, map_add, map_add, h, h', Matrix.add_mulVec]
      | tmul s a =>
        induction x using Extend.induction_on with
        | zero => simp
        | add x y h h' => rw [smul_add, map_add, map_add, h, h', Matrix.mulVec_add]
        | tmul s' n =>
          ext i
          simp [Extend.tmul_smul_tmul, hJ, hjH, m, Matrix.mulVec_diagonal, Algebra.smul_def]
    change J (σ (c • n)) = J (κ c • σ n)
    rw [hσ, hJH, hJH, hσ]
    exact twistVector_mulVec (hmT c) _

end StatementNotions.GenusOne
