import Canon.Lemmas.StatementNotions.ClusterRealisation.RankOne

/-!
# The tensor square in rank two

For `n = 2` and `q = 4` over the rational numbers, a representation of the extension of
`D_q(𝔟) ⊗ D_q(𝔟)` by the logarithms of the `K i ⊗ 1` and `1 ⊗ K' i`: the tensor product of the two
three-dimensional representations.  In it the product of two different generators `E i ⊗ F i`
depends on their order.

## Main results

* `StatementNotions.ClusterRealisation.exists_lift_of_weight`: a representation with weights in the
  root lattice extends to the logarithms.
* `StatementNotions.ClusterRealisation.exists_fundamentalRep`: the representation.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup TensorProduct Matrix

/-- A representation in which the `K i` and `K' i` are diagonal, with weights in the root lattice,
extends to the functions of their logarithms. -/
theorem exists_lift_of_weight {k A ι : Type*} [Field k] [Ring A] [Algebra k A] [Fintype ι]
    [DecidableEq ι] {q : kˣ} (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) {n : ℕ}
    (hA : ∀ w : Fin n → ℤ, CartanMatrix.A n *ᵥ w = 0 → w = 0) {K K' : Fin n → A}
    (T : A →ₐ[k] Matrix ι ι k) (wt : ι → (Fin n → ℤ) × (Fin n → ℤ))
    (hK : ∀ i, T (K i) = diagonal fun a => ((q ^ (CartanMatrix.A n *ᵥ (wt a).1) i : kˣ) : k))
    (hK' : ∀ i, T (K' i) = diagonal fun a => ((q ^ (CartanMatrix.A n *ᵥ (wt a).2) i : kˣ) : k)) :
    ∃ ρ : LogExtension q K K' →ₐ[k] Matrix ι ι k, ∀ x, ρ (LogExtension.of q K K' x) = T x := by
  let F : ((Fin n → ℤ) × (Fin n → ℤ) → k) →ₐ[k] Matrix ι ι k :=
    (diagonalAlgHom k).comp (AlgHom.pi fun i => Pi.evalAlgHom k _ (wt i))
  have hF (f) : F f = diagonal fun a => f (wt a) := rfl
  have hw {x y : Fin n → ℤ} {w : Fin n → ℤ} {c : k} (hc : c ≠ 0)
      (h : ∀ i, ((q ^ (CartanMatrix.A n *ᵥ x) i : kˣ) : k) * c =
        ((q ^ (CartanMatrix.A n *ᵥ w) i : kˣ) : k) *
          (c * ((q ^ (CartanMatrix.A n *ᵥ y) i : kˣ) : k))) : x = y + w := by
    refine sub_eq_zero.1 (hA _ (funext fun i => hq _ ?_))
    have h1 := h i
    rw [mul_left_comm, mul_comm c] at h1
    have h2 := mul_right_cancel₀ hc h1
    rw [← Units.val_mul, Units.val_inj] at h2
    rw [mulVec_sub, mulVec_add, Pi.sub_apply, Pi.add_apply, zpow_sub, zpow_add, h2, mul_comm,
      mul_comm (q ^ _), inv_mul_cancel]
  have hg : ∀ ⦃a b⦄, LogRel q K K' a b →
      FreeAlgebra.lift k (Sum.elim T F) a = FreeAlgebra.lift k (Sum.elim T F) b := by
    intro a b h
    have hl (x) : FreeAlgebra.lift k (Sum.elim T F) (FreeAlgebra.ι k (.inl x)) = T x :=
      FreeAlgebra.lift_ι_apply _ _
    have hr (f) : FreeAlgebra.lift k (Sum.elim T F) (FreeAlgebra.ι k (.inr f)) = F f :=
      FreeAlgebra.lift_ι_apply _ _
    cases h with
    | add x y => simp only [map_add, hl]
    | mul x y => simp only [map_mul, hl]
    | scalar c => simp only [hl, AlgHom.commutes]
    | add_fun f g => simp only [map_add, hr]
    | mul_fun f g => simp only [map_mul, hr]
    | scalar_fun c =>
      rw [hr, AlgHom.commutes]
      exact F.commutes c
    | exp i => rw [hl, hr, hK, hF]
    | exp' i => rw [hl, hr, hK', hF]
    | shift f x w h h' =>
      have entry {L : Fin n → A} {u : Fin n → ℤ} {p : ι → Fin n → ℤ}
          (hL : ∀ i, T (L i) = diagonal fun a => ((q ^ (CartanMatrix.A n *ᵥ p a) i : kˣ) : k))
          (h : ∀ i, L i * x = ((q ^ (CartanMatrix.A n *ᵥ u) i : kˣ) : k) • (x * L i)) {a b : ι}
          (hx : T x a b ≠ 0) : p a = p b + u := hw hx fun i => by
        have h1 := congrFun (congrFun (congrArg T (h i)) a) b
        rw [map_smul, map_mul, map_mul, hL] at h1
        simpa [diagonal_mul, mul_diagonal] using h1
      ext a b
      rw [map_mul, map_mul, hl, hr, hr, hF, hF, diagonal_mul, mul_diagonal]
      by_cases hx : T x a b = 0
      · simp [hx]
      · rw [mul_comm, show wt a = wt b + w from Prod.ext (entry hK h hx) (entry hK' h' hx)]
  exact ⟨RingQuot.liftAlgHom k ⟨_, hg⟩, fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hg _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- The values of the generators in the two three-dimensional representations. -/
def fundamentalGen : Bool → BorelDouble.Gen 2 → Matrix (Fin 3) (Fin 3) ℚ
  | false, .E i => ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] i
  | false, .F i => ![!![0, 0, 0; 225/64, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 225/16, 0]] i
  | false, .K i => ![!![1, 0, 0; 0, 1/16, 0; 0, 0, 1/4], !![1, 0, 0; 0, 4, 0; 0, 0, 1/4]] i
  | false, .Kinv i => ![!![1, 0, 0; 0, 16, 0; 0, 0, 4], !![1, 0, 0; 0, 1/4, 0; 0, 0, 4]] i
  | false, .K' i => ![!![1/16, 0, 0; 0, 1, 0; 0, 0, 1/4], !![1, 0, 0; 0, 1/4, 0; 0, 0, 4]] i
  | false, .K'inv i => ![!![16, 0, 0; 0, 1, 0; 0, 0, 4], !![1, 0, 0; 0, 4, 0; 0, 0, 1/4]] i
  | true, .E i => ![!![0, 0, 0; 0, 0, 1; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, 0, 0]] i
  | true, .F i => ![!![0, 0, 0; 0, 0, 0; 0, 225/64, 0], !![0, 0, 0; 225/16, 0, 0; 0, 0, 0]] i
  | true, .K i => ![!![1/4, 0, 0; 0, 1, 0; 0, 0, 1/16], !![4, 0, 0; 0, 1/4, 0; 0, 0, 1]] i
  | true, .Kinv i => ![!![4, 0, 0; 0, 1, 0; 0, 0, 16], !![1/4, 0, 0; 0, 4, 0; 0, 0, 1]] i
  | true, .K' i => ![!![1/4, 0, 0; 0, 1/16, 0; 0, 0, 1], !![1/4, 0, 0; 0, 4, 0; 0, 0, 1]] i
  | true, .K'inv i => ![!![4, 0, 0; 0, 16, 0; 0, 0, 1], !![4, 0, 0; 0, 1/4, 0; 0, 0, 1]] i

/-- They satisfy the relations. -/
theorem lift_fundamentalGen_rel (s : Bool) ⦃a b : FreeAlgebra ℚ (BorelDouble.Gen 2)⦄
    (h : BorelDouble.Rel ℚ four 2 a b) :
    FreeAlgebra.lift ℚ (fundamentalGen s) a = FreeAlgebra.lift ℚ (fundamentalGen s) b := by
  have hA (i j : Fin 2) : CartanMatrix.A 2 i j = if i = j then 2 else -1 := by
    fin_cases i <;> fin_cases j <;> simp [CartanMatrix.A]
  cases h <;>
  simp only [map_mul, map_add, map_sub, map_smul, map_one, map_pow, FreeAlgebra.lift_ι_apply]
  case comm_E i j h => rw [hA] at h; split_ifs at h; omega
  case comm_F i j h => rw [hA] at h; split_ifs at h; omega
  case serre_E i j h =>
    replace h : i ≠ j := by rintro rfl; simp [hA] at h
    revert s i j; decide +kernel
  case serre_F i j h =>
    replace h : i ≠ j := by rintro rfl; simp [hA] at h
    revert s i j; decide +kernel
  case E_F_ne i j h => revert s i j; decide +kernel
  case K_K i j => revert s i j; decide +kernel
  case K'_K' i j => revert s i j; decide +kernel
  case K_K' i j => revert s i j; decide +kernel
  case K_E i j => revert s i j; decide +kernel
  case K_F i j => revert s i j; decide +kernel
  case K'_E i j => revert s i j; decide +kernel
  case K'_F i j => revert s i j; decide +kernel
  all_goals
    rename_i i
    revert s i
    decide +kernel

/-- The two three-dimensional representations. -/
noncomputable def fundamentalRep (s : Bool) :
    BorelDouble ℚ four 2 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (fundamentalGen s), lift_fundamentalGen_rel s⟩

/-- The value at a generator. -/
theorem fundamentalRep_mk (s : Bool) (a : BorelDouble.Gen 2) :
    fundamentalRep s (BorelDouble.mk ℚ four 2 (FreeAlgebra.ι ℚ a)) = fundamentalGen s a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ (lift_fundamentalGen_rel s) _).trans
    (FreeAlgebra.lift_ι_apply _ _)

/-- The values of the logarithms of the `K i ⊗ 1` and `1 ⊗ K' i` at the basis vectors. -/
def fundamentalWeight (a : Fin 3 × Fin 3) : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  (![![0, 0], ![-1, 0], ![-1, -1]] a.1, ![![-1, -1], ![-1, 0], ![0, 0]] a.2)

/-- The values of the logarithms in terms of the root lattice. -/
theorem mulVec_two (w : Fin 2 → ℤ) (i : Fin 2) :
    (CartanMatrix.A 2 *ᵥ w) i = 2 * w i - w (i + 1) := by
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, CartanMatrix.A] <;> ring

/-- The tensor product of the two representations, on the extension by logarithms. -/
theorem exists_fundamentalRep :
    ∃ ρ : LogExtension four (fun i => BorelDouble.K ℚ four 2 i ⊗ₜ[ℚ] 1)
        (fun i => (1 : BorelDouble ℚ four 2) ⊗ₜ[ℚ] BorelDouble.K' ℚ four 2 i) →ₐ[ℚ]
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ,
      ∀ x y, ρ (LogExtension.of _ _ _ (x ⊗ₜ y)) =
        kroneckerMap (· * ·) (fundamentalRep false x) (fundamentalRep true y) := by
  let T : BorelDouble ℚ four 2 ⊗[ℚ] BorelDouble ℚ four 2 →ₐ[ℚ]
      Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ :=
    (kroneckerAlgEquiv (Fin 3) (Fin 3) ℚ).toAlgHom.comp
      (Algebra.TensorProduct.map (fundamentalRep false) (fundamentalRep true))
  have hT (x y) : T (x ⊗ₜ y) =
      kroneckerMap (· * ·) (fundamentalRep false x) (fundamentalRep true y) := rfl
  have hq (j : ℤ) (h : four ^ j = 1) : j = 0 :=
    zpow_right_injective₀ (a := (4 : ℚ)) (by norm_num) (by norm_num)
      (by simpa using congrArg Units.val h)
  have hA (w : Fin 2 → ℤ) (h : CartanMatrix.A 2 *ᵥ w = 0) : w = 0 := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [mulVec_two] at h0 h1
    simp only [Pi.zero_apply, zero_add, show (1 : Fin 2) + 1 = 0 from rfl] at h0 h1
    ext i
    fin_cases i <;> simp <;> omega
  obtain ⟨ρ, hρ⟩ := exists_lift_of_weight hq hA T fundamentalWeight
    (K := fun i => BorelDouble.K ℚ four 2 i ⊗ₜ[ℚ] 1)
    (K' := fun i => 1 ⊗ₜ[ℚ] BorelDouble.K' ℚ four 2 i)
    (fun i => by
      ext a b
      rw [hT, map_one, BorelDouble.K, fundamentalRep_mk, kroneckerMap_apply, diagonal_apply, mulVec_two]
      revert i a b
      decide +kernel)
    (fun i => by
      ext a b
      rw [hT, map_one, BorelDouble.K', fundamentalRep_mk, kroneckerMap_apply, diagonal_apply, mulVec_two]
      revert i a b
      decide +kernel)
  exact ⟨ρ, fun x y => (hρ _).trans (hT x y)⟩

/-- The quantum dilogarithm of a single term with square zero. -/
theorem quantumDilog_single_of_mul_self {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : kˣ)
    {d : ℕ} (hd : 0 < d) {x : A} (hx : x * x = 0) :
    quantumDilog q (HahnSeries.single (d : ℤ) x) =
      1 + HahnSeries.single (d : ℤ) ((-(q : k) / (1 - (q : k) ^ 2)) • x) := by
  have h0 (j : ℕ) : HahnSeries.single (d : ℤ) x ^ (j + 2) = 0 := by
    rw [pow_add, pow_two, HahnSeries.single_mul_single, hx, HahnSeries.single_eq_zero, mul_zero]
  ext e
  show (if 0 ≤ e then _ else 0) = _
  split_ifs with he
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
    rcases m with - | m
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by exact_mod_cast hd.ne)]
      simp [ClusterRealisation.dilogCoeff]
    · rw [Int.toNat_natCast, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero fun j _ => by rw [h0, HahnSeries.coeff_zero, smul_zero]]
      rcases eq_or_ne ((m : ℤ) + 1) d with h | h
      · simp [ClusterRealisation.dilogCoeff, h, add_comm]
      · simp [ClusterRealisation.dilogCoeff, HahnSeries.coeff_single_of_ne h]
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega),
      HahnSeries.coeff_single_of_ne (by omega), add_zero]

end StatementNotions.ClusterRealisation
