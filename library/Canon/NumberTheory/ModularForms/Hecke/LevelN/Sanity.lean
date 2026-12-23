import Canon.NumberTheory.ModularForms.Hecke.LevelN

open scoped MatrixGroups ModularForm HeckeCosetModule

open UpperHalfPlane CongruenceSubgroup ModularForm

noncomputable section

namespace ModularForm.LevelNSanity

/-- An integer matrix of nonzero determinant, in `GL(2, ℝ)`. -/
def ofIntGL (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M.det ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M)
    (by rw [← RingHom.map_det]; simpa using h)

theorem mem_gammaHeckeMonoid_ofIntGL {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℤ) (h) :
    ofIntGL M h ∈ gammaHeckeMonoid N ↔ 0 < M.det ∧ IsCoprime M.det (N : ℤ) ∧
      (M 0 0 : ZMod N) = 1 ∧ (M 0 1 : ZMod N) = 0 ∧ (M 1 0 : ZMod N) = 0 := by
  constructor
  · rintro ⟨M', hM', h'⟩
    have h2 := hM'.trans (Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _)
    have : M' = M := by
      ext i j
      simpa using congrFun (congrFun h2 i) j
    subst this
    exact h'
  · exact fun h' => ⟨M, (Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _).symm, h'⟩

theorem slash_eq_of_mem {N : ℕ} {k : ℤ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma N) : ⇑f ∣[k] γ = ⇑f := by
  funext z
  rw [SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ z, mul_right_comm,
    ← zpow_add₀ (denom_ne_zero _ _), add_neg_cancel, zpow_zero, one_mul]

/-- `(1 0; 0 2) ∈ Δ(3)`. -/
theorem diag_one_two_mem : ofIntGL !![1, 0; 0, 2] (by norm_num [Matrix.det_fin_two_of]) ∈
    gammaHeckeMonoid 3 := by
  rw [mem_gammaHeckeMonoid_ofIntGL]
  refine ⟨by simp [Matrix.det_fin_two_of], ?_, by simp, by simp, by simp⟩
  rw [Matrix.det_fin_two_of, Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-- `(2 0; 0 1) ∉ Δ(3)`: its determinant is prime to `3` but it is not `≡ (1 0; 0 n) mod 3`. -/
theorem diag_two_one_not_mem : ofIntGL !![2, 0; 0, 1] (by norm_num [Matrix.det_fin_two_of]) ∉
    gammaHeckeMonoid 3 := by
  rw [mem_gammaHeckeMonoid_ofIntGL]
  rintro ⟨-, -, h, -, -⟩
  revert h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  decide

/-- `(1 0; 0 3) ∉ Δ(3)`: its determinant is not prime to `3`. -/
theorem diag_one_three_not_mem : ofIntGL !![1, 0; 0, 3] (by norm_num [Matrix.det_fin_two_of]) ∉
    gammaHeckeMonoid 3 := by
  rw [mem_gammaHeckeMonoid_ofIntGL]
  rintro ⟨-, h, -⟩
  rw [Matrix.det_fin_two_of, Int.isCoprime_iff_gcd_eq_one] at h
  norm_num at h

/-- `Δ(N) ⊆ Δ`, Milne's integral matrices of positive determinant. -/
theorem gammaHeckeMonoid_le (N : ℕ) : gammaHeckeMonoid N ≤ heckeMonoid := by
  rintro g ⟨M, hM, hd, -⟩
  refine ⟨⟨M, hM⟩, ?_⟩
  rw [← hM, ← RingHom.map_det, Int.coe_castRingHom, Int.cast_pos]
  exact hd

/-- For `(ad, N) = 1`, the representative of `T^N(a, d)` lies in `Γ(1) (a 0; 0 d)`, so its double
coset maps to `T(a, d)` under Lemma 5.33. -/
theorem heckeDiagGamma_rep (N a d : ℕ) (h : Nat.Coprime (a * d) N) (had : a * d ≠ 0) :
    ∃ α : gammaHeckeMonoid N, heckeDiagGamma N a d = HeckeRing.doubleCoset _ α ∧
      ∃ γ : SL(2, ℤ), ((α : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (Int.castRingHom ℝ).mapMatrix ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), 0; 0, d]) := by
  have hb := Nat.gcd_eq_gcd_ab a N
  rw [(Nat.Coprime.coprime_dvd_left (dvd_mul_right a d) h).gcd_eq_one, Nat.cast_one] at hb
  have hbR : (1 : ℝ) = a * Nat.gcdA a N + N * Nat.gcdB a N := by exact_mod_cast hb
  refine ⟨_, dif_pos ⟨h, had⟩, ⟨!![Nat.gcdA a N, -(N * Nat.gcdB a N ^ 2);
    N, a * (1 + N * Nat.gcdB a N)], by
      rw [Matrix.det_fin_two_of]; linear_combination (-(1 + N * Nat.gcdB a N)) * hb⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero] <;>
    first | linear_combination hbR | ring

/-- `T^N(1, 2) = 0` for `N = 2`: there is no double coset of `Δ(2)` over `T(1, 2)`. -/
theorem heckeDiagGamma_two_one_two : heckeDiagGamma 2 1 2 = 0 :=
  dif_neg (by decide)

/-- `T^N(1) = T^N(1, 1)`. -/
theorem heckeTGamma_one (N : ℕ) : heckeTGamma N 1 = heckeDiagGamma N 1 1 := by
  rw [heckeTGamma, show (Nat.divisorsAntidiagonal 1).filter (fun x => x.1 ∣ x.2) = {(1, 1)} by
    decide, Finset.sum_singleton]

/-- `T^N(2) = T^N(1, 2)`: the pair `(2, 1)` has `2 ∤ 1`. -/
theorem heckeTGamma_two (N : ℕ) : heckeTGamma N 2 = heckeDiagGamma N 1 2 := by
  rw [heckeTGamma, show (Nat.divisorsAntidiagonal 2).filter (fun x => x.1 ∣ x.2) = {(1, 2)} by
    decide, Finset.sum_singleton]

/-- On `V(ζ)`, `f(z + 1) = ζ f(z)`: `U` is translation by `+1`. -/
theorem translationEigenspace_add_one {N : ℕ} {k : ℤ} {ζ : ℂ} {f : ModularForm (Gamma N) k}
    (hf : f ∈ translationEigenspace N k ζ) (z : ℍ) : f ((1 : ℝ) +ᵥ z) = ζ * f z := by
  have hf' : ∀ m : ℤ, ⇑f ∣[k] (ModularGroup.T ^ m) = ζ ^ m • ⇑f := hf
  have h := congr_fun (hf' 1) z
  simp only [zpow_one, SL_slash_apply, modular_T_smul, ModularGroup.denom_apply] at h
  simpa [ModularGroup.T] using h

/-- `V(ζ) = 0` unless `ζ^N = 1`. -/
theorem translationEigenspace_eq_bot {N : ℕ} (k : ℤ) {ζ : ℂ} (hζ : ζ ^ N ≠ 1) :
    translationEigenspace N k ζ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hf' : ∀ m : ℤ, ⇑f ∣[k] (ModularGroup.T ^ m) = ζ ^ m • ⇑f := hf
  have hT : ModularGroup.T ^ (N : ℤ) ∈ Γ(N) := by
    simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) N dvd_rfl
  have h := hf' N
  rw [slash_eq_of_mem f hT, zpow_natCast] at h
  refine ModularForm.ext fun z => ?_
  have hz : f z = ζ ^ N * f z := by simpa using congr_fun h z
  have h2 : (1 - ζ ^ N) * f z = 0 := by linear_combination hz
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hζ))

/-- At level `1`, every form is `U`-invariant: `V(1) = M_k(Γ(1))`. -/
theorem translationEigenspace_one_one (k : ℤ) : translationEigenspace 1 k 1 = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  show ∀ m : ℤ, ⇑f ∣[k] (ModularGroup.T ^ m) = (1 : ℂ) ^ m • ⇑f
  intro m
  rw [slash_eq_of_mem f (mem_Gamma_one _), one_zpow, one_smul]

/-- `R_1` acts as the identity on `M_k(Γ(N))`. -/
theorem diamondMatrix_one_slash (N : ℕ) [NeZero N] {k : ℤ} (f : ModularForm (Gamma N) k) :
    ⇑f ∣[k] diamondMatrix N 1 = ⇑f := by
  refine slash_eq_of_mem f ?_
  have hb := Nat.gcd_eq_gcd_ab ((1 : (ZMod N)ˣ) : ZMod N).val N
  rw [(ZMod.val_coe_unit_coprime 1).gcd_eq_one, Nat.cast_one] at hb
  have hb' := congrArg (Int.cast : ℤ → ZMod N) hb
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, Units.val_one, ZMod.natCast_zmod_val, one_mul] at hb'
  rw [Gamma_mem]
  simp [diamondMatrix, ← hb']

/-- Agreement with the Nebentypus: a form on `Γ₁(N)` with character `ε` satisfies
`f ∣[k] R_d = ε(d) f`, i.e. `R_d` has lower-right entry `≡ d` (not `d⁻¹`). -/
theorem diamondMatrix_slash_of_hasCharacter {N : ℕ} [NeZero N] {k : ℤ}
    (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) k) (hf : f.HasCharacter ε)
    (d : (ZMod N)ˣ) : ⇑f ∣[k] diamondMatrix N d = ε d • ⇑f := by
  rw [hf _ (Gamma0_mem.2 (by simp [diamondMatrix]))]
  congr 1
  simp [DirichletCharacter.onSL2, diamondMatrix]

/-- `V(ε₁) ∩ V(ε₂) = 0` for distinct characters. -/
theorem diamondEigenspace_inf_eq_bot {N : ℕ} [NeZero N] (k : ℤ) {ε₁ ε₂ : DirichletCharacter ℂ N}
    (h : ε₁ ≠ ε₂) : diamondEigenspace N k ε₁ ⊓ diamondEigenspace N k ε₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  have h1' : ∀ d : (ZMod N)ˣ, ⇑f ∣[k] diamondMatrix N d = ε₁ d • ⇑f := h1
  have h2' : ∀ d : (ZMod N)ˣ, ⇑f ∣[k] diamondMatrix N d = ε₂ d • ⇑f := h2
  obtain ⟨d, hd⟩ : ∃ d : (ZMod N)ˣ, ε₁ d ≠ ε₂ d := by
    by_contra! H
    exact h (MulChar.ext H)
  refine ModularForm.ext fun z => ?_
  have hz : ε₁ d * f z = ε₂ d * f z := by simpa using congr_fun ((h1' d).symm.trans (h2' d)) z
  have h3 : (ε₁ d - ε₂ d) * f z = 0 := by linear_combination hz
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hd)

/-- At level `1` (`(ℤ/1ℤ)^×` trivial) `V(ε) = M_k(Γ(1))`. -/
theorem diamondEigenspace_one (k : ℤ) (ε : DirichletCharacter ℂ 1) :
    diamondEigenspace 1 k ε = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  show ∀ d : (ZMod 1)ˣ, ⇑f ∣[k] diamondMatrix 1 d = ε d • ⇑f
  intro d
  rw [slash_eq_of_mem f (mem_Gamma_one _), Subsingleton.elim d 1, Units.val_one, map_one,
    one_smul]

/-- `V(N) = V(1)`: the only primitive first root of unity is `1`. -/
theorem primitiveTranslationSubspace_self (N : ℕ) [NeZero N] (k : ℤ) :
    primitiveTranslationSubspace N k N = translationEigenspace N k 1 := by
  have hN : N / N = 1 := Nat.div_self (NeZero.pos N)
  apply le_antisymm
  · refine iSup₂_le fun ζ hζ => ?_
    rw [hN, IsPrimitiveRoot.one_right_iff] at hζ
    obtain ⟨-, rfl⟩ := hζ
    exact le_rfl
  · exact le_iSup₂_of_le (f := fun ζ (_ : N ∣ N ∧ IsPrimitiveRoot ζ (N / N)) =>
      translationEigenspace N k ζ) 1 ⟨dvd_rfl, hN ▸ IsPrimitiveRoot.one⟩ le_rfl

/-- `V(2) = 0` at level `3`: `2 ∤ 3`. -/
theorem primitiveTranslationSubspace_three_two (k : ℤ) :
    primitiveTranslationSubspace 3 k 2 = ⊥ :=
  iSup₂_eq_bot.2 fun _ h => absurd h.1 (by decide)

/-- `T^t(1)` is the identity. -/
theorem heckeOperatorBadPart_one (N t : ℕ) (k : ℤ) (f : ℍ → ℂ) :
    heckeOperatorBadPart N t k 1 f = f := by
  have h1 : heckeMatrix 1 1 0 = 1 := by
    rw [heckeMatrix, dif_neg (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  rw [heckeOperatorBadPart, Finset.sum_range_one, zero_mul, Nat.cast_zero, h1,
    SlashAction.slash_one]

theorem slash_heckeMatrix_one_two (s : ℤ) (z : ℍ) :
    ((fun w : ℍ => (w : ℂ)) ∣[(0 : ℤ)] heckeMatrix 1 2 s) z = ((z : ℂ) + s) / 4 := by
  have hM : ((heckeMatrix 1 2 s : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (s : ℝ); 0, 2] := by
    rw [heckeMatrix, dif_neg (by norm_num)]
    simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  rw [slash_def]
  simp only [UpperHalfPlane.coe_smul, σ_sq]
  simp [UpperHalfPlane.num, denom, hM, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_fin_two_of]
  ring

/-- `T^t(2)` at `N = 2`, `t = 1`, weight `0`, on `f(z) = z`: shifts `0, 2` (`bN/t`) and no extra
factor, `T^t(2) f = ((z/2) + ((z + 2)/2))/2 = (z + 1)/2`. -/
theorem heckeOperatorBadPart_two_one_two :
    heckeOperatorBadPart 2 1 0 2 (fun z => (z : ℂ)) = fun z : ℍ => ((z : ℂ) + 1) / 2 := by
  funext z
  simp only [heckeOperatorBadPart, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.sum_apply, slash_heckeMatrix_one_two]
  push_cast
  ring

/-- For `(n, N) = 1`, `T^t(n) = T^N(n)`. -/
theorem heckeOperatorOfDivisor_of_coprime (N t : ℕ) (k : ℤ) {n : ℕ} (h : Nat.Coprime n N)
    (f : ℍ → ℂ) :
    heckeOperatorOfDivisor N t k n f = HeckeRing.slashAction k (heckeTGamma N n) f := by
  rw [heckeOperatorOfDivisor, (Nat.Coprime.pow_right n h).gcd_eq_one, Nat.div_one,
    heckeOperatorBadPart_one]

/-- `T^t(4)` at `N = 2`: `4 = 4·1`, so `T^t(4) = T^N(1)·T^t(4)` (the whole `2`-part is in `m`). -/
theorem heckeOperatorOfDivisor_two_four (t : ℕ) (k : ℤ) (f : ℍ → ℂ) :
    heckeOperatorOfDivisor 2 t k 4 f =
      HeckeRing.slashAction k (heckeTGamma 2 1) (heckeOperatorBadPart 2 t k 4 f) := by
  rw [heckeOperatorOfDivisor, show Nat.gcd 4 (2 ^ 4) = 4 by norm_num]

end ModularForm.LevelNSanity
