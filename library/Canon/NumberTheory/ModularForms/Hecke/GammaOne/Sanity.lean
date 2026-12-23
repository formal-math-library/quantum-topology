import Canon.NumberTheory.ModularForms.Hecke.GammaOne

open scoped MatrixGroups ModularForm Pointwise

open UpperHalfPlane CongruenceSubgroup ConjAct

namespace CuspForm

/-- If `Γ₁(N) ⊆ g⁻¹ Γ₁(N) g`, the double coset has one coset and
`[Γ₁(N) g Γ₁(N)] f = f ∣[k] g`. -/
theorem gammaOneDoubleCoset_apply_of_le (N : ℕ) [NeZero N] (k : ℤ) (g₀ : GL (Fin 2) ℚ)
    (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val)
    (hle : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ • (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
    (f : CuspForm (Gamma1 N) k) :
    ⇑(gammaOneDoubleCoset N k g₀ f) = ⇑f ∣[k] (g₀.map (Rat.castHom ℝ)) := by
  have hall : ∀ a b : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ •
        (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf (Gamma1 N), a = b := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact hle (x⁻¹ * y).2
  have : Subsingleton ((Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ •
        (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf (Gamma1 N)) := ⟨hall⟩
  let : Fintype ((Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ •
        (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf (Gamma1 N)) := Fintype.ofFinite _
  rw [gammaOneDoubleCoset, dif_pos hdet]
  simp only [doubleCoset, LinearMap.coe_mk, AddHom.coe_mk, CuspForm.coe_trace]
  rw [Finset.sum_eq_single (QuotientGroup.mk (1 : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))) ?_ ?_]
  · refine (SlashInvariantForm.quotientFunc_mk _ 1).trans ?_
    change (⇑f ∣[k] (_ : GL (Fin 2) ℝ)) ∣[k] (_ : GL (Fin 2) ℝ) = _
    simp
  · intro b _ hb
    exact (hb (hall b _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Agreement with the diamond operator: for `γ ∈ Γ₀(N)`, which normalises `Γ₁(N)`,
`[Γ₁(N) γ Γ₁(N)] f = f ∣[k] γ`. -/
theorem gammaOneDoubleCoset_gamma0 (N : ℕ) [NeZero N] (k : ℤ) (γ : Gamma0 N) :
    gammaOneDoubleCoset N k (Matrix.SpecialLinearGroup.mapGL ℚ (γ : SL(2, ℤ))) =
      diamondOp k γ := by
  have hg : (Matrix.SpecialLinearGroup.mapGL ℚ (γ : SL(2, ℤ))).map (Rat.castHom ℝ) =
      Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) := by
    exact Matrix.SpecialLinearGroup.map_mapGL (S := ℚ) (T := ℝ) (γ : SL(2, ℤ))
  have hdet : 0 < ((Matrix.SpecialLinearGroup.mapGL ℚ (γ : SL(2, ℤ))).map
      (Rat.castHom ℝ)).det.val := by
    rw [hg, Matrix.SpecialLinearGroup.det_mapGL, Units.val_one]
    exact one_pos
  have key : ∀ A ∈ Gamma1 N, (γ : SL(2, ℤ)) * A * (γ : SL(2, ℤ))⁻¹ ∈ Gamma1 N := by
    intro A hA
    rw [Gamma1, Subgroup.mem_map] at hA ⊢
    obtain ⟨A, -, rfl⟩ := hA
    exact ⟨⟨_, (Gamma0Map N).normal_ker.conj_mem _ A.2 γ⟩, trivial, rfl⟩
  have hle : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct ((Matrix.SpecialLinearGroup.mapGL ℚ (γ : SL(2, ℤ))).map (Rat.castHom ℝ))⁻¹ •
        (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) := by
    intro x hx
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul, hg]
    obtain ⟨B, hB, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mem_map.mpr ⟨_, key B hB, by rw [map_mul, map_mul, map_inv]⟩
  refine LinearMap.ext fun f ↦ CuspForm.ext fun τ ↦ ?_
  rw [gammaOneDoubleCoset_apply_of_le N k _ hdet hle f, coe_diamondOp, ModularForm.SL_slash, hg]
  all_goals rfl

/-- Degenerate case: the trivial double coset `[Γ₁(N) 1 Γ₁(N)]` is the identity. -/
theorem gammaOneDoubleCoset_one (N : ℕ) [NeZero N] (k : ℤ) :
    gammaOneDoubleCoset N k 1 = 1 := by
  refine LinearMap.ext fun f ↦ CuspForm.ext fun τ ↦ ?_
  rw [gammaOneDoubleCoset_apply_of_le N k 1 (by simp) (by simp) f]
  simp

/-- Agreement with `HeckeAlgebra.Integral`: for `det g > 0`, `[Γ₁(N) g Γ₁(N)]` is
`CuspForm.doubleCoset (Gamma1 N) k g`. -/
theorem gammaOneDoubleCoset_eq_doubleCoset (N : ℕ) [NeZero N] (k : ℤ) (g₀ : GL (Fin 2) ℚ)
    (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val) :
    gammaOneDoubleCoset N k g₀ = doubleCoset (Gamma1 N) k g₀ hdet := by
  rw [gammaOneDoubleCoset, dif_pos hdet]

/-- Agreement with `HeckeAlgebra.Integral`: the diamond operator `CuspForm.diamond (Gamma1 N) k N d`
(the double coset of `γ_d`) is `diamondOfUnit k d` (the slash by `γ_d`). -/
theorem diamond_gamma1_eq_diamondOfUnit (N : ℕ) [NeZero N] (k : ℤ) (d : (ZMod N)ˣ) :
    diamond (Gamma1 N) k N d = diamondOfUnit k d := by
  have hd : 0 < ((Matrix.SpecialLinearGroup.mapGL ℚ
      (ModularCurve.diamondLift N d : SL(2, ℤ))).map (Rat.castHom ℝ)).det.val := by
    rw [Matrix.GeneralLinearGroup.map_det, Matrix.SpecialLinearGroup.det_mapGL, map_one,
      Units.val_one]
    exact one_pos
  rw [diamondOfUnit, ← gammaOneDoubleCoset_gamma0, gammaOneDoubleCoset, dif_pos hd]
  rfl

/-- Degenerate case: at level one every diamond operator is the identity (`(ℤ/1)ˣ = 1`,
`Γ₁(1) = SL(2, ℤ)`). -/
theorem diamond_gamma1_one_gammaOne (k : ℤ) (d : (ZMod 1)ˣ) : diamond (Gamma1 1) k 1 d = 1 := by
  rw [diamond_gamma1_eq_diamondOfUnit]
  refine LinearMap.ext fun f ↦ CuspForm.ext fun τ ↦ ?_
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
  have hγ : ((ModularCurve.diamondLift 1 d : Gamma0 1) : SL(2, ℤ)) ∈ Gamma1 1 :=
    (Gamma1_mem _ _).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact congrFun (SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map.2 ⟨_, hγ, rfl⟩)) τ

/-- Agreement with `HeckeAlgebra.Integral`: for `p` prime, `T_p` on `S_k(Γ)` is
`CuspForm.heckeT Γ k p`, the double coset of `heckeDiag 1 p = diag(1, p)` (not `diag(p, 1)`). -/
theorem gammaHHeckeT_eq_heckeT (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) (p : Nat.Primes) : gammaHHeckeT Γ k p = heckeT Γ k p :=
  rfl

/-- Agreement with `HeckeAlgebra.Integral`: for `p` prime, `T_p` on `S_k(Γ₁(N))` is
`CuspForm.heckeT (Gamma1 N) k p`. -/
theorem gammaOneHeckeT_eq_heckeT (N : ℕ) [NeZero N] (k : ℤ) (p : Nat.Primes) :
    gammaOneHeckeT N k p = heckeT (Gamma1 N) k p :=
  rfl

/-- `T_p = [Γ₁(N) diag(1, p) Γ₁(N)]`, with `heckeDiag 1 p = diag(1, p)`. -/
theorem gammaOneHeckeT_eq_gammaOneDoubleCoset (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ) :
    gammaOneHeckeT N k p = gammaOneDoubleCoset N k (heckeDiag 1 p) := by
  have hdet : 0 < ((heckeDiag 1 p).map (Rat.castHom ℝ)).det.val := by
    simp only [heckeDiag]
    split_ifs with h
    · simp only [map_one, Units.val_one, zero_lt_one]
    · simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Matrix.det_fin_two,
        Fin.isValue, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        sub_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Rat.cast_natCast, Rat.cast_zero,
        mul_zero]
      exact_mod_cast Nat.pos_of_ne_zero h
  rw [gammaOneDoubleCoset, dif_pos hdet]
  rfl

/-- The entries of `T_p`'s matrix: for `p ≠ 0`, `T_p` is the double coset operator of the matrix
`(1 0; 0 p)`, with `1` in the upper left and `p` in the lower right. -/
theorem gammaOneHeckeT_eq_gammaOneDoubleCoset_diag (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ}
    (hp : p ≠ 0) (h : Matrix.det !![(1 : ℚ), 0; 0, (p : ℚ)] ≠ 0) :
    gammaOneHeckeT N k p =
      gammaOneDoubleCoset N k (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℚ)] h) := by
  rw [gammaOneHeckeT_eq_gammaOneDoubleCoset, heckeDiag, dif_neg (by rwa [one_mul])]
  simp only [Nat.cast_one]

theorem gammaOneHeckeT_mem_gammaOneHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) : gammaOneHeckeT N k p ∈ gammaOneHeckeAlgebra N k :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨p, ⟨hp, hpN⟩, rfl⟩))

/-- `U_q ∈ 𝕋` for `q` prime, `q ∣ N`. -/
theorem gammaOneHeckeU_mem_gammaOneHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) {q : ℕ}
    (hq : q.Prime) (hqN : q ∣ N) : gammaOneHeckeU N k q ∈ gammaOneHeckeAlgebra N k :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨q, ⟨hq, hqN⟩, rfl⟩))

/-- The diamond operators lie in `𝕋`. -/
theorem diamondOfUnit_mem_gammaOneHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) (d : (ZMod N)ˣ) :
    diamondOfUnit k d ∈ gammaOneHeckeAlgebra N k :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨d, diamond_gamma1_eq_diamondOfUnit N k d⟩)

theorem gammaOneHeckeT_mem_gammaOneGoodHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) : gammaOneHeckeT N k p ∈ gammaOneGoodHeckeAlgebra N k :=
  Algebra.subset_adjoin (Set.mem_union_left _ ⟨p, ⟨hp, hpN⟩, rfl⟩)

/-- The diamond operators lie in `𝕋₀`. -/
theorem diamondOfUnit_mem_gammaOneGoodHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ)
    (d : (ZMod N)ˣ) : diamondOfUnit k d ∈ gammaOneGoodHeckeAlgebra N k :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨d, diamond_gamma1_eq_diamondOfUnit N k d⟩)

/-- `𝕋₀ ⊆ 𝕋`. -/
theorem gammaOneGoodHeckeAlgebra_le (N : ℕ) [NeZero N] (k : ℤ) :
    gammaOneGoodHeckeAlgebra N k ≤ gammaOneHeckeAlgebra N k := by
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · rintro _ ⟨p, ⟨hp, hpN⟩, rfl⟩
    exact gammaOneHeckeT_mem_gammaOneHeckeAlgebra N k hp hpN
  · rintro _ ⟨d, rfl⟩
    rw [diamond_gamma1_eq_diamondOfUnit]
    exact diamondOfUnit_mem_gammaOneHeckeAlgebra N k d

/-- Degenerate case: at level one there is no `U_q` and the diamond operators are trivial, so
`𝕋 = ℂ[T_p : p prime]`. -/
theorem gammaOneHeckeAlgebra_one (k : ℤ) :
    gammaOneHeckeAlgebra 1 k = Algebra.adjoin ℂ (gammaOneHeckeT 1 k '' {p | p.Prime}) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ((⟨p, ⟨hp, -⟩, rfl⟩ | ⟨q, ⟨hq, hq1⟩, rfl⟩) | ⟨d, rfl⟩)
    · exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
    · exact absurd (Nat.dvd_one.1 hq1) hq.ne_one
    · rw [diamond_gamma1_one_gammaOne]
      exact one_mem _
  · rintro _ ⟨p, hp, rfl⟩
    exact gammaOneHeckeT_mem_gammaOneHeckeAlgebra 1 k hp fun h ↦ hp.ne_one (Nat.dvd_one.1 h)

/-- Degenerate case: at level one no prime divides `N = 1`, so `𝕋₀ = 𝕋`. -/
theorem gammaOneGoodHeckeAlgebra_one (k : ℤ) :
    gammaOneGoodHeckeAlgebra 1 k = gammaOneHeckeAlgebra 1 k := by
  refine le_antisymm (gammaOneGoodHeckeAlgebra_le 1 k) (Algebra.adjoin_le ?_)
  rintro _ ((⟨p, ⟨hp, hp1⟩, rfl⟩ | ⟨q, ⟨hq, hq1⟩, rfl⟩) | ⟨d, rfl⟩)
  · exact gammaOneHeckeT_mem_gammaOneGoodHeckeAlgebra 1 k hp hp1
  · exact absurd (Nat.dvd_one.1 hq1) hq.ne_one
  · rw [diamond_gamma1_eq_diamondOfUnit]
    exact diamondOfUnit_mem_gammaOneGoodHeckeAlgebra 1 k d

/-- A subalgebra containing `T_p` and `⟨p⟩` (if `(p, N) = 1`), resp. `U_p` (otherwise),
contains every `T_{p^n}`. -/
theorem gammaOneHeckePrimePow_mem (N : ℕ) [NeZero N] (k : ℤ)
    (A : Subalgebra ℂ (Module.End ℂ (CuspForm (Gamma1 N) k))) (p : ℕ)
    (hT : ∀ h : p.Coprime N,
      gammaOneHeckeT N k p ∈ A ∧ diamondOfUnit k (ZMod.unitOfCoprime p h) ∈ A)
    (hU : ¬ p.Coprime N → gammaOneHeckeU N k p ∈ A) :
    ∀ n, gammaOneHeckePrimePow N k p n ∈ A
  | 0 => by
    simp only [gammaOneHeckePrimePow, gammaHHeckePrimePow]
    exact one_mem A
  | 1 => by
    simp only [gammaOneHeckePrimePow, gammaHHeckePrimePow]
    split_ifs with h
    · exact (hT h).1
    · exact hU h
  | n + 2 => by
    simp only [gammaOneHeckePrimePow, gammaHHeckePrimePow, diamond_gamma1_eq_diamondOfUnit]
    split_ifs with h
    · exact sub_mem (mul_mem (hT h).1 (gammaOneHeckePrimePow_mem N k A p hT hU (n + 1)))
        (Subalgebra.smul_mem A (mul_mem (hT h).2 (gammaOneHeckePrimePow_mem N k A p hT hU n)) _)
    · exact pow_mem (hU h) _

/-- A subalgebra containing every `T_{p^m}`, `p ∣ n` prime, contains `T_n`. -/
theorem gammaOneHecke_mem (N : ℕ) [NeZero N] (k : ℤ)
    (A : Subalgebra ℂ (Module.End ℂ (CuspForm (Gamma1 N) k))) (n : ℕ)
    (hA : ∀ p, p.Prime → p ∣ n → ∀ m, gammaOneHeckePrimePow N k p m ∈ A) :
    gammaOneHecke N k n ∈ A := by
  rw [gammaOneHecke, gammaHHecke]
  split_ifs with hn
  · exact zero_mem A
  · refine Subalgebra.list_prod_mem A fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [Finset.mem_sort] at hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    exact hA p hpp hpn _

/-- `T_{p^2} = T_p² - p^{k-1} ⟨p⟩` for `(p, N) = 1`. -/
theorem gammaOneHeckePrimePow_two (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ} (h : p.Coprime N) :
    gammaOneHeckePrimePow N k p 2 = gammaOneHeckeT N k p * gammaOneHeckeT N k p -
      (p : ℂ) ^ (k - 1) • diamondOfUnit k (ZMod.unitOfCoprime p h) := by
  simp only [gammaOneHeckePrimePow, gammaHHeckePrimePow, dif_pos h, if_pos h, mul_one,
    diamond_gamma1_eq_diamondOfUnit]
  rfl

/-- `T_{p^n} = U_p^n` when `p ∣ N`, i.e. `(p, N) ≠ 1`. -/
theorem gammaOneHeckePrimePow_of_not_coprime (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ}
    (h : ¬ p.Coprime N) (n : ℕ) : gammaOneHeckePrimePow N k p n = gammaOneHeckeU N k p ^ n := by
  rcases n with _ | _ | n
  · simp [gammaOneHeckePrimePow, gammaHHeckePrimePow]
  · simp [gammaOneHeckePrimePow, gammaHHeckePrimePow, gammaOneHeckeU, h]
  · simp [gammaOneHeckePrimePow, gammaHHeckePrimePow, gammaOneHeckeU, h]

/-- Every `T_{p^n}`, `p` prime, lies in `𝕋`. -/
theorem gammaOneHeckePrimePow_mem_gammaOneHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ}
    (hp : p.Prime) (n : ℕ) : gammaOneHeckePrimePow N k p n ∈ gammaOneHeckeAlgebra N k :=
  gammaOneHeckePrimePow_mem N k _ p
    (fun h ↦ ⟨gammaOneHeckeT_mem_gammaOneHeckeAlgebra N k hp (hp.coprime_iff_not_dvd.1 h),
      diamondOfUnit_mem_gammaOneHeckeAlgebra N k _⟩)
    (fun h ↦ gammaOneHeckeU_mem_gammaOneHeckeAlgebra N k hp
      (not_not.mp fun h' ↦ h (hp.coprime_iff_not_dvd.2 h'))) n

/-- Degenerate case: `T_0 = 0`. -/
theorem gammaOneHecke_zero (N : ℕ) [NeZero N] (k : ℤ) : gammaOneHecke N k 0 = 0 := by
  simp [gammaOneHecke, gammaHHecke]

/-- Degenerate case: `T_1 = 1`. -/
theorem gammaOneHecke_one (N : ℕ) [NeZero N] (k : ℤ) : gammaOneHecke N k 1 = 1 := by
  simp [gammaOneHecke, gammaHHecke]

/-- `T_{p^n}` (`n ≥ 1`) in the family `T_n` is the operator `T_{p^n}` of the recursion. -/
theorem gammaOneHecke_prime_pow (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : n ≠ 0) : gammaOneHecke N k (p ^ n) = gammaOneHeckePrimePow N k p n := by
  rw [gammaOneHecke, gammaHHecke, if_neg (pow_ne_zero n hp.ne_zero),
    Nat.primeFactors_prime_pow hn hp, Finset.sort_singleton, List.map_singleton,
    List.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
  rfl

/-- For `p ∣ N` prime, `T_p = U_p` in the family `T_n`. -/
theorem gammaOneHecke_prime_of_dvd (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) : gammaOneHecke N k p = gammaOneHeckeU N k p := by
  have h := gammaOneHecke_prime_pow N k hp one_ne_zero
  rw [pow_one] at h
  rw [h, gammaOneHeckePrimePow_of_not_coprime N k (fun hc ↦ hp.coprime_iff_not_dvd.1 hc hpN),
    pow_one]

/-- `U_p` is the double coset `[Γ₁(N) (1 0; 0 p) Γ₁(N)]` that defines `T_p`. -/
theorem gammaOneHeckeU_eq_gammaOneHeckeT (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ) :
    gammaOneHeckeU N k p = gammaOneHeckeT N k p :=
  rfl

/-- Degenerate case: `U_0` is the double coset of `heckeDiag 1 0 = 1`, the identity. -/
theorem gammaOneHeckeU_zero (N : ℕ) [NeZero N] (k : ℤ) : gammaOneHeckeU N k 0 = 1 := by
  rw [gammaOneHeckeU_eq_gammaOneHeckeT, gammaOneHeckeT_eq_gammaOneDoubleCoset,
    show heckeDiag 1 0 = 1 from dif_pos (mul_zero 1), gammaOneDoubleCoset_one]

/-- The entries of `U_p`'s matrix: for `p ≠ 0`, `U_p` is the double coset operator of
`(1 0; 0 p)`. -/
theorem gammaOneHeckeU_eq_gammaOneDoubleCoset_diag (N : ℕ) [NeZero N] (k : ℤ) {p : ℕ}
    (hp : p ≠ 0) (h : Matrix.det !![(1 : ℚ), 0; 0, (p : ℚ)] ≠ 0) :
    gammaOneHeckeU N k p =
      gammaOneDoubleCoset N k (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℚ)] h) := by
  rw [gammaOneHeckeU_eq_gammaOneHeckeT, gammaOneHeckeT_eq_gammaOneDoubleCoset_diag N k hp h]

/-- Every `T_n` lies in `𝕋`. -/
theorem gammaOneHecke_mem_gammaOneHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) (n : ℕ) :
    gammaOneHecke N k n ∈ gammaOneHeckeAlgebra N k :=
  gammaOneHecke_mem N k _ n fun _ hp _ m ↦ gammaOneHeckePrimePow_mem_gammaOneHeckeAlgebra N k hp m

/-- `T_n ∈ 𝕋₀` for `(n, N) = 1`. -/
theorem gammaOneHecke_mem_gammaOneGoodHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) {n : ℕ}
    (hn : n.Coprime N) : gammaOneHecke N k n ∈ gammaOneGoodHeckeAlgebra N k :=
  gammaOneHecke_mem N k _ n fun p hp hpn m ↦ gammaOneHeckePrimePow_mem N k _ p
    (fun h ↦ ⟨gammaOneHeckeT_mem_gammaOneGoodHeckeAlgebra N k hp (hp.coprime_iff_not_dvd.1 h),
      diamondOfUnit_mem_gammaOneGoodHeckeAlgebra N k _⟩)
    (fun h ↦ absurd (Nat.Coprime.coprime_dvd_left hpn hn) h) m

/-- Non-instance: `0` is not an eigenform. -/
theorem not_isGammaOneHeckeEigenform_zero (N : ℕ) [NeZero N] (k : ℤ) :
    ¬ IsGammaOneHeckeEigenform (0 : CuspForm (Gamma1 N) k) :=
  fun h ↦ h.1 rfl

/-- Degenerate case: in weight `k < 0`, `S_k(Γ₁(N)) = 0` has no eigenform. -/
theorem not_isGammaOneHeckeEigenform_of_neg (N : ℕ) [NeZero N] {k : ℤ} (hk : k < 0)
    (f : CuspForm (Gamma1 N) k) : ¬ IsGammaOneHeckeEigenform f := by
  refine fun h ↦ h.1 (CuspForm.ext fun τ ↦ ?_)
  have h0 := congrArg (fun g : ModularForm (Gamma1 N) k ↦ g τ)
    (ModularForm.isZero_of_neg_weight hk (ModularFormClass.modularForm f))
  exact h0

/-- An eigenform is an eigenvector of every `T_n`. -/
theorem IsGammaOneHeckeEigenform.exists_gammaOneHecke_eq_smul {N : ℕ} [NeZero N] {k : ℤ}
    {f : CuspForm (Gamma1 N) k} (hf : IsGammaOneHeckeEigenform f) (n : ℕ) :
    ∃ c : ℂ, gammaOneHecke N k n f = c • f := by
  obtain ⟨-, θ, hθ⟩ := hf
  exact ⟨θ ⟨_, gammaOneHecke_mem_gammaOneHeckeAlgebra N k n⟩,
    hθ ⟨_, gammaOneHecke_mem_gammaOneHeckeAlgebra N k n⟩⟩

end CuspForm
