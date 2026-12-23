import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.ModularForms.NormTrace

open scoped MatrixGroups ModularForm Pointwise Real

open UpperHalfPlane CongruenceSubgroup ConjAct

noncomputable section

namespace ModularForm

/-- `δ_t = (t 0; 0 1) ∈ GL(2, ℚ)`, `t ≥ 1`; `δ_t τ = tτ`, so `f(q) ↦ f(q^t)` is `f ↦ f ∘ δ_t`.
See more: Stein, *Modular Forms: A Computational Approach*, equation (9.2.1), p. 161.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
def degeneracyMatrix (t : ℕ+) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(t : ℚ), 0; 0, 1] (by
    rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero, PNat.ne_zero,
      not_false_eq_true])

/-- `f ↦ f ∣[k] g` for `g ∈ GL(2, ℝ)`, `det g > 0`, from `M_k(Γ)` to `M_k(Γ')` when
`Γ' ⊆ g⁻¹ Γ g` (a ℂ-linear map: `σ(g)` is the identity).
See more: Stein, *Modular Forms: A Computational Approach*, equation (9.2.1), p. 161.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
def slashLinear {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ'.HasDetOne] (k : ℤ)
    (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (h : Γ' ≤ toConjAct g⁻¹ • Γ) :
    ModularForm Γ k →ₗ[ℂ] ModularForm Γ' k where
  toFun f :=
    { toFun := ⇑f ∣[k] g
      slash_action_eq' γ hγ := (translate f g).slash_action_eq' γ (h hγ)
      holo' := (translate f g).holo'
      bdd_at_cusps' hc := (translate f g).bdd_at_cusps' (hc.mono h) }
  map_add' f f' := by
    ext z
    change (⇑(f + f') ∣[k] g) z = (⇑f ∣[k] g) z + (⇑f' ∣[k] g) z
    rw [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply]
  map_smul' c f := by
    ext z
    change (⇑(c • f) ∣[k] g) z = c • (⇑f ∣[k] g) z
    rw [FunLike.coe_smul, ModularForm.smul_slash]
    rw [Matrix.GeneralLinearGroup.val_det_apply] at hg
    simp only [σ, Matrix.GeneralLinearGroup.val_det_apply, hg, ↓reduceIte,
      ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul]

/-- The degeneracy map `α_t : M_k(Γ₁(M)) → M_k(Γ₁(N))`, `f(q) ↦ f(q^t)`, i.e.
`f ↦ t^{1-k} f ∣[k] δ_t = f(tτ)`, for `Mt ∣ N` (`M ∣ N`, `t ∣ N/M`). It maps cusp forms to cusp
forms and `M_k(M, ε′)` into `M_k(N, ε)` for `ε = ε′ ∘ ((ℤ/N)^× → (ℤ/M)^×)`.
See more: Stein, *Modular Forms: A Computational Approach*, equation (9.2.1), p. 161.
See more: Stein, *Modular Forms: A Computational Approach*, §8.6, unnumbered (setup for
Proposition 8.26), p. 142.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
def degeneracyAlpha (M N t : ℕ+) (ht : (M : ℕ) * t ∣ N) (k : ℤ) :
    ModularForm (Gamma1 M) k →ₗ[ℂ] ModularForm (Gamma1 N) k :=
  (t : ℂ) ^ (1 - k) • (slashLinear k ((degeneracyMatrix t).map (Rat.castHom ℝ))
    (by
      simp only [degeneracyMatrix, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
        Rat.coe_castHom, Matrix.det_fin_two, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Rat.cast_natCast,
        Matrix.cons_val_one, Rat.cast_one, mul_one, Rat.cast_zero, mul_zero, sub_zero,
        Nat.cast_pos, PNat.pos]) <| by
    refine Subgroup.map_le_iff_le_comap.2 fun γ hγ ↦ mem_conjGL.2 ?_
    obtain ⟨hγa, hγd, hγc⟩ := (Gamma1_mem _ γ).1 hγ
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγc
    obtain ⟨r, hr⟩ := ht
    have hN : ((N : ℕ) : ℤ) = M * t * r := by exact_mod_cast hr
    rw [hN] at hc
    have hMN : (M : ℕ) ∣ N := ⟨t * r, by rw [hr]; ring⟩
    have key : ∀ a : ℤ, (a : ZMod N) = 1 → (a : ZMod M) = 1 := fun a h ↦ by
      simpa only [map_intCast, ZMod.castHom_apply, ZMod.cast_one hMN] using
        congrArg (ZMod.castHom hMN (ZMod M)) h
    obtain ⟨γ', hγ'⟩ : ∃ γ' : SL(2, ℤ),
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, t * γ 0 1; M * r * c, γ 1 1] :=
      ⟨⟨!![γ 0 0, t * γ 0 1; M * r * c, γ 1 1], by
        have h1 := γ.det_coe; rw [Matrix.det_fin_two] at h1; rw [Matrix.det_fin_two_of]
        linear_combination h1 + γ 0 1 * hc⟩, rfl⟩
    refine ⟨γ', (Gamma1_mem _ γ').2 ⟨by
      simpa only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one] using key _ hγa, by
      simpa only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using key _ hγd, by
      simp only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast,
        CharP.cast_eq_zero, zero_mul]⟩, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [degeneracyMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, Units.val_mul,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, hγ',
        RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Matrix.mul_apply,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Rat.cast_natCast,
        Int.cast_mul, Int.cast_natCast, Rat.cast_zero, Rat.cast_one, mul_zero, mul_one, add_zero,
        zero_add, zero_mul, one_mul, hc] <;> ring)

/-- The degeneracy map `β_t : M_k(Γ₁(N)) → M_k(Γ₁(M))` in the direction opposite to `α_t`:
the trace `Σ_i (f ∣[k] δ_t⁻¹) ∣[k] γ_i` over `(δ_t Γ₁(N) δ_t⁻¹ ∩ Γ₁(M)) \ Γ₁(M)`; it is the
Petersson adjoint of `α_t` up to a positive scalar, and on `M_k(N, ε)` a positive multiple of
Stein's `Σ ε′(γ_i)^{-1} Tγ_i`, `T = (1 0; 0 t)`. Defined for all `t`; the sources take `Mt ∣ N`.
See more: Stein, *Modular Forms: A Computational Approach*, §9.2, p. 161, unnumbered.
See more: Stein, *Modular Forms: A Computational Approach*, §8.6, unnumbered (setup for
Proposition 8.26), p. 142.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-3. -/
def degeneracyBeta (M N t : ℕ+) (k : ℤ) :
    ModularForm (Gamma1 N) k →ₗ[ℂ] ModularForm (Gamma1 M) k :=
  haveI : (toConjAct ((degeneracyMatrix t).map (Rat.castHom ℝ))⁻¹⁻¹ •
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).IsFiniteRelIndex (Gamma1 M) := by
    rw [inv_inv]
    have := Subgroup.IsArithmetic.conj (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) (degeneracyMatrix t)
    exact ⟨(this.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable :
      Subgroup.Commensurable (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 𝒮ℒ).symm).1⟩
  { toFun f := ModularForm.trace _ (translate f ((degeneracyMatrix t).map (Rat.castHom ℝ))⁻¹)
    map_add' f f' := by
      ext z
      simp only [ModularForm.coe_trace, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        change ((⇑(f + f') ∣[k] (_ : GL (Fin 2) ℝ)) ∣[k] (_ : GL (Fin 2) ℝ)) z =
          ((⇑f ∣[k] (_ : GL (Fin 2) ℝ)) ∣[k] (_ : GL (Fin 2) ℝ)) z +
            ((⇑f' ∣[k] (_ : GL (Fin 2) ℝ)) ∣[k] (_ : GL (Fin 2) ℝ)) z
        simp only [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply]
    map_smul' c f := by
      ext z
      simp only [ModularForm.coe_trace, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        obtain ⟨_, γ, -, rfl⟩ := r
        change ((⇑(c • f) ∣[k] (_ : GL (Fin 2) ℝ)) ∣[k] (_ : GL (Fin 2) ℝ)) z =
          c • ((⇑f ∣[k] (_ : GL (Fin 2) ℝ)) ∣[k] (_ : GL (Fin 2) ℝ)) z
        simp only [degeneracyMatrix, FunLike.coe_smul, ModularForm.smul_slash, σ, map_inv,
          Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply,
          Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
          Rat.coe_castHom, Matrix.det_fin_two, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Rat.cast_natCast,
          Matrix.cons_val_one, Rat.cast_one, mul_one, Rat.cast_zero, mul_zero, sub_zero, inv_pos,
          Nat.cast_pos, PNat.pos, ↓reduceIte, ContinuousAlgEquiv.refl_apply,
          Matrix.SpecialLinearGroup.det_mapGL, inv_one, Units.val_one, zero_lt_one, Pi.smul_apply,
          smul_eq_mul] }

/-- The old subspace `S_k(Γ₁(N))^old`: the sum of the images `α_t(S_k(Γ₁(M)))` over the proper
divisors `M` of `N` and the divisors `t` of `N/M`. At level `N = 1` it is `0`.
See more: Stein, *Modular Forms: A Computational Approach*, §9.2, p. 162, unnumbered.
Catalogue: nt-def-old-subspace. -/
def oldSubspace (N : ℕ+) (k : ℤ) : Submodule ℂ (ModularForm (Gamma1 N) k) :=
  ⨆ (M : ℕ+) (t : ℕ+) (ht : (M : ℕ) * t ∣ N) (_ : M ≠ N),
    (cuspFormSubmodule (Gamma1 M) k).map (degeneracyAlpha M N t ht k)

/-- The new subspace `S_k(Γ₁(N))^new`: the cusp forms killed by every `β_t`, `M` a proper divisor
of `N`, `t ∣ N/M`. At level `N = 1` it is all of `S_k(SL(2, ℤ))`.
See more: Stein, *Modular Forms: A Computational Approach*, §9.2, p. 162, unnumbered.
Catalogue: nt-def-new-subspace-2. -/
def newSubspace (N : ℕ+) (k : ℤ) : Submodule ℂ (ModularForm (Gamma1 N) k) :=
  cuspFormSubmodule (Gamma1 N) k ⊓
    ⨅ (M : ℕ+) (t : ℕ+) (_ : (M : ℕ) * t ∣ N) (_ : M ≠ N),
      LinearMap.ker (degeneracyBeta M N t k)

/-- A newform of level `N` and weight `k`: an eigenform for the full Hecke algebra `𝕋` in
`S_k(Γ₁(N))^new` with `a₁ = 1`. Eigenforms for `𝕋` (which contains the diamond operators) are the
forms with a character `ε` that are eigenvectors of every `Tₙ = heckeOperatorChar ε k n`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 9.9, p. 164.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §1.7, p. 509.
Catalogue: nt-def-newform. -/
def IsNewform {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k) : Prop :=
  f ∈ newSubspace N k ∧ (∃ ε : DirichletCharacter ℂ N, f ∈ withCharacter N k ε ∧
    ∀ n : ℕ, ∃ c : ℂ, heckeOperatorChar ε k n ⇑f = c • ⇑f) ∧ (qExpansion 1 f).coeff 1 = 1

/-- `w_N = (0 -1; N 0) ∈ GL(2, ℚ)`, `det w_N = N`, `w_N τ = -1/(Nτ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.5, p. 183, unnumbered.
Catalogue: nt-def-atkin-lehner-involution-2. -/
def atkinLehnerMatrix (N : ℕ+) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; (N : ℚ), 0] (by
    rw [Matrix.det_fin_two_of]
    simp only [mul_zero, neg_mul, one_mul, sub_neg_eq_add, zero_add, ne_eq, Nat.cast_eq_zero,
      PNat.ne_zero, not_false_eq_true])

/-- The Atkin–Lehner (Fricke) involution on `M_k(Γ₁(N))`,
`W_N(f) = N^{(2-k)/2} f|[w_N]_k = N^{-k/2} τ^{-k} f(-1/(Nτ))` (positive root of `N` for odd `k`);
`W_N² = (-1)^k`. Defined for every `k ∈ ℤ`; the source takes `k ≥ 2`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.5, p. 183, unnumbered.
Catalogue: nt-def-atkin-lehner-involution-2. -/
def atkinLehner (N : ℕ+) (k : ℤ) : ModularForm (Gamma1 N) k →ₗ[ℂ] ModularForm (Gamma1 N) k :=
  (((N : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ) • (slashLinear k
    ((atkinLehnerMatrix N).map (Rat.castHom ℝ))
    (by
      simp only [atkinLehnerMatrix, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
        Rat.coe_castHom, Matrix.det_fin_two, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Rat.cast_zero,
        Matrix.cons_val_one, mul_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, neg_mul,
        one_mul, sub_neg_eq_add, zero_add, Nat.cast_pos, PNat.pos]) <| by
    refine Subgroup.map_le_iff_le_comap.2 fun γ hγ ↦ mem_conjGL.2 ?_
    obtain ⟨hγa, hγd, hγc⟩ := (Gamma1_mem _ γ).1 hγ
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγc
    obtain ⟨γ', hγ'⟩ : ∃ γ' : SL(2, ℤ),
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 1 1, -c; -(N * γ 0 1), γ 0 0] :=
      ⟨⟨!![γ 1 1, -c; -(N * γ 0 1), γ 0 0], by
        have h1 := γ.det_coe; rw [Matrix.det_fin_two] at h1; rw [Matrix.det_fin_two_of]
        linear_combination h1 + γ 0 1 * hc⟩, rfl⟩
    refine ⟨γ', (Gamma1_mem _ γ').2 ⟨by
      simpa only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one] using hγd, by
      simpa only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using hγa, by
      simp only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
        CharP.cast_eq_zero, zero_mul, neg_zero]⟩, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [atkinLehnerMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, Units.val_mul,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, hγ',
        RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Matrix.mul_apply,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Rat.cast_zero, Rat.cast_neg,
        Rat.cast_one, Rat.cast_natCast, Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_zero,
        mul_neg, mul_one, neg_mul, one_mul, zero_add, add_zero, zero_mul, neg_neg, neg_inj,
        hc] <;> ring)

/-- `V_f`: the span in `S_k(Γ₁(N))` of the Galois conjugates of `f`, the cusp forms `g` with
`aₙ(g) = τ(aₙ(f))` for all `n` and one automorphism `τ` of `ℂ` (for algebraic `aₙ(f)`, as for a
newform, these are the conjugates under `Gal(ℚ̄/ℚ)`). Defined for every `f`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.2, (10.2.1), p. 178.
Catalogue: nt-def-vf-the-span-of-the-galois-conjugates-of-a-newform. -/
def galoisConjugateSpan {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    Submodule ℂ (ModularForm (Gamma1 N) k) :=
  Submodule.span ℂ {g | g ∈ cuspFormSubmodule (Gamma1 N) k ∧
    ∃ τ : ℂ ≃+* ℂ, ∀ n, (qExpansion 1 g).coeff n = τ ((qExpansion 1 f).coeff n)}

end ModularForm

namespace LSeries

/-- The completed `L`-function `Λ(s) = N^{s/2} (2π)^{-s} Γ(s) L(s)` of an `L`-function `L` of
conductor `N` (Stein's `Λ(E, s)` for `L = L(E, s)`). At the poles of `Γ` Mathlib's `Γ` is `0`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.5.1, p. 185, unnumbered.
Catalogue: nt-def-root-number. -/
def completedOfConductor (N : ℕ+) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s * L s

/-- `ε ∈ {±1}` is the root number of `L` (conductor `N`): `Λ(s) = ε Λ(2 - s)`, for all `s` with
neither `s` nor `2 - s` a pole `0, -1, -2, …` of `Γ`. Unique unless `Λ = 0`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.5.1, p. 185, unnumbered.
Catalogue: nt-def-root-number. -/
def IsRootNumber (N : ℕ+) (L : ℂ → ℂ) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∀ s : ℂ, (∀ n : ℕ, s ≠ -n ∧ 2 - s ≠ -n) →
    completedOfConductor N L s = ε * completedOfConductor N L (2 - s)

end LSeries
