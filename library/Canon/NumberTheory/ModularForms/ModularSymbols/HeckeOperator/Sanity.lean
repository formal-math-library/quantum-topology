import Canon.NumberTheory.ModularForms.ModularSymbols.HeckeOperator

open Matrix MvPolynomial CongruenceSubgroup OnePoint ModularSymbols SubgroupModularSymbols
open scoped MatrixGroups TensorProduct

noncomputable section

namespace ModularSymbols.HeckeOperatorSanity

/-- `δ = (1 2; 3 4) ∈ GL(2, ℚ)`. -/
def delta : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 2; 3, 4] (by norm_num [det_fin_two_of])

/-- The scalar matrix `(2 0; 0 2) ∈ GL(2, ℚ)`. -/
def two : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 2] (by norm_num [det_fin_two_of])

/-- `X ∈ ℚ[X,Y]_1`. -/
def polyX : homogeneousSubmodule (Fin 2) ℚ (3 - 2) :=
  ⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℚ 0)⟩

/-- `Y ∈ ℚ[X,Y]_1`. -/
def polyY : homogeneousSubmodule (Fin 2) ℚ (3 - 2) :=
  ⟨X 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℚ 1)⟩

/-- The integral `X ∈ ℤ[X,Y]_1`. -/
def polyXInt : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
  ⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)⟩

/-- The source's example `Δ = Γ`, for `Γ = SL(2, ℤ)`: `(SL(2, ℤ), SL(2, ℤ))` is a Hecke pair.
Catalogue: nt-def-hecke-pair. -/
theorem isHeckePair_top :
    IsHeckePair ⊤ (Set.range (SpecialLinearGroup.mapGL ℚ : SL(2, ℤ) → GL (Fin 2) ℚ)) where
  finiteIndex := inferInstance
  mul_mem_left γ _ δ := by rintro ⟨g, rfl⟩; exact ⟨γ * g, map_mul _ _ _⟩
  mul_mem_right δ := by rintro ⟨g, rfl⟩ γ _; exact ⟨g * γ, map_mul _ _ _⟩
  finite_cosets := (Set.finite_singleton (Quotient.mk'' 1)).subset (by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact Quotient.sound' (QuotientGroup.rightRel_apply.2 ⟨g⁻¹, Subgroup.mem_top _, by simp⟩))

/-- Non-instance: `(SL(2, ℤ), {2})` is not a Hecke pair, since `T · 2 ∉ {2}` (`Γ Δ ≠ Δ`).
Catalogue: nt-def-hecke-pair. -/
theorem not_isHeckePair_top_two : ¬ IsHeckePair ⊤ {two} := fun h => by
  have e := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
    (Set.mem_singleton_iff.1 (h.mul_mem_left ModularGroup.T (Subgroup.mem_top _) two rfl))
  norm_num [two, ModularGroup.coe_T, SpecialLinearGroup.mapGL_coe_matrix, mul_apply,
    Fin.sum_univ_two] at e

/-- Every element of `SL(2, ℤ)` lies in `Γ₁(1)`. -/
theorem mem_gamma1_one (γ : SL(2, ℤ)) : γ ∈ Gamma1 1 :=
  (Gamma1_mem 1 γ).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Hermite reduction: an integer matrix of determinant `n > 0` is moved by `SL(2, ℤ)` on the
left to one with all entries in `[0, n]` (namely `(a b; 0 d)`, `a d = n`, `0 ≤ b < d`). -/
theorem exists_sl_mul_mem_Icc (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℤ) (hn : 0 < n)
    (hM : M.det = n) :
    ∃ γ : SL(2, ℤ), ∀ i j, ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) i j ∈ Set.Icc 0 n := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd (M 0 0) (M 1 0) : ℤ) := ⟨_, rfl⟩
  obtain ⟨x, y, hg⟩ : ∃ x y : ℤ, g = M 0 0 * x + M 1 0 * y :=
    ⟨_, _, hgdef.trans (Int.gcd_eq_gcd_ab _ _)⟩
  obtain ⟨a', ha'⟩ : g ∣ M 0 0 := hgdef ▸ Int.gcd_dvd_left _ _
  obtain ⟨c', hc'⟩ : g ∣ M 1 0 := hgdef ▸ Int.gcd_dvd_right _ _
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = n := by rw [← hM, det_fin_two]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha' hc'
    rw [ha', hc'] at hdet
    omega
  have hxy : x * a' + y * c' = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (x * a' + y * c') = (g * a') * x + (g * c') * y := by ring
      _ = g * 1 := by rw [← ha', ← hc', ← hg, mul_one]
  let γ₁ : SL(2, ℤ) := ⟨!![x, y; -c', a'], by rw [det_fin_two_of]; linarith⟩
  set P := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * M with hP
  have hP00 : P 0 0 = g := by
    simp [hP, γ₁, Fin.sum_univ_two, vecMul, dotProduct, hg]; ring
  have hP10 : P 1 0 = 0 := by
    simp [hP, γ₁, Fin.sum_univ_two, vecMul, dotProduct]; rw [ha', hc']; ring
  have hPdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = n := by
    rw [← det_fin_two, hP, det_mul, hM, γ₁.2, one_mul]
  rw [hP00, hP10, mul_zero, sub_zero] at hPdet
  have hgpos : 0 < g := lt_of_le_of_ne (hgdef ▸ Int.natCast_nonneg _) (Ne.symm hg0)
  have hD : 0 < P 1 1 := pos_of_mul_pos_right (hPdet ▸ hn) hgpos.le
  let γ₂ : SL(2, ℤ) := ⟨!![1, -(P 0 1 / P 1 1); 0, 1], by rw [det_fin_two_of]; ring⟩
  refine ⟨γ₂ * γ₁, fun i j => ?_⟩
  change ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) * γ₁ * M) i j ∈ _
  rw [Matrix.mul_assoc, ← hP]
  have hmod := Int.emod_def (P 0 1) (P 1 1)
  have h0 := Int.emod_nonneg (P 0 1) hD.ne'
  have h1 := Int.emod_lt_of_pos (P 0 1) hD
  refine Set.mem_Icc.2 ⟨?_, ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [γ₂, mul_apply, Fin.sum_univ_two, hP00, hP10] <;> nlinarith

/-- `Δ_n` of level `1` lies in `Γ₁(1)`-cosets of the finitely many integer matrices with entries
in `[0, n]`, so `Γ₁(1) \ Δ_n` is finite. -/
theorem finite_cosets_gamma1HeckeSetGL_one (n : ℕ) (hn : 0 < n) :
    (Quotient.mk'' '' gamma1HeckeSetGL 1 n :
      Set (Quotient (QuotientGroup.rightRel ((Gamma1 1).map (SpecialLinearGroup.mapGL ℚ))))).Finite
    := by
  let B : Set (Matrix (Fin 2) (Fin 2) ℤ) := {M | ∀ i j, M i j ∈ Set.Icc 0 (n : ℤ)}
  have hB : B.Finite :=
    (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc 0 (n : ℤ)).subset
      fun M hM i _ j _ => hM i j
  let B' : Set (GL (Fin 2) ℚ) :=
    Units.val ⁻¹' ((fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map (Int.cast : ℤ → ℚ)) '' B)
  have hB' : B'.Finite := (hB.image _).preimage Units.val_injective.injOn
  refine (hB'.image Quotient.mk'').subset ?_
  rintro _ ⟨δ, ⟨M, ⟨hdet, -, -⟩, hδ⟩, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_sl_mul_mem_Icc M n (by exact_mod_cast hn) hdet
  refine ⟨SpecialLinearGroup.mapGL ℚ γ * δ, ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) * M, hγ, ?_⟩, ?_⟩
  · change _ = _ * _
    rw [hδ]
    ext i j
    simp only [mul_apply, Fin.sum_univ_two, Matrix.map_apply, Int.cast_add, Int.cast_mul]
    rfl
  · refine Quotient.sound' (QuotientGroup.rightRel_apply.2 ⟨γ⁻¹, inv_mem (mem_gamma1_one γ), ?_⟩)
    simp [_root_.mul_inv_rev]

/-- Stein's Lemma 8.7 at level `1`: for `n ≥ 1`, `(Γ₁(1), Δ_n)` is a Hecke pair, `Δ_n` the
integer matrices of determinant `n` — the pair defining the classical `T_n` on `SL(2, ℤ)`. -/
theorem isHeckePair_gamma1_one (n : ℕ) (hn : 0 < n) :
    IsHeckePair (Gamma1 1) (gamma1HeckeSetGL 1 n) where
  finiteIndex := inferInstance
  mul_mem_left γ _ δ := by
    rintro ⟨M, ⟨hdet, -, -⟩, hδ⟩
    refine ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) * M, ⟨?_, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, ?_⟩
    · rw [det_mul, hdet, γ.2, one_mul]
    · rw [Units.val_mul, hδ]
      ext i j
      simp only [mul_apply, Fin.sum_univ_two, Matrix.map_apply, Int.cast_add, Int.cast_mul]
      rfl
  mul_mem_right δ := by
    rintro ⟨M, ⟨hdet, -, -⟩, hδ⟩ γ _
    refine ⟨M * (γ : Matrix (Fin 2) (Fin 2) ℤ), ⟨?_, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, ?_⟩
    · rw [det_mul, hdet, γ.2, mul_one]
    · rw [Units.val_mul, hδ]
      ext i j
      simp only [mul_apply, Fin.sum_univ_two, Matrix.map_apply, Int.cast_add, Int.cast_mul]
      rfl
  finite_cosets := finite_cosets_gamma1HeckeSetGL_one n hn

/-- The Hecke pair `(SL(2, ℤ), Δ_2)` = `(Γ₁(1), {integer matrices of determinant 2})` of the
classical Hecke operator `T_2` (three cosets `(2 0; 0 1)`, `(1 0; 0 2)`, `(1 1; 0 2)`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, Lemma 8.7, p. 128.
Catalogue: nt-def-hecke-pair. -/
theorem pairT2 : IsHeckePair (Gamma1 1) (gamma1HeckeSetGL 1 2) :=
  isHeckePair_gamma1_one 2 two_pos

/-- By the source formula, `(1 2; 3 4)` sends `X` to `d X - b Y = 4 X - 2 Y`.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
theorem glPolyRep_delta_X :
    ((glPolyRep ℚ (3 - 2) delta polyX : homogeneousSubmodule (Fin 2) ℚ (3 - 2)) :
      MvPolynomial (Fin 2) ℚ) = C 4 * X 0 + C (-2) * X 1 := by
  simp [glPolyRep, polyX, delta, adjugate_fin_two, Fin.sum_univ_two]

/-- From the source formula: `(1 2; 3 4)` sends `Y` to `-c X + a Y = -3 X + Y`.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
theorem glPolyRep_delta_Y :
    ((glPolyRep ℚ (3 - 2) delta polyY : homogeneousSubmodule (Fin 2) ℚ (3 - 2)) :
      MvPolynomial (Fin 2) ℚ) = C (-3) * X 0 + C 1 * X 1 := by
  simp [glPolyRep, polyY, delta, adjugate_fin_two, Fin.sum_univ_two]

/-- `(1 2; 3 4) (X {0, ∞}) = (4 X - 2 Y) {1/2, 1/3}` in `M_3 ⊗ ℚ`.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
theorem ratRep_delta :
    WeightModularSymbols.ratRep 3 delta (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      glPolyRep ℚ (3 - 2) delta polyX ⊗ₜ
        symbol ((1 / 2 : ℚ) : OnePoint ℚ) ((1 / 3 : ℚ) : OnePoint ℚ) := by
  have h0 : delta • ((0 : ℚ) : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
    rw [OnePoint.smul_some_eq_ite]; norm_num [delta]
  have h1 : delta • (∞ : OnePoint ℚ) = ((1 / 3 : ℚ) : OnePoint ℚ) := by
    rw [OnePoint.smul_infty_eq_ite]; norm_num [delta]
  change TensorProduct.AlgebraTensorModule.map _ _ (polyX ⊗ₜ _) = _
  rw [TensorProduct.AlgebraTensorModule.map_tmul]
  congr 1
  change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain (delta • ·)
    (Finsupp.single (((0 : ℚ) : OnePoint ℚ), ∞) (1 : ℤ)))) : ModularSymbols) = _
  rw [Finsupp.mapDomain_single, Prod.smul_mk, h0, h1]
  rfl

/-- Degenerate case: in weight `2` (degree `0`) `GL(2, ℚ)` acts trivially on the constants
`ℚ[X,Y]_0`, so `ratRep 2` reduces to the action on `M₂`.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
theorem glPolyRep_zero (g : GL (Fin 2) ℚ) : glPolyRep ℚ 0 g = 1 := by
  refine LinearMap.ext fun ⟨P, hP⟩ => Subtype.ext ?_
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hP
  obtain ⟨c, rfl⟩ := hP
  exact aeval_C _ c

/-- The base change `M_k → M_k ⊗ ℚ` intertwines the `SL(2, ℤ)`-action on `M_k` with the
`GL(2, ℚ)`-action through `SL(2, ℤ) → GL(2, ℚ)`: `(g x) ⊗ 1 = g (x ⊗ 1)`, the compatibility that
makes `toRatCoinvariants : M_k(Γ) → M_k(Γ; ℚ)` well defined.
Catalogue: nt-con-hecke-operator-10. -/
theorem toOverRat_rep (k : ℕ) (g : SL(2, ℤ)) (x : WeightModularSymbols k) :
    WeightModularSymbols.toOverRat k (WeightModularSymbols.rep k g x) =
      WeightModularSymbols.ratRep k (SpecialLinearGroup.mapGL ℚ g)
        (WeightModularSymbols.toOverRat k x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul P s =>
    have h1 (Q : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (t : ModularSymbols) :
        WeightModularSymbols.toOverRat k (Q ⊗ₜ t) = ⟨MvPolynomial.map (Int.castRingHom ℚ) Q,
          (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 Q.2).map _)⟩ ⊗ₜ t :=
      rfl
    have h2 : WeightModularSymbols.rep k g (P ⊗ₜ s) = polyRep ℤ (k - 2) g P ⊗ₜ
        glRep (SpecialLinearGroup.mapGL ℚ g) s :=
      rfl
    have h3 (h : GL (Fin 2) ℚ) (Q : homogeneousSubmodule (Fin 2) ℚ (k - 2)) (t : ModularSymbols) :
        WeightModularSymbols.ratRep k h (Q ⊗ₜ t) = glPolyRep ℚ (k - 2) h Q ⊗ₜ glRep h t :=
      rfl
    rw [h2, h1, h1, h3]
    congr 1
    apply Subtype.ext
    change MvPolynomial.map _ (aeval _ (P : MvPolynomial (Fin 2) ℤ)) =
      aeval _ (MvPolynomial.map _ _)
    rw [← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom (aeval _), ← RingHom.comp_apply,
      ← RingHom.comp_apply]
    congr 1
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp [adjugate_fin_two, Fin.sum_univ_two, SpecialLinearGroup.mapGL_coe_matrix]

/-- The base change `M_3 → M_3 ⊗ ℚ` sends the integral symbol `X {0, ∞}` to the rational
symbol `X {0, ∞}` (it is not the zero map and keeps the coefficients).
Catalogue: nt-con-hecke-operator-10. -/
theorem toOverRat_polyXInt :
    WeightModularSymbols.toOverRat 3 (polyXInt ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞ := by
  change TensorProduct.map _ _ (polyXInt ⊗ₜ _) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  exact Subtype.ext (map_X _ _)

/-- The comparison map `M_k(Γ) → M_k(Γ; ℚ)` on classes: the class of `x ∈ M_k` goes to the class of
its base change `x ∈ M_k ⊗ ℚ`.
Catalogue: nt-con-hecke-operator-10. -/
theorem toRatCoinvariants_mk (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (x : WeightModularSymbols k) :
    toRatCoinvariants k Γ (mk k Γ x) =
      Representation.Coinvariants.mk _ (WeightModularSymbols.toOverRat k x) :=
  rfl

/-- The easy half of `ℚ ⊗ M_k(Γ) ≅ M_k(Γ; ℚ)`: the `ℚ`-linear extension of `M_k(Γ) → M_k(Γ; ℚ)`
is surjective (every `P {α, β}` with `P` rational is a `ℚ`-combination of integral symbols).
Catalogue: nt-con-hecke-operator-10. -/
theorem overRing_toRatCoinvariants_surjective (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (OverRing.toRatCoinvariants k Γ) := by
  intro y
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  change Representation.Coinvariants.mk _ x ∈ LinearMap.range (OverRing.toRatCoinvariants k Γ)
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul P s =>
    have hmon (d : Fin 2 →₀ ℕ) (hd : d.degree = k - 2) (c : ℚ)
        (hm : monomial d c ∈ homogeneousSubmodule (Fin 2) ℚ (k - 2)) :
        Representation.Coinvariants.mk _
            ((⟨monomial d c, hm⟩ : homogeneousSubmodule (Fin 2) ℚ (k - 2)) ⊗ₜ[ℤ] s) ∈
          LinearMap.range (OverRing.toRatCoinvariants k Γ) := by
      let Q : homogeneousSubmodule (Fin 2) ℤ (k - 2) :=
        ⟨monomial d 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial 1 hd)⟩
      refine ⟨c ⊗ₜ mk k Γ (Q ⊗ₜ s), ?_⟩
      rw [OverRing.toRatCoinvariants, LinearMap.liftBaseChange_tmul, toRatCoinvariants_mk,
        ← LinearMap.map_smul]
      congr 1
      change c • (TensorProduct.map _ _ (Q ⊗ₜ s)) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.smul_tmul']
      congr 1
      refine Subtype.ext ?_
      change c • MvPolynomial.map (Int.castRingHom ℚ) (monomial d 1) = monomial d c
      rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
    have key : ∀ (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℚ), (∀ d ∈ S, d.degree = k - 2) →
        ∀ hS : ∑ d ∈ S, monomial d (c d) ∈ homogeneousSubmodule (Fin 2) ℚ (k - 2),
          Representation.Coinvariants.mk _
              ((⟨_, hS⟩ : homogeneousSubmodule (Fin 2) ℚ (k - 2)) ⊗ₜ[ℤ] s) ∈
            LinearMap.range (OverRing.toRatCoinvariants k Γ) := by
      intro S c
      induction S using Finset.cons_induction with
      | empty =>
        intro _ hS
        have : (⟨_, hS⟩ : homogeneousSubmodule (Fin 2) ℚ (k - 2)) = 0 :=
          Subtype.ext (by simp only [Finset.sum_empty, ZeroMemClass.coe_zero])
        rw [this, TensorProduct.zero_tmul, map_zero]
        exact zero_mem _
      | cons a S ha ih =>
        intro hdeg hS
        have h1 : monomial a (c a) ∈ homogeneousSubmodule (Fin 2) ℚ (k - 2) :=
          (mem_homogeneousSubmodule _ _).2
            (isHomogeneous_monomial _ (hdeg a (Finset.mem_cons_self a S)))
        have h2 : ∑ d ∈ S, monomial d (c d) ∈ homogeneousSubmodule (Fin 2) ℚ (k - 2) :=
          Submodule.sum_mem _ fun d hd => (mem_homogeneousSubmodule _ _).2
            (isHomogeneous_monomial _ (hdeg d (Finset.mem_cons_of_mem hd)))
        have : (⟨_, hS⟩ : homogeneousSubmodule (Fin 2) ℚ (k - 2)) = ⟨_, h1⟩ + ⟨_, h2⟩ :=
          Subtype.ext (Finset.sum_cons ha)
        rw [this, TensorProduct.add_tmul, map_add]
        exact add_mem (hmon a (hdeg a (Finset.mem_cons_self a S)) _ h1)
          (ih (fun d hd => hdeg d (Finset.mem_cons_of_mem hd)) h2)
    obtain ⟨P, hP⟩ := P
    have hP' := (mem_homogeneousSubmodule _ _).1 hP
    have hdeg : ∀ d ∈ P.support, d.degree = k - 2 := fun d hd => by
      by_contra hne
      exact (mem_support_iff.1 hd) (hP'.coeff_eq_zero hne)
    have hS : ∑ d ∈ P.support, monomial d (coeff d P) ∈ homogeneousSubmodule (Fin 2) ℚ (k - 2) :=
      P.as_sum ▸ hP
    have e : (⟨P, hP⟩ : homogeneousSubmodule (Fin 2) ℚ (k - 2)) = ⟨_, hS⟩ :=
      Subtype.ext P.as_sum
    rw [e]
    exact key _ _ hdeg hS

/-- `T_Δ = id` when `Γ \ Δ` is the single coset `Γ`. -/
theorem heckeOperator_eq_id_of (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (Δ : Set (GL (Fin 2) ℚ))
    (h : IsHeckePair Γ Δ) (hs : (Quotient.mk'' '' Δ :
      Set (Quotient (QuotientGroup.rightRel (Γ.map (SpecialLinearGroup.mapGL ℚ))))) =
        {Quotient.mk'' 1}) :
    heckeOperator k Γ Δ h = LinearMap.id := by
  have ht : h.finite_cosets.toFinset = {Quotient.mk'' 1} := by
    ext c; rw [Set.Finite.mem_toFinset, hs, Finset.mem_singleton, Set.mem_singleton_iff]
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun x => ?_)
  simp only [heckeOperator, LinearMap.comp_apply, Representation.Coinvariants.lift_mk, ht,
    Finset.sum_singleton, LinearMap.id_apply]
  show Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k 1 x) = _
  rw [map_one]
  rfl

/-- The source's example `Δ = Γ`: `T_Γ` is the identity of `M_k(Γ; ℚ)`.
Catalogue: nt-con-hecke-operator-10. -/
theorem heckeOperator_self (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (h : IsHeckePair Γ (Γ.map (SpecialLinearGroup.mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    heckeOperator k Γ _ h = LinearMap.id :=
  heckeOperator_eq_id_of k Γ _ h (by
    ext c; constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact Quotient.sound' (QuotientGroup.rightRel_apply.2 (by simpa using inv_mem hδ))
    · intro hc; rw [Set.mem_singleton_iff.1 hc]; exact ⟨1, one_mem _, rfl⟩)

/-- Degenerate case: the empty `Δ` gives the zero operator.
Catalogue: nt-con-hecke-operator-10. -/
theorem heckeOperator_empty (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (Δ : Set (GL (Fin 2) ℚ))
    (h : IsHeckePair Γ Δ) (hΔ : Δ = ∅) : heckeOperator k Γ Δ h = 0 := by
  have ht : h.finite_cosets.toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty, hΔ, Set.image_empty]
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun x => ?_)
  simp only [heckeOperator, LinearMap.comp_apply, Representation.Coinvariants.lift_mk, ht,
    Finset.sum_empty, LinearMap.zero_apply, LinearMap.zero_comp]

/-- The matrices `(1 r; 0 p)`, `r < p`, are pairwise distinct. -/
theorem heckeRepsPrime_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (fun r : ℕ => GeneralLinearGroup.mkOfDetNeZero
      !![1, (r : ℚ); 0, (p : ℚ)] (by simp [det_fin_two_of, hp.ne_zero])) := fun a b hab => by
  have := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hab
  simpa using this

/-- For `p ∤ N`, `R_p` has the `p + 1` elements of the `p + 1` index-`p` subgroups of `ℤ × ℤ`.
Catalogue: nt-def-hecke-operator-6. -/
theorem card_heckeRepsPrime_of_not_dvd (N p : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) :
    (heckeRepsPrime N p hp).card = p + 1 := by
  rw [heckeRepsPrime, if_neg hN, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
    (heckeRepsPrime_injective p hp), Finset.card_range, Finset.card_singleton]
  rw [Finset.disjoint_singleton_right, Finset.mem_image]
  rintro ⟨r, -, hr⟩
  have := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0) hr
  have h1 : ((1 : ℕ) : ℚ) = p := by simpa using this
  exact hp.one_lt.ne (by exact_mod_cast h1)

/-- For `p ∣ N`, `(p 0; 0 1)` is omitted and `R_p` has `p` elements.
Catalogue: nt-def-hecke-operator-6. -/
theorem card_heckeRepsPrime_of_dvd (N p : ℕ) (hp : p.Prime) (hN : p ∣ N) :
    (heckeRepsPrime N p hp).card = p := by
  rw [heckeRepsPrime, if_pos hN, Finset.union_empty, Finset.card_image_of_injective _
    (heckeRepsPrime_injective p hp), Finset.card_range]

/-- The defining formula of `T_p` on classes: `T_p (x) = ∑_{g ∈ R_p} g x`.
Catalogue: nt-def-hecke-operator-6. -/
theorem heckeOperatorPrime_mk (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N p : ℕ) (hp : p.Prime)
    (h : ∀ γ : Γ.map (SpecialLinearGroup.mapGL ℚ), (∑ g ∈ heckeRepsPrime N p hp,
      (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k Γ) ∘ₗ
        WeightModularSymbols.ratRep k g) ∘ₗ WeightModularSymbols.ratRep k (γ : GL (Fin 2) ℚ) =
      ∑ g ∈ heckeRepsPrime N p hp, (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k Γ)
        ∘ₗ WeightModularSymbols.ratRep k g)
    (x : WeightModularSymbols.OverRat k) :
    heckeOperatorPrime k Γ N p hp h (Representation.Coinvariants.mk _ x) =
      ∑ g ∈ heckeRepsPrime N p hp,
        Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k g x) := by
  change (∑ g ∈ heckeRepsPrime N p hp, _ ∘ₗ _) x = _
  rw [LinearMap.sum_apply]
  rfl

/-- The constant `1 ∈ ℚ[X,Y]_0`. -/
def one0 : homogeneousSubmodule (Fin 2) ℚ (2 - 2) :=
  ⟨1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_one _ _)⟩

/-- Test (§3.4.1): in weight `2` for `Γ₀(N)`, `T_p {α, β} = ∑_{r < p} (1 r; 0 p) {α, β}`
`+ [p ∤ N] (p 0; 0 1) {α, β}` on the generators `1 ⊗ {α, β}` of `M₂(Γ₀(N); ℚ)`.
Catalogue: nt-def-hecke-operator-6. -/
theorem test_Tp_weight_two (N p : ℕ) (hp : p.Prime)
    (h : ∀ γ : (Gamma0 N).map (SpecialLinearGroup.mapGL ℚ), (∑ g ∈ heckeRepsPrime N p hp,
      (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants 2 (Gamma0 N)) ∘ₗ
        WeightModularSymbols.ratRep 2 g) ∘ₗ WeightModularSymbols.ratRep 2 (γ : GL (Fin 2) ℚ) =
      ∑ g ∈ heckeRepsPrime N p hp,
        (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants 2 (Gamma0 N))
          ∘ₗ WeightModularSymbols.ratRep 2 g)
    (α β : OnePoint ℚ) :
    heckeOperatorPrime 2 (Gamma0 N) N p hp h
        (Representation.Coinvariants.mk _ (one0 ⊗ₜ symbol α β)) =
      ∑ g ∈ heckeRepsPrime N p hp,
        Representation.Coinvariants.mk _ (one0 ⊗ₜ symbol (g • α) (g • β)) := by
  rw [heckeOperatorPrime_mk]
  refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
  change TensorProduct.AlgebraTensorModule.map _ _ (one0 ⊗ₜ _) = _
  rw [TensorProduct.AlgebraTensorModule.map_tmul, glPolyRep_zero]
  congr 1
  change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain (g • ·)
    (Finsupp.single (α, β) (1 : ℤ)))) : ModularSymbols) = _
  rw [Finsupp.mapDomain_single, Prod.smul_mk]
  rfl

/-- Hermite form. An integer matrix of determinant `n > 0` is moved by `SL(2, ℤ)` on the
left to `(a b; 0 d)` with `a > 0`, `a d = n`, `0 ≤ b < d`. -/
theorem exists_sl_mul_eq_upper (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℤ) (hn : 0 < n)
    (hM : M.det = n) : ∃ γ : SL(2, ℤ), ∃ a b d : ℤ,
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = !![a, b; 0, d] ∧ 0 < a ∧ a * d = n ∧ 0 ≤ b ∧ b < d := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd (M 0 0) (M 1 0) : ℤ) := ⟨_, rfl⟩
  obtain ⟨x, y, hg⟩ : ∃ x y : ℤ, g = M 0 0 * x + M 1 0 * y :=
    ⟨_, _, hgdef.trans (Int.gcd_eq_gcd_ab _ _)⟩
  obtain ⟨a', ha'⟩ : g ∣ M 0 0 := hgdef ▸ Int.gcd_dvd_left _ _
  obtain ⟨c', hc'⟩ : g ∣ M 1 0 := hgdef ▸ Int.gcd_dvd_right _ _
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = n := by rw [← hM, det_fin_two]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha' hc'
    rw [ha', hc'] at hdet
    omega
  have hxy : x * a' + y * c' = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (x * a' + y * c') = (g * a') * x + (g * c') * y := by ring
      _ = g * 1 := by rw [← ha', ← hc', ← hg, mul_one]
  let γ₁ : SL(2, ℤ) := ⟨!![x, y; -c', a'], by rw [det_fin_two_of]; linarith⟩
  set P := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * M with hP
  have hP00 : P 0 0 = g := by
    simp [hP, γ₁, Fin.sum_univ_two, vecMul, dotProduct, hg]; ring
  have hP10 : P 1 0 = 0 := by
    simp [hP, γ₁, Fin.sum_univ_two, vecMul, dotProduct]; rw [ha', hc']; ring
  have hPdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = n := by
    rw [← det_fin_two, hP, det_mul, hM, γ₁.2, one_mul]
  rw [hP00, hP10, mul_zero, sub_zero] at hPdet
  have hgpos : 0 < g := lt_of_le_of_ne (hgdef ▸ Int.natCast_nonneg _) (Ne.symm hg0)
  have hD : 0 < P 1 1 := pos_of_mul_pos_right (hPdet ▸ hn) hgpos.le
  let γ₂ : SL(2, ℤ) := ⟨!![1, -(P 0 1 / P 1 1); 0, 1], by rw [det_fin_two_of]; ring⟩
  refine ⟨γ₂ * γ₁, g, P 0 1 % P 1 1, P 1 1, ?_, hgpos, hPdet, Int.emod_nonneg _ hD.ne',
    Int.emod_lt_of_pos _ hD⟩
  change (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) * γ₁ * M = _
  rw [Matrix.mul_assoc, ← hP]
  have hmod := Int.emod_def (P 0 1) (P 1 1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ₂, mul_apply, Fin.sum_univ_two, hP00, hP10, hmod]
  ring

/-- Two elements of `GL(2, ℚ)` lie in the same right coset of `Γ₁(1) = SL(2, ℤ)` iff
one is an `SL(2, ℤ)`-multiple of the other. -/
theorem mk_eq_mk_gamma1_one_iff (g₁ g₂ : GL (Fin 2) ℚ) :
    (Quotient.mk'' g₁ : Quotient (QuotientGroup.rightRel
      ((Gamma1 1).map (SpecialLinearGroup.mapGL ℚ)))) = Quotient.mk'' g₂ ↔
      ∃ γ : SL(2, ℤ), SpecialLinearGroup.mapGL ℚ γ * g₁ = g₂ := by
  rw [Quotient.eq'', QuotientGroup.rightRel_apply]
  constructor
  · rintro ⟨γ, -, hγ⟩
    exact ⟨γ, by rw [hγ, inv_mul_cancel_right]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ, mem_gamma1_one γ, by rw [mul_inv_cancel_right]⟩

/-- The entries of `γ g` for `γ ∈ SL(2, ℤ)`, `g ∈ GL(2, ℚ)`. -/
theorem mapGL_mul_apply (γ : SL(2, ℤ)) (g : GL (Fin 2) ℚ) (i j : Fin 2) :
    ((SpecialLinearGroup.mapGL ℚ γ * g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j =
      (γ i 0 : ℚ) * (g : Matrix (Fin 2) (Fin 2) ℚ) 0 j +
        (γ i 1 : ℚ) * (g : Matrix (Fin 2) (Fin 2) ℚ) 1 j := by
  simp [mul_apply, Fin.sum_univ_two, SpecialLinearGroup.mapGL_coe_matrix]

/-- At level `1`, `R_p` is a set of representatives of `SL(2, ℤ) \ Δ_p`, so the `R_p` sum
is `T_{Δ_p}` on classes. -/
theorem heckeRepsPrime_sum_eq (k p : ℕ) (hp : p.Prime) :
    ∑ g ∈ heckeRepsPrime 1 p hp,
      (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k (Gamma1 1)) ∘ₗ
        WeightModularSymbols.ratRep k g =
      heckeOperator k (Gamma1 1) (gamma1HeckeSetGL 1 p) (isHeckePair_gamma1_one p hp.pos) ∘ₗ
        Representation.Coinvariants.mk _ := by
  simp only [heckeOperator, Representation.Coinvariants.lift_comp_mk]
  have hp1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  have memR : ∀ g ∈ heckeRepsPrime 1 p hp, (∃ r < p, g = GeneralLinearGroup.mkOfDetNeZero
      !![1, (r : ℚ); 0, (p : ℚ)] (by simp [det_fin_two_of, hp.ne_zero])) ∨
      g = GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
        (by simp [det_fin_two_of, hp.ne_zero]) := by
    intro g hg
    rw [heckeRepsPrime, if_neg hp1, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton] at hg
    rcases hg with ⟨r, hr, rfl⟩ | rfl
    · exact Or.inl ⟨r, Finset.mem_range.1 hr, rfl⟩
    · exact Or.inr rfl
  refine Finset.sum_bij (fun g _ => Quotient.mk'' g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g hg
    refine (Set.Finite.mem_toFinset _).2 ⟨g, ?_, rfl⟩
    rcases memR g hg with ⟨r, -, rfl⟩ | rfl
    · refine ⟨!![1, (r : ℤ); 0, (p : ℤ)], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · refine ⟨!![(p : ℤ), 0; 0, 1], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro g₁ hg₁ g₂ hg₂ he
    obtain ⟨γ, hγ⟩ := (mk_eq_mk_gamma1_one_iff g₁ g₂).1 he
    have e := fun i j => congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) i j) hγ
    simp only [mapGL_mul_apply] at e
    rcases memR g₁ hg₁ with ⟨r, hr, rfl⟩ | rfl <;> rcases memR g₂ hg₂ with ⟨s, hs, rfl⟩ | rfl
    · have e00 := e 0 0
      have e01 := e 0 1
      simp at e00 e01
      rw [e00, Int.cast_one, one_mul] at e01
      have h : (s : ℤ) - r = γ 0 1 * p := by
        have : ((s : ℤ) : ℚ) - (r : ℤ) = ((γ 0 1 * p : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      have := Int.eq_zero_of_abs_lt_dvd ⟨γ 0 1, by rw [h, mul_comm]⟩
        (by rw [abs_lt]; constructor <;> omega : |(s : ℤ) - r| < p)
      have hrs : r = s := by omega
      rw [hrs]
    · have e11 := e 1 1
      have e10 := e 1 0
      simp at e10 e11
      rw [e10, Int.cast_zero, zero_mul, zero_add] at e11
      have : (γ 1 1 * p : ℤ) = 1 := by exact_mod_cast e11
      exact (hp1 (Int.natCast_dvd_natCast.1 ⟨γ 1 1, by push_cast; linarith⟩)).elim
    · have e00 := e 0 0
      simp at e00
      have : (γ 0 0 * p : ℤ) = 1 := by exact_mod_cast e00
      exact (hp1 (Int.natCast_dvd_natCast.1 ⟨γ 0 0, by push_cast; linarith⟩)).elim
    · rfl
  · intro c hc
    obtain ⟨δ, ⟨M, ⟨hdet, -, -⟩, hδ⟩, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
    obtain ⟨γ, a, b, d, hγ, ha, had, hb0, hbd⟩ :=
      exists_sl_mul_eq_upper M p (by exact_mod_cast hp.pos) hdet
    have hδγ : ∀ g : GL (Fin 2) ℚ, (g : Matrix (Fin 2) (Fin 2) ℚ) = !![a, b; 0, d].map Int.cast →
        (Quotient.mk'' g : Quotient (QuotientGroup.rightRel
          ((Gamma1 1).map (SpecialLinearGroup.mapGL ℚ)))) = Quotient.mk'' δ := by
      intro g hg
      refine (mk_eq_mk_gamma1_one_iff g δ).2 ⟨γ⁻¹, ?_⟩
      rw [map_inv, inv_mul_eq_iff_eq_mul]
      ext i j
      rw [hg, ← hγ, Units.val_mul, hδ]
      simp only [mul_apply, Fin.sum_univ_two, Matrix.map_apply, Int.cast_add, Int.cast_mul]
      rfl
    have hpa : a.natAbs = 1 ∨ a.natAbs = p := hp.eq_one_or_self_of_dvd _
      ⟨d.natAbs, by rw [← Int.natAbs_mul, had, Int.natAbs_natCast]⟩
    rcases hpa with h1 | h1
    · have ha1 : a = 1 := by omega
      subst ha1
      have hdp : d = p := by linarith
      subst hdp
      refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨b.toNat,
        Finset.mem_range.2 (by omega), rfl⟩), hδγ _ ?_⟩
      have hb' : ((b.toNat : ℕ) : ℚ) = (b : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hb0
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb']
    · have hap : a = p := by omega
      subst hap
      have hd1 : d = 1 := by
        have := hp.pos
        nlinarith
      subst hd1
      have hb : b = 0 := by omega
      subst hb
      refine ⟨_, Finset.mem_union_right _ (by rw [if_neg hp1]; exact Finset.mem_singleton_self _),
        hδγ _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The invariance hypothesis of `T_p` is satisfiable: it holds at level `1`,
`Γ = Γ₁(1) = SL(2, ℤ)`, for every prime `p`.
Catalogue: nt-def-hecke-operator-6. -/
theorem tpInvariance_gamma1_one (k p : ℕ) (hp : p.Prime) :
    ∀ γ : (Gamma1 1).map (SpecialLinearGroup.mapGL ℚ), (∑ g ∈ heckeRepsPrime 1 p hp,
      (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k (Gamma1 1)) ∘ₗ
        WeightModularSymbols.ratRep k g) ∘ₗ WeightModularSymbols.ratRep k (γ : GL (Fin 2) ℚ) =
      ∑ g ∈ heckeRepsPrime 1 p hp,
        (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k (Gamma1 1))
          ∘ₗ WeightModularSymbols.ratRep k g := fun γ => by
  rw [heckeRepsPrime_sum_eq, LinearMap.comp_assoc]
  congr 1
  exact LinearMap.ext fun x => Representation.Coinvariants.mk_self_apply _ γ x

/-- At level `1`, `T_p = ∑_{g ∈ R_p} g` is the double coset operator `T_{Δ_p}` of the Hecke pair
`(SL(2, ℤ), Δ_p)` (Lemma 8.7 with `N = 1`, `n = p`).
Catalogue: nt-def-hecke-operator-6. -/
theorem heckeOperatorPrime_gamma1_one (k p : ℕ) (hp : p.Prime) :
    heckeOperatorPrime k (Gamma1 1) 1 p hp (tpInvariance_gamma1_one k p hp) =
      heckeT k 1 p (isHeckePair_gamma1_one p hp.pos) :=
  Representation.Coinvariants.hom_ext (heckeRepsPrime_sum_eq k p hp)

/-- `(1 0; 0 n) ∈ Δ_n` for every `N`.
Catalogue: nt-con-the-set-delta-n-for-gamma1-n. -/
theorem diag_one_mem_gamma1HeckeSet (N n : ℕ) : !![1, 0; 0, (n : ℤ)] ∈ gamma1HeckeSet N n := by
  simp [gamma1HeckeSet, det_fin_two_of]

/-- Non-instance: `(2 0; 0 1) ∉ Δ_2` for `N = 5` (`a ≢ 1`).
Catalogue: nt-con-the-set-delta-n-for-gamma1-n. -/
theorem diag_two_not_mem_gamma1HeckeSet : !![2, 0; 0, 1] ∉ gamma1HeckeSet 5 2 := by
  simp +decide [gamma1HeckeSet]

/-- Non-instance: `(1 0; 1 2) ∉ Δ_2` for `N = 5` (`c ≢ 0`).
Catalogue: nt-con-the-set-delta-n-for-gamma1-n. -/
theorem lower_not_mem_gamma1HeckeSet : !![1, 0; 1, 2] ∉ gamma1HeckeSet 5 2 := by
  simp +decide [gamma1HeckeSet]

/-- Degenerate case: `Δ_0 ⊆ GL(2, ℚ)` is empty.
Catalogue: nt-con-the-set-delta-n-for-gamma1-n. -/
theorem gamma1HeckeSetGL_zero (N : ℕ) : gamma1HeckeSetGL N 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g ⟨M, hM, hg⟩ => g.det_ne_zero ?_
  rw [hg]
  simpa [hM.1] using ((Int.castRingHom ℚ).map_det M).symm

/-- Degenerate case: `T_0 = 0`.
Catalogue: nt-def-hecke-operator-5. -/
theorem heckeT_zero (k N : ℕ) (h : IsHeckePair (Gamma1 N) (gamma1HeckeSetGL N 0)) :
    heckeT k N 0 h = 0 :=
  heckeOperator_empty k _ _ h (gamma1HeckeSetGL_zero N)

/-- `Γ₁(N) \ Δ_1` is the single coset `Γ₁(N)`. -/
theorem gamma1HeckeSetGL_one_cosets (N : ℕ) : (Quotient.mk'' '' gamma1HeckeSetGL N 1 :
    Set (Quotient (QuotientGroup.rightRel ((Gamma1 N).map (SpecialLinearGroup.mapGL ℚ))))) =
      {Quotient.mk'' 1} := by
  ext c; constructor
  · rintro ⟨g, ⟨M, ⟨hdet, ha, hc⟩, hg⟩, rfl⟩
    have hdet' : M.det = 1 := by simpa using hdet
    let m : SL(2, ℤ) := ⟨M, hdet'⟩
    have hm : m ∈ Gamma1 N := by
      refine (Gamma1_mem N m).2 ⟨ha, ?_, hc⟩
      have := congrArg (Int.cast : ℤ → ZMod N) hdet'
      rw [det_fin_two] at this
      push_cast at this
      rw [ha, hc] at this
      show ((M 1 1 : ℤ) : ZMod N) = 1
      simpa using this
    have hgm : g = SpecialLinearGroup.mapGL ℚ m := by
      ext i j
      rw [hg]
      rfl
    refine Quotient.sound' (QuotientGroup.rightRel_apply.2 ⟨m⁻¹, inv_mem hm, ?_⟩)
    rw [hgm, map_inv, one_mul]
  · intro hc
    rw [Set.mem_singleton_iff.1 hc]
    refine ⟨1, ⟨1, ?_, (Matrix.map_one _ Int.cast_zero Int.cast_one).symm⟩, rfl⟩
    simp [gamma1HeckeSet]

/-- `T_1` is the identity of `M_k(Γ₁(N); ℚ)`.
Catalogue: nt-def-hecke-operator-5. -/
theorem heckeT_one (k N : ℕ) (h : IsHeckePair (Gamma1 N) (gamma1HeckeSetGL N 1)) :
    heckeT k N 1 h = LinearMap.id :=
  heckeOperator_eq_id_of k _ _ h (gamma1HeckeSetGL_one_cosets N)

/-- Each `T_n = T_{Γ Δ_n}`, `n ≥ 1`, lies in `𝕋`. -/
theorem heckeOperator_mem_heckeAlgebra (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N n : ℕ) (hn : 0 < n)
    (h : IsHeckePair Γ
      {g | ∃ γ ∈ Γ, ∃ δ ∈ gamma1HeckeSetGL N n, g = SpecialLinearGroup.mapGL ℚ γ * δ}) :
    heckeOperator k Γ _ h ∈ heckeAlgebra k Γ N :=
  Subring.subset_closure ⟨n, h, hn, rfl⟩

/-- `Γ₁(N) Δ_n = Δ_n`. -/
theorem gamma1_mul_gamma1HeckeSetGL (N n : ℕ) :
    {g | ∃ γ ∈ Gamma1 N, ∃ δ ∈ gamma1HeckeSetGL N n, g = SpecialLinearGroup.mapGL ℚ γ * δ} =
      gamma1HeckeSetGL N n := by
  ext g; constructor
  · rintro ⟨γ, hγ, δ, ⟨M, ⟨hdet, ha, hc⟩, hδ⟩, rfl⟩
    obtain ⟨h00, h11, h10⟩ := (Gamma1_mem N γ).1 hγ
    refine ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) * M, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [det_mul, hdet]; simp
    · simp only [mul_apply, Fin.sum_univ_two]; push_cast; rw [h00, ha, hc]; ring
    · simp only [mul_apply, Fin.sum_univ_two]; push_cast; rw [h10, h11, ha, hc]; ring
    · rw [Units.val_mul, hδ]
      ext i j
      simp only [mul_apply, Fin.sum_univ_two, Matrix.map_apply, Int.cast_add, Int.cast_mul]
      rfl
  · intro hg
    exact ⟨1, one_mem _, g, hg, by simp⟩

/-- The `T_n` of `Γ₁(N)` (`n ≥ 1`) lies in the Hecke algebra of `Γ₁(N)`.
Catalogue: nt-con-hecke-algebra. -/
theorem heckeT_mem_heckeAlgebra (k N n : ℕ) (hn : 0 < n)
    (h : IsHeckePair (Gamma1 N) (gamma1HeckeSetGL N n)) :
    heckeT k N n h ∈ heckeAlgebra k (Gamma1 N) N := by
  have key : ∀ (S : Set (GL (Fin 2) ℚ)) (_ : S = gamma1HeckeSetGL N n)
      (h' : IsHeckePair (Gamma1 N) S), heckeOperator k (Gamma1 N) S h' ∈
        heckeAlgebra k (Gamma1 N) N → heckeT k N n h ∈ heckeAlgebra k (Gamma1 N) N := by
    rintro _ rfl _ hm
    exact hm
  have hS := gamma1_mul_gamma1HeckeSetGL N n
  exact key _ hS _ (heckeOperator_mem_heckeAlgebra k _ N n hn (by rw [hS]; exact h))

/-- At level `1`, `𝕋 = ℤ[T_1, T_2, …]` with `T_n` the operators of the Hecke pairs
`(SL(2, ℤ), Δ_n)` (Lemma 8.7 at `N = 1`): the source's description of `𝕋` as a ring generated by
all the `T_n`.
Catalogue: nt-con-hecke-algebra. -/
theorem heckeAlgebra_gamma1_one (k : ℕ) :
    heckeAlgebra k (Gamma1 1) 1 = Subring.closure
      (Set.range fun n : ℕ => heckeT k 1 (n + 1) (isHeckePair_gamma1_one (n + 1) n.succ_pos)) := by
  refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_le.2 ?_)
  · rintro _ ⟨n, h, hn, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine Subring.subset_closure ⟨m, ?_⟩
    have key : ∀ (S : Set (GL (Fin 2) ℚ)) (_ : S = gamma1HeckeSetGL 1 (m + 1))
        (h' : IsHeckePair (Gamma1 1) S), heckeT k 1 (m + 1) (isHeckePair_gamma1_one (m + 1)
          m.succ_pos) = heckeOperator k (Gamma1 1) S h' := by
      rintro _ rfl _
      rfl
    exact key _ (gamma1_mul_gamma1HeckeSetGL 1 (m + 1)) h
  · rintro _ ⟨n, rfl⟩
    exact heckeT_mem_heckeAlgebra k 1 (n + 1) n.succ_pos _

/-- Degenerate case: for `Γ` of infinite index no `(Γ, Γ Δ_n)` is a Hecke pair, so `𝕋 = ℤ · 1`.
Catalogue: nt-con-hecke-algebra. -/
theorem heckeAlgebra_eq_bot_of_not_finiteIndex (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N : ℕ)
    (hΓ : ¬ Γ.FiniteIndex) : heckeAlgebra k Γ N = ⊥ := by
  rw [heckeAlgebra, ← Subring.closure_empty]
  congr 1
  exact Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => hΓ h.finiteIndex

/-- Basmaji's conclusion: if `Ψ` is injective and `Ψ(t) = ∑ a_j Ψ(t_j)`, then `t = ∑ a_j t_j` in
`𝕋`.
Catalogue: nt-con-basmaji-s-trick-for-computing-t-n-for-large-n. -/
theorem eq_sum_of_basmajiMap_eq_sum (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N r : ℕ)
    (x : Fin r → RatCoinvariants k Γ) (hΨ : Function.Injective (basmajiMap k Γ N x))
    {s : ℕ} (t : heckeAlgebra k Γ N) (T : Fin s → heckeAlgebra k Γ N) (a : Fin s → ℤ)
    (h : basmajiMap k Γ N x t = ∑ j, a j • basmajiMap k Γ N x (T j)) :
    t = ∑ j, a j • T j :=
  hΨ (h.trans (by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).symm))

/-- If the `x_i` span `M_k(Γ; ℚ)` then `Ψ` is injective.
Catalogue: nt-con-basmaji-s-trick-for-computing-t-n-for-large-n. -/
theorem basmajiMap_injective (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N r : ℕ)
    (x : Fin r → RatCoinvariants k Γ) (hx : Submodule.span ℚ (Set.range x) = ⊤) :
    Function.Injective (basmajiMap k Γ N x) := fun _ _ hst =>
  Subtype.ext (LinearMap.ext_on_range hx fun i => congrFun hst i)

/-- `Ψ(T_1) = (x_1, …, x_r)`: `Ψ` evaluates `t` at `x_i` in the `i`th slot (with `T_1 = id`).
Catalogue: nt-con-basmaji-s-trick-for-computing-t-n-for-large-n. -/
theorem basmajiMap_heckeT_one (k N r : ℕ) (x : Fin r → RatCoinvariants k (Gamma1 N))
    (h : IsHeckePair (Gamma1 N) (gamma1HeckeSetGL N 1))
    (hT : heckeT k N 1 h ∈ heckeAlgebra k (Gamma1 N) N) :
    basmajiMap k (Gamma1 N) N x ⟨heckeT k N 1 h, hT⟩ = x := by
  funext i
  change heckeT k N 1 h (x i) = x i
  rw [heckeT_one, LinearMap.id_apply]

end ModularSymbols.HeckeOperatorSanity
