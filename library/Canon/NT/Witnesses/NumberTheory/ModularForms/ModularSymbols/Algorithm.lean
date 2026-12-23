import Canon.NumberTheory.ModularForms.ModularSymbols.Algorithm

open Matrix CongruenceSubgroup SubgroupModularSymbols ModularSymbols OnePoint MvPolynomial
open scoped MatrixGroups TensorProduct

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Algorithm

/-- `Γ₁(2)` inside `GL(2, ℚ)`. -/
abbrev G2 : Subgroup (GL (Fin 2) ℚ) := (Gamma1 2).map (SpecialLinearGroup.mapGL ℚ)

/-- `M₂(Γ₁(2); ℚ)`. -/
abbrev V2 : Type := RatCoinvariants 2 (Gamma1 2)

/-- The constant polynomial `1` in `ℚ[X, Y]_0`. -/
def one0 : homogeneousSubmodule (Fin 2) ℚ (2 - 2) :=
  ⟨1, (mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_one _ _)⟩

/-- The class `[1 ⊗ {α, β}] ∈ M₂(Γ₁(2); ℚ)`. -/
def s (α β : OnePoint ℚ) : V2 :=
  Representation.Coinvariants.mk _ (one0 ⊗ₜ symbol α β)

/-- The three-term relation in `M₂`. -/
theorem symbol_add (α β γ : OnePoint ℚ) : symbol α β + symbol β γ + symbol γ α = 0 := by
  have h : (Submodule.Quotient.mk (p := threeTermRelations) (Finsupp.single (α, β) 1 +
      Finsupp.single (β, γ) 1 + Finsupp.single (γ, α) 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(α, β, γ), rfl⟩)
  simp only [symbol, ← Submodule.Quotient.mk_add, h, Submodule.Quotient.mk_zero]

/-- The three-term relation in `M₂(Γ₁(2); ℚ)`. -/
theorem s_add (α β γ : OnePoint ℚ) : s α β + s β γ + s γ α = 0 := by
  simp only [s, ← map_add, ← TensorProduct.tmul_add, symbol_add, TensorProduct.tmul_zero,
    map_zero]

/-- `[{α, α}] = 0`. -/
theorem s_self (α : OnePoint ℚ) : s α α = 0 := by
  have h := s_add α α α
  have h3 : (3 : ℚ) • s α α = 0 := by rw [← h]; module
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- `[{β, α}] = -[{α, β}]`. -/
theorem s_swap (α β : OnePoint ℚ) : s β α = -s α β := by
  have h := s_add α β α
  rw [s_self, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `[{α, β}] = [{α, γ}] + [{γ, β}]`. -/
theorem s_trans (α β γ : OnePoint ℚ) : s α β = s α γ + s γ β := by
  have h := s_add α γ β
  rw [s_swap α β] at h
  linear_combination (norm := module) -h

/-- `g {α, β} = {g α, g β}`. -/
theorem glRep_symbol (g : GL (Fin 2) ℚ) (α β : OnePoint ℚ) :
    glRep g (symbol α β) = symbol (g • α) (g • β) := by
  simp only [glRep, symbol, Representation.quotient_apply, Submodule.mapQ_apply]
  erw [Representation.quotient_apply, Submodule.mapQ_apply]
  simp [Finsupp.mapDomain_single]

/-- `Γ₁(2)`-invariance: `[{γ α, γ β}] = [{α, β}]`. -/
theorem s_smul (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 2) (α β : OnePoint ℚ) :
    s (SpecialLinearGroup.mapGL ℚ γ • α) (SpecialLinearGroup.mapGL ℚ γ • β) = s α β := by
  have e := Representation.Coinvariants.mk_self_apply
    ((WeightModularSymbols.ratRep 2).comp G2.subtype) ⟨_, Subgroup.mem_map_of_mem _ hγ⟩
    (one0 ⊗ₜ symbol α β)
  rw [s, s, ← e]
  congr 1
  change _ = ModularSymbols.glPolyRep ℚ (2 - 2) (SpecialLinearGroup.mapGL ℚ γ) one0 ⊗ₜ
    glRep (SpecialLinearGroup.mapGL ℚ γ) (symbol α β)
  congr 1
  · exact Subtype.ext (map_one (MvPolynomial.aeval _)).symm
  · exact (glRep_symbol _ _ _).symm

/-- An element of `SL(2, ℤ)` with even lower-left entry lies in `Γ₁(2)`. -/
theorem mem_gamma1_two (γ : SL(2, ℤ)) (h : Even (γ 1 0)) : γ ∈ Gamma1 2 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [det_fin_two] at this
  have hodd : Odd (γ 0 0 * γ 1 1) := by
    obtain ⟨c, hc⟩ := h
    exact ⟨γ 0 1 * c, by rw [hc] at hdet; linarith⟩
  obtain ⟨ha, hd⟩ := Int.odd_mul.1 hodd
  exact (Gamma1_mem 2 γ).2 ⟨ZMod.intCast_eq_one_iff_odd.2 ha, ZMod.intCast_eq_one_iff_odd.2 hd,
    ZMod.intCast_eq_zero_iff_even.2 h⟩

/-- `γ ∞ = a / c` (`∞` if `c = 0`). -/
theorem smul_infty' (γ : SL(2, ℤ)) : SpecialLinearGroup.mapGL ℚ γ • (∞ : OnePoint ℚ) =
    if ((γ 1 0 : ℤ) : ℚ) = 0 then ∞ else (((γ 0 0 : ℚ) / (γ 1 0 : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [smul_infty_eq_ite]
  simp

/-- `γ r = (a r + b) / (c r + d)` (`∞` if `c r + d = 0`). -/
theorem smul_coe' (γ : SL(2, ℤ)) (r : ℚ) : SpecialLinearGroup.mapGL ℚ γ • (r : OnePoint ℚ) =
    if (γ 1 0 : ℚ) * r + (γ 1 1 : ℚ) = 0 then ∞ else
      ((((γ 0 0 : ℚ) * r + γ 0 1) / ((γ 1 0 : ℚ) * r + γ 1 1) : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]
  simp

/-- The generator `e = [{0, ∞}]` of `M₂(Γ₁(2); ℚ)`. -/
def e : V2 := s ((0 : ℚ) : OnePoint ℚ) ∞

/-- `[{∞, n}] = -e` for `n ∈ ℤ` (translate by `(1 n; 0 1) ∈ Γ₁(2)`). -/
theorem s_infty_int (n : ℤ) : s ∞ ((n : ℚ) : OnePoint ℚ) = -e := by
  let T : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [det_fin_two_of]⟩
  have h1 : SpecialLinearGroup.mapGL ℚ T • (∞ : OnePoint ℚ) = ∞ := by
    rw [smul_infty']; simp [T]
  have h2 : SpecialLinearGroup.mapGL ℚ T • ((0 : ℚ) : OnePoint ℚ) = ((n : ℚ) : OnePoint ℚ) := by
    rw [smul_coe']; simp [T]
  rw [← h1, ← h2, s_smul T (mem_gamma1_two T (by simp [T])), e, s_swap]

/-- Manin symbols: `[g {0, ∞}]` lies in `ℚ e` for every `g ∈ SL(2, ℤ)`. -/
theorem s_manin (g : SL(2, ℤ)) :
    s (SpecialLinearGroup.mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ))
      (SpecialLinearGroup.mapGL ℚ g • ∞) ∈ ℚ ∙ e := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [det_fin_two] at this
  have key (γ h : SL(2, ℤ)) (hh : Even (γ 1 0)) (hg : g = γ * h) :
      s (SpecialLinearGroup.mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ))
        (SpecialLinearGroup.mapGL ℚ g • ∞) =
      s (SpecialLinearGroup.mapGL ℚ h • ((0 : ℚ) : OnePoint ℚ))
        (SpecialLinearGroup.mapGL ℚ h • ∞) := by
    rw [hg, map_mul, mul_smul, mul_smul, s_smul _ (mem_gamma1_two _ hh)]
  rcases Int.even_or_odd (g 1 0) with hc | hc
  · rw [s_smul g (mem_gamma1_two g hc)]
    exact Submodule.mem_span_singleton_self _
  rcases Int.even_or_odd (g 1 1) with hd | hd
  · let S : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
    let γ : SL(2, ℤ) := ⟨!![-g 0 1, g 0 0; -g 1 1, g 1 0], by
      simp only [det_fin_two_of]; linarith⟩
    rw [key γ S (by simpa [γ] using hd.neg) (Subtype.ext (show (g : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-g 0 1, g 0 0; -g 1 1, g 1 0] * !![0, -1; 1, 0] by
        rw [mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp))]
    have h1 : SpecialLinearGroup.mapGL ℚ S • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
      rw [smul_infty']; simp [S]
    have h2 : SpecialLinearGroup.mapGL ℚ S • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
      rw [smul_coe']; simp [S]
    rw [h1, h2, s_swap]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · let U : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩
    let γ : SL(2, ℤ) := ⟨!![g 0 0 - g 0 1, g 0 1; g 1 0 - g 1 1, g 1 1], by
      simp only [det_fin_two_of]; linarith⟩
    rw [key γ U (by simpa [γ] using hc.sub_odd hd)
      (Subtype.ext (show (g : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g 0 0 - g 0 1, g 0 1; g 1 0 - g 1 1, g 1 1] * !![1, 0; 1, 1] by
        rw [mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp))]
    have h1 : SpecialLinearGroup.mapGL ℚ U • (∞ : OnePoint ℚ) = (((1 : ℤ) : ℚ) : OnePoint ℚ) := by
      rw [smul_infty']; simp [U]
    have h2 : SpecialLinearGroup.mapGL ℚ U • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
      rw [smul_coe']; simp [U]
    rw [h1, h2, s_trans _ _ ∞, s_infty_int, ← e, add_neg_cancel]
    exact Submodule.zero_mem _

/-- Manin's trick: `[{∞, r}] ∈ ℚ e`, by induction on the denominator of `r`. -/
theorem s_infty_rat (n : ℕ) : ∀ r : ℚ, r.den = n → s ∞ (r : OnePoint ℚ) ∈ ℚ ∙ e := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr
  by_cases h1 : r.den = 1
  · rw [← Rat.coe_int_num_of_den_eq_one h1, s_infty_int]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  set p : ℤ := r.num
  set q : ℤ := (r.den : ℤ) with hq
  have hq1 : 1 < q := by have := r.den_pos; omega
  have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
  obtain ⟨u, v, huv⟩ := hcop
  set q' : ℤ := u % q
  set p' : ℤ := -v - p * (u / q)
  have hdet : p * q' - p' * q = 1 := by
    simp only [q', p', Int.emod_def]; linear_combination huv
  have hq'0 : 0 ≤ q' := Int.emod_nonneg _ (by omega)
  have hq'q : q' < q := Int.emod_lt_of_pos _ (by omega)
  have hq'pos : 0 < q' := by
    rcases hq'0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hdet
      rcases le_or_gt 0 p' with h' | h' <;> nlinarith
  have hcop' : IsCoprime p' q' := ⟨-q, p, by linear_combination hdet⟩
  set r' : ℚ := (p' : ℚ) / (q' : ℚ)
  have hden' : ((r'.den : ℕ) : ℤ) = q' :=
    Rat.den_div_eq_of_coprime hq'pos (Int.isCoprime_iff_gcd_eq_one.1 hcop')
  rw [s_trans _ _ (r' : OnePoint ℚ)]
  refine Submodule.add_mem _ (ih r'.den (by omega) r' rfl) ?_
  let g : SL(2, ℤ) := ⟨!![p, p'; q, q'], by simp only [det_fin_two_of]; linarith⟩
  have h1 : SpecialLinearGroup.mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = (r' : OnePoint ℚ) := by
    rw [smul_coe']
    have : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'pos.ne'
    simp [g, this, r']
  have h2 : SpecialLinearGroup.mapGL ℚ g • (∞ : OnePoint ℚ) = (r : OnePoint ℚ) := by
    rw [smul_infty']
    simp only [g]
    simp [p, q, Rat.num_div_den]
  rw [← h1, ← h2]
  exact s_manin g

/-- Every `[{α, β}]` lies in `ℚ e`. -/
theorem s_mem (α β : OnePoint ℚ) : s α β ∈ ℚ ∙ e := by
  have hinf (γ : OnePoint ℚ) : s ∞ γ ∈ ℚ ∙ e := by
    induction γ using OnePoint.rec with
    | infty => rw [s_self]; exact Submodule.zero_mem _
    | coe r => exact s_infty_rat _ r rfl
  rw [s_trans _ _ ∞, s_swap]
  exact Submodule.add_mem _ (Submodule.neg_mem _ (hinf α)) (hinf β)

/-- `ℚ[X, Y]_0` is spanned by `1`. -/
theorem eq_smul_one0 (P : homogeneousSubmodule (Fin 2) ℚ (2 - 2)) :
    P = (P : MvPolynomial (Fin 2) ℚ).coeff 0 • one0 := by
  have h := totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 (((mem_homogeneousSubmodule _ _).1 P.2).totalDegree_le))
  refine Subtype.ext ?_
  change (P : MvPolynomial (Fin 2) ℚ) = (P : MvPolynomial (Fin 2) ℚ).coeff 0 • 1
  rw [smul_eq_C_mul, mul_one]
  exact h

/-- `M₂(Γ₁(2); ℚ) = ℚ e`. -/
theorem span_e : ℚ ∙ e = (⊤ : Submodule ℚ V2) := by
  suffices h : ∀ v : V2, v ∈ ℚ ∙ e from eq_top_iff.2 fun v _ => h v
  intro v
  induction v using Representation.Coinvariants.induction_on with
  | h x =>
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul P m =>
    rw [eq_smul_one0 P, ← TensorProduct.smul_tmul', _root_.map_smul]
    refine Submodule.smul_mem _ _ ?_
    induction m using Submodule.Quotient.induction_on with
    | H m =>
    induction m using Submodule.Quotient.induction_on with
    | H f =>
    induction f using Finsupp.induction_linear with
    | zero =>
      simp only [Submodule.Quotient.mk_zero, TensorProduct.tmul_zero, map_zero]
      exact Submodule.zero_mem _
    | add f f' hf hf' =>
      simp only [Submodule.Quotient.mk_add, TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ hf hf'
    | single a n =>
      have : Finsupp.single a n = n • Finsupp.single a (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, TensorProduct.tmul_smul,
        ← Int.cast_smul_eq_zsmul ℚ, _root_.map_smul]
      exact Submodule.smul_mem _ _ (s_mem a.1 a.2)

/-- The scalar by which an endomorphism of the line `M₂(Γ₁(2); ℚ)` acts. -/
def scalar (f : Module.End ℚ V2) : ℚ :=
  (Submodule.mem_span_singleton.1 (span_e ▸ Submodule.mem_top : f e ∈ ℚ ∙ e)).choose

/-- Every endomorphism of `M₂(Γ₁(2); ℚ)` is a scalar. -/
theorem eq_scalar (f : Module.End ℚ V2) : f = scalar f • LinearMap.id := by
  have hf : scalar f • e = f e :=
    (Submodule.mem_span_singleton.1 (span_e ▸ Submodule.mem_top : f e ∈ ℚ ∙ e)).choose_spec
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (span_e ▸ Submodule.mem_top : v ∈ ℚ ∙ e)
  rw [_root_.map_smul, ← hf, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]

/-- The indicator of the `Γ₀(2)`-cusp class of `∞`: `1` at `∞` and at `p/q` with `q` even. -/
def chi (α : OnePoint ℚ) : ℤ := Option.elim α 1 fun r => if Even r.den then 1 else 0

/-- `χ(∞) = 1`. -/
theorem chi_infty : chi ∞ = 1 := rfl

/-- `χ(r) = 1` iff the denominator of `r` is even. -/
theorem chi_coe (r : ℚ) : chi (r : OnePoint ℚ) = if Even r.den then 1 else 0 := rfl

/-- The denominator of `x / y` for coprime `x`, `y` is `|y|`. -/
theorem den_div_abs (x y : ℤ) (hy : y ≠ 0) (h : IsCoprime x y) :
    ((((x : ℚ) / y).den : ℕ) : ℤ) = |y| := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have e : (x : ℚ) / y = ((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ) := by push_cast; rw [neg_div_neg_eq]
    rw [e, Rat.den_div_eq_of_coprime (by omega) (Int.isCoprime_iff_gcd_eq_one.1 h.neg_neg),
      abs_of_neg hneg]
  · rw [Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_gcd_eq_one.1 h), abs_of_pos hpos]

/-- `χ` is `Γ₁(2)`-invariant: `Γ₀(2)` preserves the parity of denominators. -/
theorem chi_smul (γ : SL(2, ℤ)) (hγ : Even (γ 1 0)) (α : OnePoint ℚ) :
    chi (SpecialLinearGroup.mapGL ℚ γ • α) = chi α := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [det_fin_two] at this
  have hd : Odd (γ 1 1) := by
    obtain ⟨c, hc⟩ := hγ
    exact (Int.odd_mul.1 (⟨γ 0 1 * c, by rw [hc] at hdet; linear_combination hdet⟩ :
      Odd (γ 0 0 * γ 1 1))).2
  induction α using OnePoint.rec with
  | infty =>
    rw [smul_infty']
    split_ifs with hc
    · rfl
    · have hc' : γ 1 0 ≠ 0 := by exact_mod_cast hc
      rw [chi_coe, chi_infty, if_pos]
      have := den_div_abs (γ 0 0) (γ 1 0) hc' ⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩
      rw [← Int.even_coe_nat, this, even_abs]
      exact hγ
  | coe r =>
    set p := r.num
    set q : ℤ := (r.den : ℤ)
    have hq : (q : ℚ) ≠ 0 := by have := r.den_pos; exact_mod_cast (by omega : q ≠ 0)
    have hr : r = (p : ℚ) / q := (Rat.num_div_den r).symm
    set x := γ 0 0 * p + γ 0 1 * q
    set y := γ 1 0 * p + γ 1 1 * q
    have hy : (γ 1 0 : ℚ) * r + γ 1 1 = (y : ℚ) / q := by
      rw [hr]; push_cast [y]; field_simp
    have hx : (γ 0 0 : ℚ) * r + γ 0 1 = (x : ℚ) / q := by
      rw [hr]; push_cast [x]; field_simp
    have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
    have hxy : IsCoprime x y := by
      obtain ⟨u, v, huv⟩ := hcop
      exact ⟨u * γ 1 1 - v * γ 1 0, v * γ 0 0 - u * γ 0 1, by
        simp only [x, y]
        linear_combination (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * huv + hdet⟩
    have hpar : Even y ↔ Even q := by
      have h1 : Even (γ 1 0 * p) := hγ.mul_right p
      constructor
      · intro hy
        have h2 : Even (γ 1 1 * q) := by simpa [y] using hy.sub h1
        exact (Int.even_mul.1 h2).resolve_left (Int.not_even_iff_odd.2 hd)
      · intro hq
        simpa [y] using h1.add (hq.mul_left (γ 1 1))
    rw [smul_coe', hy, chi_coe]
    split_ifs with h0 h1 h1
    · rfl
    · exfalso
      have : y = 0 := by
        have := (div_eq_zero_iff.1 h0).resolve_right hq; exact_mod_cast this
      exact h1 ((Int.even_coe_nat _).1 (hpar.1 (by rw [this]; exact ⟨0, rfl⟩)))
    · have hy0 : y ≠ 0 := by intro h; apply h0; rw [h]; simp
      rw [hx, div_div_div_cancel_right₀ hq, chi_coe, if_pos]
      rw [← Int.even_coe_nat, den_div_abs x y hy0 hxy, even_abs]
      exact hpar.2 ((Int.even_coe_nat _).2 h1)
    · have hy0 : y ≠ 0 := by intro h; apply h0; rw [h]; simp
      rw [hx, div_div_div_cancel_right₀ hq, chi_coe, if_neg]
      rw [← Int.even_coe_nat, den_div_abs x y hy0 hxy, even_abs]
      exact fun h => h1 ((Int.even_coe_nat _).1 (hpar.1 h))

/-- `{α, β} ↦ χ(β) - χ(α)` on `M₂`. -/
def psi : ModularSymbols →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ chi ∘ₗ toBoundary

/-- `ψ {α, β} = χ(β) - χ(α)`. -/
theorem psi_symbol (α β : OnePoint ℚ) : psi (symbol α β) = chi β - chi α := by
  simp only [psi, toBoundary, symbol, LinearMap.comp_apply, Submodule.liftQ_apply]
  erw [Submodule.liftQ_apply]
  simp [Finsupp.linearCombination_single]

/-- `ψ` is `Γ₁(2)`-invariant. -/
theorem psi_glRep (γ : SL(2, ℤ)) (hγ : Even (γ 1 0)) (m : ModularSymbols) :
    psi (glRep (SpecialLinearGroup.mapGL ℚ γ) m) = psi m := by
  induction m using Submodule.Quotient.induction_on with
  | H m =>
  induction m using Submodule.Quotient.induction_on with
  | H f =>
  induction f using Finsupp.induction_linear with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | add f f' hf hf' => simp only [Submodule.Quotient.mk_add, map_add, hf, hf']
  | single a n =>
    have : Finsupp.single a n = n • Finsupp.single a (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, _root_.map_smul,
      _root_.map_smul, _root_.map_smul]
    change n • psi (glRep _ (symbol a.1 a.2)) = n • psi (symbol a.1 a.2)
    rw [glRep_symbol, psi_symbol, psi_symbol, chi_smul γ hγ, chi_smul γ hγ]

/-- `GL(2, ℚ)` fixes the constant `1 ∈ ℚ[X, Y]_0`. -/
theorem glPolyRep_one0 (g : GL (Fin 2) ℚ) : ModularSymbols.glPolyRep ℚ (2 - 2) g one0 = one0 :=
  Subtype.ext (map_one (MvPolynomial.aeval _))

/-- `P ⊗ m ↦ P(0) ψ(m)` on `M₂ ⊗ ℚ`. -/
def phi : WeightModularSymbols.OverRat 2 →ₗ[ℚ] ℚ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℚ _ ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ psi) ∘ₗ
      (MvPolynomial.lcoeff ℚ 0 ∘ₗ (homogeneousSubmodule (Fin 2) ℚ (2 - 2)).subtype))

/-- `φ (P ⊗ m) = P(0) ψ(m)`. -/
theorem phi_tmul (P : homogeneousSubmodule (Fin 2) ℚ (2 - 2)) (m : ModularSymbols) :
    phi (P ⊗ₜ m) = (P : MvPolynomial (Fin 2) ℚ).coeff 0 * (psi m : ℚ) := by
  simp [phi]

/-- `φ` is `Γ₁(2)`-invariant. -/
theorem phi_inv (g : G2) : phi ∘ₗ ((WeightModularSymbols.ratRep 2).comp G2.subtype) g = phi := by
  obtain ⟨γ, hγ, hg⟩ := Subgroup.mem_map.1 g.2
  have hc : Even (γ 1 0) := ZMod.intCast_eq_zero_iff_even.1 ((Gamma1_mem 2 γ).1 hγ).2.2
  refine TensorProduct.AlgebraTensorModule.ext fun P m => ?_
  change phi (ModularSymbols.glPolyRep ℚ (2 - 2) (g : GL (Fin 2) ℚ) P ⊗ₜ
    glRep (g : GL (Fin 2) ℚ) m) = phi (P ⊗ₜ m)
  rw [eq_smul_one0 P, _root_.map_smul, glPolyRep_one0, ← hg, phi_tmul, phi_tmul, psi_glRep γ hc]

/-- The functional `M₂(Γ₁(2); ℚ) → ℚ`, `[{α, β}] ↦ χ(β) - χ(α)`. -/
def phiBar : V2 →ₗ[ℚ] ℚ := Representation.Coinvariants.lift _ phi phi_inv

/-- `φ̄(e) = χ(∞) - χ(0) = 1`. -/
theorem phiBar_e : phiBar e = 1 := by
  simp only [phiBar, e, s, Representation.Coinvariants.lift_mk, phi_tmul, psi_symbol]
  simp [one0, chi_infty, chi_coe]

/-- `e = [{0, ∞}] ≠ 0` in `M₂(Γ₁(2); ℚ)`. -/
theorem e_ne_zero : e ≠ 0 := fun h => by simpa [h] using phiBar_e

/-- `M₂(Γ₁(2); ℚ)` is a line. -/
theorem finrank_V2 : Module.finrank ℚ V2 = 1 := by
  rw [← finrank_top, ← span_e, finrank_span_singleton e_ne_zero]

open scoped Classical in
/-- The Hecke operator `T_n = T_{Γ₁(2) Δ_n}` on `M₂(Γ₁(2); ℚ)` (`0` if `(Γ₁(2), Γ₁(2) Δ_n)` were
not a Hecke pair; it always is, Stein Lemma 8.7). -/
def heckeOp (n : ℕ+) : Module.End ℚ V2 :=
  if h : ModularSymbols.IsHeckePair (Gamma1 2) {g | ∃ γ ∈ Gamma1 2, ∃ δ ∈ gamma1HeckeSetGL 2 n,
      g = SpecialLinearGroup.mapGL ℚ γ * δ} then heckeOperator 2 (Gamma1 2) _ h else 0

/-- The Hecke action of `𝕋 = ℤ[T₁, T₂, …]` on `M₂(Γ₁(2); ℚ)`, weight `2`, level `2`: `T_n` acts as
the Hecke operator `T_{Γ₁(2) Δ_n}`. The space is the line `ℚ [{0, ∞}]` (`span_e`, `e_ne_zero`),
so the `T_n` commute and `𝕋 → End` is evaluation at their eigenvalues.
See more: Stein, *Modular Forms: A Computational Approach*, §10.6, p. 186, unnumbered.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
def heckeActionGamma1Two : HeckeAction 2 (Gamma1 2) 2 where
  toRingHom := (algebraMap ℚ (Module.End ℚ V2)).comp
    (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) fun n => scalar (heckeOp n))
  map_T n h := by
    simp only [RingHom.comp_apply, ModularForm.HeckeAlgebra.T, MvPolynomial.eval₂Hom_X',
      Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]
    rw [← eq_scalar, heckeOp, dif_pos h]

end NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Algorithm
