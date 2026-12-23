import Canon.NumberTheory.ModularForms.ModularSymbols.WeightK

open Matrix MvPolynomial CongruenceSubgroup OnePoint ModularSymbols SubgroupModularSymbols
open scoped MatrixGroups TensorProduct

noncomputable section

namespace ModularSymbols.WeightKSanity

/-- Stein's example matrix `g = (1 2; -2 -3)` (§8.1). -/
def steinG : SL(2, ℤ) := ⟨!![1, 2; -2, -3], by norm_num [det_fin_two_of]⟩

/-- `X ∈ ℤ[X,Y]_1`. -/
def polyX : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
  ⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)⟩

/-- `X + Y ∈ ℤ[X,Y]_1`. -/
def polyXaddY : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
  ⟨X 0 + X 1, (mem_homogeneousSubmodule _ _).2 ((isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1))⟩

/-- `Y ∈ ℤ[X,Y]_1`. -/
def polyY : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
  ⟨X 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 1)⟩

/-- The monomial `X^i Y^{k-2-i} ∈ ℤ[X,Y]_{k-2}`, `i ≤ k - 2`. -/
def monomialXY (k : ℕ) (i : Fin (k - 1)) : homogeneousSubmodule (Fin 2) ℤ (k - 2) :=
  ⟨X 0 ^ (i : ℕ) * X 1 ^ (k - 2 - i), by
    have hi : (i : ℕ) + (k - 2 - i) = k - 2 := by have := i.isLt; omega
    exact (mem_homogeneousSubmodule _ _).2 (by
      simpa only [hi] using (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i).mul
        (isHomogeneous_X_pow (1 : Fin 2) (k - 2 - i)))⟩

/-- `SL(2, ℤ)` acts on `ℙ¹(ℚ)` through `GL(2, ℚ)`. -/
theorem sl_smul (γ : SL(2, ℤ)) (c : OnePoint ℚ) : γ • c = SpecialLinearGroup.mapGL ℚ γ • c := rfl

/-- `S • 0 = ∞` and `S • ∞ = 0`. -/
theorem cusp_S :
    ModularGroup.S • ((0 : ℚ) : OnePoint ℚ) = ∞ ∧
      ModularGroup.S • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  simp only [sl_smul, OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite]
  simp [SpecialLinearGroup.mapGL, ModularGroup.coe_S]

/-- `-1` fixes `0` and `∞`. -/
theorem cusp_neg_one :
    (-1 : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
      (-1 : SL(2, ℤ)) • (∞ : OnePoint ℚ) = ∞ := by
  simp only [sl_smul, OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite]
  simp [SpecialLinearGroup.mapGL, SpecialLinearGroup.coe_neg]

/-- Helper (weight 2): the 3-term relation in `M₂`. -/
theorem symbol_three_term (α β γ : OnePoint ℚ) :
    symbol α β + symbol β γ + symbol γ α = 0 := by
  have hg : Finsupp.single (α, β) (1 : ℤ) + Finsupp.single (β, γ) 1 + Finsupp.single (γ, α) 1 ∈
      threeTermRelations := Submodule.subset_span ⟨(α, β, γ), rfl⟩
  simp only [symbol, ← Submodule.Quotient.mk_add]
  rw [(Submodule.Quotient.mk_eq_zero _).2 hg, Submodule.Quotient.mk_zero]

/-- Helper (weight 2): `{α, α} = 0` in `M₂`. -/
theorem symbol_self (α : OnePoint ℚ) : symbol α α = 0 := by
  have hrel : (3 : ℤ) • Finsupp.single (α, α) (1 : ℤ) ∈ threeTermRelations := by
    have h : Finsupp.single (α, α) (1 : ℤ) + Finsupp.single (α, α) 1 + Finsupp.single (α, α) 1 ∈
        threeTermRelations := Submodule.subset_span ⟨(α, α, α), rfl⟩
    convert h using 1
    rw [← Finsupp.single_add, ← Finsupp.single_add, Finsupp.smul_single]
    norm_num
  rw [symbol, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  exact ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩,
    (Submodule.Quotient.mk_smul _ (3 : ℤ) _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hrel)⟩

/-- Helper (weight 2): `{β, α} = -{α, β}` in `M₂`. -/
theorem symbol_swap (α β : OnePoint ℚ) : symbol β α = -symbol α β := by
  have h := symbol_three_term α β α
  rw [symbol_self, add_zero] at h
  exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h)

/-- Helper (weight 2): `g {α, β} = {g α, g β}`. -/
theorem glRep_symbol (g : GL (Fin 2) ℚ) (α β : OnePoint ℚ) :
    glRep g (symbol α β) = symbol (g • α) (g • β) := by
  change (Submodule.Quotient.mk (Submodule.Quotient.mk
    (Finsupp.mapDomain (g • ·) (Finsupp.single (α, β) (1 : ℤ)))) : ModularSymbols) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- The matrix of `steinG`. -/
theorem steinG_coe : (steinG : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; -2, -3] := rfl

/-- Helper (weight 2): the symbols `{α, β}` span `M₂`. -/
theorem symbol_span :
    Submodule.span ℤ (Set.range fun x : OnePoint ℚ × OnePoint ℚ => symbol x.1 x.2) = ⊤ := by
  have hs : Function.Surjective ((Submodule.torsion ℤ _).mkQ ∘ₗ threeTermRelations.mkQ) :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := hs x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single p n =>
    rw [← Finsupp.smul_single_one, _root_.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- `ℤ[X,Y]_0 ≅ ℤ`, `P ↦` its constant term. -/
def degZeroEquiv : homogeneousSubmodule (Fin 2) ℤ (2 - 2) ≃ₗ[ℤ] ℤ where
  toFun P := coeff 0 (P : MvPolynomial (Fin 2) ℤ)
  invFun c := ⟨C c, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ c)⟩
  map_add' P Q := coeff_add 0 P.1 Q.1
  map_smul' a P := coeff_smul 0 a P.1
  left_inv P := Subtype.ext (totalDegree_eq_zero_iff_eq_C.1
    ((totalDegree_zero_iff_isHomogeneous _).2 ((mem_homogeneousSubmodule _ _).1 P.2))).symm
  right_inv c := coeff_zero_C c

/-- `SL(2, ℤ)` fixes `ℤ[X,Y]_0`. -/
theorem polyRep_degZero (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ (2 - 2)) :
    polyRep ℤ (2 - 2) g P = P := by
  apply Subtype.ext
  have hP : (P : MvPolynomial (Fin 2) ℤ) = C (coeff 0 (P : MvPolynomial (Fin 2) ℤ)) :=
    totalDegree_eq_zero_iff_eq_C.1
      ((totalDegree_zero_iff_isHomogeneous _).2 ((mem_homogeneousSubmodule _ _).1 P.2))
  change aeval _ (P : MvPolynomial (Fin 2) ℤ) = _
  rw [hP, aeval_C]
  rfl

/-- `M_2 = ℤ[X,Y]_0 ⊗ M₂ ≅ M₂`. -/
def weightTwoEquiv : WeightModularSymbols 2 ≃ₗ[ℤ] ModularSymbols :=
  (TensorProduct.congr degZeroEquiv (LinearEquiv.refl ℤ _)).trans (TensorProduct.lid ℤ _)

/-- `weightTwoEquiv` is `SL(2, ℤ)`-equivariant. -/
theorem weightTwoEquiv_rep (g : SL(2, ℤ)) (x : WeightModularSymbols 2) :
    weightTwoEquiv (WeightModularSymbols.rep 2 g x) =
      glRep (SpecialLinearGroup.mapGL ℚ g) (weightTwoEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul P m =>
    change weightTwoEquiv (polyRep ℤ (2 - 2) g P ⊗ₜ glRep (SpecialLinearGroup.mapGL ℚ g) m) = _
    rw [polyRep_degZero]
    change degZeroEquiv P • glRep (SpecialLinearGroup.mapGL ℚ g) m =
      glRep (SpecialLinearGroup.mapGL ℚ g) (degZeroEquiv P • m)
    rw [_root_.map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A linear equivalence of abelian groups carries torsion onto torsion. -/
theorem map_torsion_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃ₗ[ℤ] B) :
    (Submodule.torsion ℤ A).map (e : A →ₗ[ℤ] B) = Submodule.torsion ℤ B := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_torsion_iff, Submonoid.smul_def]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, rfl⟩
    exact ⟨a, by rw [LinearEquiv.coe_coe, ← map_zsmul, ha, map_zero]⟩
  · rintro ⟨a, ha⟩
    exact ⟨e.symm y, ⟨a, by rw [← map_zsmul, ha, map_zero]⟩, e.apply_symm_apply y⟩

/-- The coinvariants of `M_2` under `Γ₀(N)` are those of `M₂`. -/
def weightTwoCoinvariantsEquiv (N : ℕ) :
    Representation.Coinvariants ((WeightModularSymbols.rep 2).comp (Gamma0 N).subtype) ≃ₗ[ℤ]
      Representation.Coinvariants (gamma0Rep N) :=
  let f := LinearMap.intertwiningMap_of_isIntertwiningMap
    (weightTwoEquiv : WeightModularSymbols 2 →ₗ[ℤ] ModularSymbols)
    (ρ := (WeightModularSymbols.rep 2).comp (Gamma0 N).subtype) (σ := gamma0Rep N)
    fun g v => weightTwoEquiv_rep g v
  let f' := LinearMap.intertwiningMap_of_isIntertwiningMap
    (weightTwoEquiv.symm : ModularSymbols →ₗ[ℤ] WeightModularSymbols 2)
    (ρ := gamma0Rep N) (σ := (WeightModularSymbols.rep 2).comp (Gamma0 N).subtype)
    fun g v => weightTwoEquiv.injective (by
      change weightTwoEquiv (weightTwoEquiv.symm (gamma0Rep N g v)) =
        weightTwoEquiv (WeightModularSymbols.rep 2 (g : SL(2, ℤ)) (weightTwoEquiv.symm v))
      rw [weightTwoEquiv_rep, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl)
  LinearEquiv.ofLinearMap (Representation.Coinvariants.map _ _ f)
    (Representation.Coinvariants.map _ _ f')
    (Representation.Coinvariants.hom_ext (LinearMap.ext fun x => by
      change Representation.Coinvariants.mk _ (weightTwoEquiv (weightTwoEquiv.symm x)) = _
      rw [LinearEquiv.apply_symm_apply]; rfl))
    (Representation.Coinvariants.hom_ext (LinearMap.ext fun x => by
      change Representation.Coinvariants.mk _ (weightTwoEquiv.symm (weightTwoEquiv x)) = _
      rw [LinearEquiv.symm_apply_apply]; rfl))

/-- Two matrices of `SL(2, ℤ)` with the same bottom row mod `N` lie in the same right
coset of `Γ₁(N)`. -/
theorem mul_inv_mem_gamma1 {N : ℕ} (a b : SL(2, ℤ)) (hc : ((a 1 0 : ℤ) : ZMod N) = (b 1 0 : ℤ))
    (hd : ((a 1 1 : ℤ) : ZMod N) = (b 1 1 : ℤ)) : a * b⁻¹ ∈ Gamma1 N := by
  have da := congrArg (Int.cast : ℤ → ZMod N) a.det_coe
  have db := congrArg (Int.cast : ℤ → ZMod N) b.det_coe
  rw [det_fin_two] at da db
  push_cast at da db
  have h00 : ((a 0 0 : ℤ) : ZMod N) * (b 1 1 : ℤ) + ((a 0 1 : ℤ) : ZMod N) * -((b 1 0 : ℤ) : ZMod N)
      = 1 := by
    linear_combination da - ((a 0 0 : ℤ) : ZMod N) * hd + ((a 0 1 : ℤ) : ZMod N) * hc
  have h11 : ((a 1 0 : ℤ) : ZMod N) * -((b 0 1 : ℤ) : ZMod N) + ((a 1 1 : ℤ) : ZMod N) * (b 0 0 : ℤ)
      = 1 := by
    linear_combination db + ((b 0 0 : ℤ) : ZMod N) * hd - ((b 0 1 : ℤ) : ZMod N) * hc
  have h10 : ((a 1 0 : ℤ) : ZMod N) * (b 1 1 : ℤ) + ((a 1 1 : ℤ) : ZMod N) * -((b 1 0 : ℤ) : ZMod N)
      = 0 := by
    linear_combination ((b 1 1 : ℤ) : ZMod N) * hc - ((b 1 0 : ℤ) : ZMod N) * hd
  refine (Gamma1_mem N _).2 ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] using h00
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] using h11
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] using h10

/-- If `γ` has bottom row `(N, d)`, then `γ g` has bottom row `d` times that of `g`
mod `N`. -/
theorem bottomRow_mul {N : ℕ} (d : ℤ) (γ g : SL(2, ℤ)) (h0 : γ 1 0 = N) (h1 : γ 1 1 = d) :
    (((γ * g) 1 0 : ℤ) : ZMod N) = d * (g 1 0 : ℤ) ∧
      (((γ * g) 1 1 : ℤ) : ZMod N) = d * (g 1 1 : ℤ) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- Test (Stein §8.1, `g = (1 2; -2 -3)`): `g X = -3X - 2Y`, i.e. `(gP)(X, Y) = P(dX - bY, …)`.
Catches the transposed convention `P(gᵀ z)` (`X ↦ X - 2Y`) and `P(g z)`.
Catalogue: nt-con-left-action-of-g-on-z-x-y-k-2. -/
theorem polyRep_steinG_X :
    ((polyRep ℤ (3 - 2) steinG polyX : homogeneousSubmodule (Fin 2) ℤ (3 - 2)) :
      MvPolynomial (Fin 2) ℤ) = C (-3) * X 0 + C (-2) * X 1 := by
  change aeval _ (X 0) = _
  rw [aeval_X]
  simp [steinG]

/-- Degenerate: `-1 ∈ SL(2, ℤ)` acts on `ℤ[X,Y]_1` by `-1` (so odd weights die when `-1 ∈ G`).
Catches a trivial action.
Catalogue: nt-con-left-action-of-g-on-z-x-y-k-2. -/
theorem polyRep_neg_one_X : polyRep ℤ (3 - 2) (-1) polyX = -polyX := by
  apply Subtype.ext
  change aeval _ (X 0) = -X 0
  rw [aeval_X]
  simp [SpecialLinearGroup.coe_neg]

/-- Characterisation: `M_k` is generated by the `P {α, β}`. Catches a carrier with a factor other
than `M₂`.
Catalogue: nt-def-weight-k-modular-symbols. -/
theorem weightModularSymbols_span (k : ℕ) :
    Submodule.span ℤ (Set.range fun x : homogeneousSubmodule (Fin 2) ℤ (k - 2) × OnePoint ℚ ×
      OnePoint ℚ => (x.1 ⊗ₜ symbol x.2.1 x.2.2 : WeightModularSymbols k)) = ⊤ := by
  refine eq_top_iff.2 ((TensorProduct.span_tmul_eq_top ℤ (homogeneousSubmodule (Fin 2) ℤ (k - 2))
    ModularSymbols).symm.le.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨P, m, rfl⟩
  have hm : m ∈ Submodule.span ℤ (Set.range fun x : OnePoint ℚ × OnePoint ℚ => symbol x.1 x.2) :=
    symbol_span ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨α, β⟩, rfl⟩ := hx
    exact Submodule.subset_span ⟨(P, α, β), rfl⟩
  | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ a hx

/-- Degenerate weight: `M_2 = ℤ[X,Y]_0 ⊗ M₂ ≅ M₂` as `SL(2, ℤ)`-modules, through
`weightTwoEquiv` (`c ⊗ {α, β} ↦ c {α, β}`). A bare isomorphism of groups would hold at every
weight (`M₂` is free of countably infinite rank); equivariance fails at odd weight, where `-1`
acts by `-1`. Catches a carrier or action that is not `ℤ[X,Y]_0 ⊗ M₂` with `g ↦ g {α, β}`
at `k = 2`.
Catalogue: nt-def-weight-k-modular-symbols. -/
theorem exists_weightModularSymbols_two_equiv_rep :
    ∃ e : WeightModularSymbols 2 ≃ₗ[ℤ] ModularSymbols, ∀ (g : SL(2, ℤ))
      (x : WeightModularSymbols 2),
      e (WeightModularSymbols.rep 2 g x) = glRep (SpecialLinearGroup.mapGL ℚ g) (e x) :=
  ⟨weightTwoEquiv, weightTwoEquiv_rep⟩

/-- Characterisation: `g (P ⊗ {α, β}) = (g P) ⊗ {g α, g β}`. Catches an action on one factor only.
Catalogue: nt-con-left-action-of-g-on-m-k. -/
theorem rep_tmul_symbol (k : ℕ) (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (α β : OnePoint ℚ) :
    WeightModularSymbols.rep k g (P ⊗ₜ symbol α β) =
      polyRep ℤ (k - 2) g P ⊗ₜ symbol (g • α) (g • β) := by
  show polyRep ℤ (k - 2) g P ⊗ₜ glRep (SpecialLinearGroup.mapGL ℚ g) (symbol α β) = _
  exact congrArg (polyRep ℤ (k - 2) g P ⊗ₜ ·) (glRep_symbol _ α β)

/-- Degenerate: `-1` acts on `X {0, ∞} ∈ M₃` by `-1`. Catches a trivial polynomial action.
Catalogue: nt-con-left-action-of-g-on-m-k. -/
theorem rep_neg_one_polyX :
    WeightModularSymbols.rep 3 (-1) (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      -(polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) := by
  rw [rep_tmul_symbol, polyRep_neg_one_X, cusp_neg_one.1, cusp_neg_one.2, TensorProduct.neg_tmul]

/-- Test (Stein §8.1, p. 123, degree-one form): for `g = (1 2; -2 -3)`,
`g (X {0, 1/2}) = (-3X - 2Y) {-2/3, -5/8}`.
Catalogue: nt-con-left-action-of-g-on-m-k. -/
theorem rep_steinG_example :
    WeightModularSymbols.rep 3 steinG (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ)
      ((1 / 2 : ℚ) : OnePoint ℚ)) =
      ((-3 : ℤ) • polyX - (2 : ℤ) • polyY) ⊗ₜ symbol ((-2 / 3 : ℚ) : OnePoint ℚ)
        ((-5 / 8 : ℚ) : OnePoint ℚ) := by
  rw [rep_tmul_symbol]
  congr 1
  · apply Subtype.ext
    rw [polyRep_steinG_X]
    simp only [polyX, polyY, Submodule.coe_sub, Submodule.coe_smul, zsmul_eq_mul, C_neg,
      map_ofNat, Int.cast_ofNat]
    ring
  · congr 1
    · simp only [sl_smul, OnePoint.smul_some_eq_ite]
      simp [SpecialLinearGroup.mapGL, steinG_coe]
      norm_num
    · simp only [sl_smul, OnePoint.smul_some_eq_ite]
      simp [SpecialLinearGroup.mapGL, steinG_coe]
      norm_num

/-- Characterisation: `γ x = x` in `M_k(G)` for `γ ∈ G`.
Catalogue: nt-def-modular-symbols-3. -/
theorem mk_rep_of_mem (k : ℕ) (G : Subgroup SL(2, ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ G)
    (x : WeightModularSymbols k) :
    SubgroupModularSymbols.mk k G (WeightModularSymbols.rep k γ x) =
      SubgroupModularSymbols.mk k G x := by
  exact congrArg (Submodule.mkQ _) (Representation.Coinvariants.mk_self_apply
    ((WeightModularSymbols.rep k).comp G.subtype) ⟨γ, hγ⟩ x)

/-- Degenerate (odd weight): `X {0, ∞} = 0` in `M₃(Γ₀(N))`, since `-1 ∈ Γ₀(N)` gives `2 x = 0`
and `M_k(G)` is taken modulo torsion. Catches a definition that does not kill torsion.
Catalogue: nt-def-modular-symbols-3. -/
theorem mk_three_polyX_eq_zero (N : ℕ) :
    SubgroupModularSymbols.mk 3 (Gamma0 N) (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) = 0 := by
  have hm : (-1 : SL(2, ℤ)) ∈ Gamma0 N := Gamma0_mem.2 (by simp [SpecialLinearGroup.coe_neg])
  have h := Representation.Coinvariants.mk_self_apply
    ((WeightModularSymbols.rep 3).comp (Gamma0 N).subtype) ⟨-1, hm⟩
    (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)
  rw [show ((WeightModularSymbols.rep 3).comp (Gamma0 N).subtype) ⟨-1, hm⟩
      (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) = -(polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)
      from rep_neg_one_polyX, map_neg] at h
  show Submodule.Quotient.mk (Representation.Coinvariants.mk
    ((WeightModularSymbols.rep 3).comp (Gamma0 N).subtype)
    (polyX ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  exact ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩,
    (two_smul ℤ _).trans (neg_eq_iff_add_eq_zero.1 h)⟩

/-- Test (Stein, Def. 8.2 against Chapter 3): `M_2(Γ₀(N))` is the space `M₂(Γ₀(N))` of
weight-2 modular symbols of Chapter 3.
Catalogue: nt-def-modular-symbols-3. -/
theorem subgroupModularSymbols_two_gamma0_equiv (N : ℕ) :
    Nonempty (SubgroupModularSymbols 2 (Gamma0 N) ≃ₗ[ℤ] Gamma0ModularSymbols N) :=
  ⟨Submodule.Quotient.equiv _ _ (weightTwoCoinvariantsEquiv N)
    (map_torsion_linearEquiv (weightTwoCoinvariantsEquiv N))⟩

/-- Agreement: `M_k(G; ℤ) ≅ M_k(G)`. Catches a base change of the wrong group.
Catalogue: nt-def-modular-symbols-over-a-ring-m-k-g-r. -/
theorem overRing_int_equiv (k : ℕ) (G : Subgroup SL(2, ℤ)) :
    Nonempty (OverRing k G ℤ ≃ₗ[ℤ] SubgroupModularSymbols k G) :=
  ⟨TensorProduct.lid ℤ _⟩

/-- Degenerate: over the zero ring, `M_k(G; R) = 0`. Catches a definition ignoring `R`.
Catalogue: nt-def-modular-symbols-over-a-ring-m-k-g-r. -/
theorem overRing_subsingleton (k : ℕ) (G : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R]
    [Subsingleton R] : Subsingleton (OverRing k G R) :=
  Module.subsingleton R _

/-- Characterisation: `[P, γ g] = [P, g]` for `γ ∈ G`, so `[P, G g]` is well defined.
Catalogue: nt-def-manin-symbols-3. -/
theorem maninSymbol_mul_of_mem (k : ℕ) (G : Subgroup SL(2, ℤ)) {δ : SL(2, ℤ)} (hδ : δ ∈ G)
    (g : SL(2, ℤ)) : maninSymbol k G (δ * g) = maninSymbol k G g := by
  have hk : SubgroupModularSymbols.mk k G ∘ₗ WeightModularSymbols.rep k (δ * g) =
      SubgroupModularSymbols.mk k G ∘ₗ WeightModularSymbols.rep k g := LinearMap.ext fun x =>
    (congrArg (SubgroupModularSymbols.mk k G) (by rw [map_mul, Module.End.mul_apply] :
      WeightModularSymbols.rep k (δ * g) x =
        WeightModularSymbols.rep k δ (WeightModularSymbols.rep k g x))).trans
      (mk_rep_of_mem k G hδ _)
  exact congrArg (· ∘ₗ (TensorProduct.mk ℤ _ _).flip
    (ModularSymbols.symbol ((0 : ℚ) : OnePoint ℚ) ∞)) hk

/-- Characterisation (basepoint): `[P, 1] = P {0, ∞}`. Catches the basepoint `{∞, 0}` or `{1, ∞}`.
Catalogue: nt-def-manin-symbols-3. -/
theorem maninSymbol_one (k : ℕ) (G : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    maninSymbol k G 1 P = SubgroupModularSymbols.mk k G (P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) := by
  show SubgroupModularSymbols.mk k G
      (WeightModularSymbols.rep k 1 (P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) = _
  rw [map_one, Module.End.one_apply]

/-- Characterisation: the formal symbol `[P, G g]` evaluates to `g (P {0, ∞})`.
Catalogue: nt-def-manin-symbols-3. -/
theorem eval_tmul_single (k : ℕ) (G : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (g : SL(2, ℤ)) :
    ManinSymbols.eval k G (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1) = maninSymbol k G g P := by
  show (Finsupp.linearCombination ℤ (Quotient.lift (maninSymbol k G) _)
    (Finsupp.single (Quotient.mk'' g) 1)) P = _
  rw [Finsupp.linearCombination_single, one_smul]
  all_goals rfl

/-- `[X, G] T = [T⁻¹ X, G T] = [X + Y, G T]` for `T = (1 1; 0 1)`. Catches a right action
that ignores the polynomial, or moves it by `h` instead of `h⁻¹`.
Catalogue: nt-con-right-action-on-manin-symbols. -/
theorem rightRep_T (G : Subgroup SL(2, ℤ)) :
    ManinSymbols.rightRep 3 G (MulOpposite.op ModularGroup.T)
        (polyX ⊗ₜ Finsupp.single (Quotient.mk'' 1) 1) =
      polyXaddY ⊗ₜ Finsupp.single (Quotient.mk'' ModularGroup.T) 1 := by
  show polyRep ℤ (3 - 2) ModularGroup.T⁻¹ polyX ⊗ₜ Finsupp.lmapDomain ℤ ℤ
    (Quotient.map' (· * ModularGroup.T) _) (Finsupp.single (Quotient.mk'' 1) 1) = _
  congr 1
  · apply Subtype.ext
    change aeval _ (X 0) = X 0 + X 1
    rw [aeval_X]
    simp
  · simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Quotient.map'_mk'', one_mul]

/-- Characterisation (defining formula): `[P, G g] h = [h⁻¹ P, G g h]` for all `P`, `g`, `h`.
Catalogue: nt-con-right-action-on-manin-symbols. -/
theorem rightRep_tmul_single (k : ℕ) (G : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (g h : SL(2, ℤ)) :
    ManinSymbols.rightRep k G (MulOpposite.op h) (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1) =
      polyRep ℤ (k - 2) h⁻¹ P ⊗ₜ Finsupp.single (Quotient.mk'' (g * h)) 1 := by
  show _ ⊗ₜ Finsupp.lmapDomain ℤ ℤ _ _ = _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Quotient.map'_mk'']
  rfl

/-- The Manin relation `x + x σ = 0` after `eval` on a formal symbol `[P, G g]`. -/
theorem eval_add_rightRep_S_tmul_single (k : ℕ) (G : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (g : SL(2, ℤ)) :
    ManinSymbols.eval k G (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1 +
      ManinSymbols.rightRep k G (MulOpposite.op ModularGroup.S)
        (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1)) = 0 := by
  rw [rightRep_tmul_single, map_add, eval_tmul_single, eval_tmul_single]
  change SubgroupModularSymbols.mk k G (WeightModularSymbols.rep k g
      (P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) +
    SubgroupModularSymbols.mk k G (WeightModularSymbols.rep k (g * ModularGroup.S)
      (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) = 0
  have hP : polyRep ℤ (k - 2) ModularGroup.S (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P) = P := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hmul : WeightModularSymbols.rep k (g * ModularGroup.S)
      (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      WeightModularSymbols.rep k g (WeightModularSymbols.rep k ModularGroup.S
        (polyRep ℤ (k - 2) ModularGroup.S⁻¹ P ⊗ₜ symbol ((0 : ℚ) : OnePoint ℚ) ∞)) := by
    rw [map_mul, Module.End.mul_apply]
  have hsum : symbol ((0 : ℚ) : OnePoint ℚ) ∞ + symbol ∞ ((0 : ℚ) : OnePoint ℚ) = 0 := by
    have h := symbol_three_term ((0 : ℚ) : OnePoint ℚ) ∞ ((0 : ℚ) : OnePoint ℚ)
    rwa [symbol_self, add_zero] at h
  rw [hmul, rep_tmul_symbol k ModularGroup.S, hP, cusp_S.1, cusp_S.2]
  let L : ModularSymbols →ₗ[ℤ] SubgroupModularSymbols k G :=
    (SubgroupModularSymbols.mk k G ∘ₗ WeightModularSymbols.rep k g) ∘ₗ TensorProduct.mk ℤ _ _ P
  change L (symbol ((0 : ℚ) : OnePoint ℚ) ∞) + L (symbol ∞ ((0 : ℚ) : OnePoint ℚ)) = 0
  rw [← map_add, hsum, map_zero]

/-- Characterisation (Manin relation): `x + x σ = 0` in `M_k(G)` after `eval`, `σ = S`.
Catalogue: nt-con-right-action-on-manin-symbols. -/
theorem eval_add_rightRep_S (k : ℕ) (G : Subgroup SL(2, ℤ)) (x : ManinSymbols k G) :
    ManinSymbols.eval k G (x + ManinSymbols.rightRep k G (MulOpposite.op ModularGroup.S) x) =
      0 := by
  let R := ManinSymbols.rightRep k G (MulOpposite.op ModularGroup.S)
  have hΦ : ManinSymbols.eval k G + ManinSymbols.eval k G ∘ₗ R = 0 :=
    TensorProduct.ext' fun P f => by
      have hP : (ManinSymbols.eval k G + ManinSymbols.eval k G ∘ₗ R) ∘ₗ
          TensorProduct.mk ℤ _ _ P = 0 :=
        Finsupp.lhom_ext' fun q => LinearMap.ext_ring (by
          obtain ⟨g, rfl⟩ := Quotient.mk''_surjective q
          exact (map_add (ManinSymbols.eval k G) _ _).symm.trans
            (eval_add_rightRep_S_tmul_single k G P g))
      exact LinearMap.congr_fun hP f
  exact (map_add (ManinSymbols.eval k G) _ _).trans (LinearMap.congr_fun hΦ x)

/-- Characterisation: `(i, c, d) = [X^i Y^{k-2-i}, γ]` for EVERY `γ` with bottom row `(c, d)` mod
`N`. Catches swapped exponents and a symbol depending on more than the bottom row.
Catalogue: nt-def-manin-symbols-2. -/
theorem gamma1ManinSymbol_eq (k N : ℕ) (i : Fin (k - 1)) (γ : SL(2, ℤ))
    (h : ∃ γ' : SL(2, ℤ), ((γ' 1 0 : ℤ) : ZMod N) = (γ 1 0 : ℤ) ∧
      ((γ' 1 1 : ℤ) : ZMod N) = (γ 1 1 : ℤ)) :
    gamma1ManinSymbol k N i _ _ h = maninSymbol k (Gamma1 N) γ (monomialXY k i) := by
  have hmem := mul_inv_mem_gamma1 (N := N) γ h.choose h.choose_spec.1.symm h.choose_spec.2.symm
  rw [gamma1ManinSymbol, ← maninSymbol_mul_of_mem k (Gamma1 N) hmem h.choose,
    inv_mul_cancel_right]
  rfl

/-- Degenerate (level one): every `(i, c, d)` for `N = 1` is `[X^i Y^{k-2-i}, 1]`, i.e. the
symbol `(i, 0, 1)`. Catches swapped exponents at level one.
Catalogue: nt-def-manin-symbols-2. -/
theorem gamma1ManinSymbol_level_one (k : ℕ) (i : Fin (k - 1)) (c d : ZMod 1)
    (h : ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod 1) = c ∧ ((γ 1 1 : ℤ) : ZMod 1) = d) :
    gamma1ManinSymbol k 1 i c d h = maninSymbol k (Gamma1 1) 1 (monomialXY k i) := by
  obtain rfl : c = (((1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 1) := Subsingleton.elim _ _
  obtain rfl : d = (((1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod 1) := Subsingleton.elim _ _
  exact gamma1ManinSymbol_eq k 1 i 1 h

/-- Characterisation (Stein's formula): `⟨d⟩ [P, (u, v)] = [P, (du, dv)]`: `⟨d⟩` sends
`[P, Γ₁(N) g]` to `[P, Γ₁(N) g']` for every `g'` whose bottom row is `d` times that of `g` mod `N`.
Catches the operator acting on the other side (`G g γ`) or by `d⁻¹`.
Catalogue: nt-con-diamond-operator-2. -/
theorem diamond_tmul_single (k N : ℕ) (d : ℤ) (hd : IsCoprime d N)
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (g g' : SL(2, ℤ))
    (hc : ((g' 1 0 : ℤ) : ZMod N) = d * (g 1 0 : ℤ))
    (hd' : ((g' 1 1 : ℤ) : ZMod N) = d * (g 1 1 : ℤ)) :
    ManinSymbols.diamond k N d hd (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1) =
      P ⊗ₜ Finsupp.single (Quotient.mk'' g') 1 := by
  show P ⊗ₜ Finsupp.lmapDomain ℤ ℤ (Quotient.map' ((_ : SL(2, ℤ)) * ·) _)
    (Finsupp.single (Quotient.mk'' g) 1) = _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Quotient.map'_mk'']
  congr 2
  refine Quotient.sound' ((QuotientGroup.rightRel_apply (s := Gamma1 N)).2
    (mul_inv_mem_gamma1 g' _ ?_ ?_))
  · rw [hc]; exact (bottomRow_mul d _ g (by rfl) (by rfl)).1.symm
  · rw [hd']; exact (bottomRow_mul d _ g (by rfl) (by rfl)).2.symm

/-- Degenerate: `⟨1⟩` fixes every formal Manin symbol for `Γ₁(N)`.
Catalogue: nt-con-diamond-operator-2. -/
theorem diamond_one (k N : ℕ) (hd : IsCoprime (1 : ℤ) N)
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (g : SL(2, ℤ)) :
    ManinSymbols.diamond k N 1 hd (P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1) =
      P ⊗ₜ Finsupp.single (Quotient.mk'' g) 1 :=
  diamond_tmul_single k N 1 hd P g g (by simp) (by simp)

end ModularSymbols.WeightKSanity
