import Canon.NumberTheory.ModularForms.ModularSymbols.Pairing
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open Matrix MvPolynomial CongruenceSubgroup OnePoint
open scoped MatrixGroups TensorProduct ComplexConjugate UpperHalfPlane ModularForm

noncomputable section

namespace ModularSymbols.PairingSanity

/-- The class in `B_k(Γ)` of an element of `B_k`. -/
def mkB (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (x : WeightBoundarySymbols k) :
    SubgroupBoundarySymbols k Γ :=
  Submodule.Quotient.mk (Representation.Coinvariants.mk _ x)

/-- `X ∈ ℤ[X,Y]_1`. -/
def polyX : homogeneousSubmodule (Fin 2) ℤ (3 - 2) := ⟨X 0, isHomogeneous_X ℤ 0⟩

/-- `X - Y ∈ ℤ[X,Y]_1`. -/
def polyXsubY : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
  ⟨X 0 - X 1, (isHomogeneous_X ℤ 0).sub (isHomogeneous_X ℤ 1)⟩

/-- `1 ∈ ℤ[X,Y]_0`. -/
def polyOne : homogeneousSubmodule (Fin 2) ℤ (2 - 2) := ⟨1, isHomogeneous_one (Fin 2) ℤ⟩

/-- `Y^{k-2} ∈ ℤ[X,Y]_{k-2}`. -/
def polyY (k : ℕ) : homogeneousSubmodule (Fin 2) ℤ (k - 2) :=
  ⟨X 1 ^ (k - 2), isHomogeneous_X_pow (1 : Fin 2) (k - 2)⟩

/-- `bind₁ ![-X, -Y] P = (-1)ⁿ P` for `P` homogeneous of degree `n`. -/
theorem bind₁_neg_X {n : ℕ} {P : MvPolynomial (Fin 2) ℤ} (hP : P.IsHomogeneous n) :
    bind₁ ![-X 0, -X 1] P = (-1) ^ n * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := hP (mem_support_iff.mp hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at hd'
  rw [bind₁_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hd', pow_add, neg_pow (X 0 : MvPolynomial (Fin 2) ℤ),
    neg_pow (X 1 : MvPolynomial (Fin 2) ℤ)]
  ring

/-- `-1` acts on `ℤ[X,Y]_n` by `(-1)ⁿ`. -/
theorem polyRep_neg_one (n : ℕ) (P : homogeneousSubmodule (Fin 2) ℤ n) :
    ModularSymbols.polyRep ℤ n (-1) P = (-1 : ℤ) ^ n • P := by
  apply Subtype.ext
  simp [ModularSymbols.polyRep, Representation.subrepresentation]
  exact bind₁_neg_X ((mem_homogeneousSubmodule _ _).mp P.2)

/-- `SL(2, ℤ)` acts trivially on `ℤ[X,Y]_0`. -/
theorem polyRep_zero (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ 0) :
    ModularSymbols.polyRep ℤ 0 g P = P := by
  obtain ⟨P, hP⟩ := P
  apply Subtype.ext
  change aeval _ P = P
  rw [(mem_homogeneousSubmodule _ _).1 hP |>.totalDegree_le |> fun h =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h), aeval_C]
  rfl

/-- `-1 ∈ SL(2, ℤ)` fixes every cusp. -/
theorem neg_one_smul_cusp (α : OnePoint ℚ) :
    SpecialLinearGroup.mapGL ℚ (-1 : SL(2, ℤ)) • α = α := by
  cases α with
  | infty => simp [OnePoint.smul_infty_eq_ite]
  | coe t => simp [OnePoint.smul_some_eq_ite]

/-- In `B_3`, `T = (1 1; 0 1)` sends `X {0}` to `(X - Y) {1}`: `T` acts on both factors, on
polynomials through `T⁻¹` (`(g P)(X, Y) = P(dX - bY, -cX + aY)`).
Catalogue: nt-def-weight-k-boundary-symbols-b-k. -/
theorem rep_T_X_zero : WeightBoundarySymbols.rep 3 ModularGroup.T
    (polyX ⊗ₜ Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1) =
      polyXsubY ⊗ₜ Finsupp.single ((1 : ℚ) : OnePoint ℚ) 1 := by
  change ModularSymbols.polyRep ℤ (3 - 2) ModularGroup.T polyX ⊗ₜ
    Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ ModularGroup.T • ·)
      (Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1) = _
  rw [Finsupp.mapDomain_single]
  congr 1
  · apply Subtype.ext
    change aeval _ (X 0 : MvPolynomial (Fin 2) ℤ) = X 0 - X 1
    simp [ModularGroup.coe_T, sub_eq_add_neg]
  · congr 1
    rw [OnePoint.smul_some_eq_ite]
    simp [ModularGroup.coe_T]

/-- The central element `-1` fixes every cusp and acts on `ℤ[X,Y]_{k-2}` by `(-1)^{k-2}`, so it acts
on `B_k` by `(-1)^{k-2}`.
Catalogue: nt-def-weight-k-boundary-symbols-b-k. -/
theorem rep_neg_one (k : ℕ) (x : WeightBoundarySymbols k) :
    WeightBoundarySymbols.rep k (-1) x = (-1 : ℤ) ^ (k - 2) • x := by
  have hid : (SpecialLinearGroup.mapGL ℚ (-1 : SL(2, ℤ)) • · : OnePoint ℚ → OnePoint ℚ) = id :=
    funext neg_one_smul_cusp
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul P y =>
    change ModularSymbols.polyRep ℤ (k - 2) (-1) P ⊗ₜ
      Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ (-1 : SL(2, ℤ)) • ·) y = _
    rw [polyRep_neg_one, hid, Finsupp.mapDomain_id, TensorProduct.smul_tmul']

/-- In weight `2` the polynomial factor is trivial: `g (1 {α}) = 1 {g α}`.
Catalogue: nt-def-weight-k-boundary-symbols-b-k. -/
theorem rep_two_tmul_single (g : SL(2, ℤ)) (α : OnePoint ℚ) :
    WeightBoundarySymbols.rep 2 g (polyOne ⊗ₜ Finsupp.single α 1) =
      polyOne ⊗ₜ Finsupp.single (SpecialLinearGroup.mapGL ℚ g • α) 1 := by
  change ModularSymbols.polyRep ℤ (2 - 2) g polyOne ⊗ₜ
    Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ g • ·) (Finsupp.single α 1) = _
  rw [Finsupp.mapDomain_single, polyRep_zero]

/-- `B_k(Γ)` is torsion-free.
Catalogue: nt-def-boundary-symbols-b-k-gamma. -/
theorem torsion_eq_bot (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Submodule.torsion ℤ (SubgroupBoundarySymbols k Γ) = ⊥ :=
  Submodule.QuotientTorsion.torsion_eq_bot

/-- In `B_k(Γ)`, `g x = x` for `g ∈ Γ`.
Catalogue: nt-def-boundary-symbols-b-k-gamma. -/
theorem mkB_rep (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) (hg : g ∈ Γ)
    (x : WeightBoundarySymbols k) : mkB k Γ (WeightBoundarySymbols.rep k g x) = mkB k Γ x :=
  congrArg Submodule.Quotient.mk (Representation.Coinvariants.mk_self_apply
    ((WeightBoundarySymbols.rep k).comp Γ.subtype) ⟨g, hg⟩ x)

/-- Odd weight with `-1 ∈ Γ`: `B_3(SL(2, ℤ)) = 0` (`x = (-1) x = -x`, so `2 x = 0`, and torsion is
killed).
Catalogue: nt-def-boundary-symbols-b-k-gamma. -/
theorem subsingleton_three_top : Subsingleton (SubgroupBoundarySymbols 3 ⊤) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
  have h1 := Representation.Coinvariants.mk_self_apply
    ((WeightBoundarySymbols.rep 3).comp (⊤ : Subgroup SL(2, ℤ)).subtype)
      ⟨-1, Subgroup.mem_top _⟩ z
  have h2 : ((WeightBoundarySymbols.rep 3).comp (⊤ : Subgroup SL(2, ℤ)).subtype)
      ⟨-1, Subgroup.mem_top _⟩ z = -z := by
    change WeightBoundarySymbols.rep 3 (-1) z = -z
    exact (rep_neg_one 3 z).trans (by norm_num)
  rw [h2, map_neg] at h1
  rw [Submonoid.smul_def]
  change (2 : ℤ) • _ = 0
  rw [two_smul]
  nth_rewrite 1 [← h1]
  exact neg_add_cancel _

/-- At level one every cusp is `SL(2, ℤ)`-equivalent to `∞`: `P {α} = P {∞}` in `B_2(SL(2, ℤ))`. -/
theorem mkB_two_top_tmul_single (P : homogeneousSubmodule (Fin 2) ℤ (2 - 2))
    (α : OnePoint ℚ) (n : ℤ) :
    mkB 2 ⊤ (P ⊗ₜ Finsupp.single α n) = mkB 2 ⊤ (P ⊗ₜ Finsupp.single ∞ n) := by
  obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 (K := ℚ) ℤ α
  rw [← mkB_rep 2 ⊤ g (Subgroup.mem_top g) (P ⊗ₜ Finsupp.single ∞ n)]
  congr 1
  change _ = ModularSymbols.polyRep ℤ (2 - 2) g P ⊗ₜ[ℤ]
    Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ g • ·) (Finsupp.single (∞ : OnePoint ℚ) n)
  rw [Finsupp.mapDomain_single, polyRep_zero]

/-- `{α, β} ↦ {β} - {α}` on `M₂`.
Catalogue: nt-con-boundary-map-on-modular-symbols. -/
theorem toBoundary_symbol (α β : OnePoint ℚ) :
    ModularSymbols.toBoundary (ModularSymbols.symbol α β) =
      Finsupp.single β 1 - Finsupp.single α 1 := by
  change Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
    Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (α, β) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- `b(P {α, β}) = P {β} - P {α}` in `B_k(Γ)`.
Catalogue: nt-con-boundary-map-on-modular-symbols. -/
theorem boundary_mk_tmul (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α β : OnePoint ℚ) :
    SubgroupModularSymbols.boundary k Γ (SubgroupModularSymbols.mk k Γ
      (P ⊗ₜ ModularSymbols.symbol α β)) =
        mkB k Γ (P ⊗ₜ (Finsupp.single β 1 - Finsupp.single α 1)) := by
  change mkB k Γ (P ⊗ₜ ModularSymbols.toBoundary (ModularSymbols.symbol α β)) = _
  rw [toBoundary_symbol]

/-- At level one in weight `2` all cusps are `SL(2, ℤ)`-equivalent, so `b = 0` on `M_2(SL(2, ℤ))`.
Catalogue: nt-con-boundary-map-on-modular-symbols. -/
theorem boundary_two_top : SubgroupModularSymbols.boundary 2 ⊤ = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  change mkB 2 ⊤ (WeightModularSymbols.boundary 2 w) = 0
  have hadd (a b : WeightBoundarySymbols 2) : mkB 2 ⊤ (a + b) = mkB 2 ⊤ a + mkB 2 ⊤ b := by
    simp only [mkB, map_add, Submodule.Quotient.mk_add]
  have hsub (a b : WeightBoundarySymbols 2) : mkB 2 ⊤ (a - b) = mkB 2 ⊤ a - mkB 2 ⊤ b := by
    simp only [mkB, map_sub, Submodule.Quotient.mk_sub]
  have hzero : mkB 2 ⊤ 0 = 0 := by simp only [mkB, map_zero, Submodule.Quotient.mk_zero]
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, hzero]
  | add x y hx hy => rw [map_add, hadd, hx, hy, add_zero]
  | tmul P x =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change mkB 2 ⊤ (P ⊗ₜ Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
      Finsupp.single p.2 1 - Finsupp.single p.1 1) f) = 0
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, TensorProduct.tmul_zero, hzero]
    | add f₁ f₂ h₁ h₂ => rw [map_add, TensorProduct.tmul_add, hadd, h₁, h₂, add_zero]
    | single p n =>
      rw [Finsupp.linearCombination_single, smul_sub, Finsupp.smul_single_one,
        Finsupp.smul_single_one, TensorProduct.tmul_sub, hsub, mkB_two_top_tmul_single,
        mkB_two_top_tmul_single P p.1, sub_self]

/-- For `γ ∈ Γ`, `{α, γ α} ∈ S_2(Γ)`: its two cusps are `Γ`-equivalent.
Catalogue: nt-def-cuspidal-modular-symbols-2. -/
theorem symbol_smul_mem_cuspidal (Γ : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ)) (hγ : γ ∈ Γ)
    (α : OnePoint ℚ) : SubgroupModularSymbols.mk 2 Γ
      (polyOne ⊗ₜ ModularSymbols.symbol α (SpecialLinearGroup.mapGL ℚ γ • α)) ∈
        SubgroupModularSymbols.cuspidal 2 Γ := by
  rw [SubgroupModularSymbols.cuspidal, LinearMap.mem_ker, boundary_mk_tmul]
  simp only [mkB, TensorProduct.tmul_sub, map_sub, Submodule.Quotient.mk_sub, sub_eq_zero]
  have h : WeightBoundarySymbols.rep 2 γ (polyOne ⊗ₜ Finsupp.single α 1) =
      polyOne ⊗ₜ Finsupp.single (SpecialLinearGroup.mapGL ℚ γ • α) 1 := by
    change ModularSymbols.polyRep ℤ (2 - 2) γ polyOne ⊗ₜ
      Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ γ • ·) (Finsupp.single α 1) = _
    rw [Finsupp.mapDomain_single]
    congr 1
    exact Subtype.ext (map_one (aeval _))
  rw [← h]
  exact mkB_rep 2 Γ γ hγ _

/-- `P {α} ↦ (constant coefficient of P) · (coefficient of {∞})` on `B_2`. -/
def constInfty : WeightBoundarySymbols 2 →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂
    (lcoeff ℤ 0 ∘ₗ (homogeneousSubmodule (Fin 2) ℤ (2 - 2)).subtype) (Finsupp.lapply ∞))

/-- For the trivial group, `{0, ∞}` is not cuspidal: `b {0, ∞} = {∞} - {0} ≠ 0` in `B_2(1) = B`.
Catalogue: nt-def-cuspidal-modular-symbols-2. -/
theorem mk_symbol_zero_infty_notMem_cuspidal :
    SubgroupModularSymbols.mk 2 ⊥ (polyOne ⊗ₜ ModularSymbols.symbol ((0 : ℚ) : OnePoint ℚ) ∞) ∉
      SubgroupModularSymbols.cuspidal 2 ⊥ := by
  have hψ (g : (⊥ : Subgroup SL(2, ℤ))) :
      constInfty ∘ₗ (WeightBoundarySymbols.rep 2).comp (⊥ : Subgroup SL(2, ℤ)).subtype g =
        constInfty := by
    obtain ⟨g, hg⟩ := g
    rw [Subgroup.mem_bot] at hg
    subst hg
    change constInfty ∘ₗ WeightBoundarySymbols.rep 2 1 = constInfty
    rw [map_one, Module.End.one_eq_id, LinearMap.comp_id]
  intro hmem
  rw [SubgroupModularSymbols.cuspidal, LinearMap.mem_ker, boundary_mk_tmul, mkB,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h := congrArg (Representation.Coinvariants.lift _ constInfty hψ) ha
  rw [Submonoid.smul_def, _root_.map_smul, map_zero, Representation.Coinvariants.lift_mk] at h
  have h1 : constInfty (polyOne ⊗ₜ (Finsupp.single ∞ 1 -
      Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1)) = 1 := by
    change (1 : MvPolynomial (Fin 2) ℤ).coeff 0 *
      (Finsupp.single ∞ 1 - Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1 : OnePoint ℚ →₀ ℤ) ∞ = 1
    rw [coeff_zero_one, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (OnePoint.infty_ne_coe 0), sub_zero, one_mul]
  rw [h1, smul_eq_mul, mul_one] at h
  exact nonZeroDivisors.coe_ne_zero a h

/-- At level one in weight `2` every modular symbol is cuspidal: `S_2(SL(2, ℤ)) = M_2(SL(2, ℤ))`.
Catalogue: nt-def-cuspidal-modular-symbols-2. -/
theorem cuspidal_two_top : SubgroupModularSymbols.cuspidal 2 ⊤ = ⊤ :=
  LinearMap.ker_eq_top.2 boundary_two_top

/-- `f̄ ∈ S̄_k(Γ)` for every cusp form `f`.
Catalogue: nt-def-antiholomorphic-cusp-form. -/
theorem conj_mem_antiholomorphicSpace (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ)
    (f : CuspForm Γ k) : conj ∘ ⇑f ∈ CuspForm.antiholomorphicSpace Γ k :=
  ⟨f, rfl⟩

/-- `g ∈ S̄_k(Γ)` iff `ḡ` is a cusp form.
Catalogue: nt-def-antiholomorphic-cusp-form. -/
theorem mem_antiholomorphicSpace_iff (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ)
    (g : ℍ → ℂ) : g ∈ CuspForm.antiholomorphicSpace Γ k ↔ ∃ f : CuspForm Γ k, conj ∘ g = ⇑f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, funext fun τ => by simp⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, funext fun τ => by simpa using congrArg conj (congrFun hf τ)⟩

/-- At level one there are no cusp forms of odd weight (`-1 ∈ SL(2, ℤ)`), so `S̄_k(SL(2, ℤ)) = 0`.
Catalogue: nt-def-antiholomorphic-cusp-form. -/
theorem antiholomorphicSpace_levelOne_odd (k : ℤ) (hk : Odd k) :
    CuspForm.antiholomorphicSpace 𝒮ℒ k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨f, rfl⟩
  funext τ
  have h := congrArg (fun F : ModularForm 𝒮ℒ k => F τ)
    (ModularForm.levelOne_odd_weight_eq_zero hk (CuspForm.toModularFormₗ f))
  simp only [CuspForm.toModularFormₗ_apply] at h
  simp [h]

/-- `∫_α^{i∞} f̄(z) z̄^j dz̄ = conj (∫_α^{i∞} f(z) z^j dz)`.
Catalogue: nt-def-period-pairing-2. -/
theorem conjPeriodIntegral_conj (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    ModularSymbols.conjPeriodIntegral (conj ∘ F) j α =
      conj (ModularSymbols.periodIntegral F j α) := by
  rcases α with _ | a
  · exact (map_zero _).symm
  · change ∫ t in Set.Ioi (0 : ℝ), (conj ∘ F) (UpperHalfPlane.ofComplex ((a : ℂ) + Complex.I * t)) *
        ((a : ℂ) - Complex.I * t) ^ j * -Complex.I = conj (∫ t in Set.Ioi (0 : ℝ),
          F (UpperHalfPlane.ofComplex ((a : ℂ) + Complex.I * t)) *
            ((a : ℂ) + Complex.I * t) ^ j * Complex.I)
    rw [← integral_conj]
    congr 1
    funext t
    simp [sub_eq_add_neg]

/-- `I(∞) = 0`: both half-line integrals from the cusp `∞` vanish.
Catalogue: nt-def-period-pairing-2. -/
theorem periodIntegral_infty (F : ℍ → ℂ) (j : ℕ) :
    ModularSymbols.periodIntegral F j ∞ = 0 ∧ ModularSymbols.conjPeriodIntegral F j ∞ = 0 :=
  ⟨rfl, rfl⟩

/-- The period functional on `P {α}`: `P` evaluated on the monomial basis, `X^a Y^b ↦
∫_α^{i∞} F₁ z^a dz + ∫_α^{i∞} F₂ z̄^a dz̄`.
Catalogue: nt-def-period-pairing-2. -/
theorem period_tmul_single (k : ℕ) (F₁ F₂ : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (α : OnePoint ℚ) : WeightBoundarySymbols.period k F₁ F₂ (P ⊗ₜ Finsupp.single α 1) =
      (basisMonomials (Fin 2) ℤ).constr ℤ (fun m => ModularSymbols.periodIntegral F₁ (m 0) α +
        ModularSymbols.conjPeriodIntegral F₂ (m 0) α) (P : MvPolynomial (Fin 2) ℤ) := by
  change (Finsupp.linearCombination ℤ fun β => (basisMonomials (Fin 2) ℤ).constr ℤ
    (fun m => ModularSymbols.periodIntegral F₁ (m 0) β +
      ModularSymbols.conjPeriodIntegral F₂ (m 0) β) ∘ₗ
        (homogeneousSubmodule (Fin 2) ℤ (k - 2)).subtype) (Finsupp.single α 1) P = _
  rw [Finsupp.linearCombination_single, one_smul]
  all_goals rfl

/-- `⟨(f, 0), Y^{k-2} {0, ∞}⟩ = ∫_0^{i∞} f(z) dz = i L(f, 1) / (2π)` for a cusp form `f`.
Catalogue: nt-def-period-pairing-2. -/
theorem period_Y_zero_infty (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℕ) (hk : 0 < (k : ℤ))
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    WeightModularSymbols.period k f 0 (polyY k ⊗ₜ ModularSymbols.symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      Complex.I * ModularForm.L hk f 1 / (2 * Real.pi) := by
  have hY : ((polyY k : homogeneousSubmodule (Fin 2) ℤ (k - 2)) : MvPolynomial (Fin 2) ℤ) =
      basisMonomials (Fin 2) ℤ (Finsupp.single 1 (k - 2)) := by
    change X 1 ^ (k - 2) = _
    rw [coe_basisMonomials, X_pow_eq_monomial]
  have h0 : (Finsupp.single (1 : Fin 2) (k - 2)) 0 = 0 := by
    rw [Finsupp.single_apply, if_neg (by decide)]
  have hΛ := congrFun (CuspForm.Λ_eq_mellin hk f) 1
  change -(WeightBoundarySymbols.period k f 0 (polyY k ⊗ₜ
    ModularSymbols.toBoundary (ModularSymbols.symbol ((0 : ℚ) : OnePoint ℚ) ∞))) = _
  rw [toBoundary_symbol, TensorProduct.tmul_sub, map_sub, period_tmul_single, period_tmul_single,
    hY, Module.Basis.constr_basis, Module.Basis.constr_basis, h0]
  simp [ModularSymbols.periodIntegral, ModularSymbols.conjPeriodIntegral, ModularForm.L, hΛ,
    mellin, Complex.Gammaℂ_one, MeasureTheory.integral_mul_const]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [mul_div_assoc, mul_div_cancel_right₀ _ h2π, mul_comm]

/-- A weight-`12` cusp form has `11` critical integers.
Catalogue: nt-def-critical-integer. -/
theorem card_criticalIntegers_twelve : (ModularForm.criticalIntegers 12).card = 11 := by
  simp [ModularForm.criticalIntegers]

/-- In weight `2` the only critical integer is `1`.
Catalogue: nt-def-critical-integer. -/
theorem criticalIntegers_two : ModularForm.criticalIntegers 2 = {1} := by
  simp [ModularForm.criticalIntegers]

/-- Neither `0` nor `k` is critical.
Catalogue: nt-def-critical-integer. -/
theorem zero_notMem_and_notMem_criticalIntegers (k : ℤ) :
    0 ∉ ModularForm.criticalIntegers k ∧ k ∉ ModularForm.criticalIntegers k := by
  simp only [ModularForm.criticalIntegers, Finset.mem_Icc]
  omega

/-- Every representative `r ∈ R_n` has `det r = n`, and `n ≠ 0` (as `r` is invertible).
Catalogue: nt-def-hecke-operator-9. -/
theorem det_eq_of_mem {N n : ℕ} (R : Gamma1HeckeReps N n) {r : GL (Fin 2) ℚ} (hr : r ∈ R.reps) :
    (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) r).det.val = n ∧ n ≠ 0 := by
  obtain ⟨M, ⟨hM, -⟩, hrM⟩ := R.subset hr
  have h1 : (r : Matrix (Fin 2) (Fin 2) ℚ).det = (n : ℚ) := by
    rw [hrM, show M.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix M from rfl,
      ← RingHom.map_det, hM]
    simp
  have h2 : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) r).det.val =
      Rat.castHom ℝ (r : Matrix (Fin 2) (Fin 2) ℚ).det :=
    (RingHom.map_det (Rat.castHom ℝ) (r : Matrix (Fin 2) (Fin 2) ℚ)).symm
  have h3 := Matrix.GeneralLinearGroup.det_ne_zero r
  rw [h1] at h3
  exact ⟨by rw [h2, h1]; simp, Nat.cast_ne_zero.1 h3⟩

/-- Every representative `r ∈ R_n` has `det r > 0`.
Catalogue: nt-def-hecke-operator-9. -/
theorem det_pos_of_mem {N n : ℕ} (R : Gamma1HeckeReps N n) {r : GL (Fin 2) ℚ} (hr : r ∈ R.reps) :
    0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) r).det.val := by
  obtain ⟨h, hn⟩ := det_eq_of_mem R hr
  rw [h]
  exact_mod_cast Nat.pos_of_ne_zero hn

/-- `T_0 = 0`: `Δ_0 = ∅`, so every `R_0` is empty.
Catalogue: nt-def-hecke-operator-9. -/
theorem gamma1Hecke_zero {N : ℕ} (R : Gamma1HeckeReps N 0) (k : ℤ) (f : ℍ → ℂ) :
    ModularForm.gamma1Hecke R k f = 0 := by
  have h : R.reps = ∅ :=
    Finset.eq_empty_of_forall_notMem fun r hr => (det_eq_of_mem R hr).2 rfl
  simp [ModularForm.gamma1Hecke, h]

/-- `f[γ]'_k` of `ḡ` is `conj (g ∣[k] γ)` when `det γ > 0`.
Catalogue: nt-def-hecke-operator-9. -/
theorem conjSlash_conj (k : ℤ) (γ : GL (Fin 2) ℝ) (hγ : 0 < γ.det.val) (g : ℍ → ℂ) :
    ModularForm.conjSlash k γ (conj ∘ g) = conj ∘ (g ∣[k] γ) := by
  have hγ' : 0 < (γ : Matrix (Fin 2) (Fin 2) ℝ).det := hγ
  funext τ
  simp [ModularForm.conjSlash, ModularForm.slash_apply, UpperHalfPlane.σ, hγ', map_zpow₀]

/-- On `S̄_k`, `T_n ḡ = conj (T_n g)`.
Catalogue: nt-def-hecke-operator-9. -/
theorem gamma1HeckeConj_conj {N n : ℕ} (R : Gamma1HeckeReps N n) (k : ℤ) (g : ℍ → ℂ) :
    ModularForm.gamma1HeckeConj R k (conj ∘ g) = conj ∘ ModularForm.gamma1Hecke R k g := by
  funext τ
  simp only [ModularForm.gamma1HeckeConj, ModularForm.gamma1Hecke, Finset.sum_apply,
    Function.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun r hr => congrFun (conjSlash_conj k _ (det_pos_of_mem R hr) g) τ

/-- Every element of `SL(2, ℤ)` lies in `Γ₁(1)`. -/
theorem mem_gamma1_one (γ : SL(2, ℤ)) : γ ∈ Gamma1 1 :=
  (Gamma1_mem 1 γ).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Hermite reduction: an integer matrix of determinant `n > 0` is moved by `SL(2, ℤ)` on the
left to `(a b; 0 d)` with `a d = n`, `a > 0`, `0 ≤ b < d`. -/
theorem exists_sl_mul_eq_hermite (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℤ) (hn : 0 < n)
    (hM : M.det = n) : ∃ γ : SL(2, ℤ), ∃ a b d : ℤ,
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = !![a, b; 0, d] ∧ 0 < a ∧ 0 ≤ b ∧ b < d ∧
        a * d = n := by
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
  have hmod := Int.emod_def (P 0 1) (P 1 1)
  refine ⟨γ₂ * γ₁, g, P 0 1 % P 1 1, P 1 1, ?_, hgpos, Int.emod_nonneg _ hD.ne',
    Int.emod_lt_of_pos _ hD, hPdet⟩
  change (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) * γ₁ * M = _
  rw [Matrix.mul_assoc, ← hP]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ₂, mul_apply, Fin.sum_univ_two, hP00, hP10, hmod]
  ring

/-- `(2 0; 0 1) ∈ GL(2, ℚ)`. -/
def repA : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num)

/-- `(1 0; 0 2) ∈ GL(2, ℚ)`. -/
def repB : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by norm_num)

/-- `(1 1; 0 2) ∈ GL(2, ℚ)`. -/
def repC : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by norm_num)

/-- The integer Hermite form `(a b; 0 d)` with `a d = 2`, `a > 0`, `0 ≤ b < d`, read in `ℚ`, is one
of the three representatives. -/
theorem hermite_two_mem (a b d : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hbd : b < d) (had : a * d = 2) :
    ∃ r ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ)),
      (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) = r := by
  have hd : 0 < d := pos_of_mul_pos_right (had ▸ two_pos) ha.le
  have ha2 : a ≤ 2 := by nlinarith
  interval_cases a
  · have hd2 : d = 2 := by omega
    subst hd2
    interval_cases b
    · exact ⟨repB, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [repB]⟩
    · exact ⟨repC, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [repC]⟩
  · have hd1 : d = 1 := by omega
    subst hd1
    have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨repA, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [repA]⟩

/-- Two of the representatives in one `SL(2, ℤ)`-orbit are equal. -/
theorem rep_eq_of_eq_mul {r₁ r₂ : GL (Fin 2) ℚ}
    (h₁ : r₁ ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ)))
    (h₂ : r₂ ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ))) (γ : SL(2, ℤ))
    (h : r₁ = SpecialLinearGroup.mapGL ℚ γ * r₂) : r₁ = r₂ := by
  have e : ∀ i j, (r₁ : Matrix (Fin 2) (Fin 2) ℚ) i j =
      ((SpecialLinearGroup.mapGL ℚ γ * r₂ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j :=
    fun i j => congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) i j) h
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> try rfl
  all_goals
    simp [repA, repB, repC, SpecialLinearGroup.mapGL_coe_matrix, mul_apply,
      Fin.sum_univ_two] at e00 e01 e10 e11
    norm_cast at e00 e01 e10 e11
    omega

/-- Stein's `R_2` at level `1` (the classical `T_2` on `SL(2, ℤ)`): the representatives
`(2 0; 0 1)`, `(1 0; 0 2)`, `(1 1; 0 2)` of `Γ₁(1) \ Δ_2`, `Δ_2` the integer matrices of
determinant `2`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 139 (with §8.3.1,
Lemma 8.7, p. 128).
Catalogue: nt-def-hecke-operator-9. -/
def heckeRepsLevelOneTwo : Gamma1HeckeReps 1 2 where
  reps := {repA, repB, repC}
  subset := by
    intro r hr
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨!![2, 0; 0, 1], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [repA]
    · refine ⟨!![1, 0; 0, 2], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [repB]
    · refine ⟨!![1, 1; 0, 2], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [repC]
  existsUnique := by
    rintro δ ⟨M, ⟨hdet, -, -⟩, hδ⟩
    obtain ⟨γ, a, b, d, hγ, ha, hb, hbd, had⟩ :=
      exists_sl_mul_eq_hermite M 2 two_pos (by exact_mod_cast hdet)
    obtain ⟨r, hr, hrM⟩ := hermite_two_mem a b d ha hb hbd had
    have hγδ : SpecialLinearGroup.mapGL ℚ γ * δ = r := by
      apply Units.ext
      rw [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix, hδ, ← hrM, ← hγ]
      exact (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
    have hδr : δ = SpecialLinearGroup.mapGL ℚ γ⁻¹ * r := by
      rw [← hγδ, map_inv, inv_mul_cancel_left]
    refine ⟨r, ⟨hr, γ⁻¹, mem_gamma1_one _, hδr⟩, ?_⟩
    rintro r' ⟨hr', γ', -, hδr'⟩
    refine rep_eq_of_eq_mul hr' hr (γ'⁻¹ * γ⁻¹) ?_
    rw [map_mul, map_inv, mul_assoc, ← hδr, hδr', inv_mul_cancel_left]

end ModularSymbols.PairingSanity
