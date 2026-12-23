import Canon.NumberTheory.ModularForms.ModularSymbols.Manin
import Canon.NumberTheory.ModularForms.ModularSymbols.Manin.Sanity

open Matrix MvPolynomial CongruenceSubgroup UpperHalfPlane ModularSymbols ModularForm
open scoped MatrixGroups TensorProduct ComplexConjugate

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Manin

/-- `(f ∣[k] J) τ = conj (f (J • τ))`. -/
theorem slash_J_apply (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) : (f ∣[k] J) τ = conj (f (J • τ)) := by
  simp [slash_def, J_smul]

/-- `J • J • τ = τ`. -/
theorem J_smul_J_smul (τ : ℍ) : J • J • τ = τ := by
  rw [← mul_smul, ← sq, J_sq, one_smul]

/-- `Γ₀(N)` (in `GL(2, ℝ)`) is stable under conjugation by `J`. -/
theorem J_mul_mem_gamma0 (N : ℕ) (g : GL (Fin 2) ℝ) (hg : g ∈ ((Gamma0 N : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ))) : J * g * J ∈ ((Gamma0 N : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ)) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
  refine Subgroup.mem_map.2 ⟨⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [det_fin_two] at h; rw [det_fin_two_of]; linear_combination h⟩, Gamma0_mem.2 ?_,
    Units.ext ?_⟩
  · simp [Gamma0_mem.1 hγ]
  · change Matrix.map !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] (algebraMap ℤ ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

/-- `Γ ⊆ SL(2, ℤ)` is `J`-stable: `J g J ∈ Γ` for `g ∈ Γ` (in `GL(2, ℝ)`), i.e. `η Γ η = Γ`. -/
def JStable (Γ : Subgroup SL(2, ℤ)) : Prop :=
  ∀ g ∈ (Γ : Subgroup (GL (Fin 2) ℝ)), J * g * J ∈ (Γ : Subgroup (GL (Fin 2) ℝ))

/-- `Γ₀(N)` is `J`-stable. -/
theorem jStable_gamma0 (N : ℕ) : JStable (Gamma0 N) := J_mul_mem_gamma0 N

open ConjAct Pointwise in
/-- A `J`-stable subgroup is its own conjugate by `J`. -/
theorem eq_conjAct_J_smul {Γ : Subgroup SL(2, ℤ)} (hΓ : JStable Γ) :
    (Γ : Subgroup (GL (Fin 2) ℝ)) = toConjAct J⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ)) := by
  have hJ : J⁻¹ = J := inv_eq_of_mul_eq_one_right (by rw [← sq, J_sq])
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, toConjAct_smul, inv_inv, hJ]
  refine ⟨hΓ g, fun h => ?_⟩
  have e : J * (J * g * J) * J = g := by
    rw [show J * (J * g * J) * J = (J * J) * g * (J * J) by group, ← sq, J_sq, one_mul, mul_one]
  exact e ▸ hΓ _ h

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- `f ↦ f ∣[k] J`, `τ ↦ conj (f (-τ̄))`, on `S_k(Γ)` for `J`-stable `Γ` (Mathlib's translate). -/
def conjStar (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k :=
  (CuspForm.translate f J).copy (⇑f ∣[(k : ℤ)] J) rfl (eq_conjAct_J_smul hΓ)

theorem conjStar_apply (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (τ : ℍ) :
    conjStar hΓ f τ = conj (f (J • τ)) :=
  slash_J_apply _ _ _

/-- `S_k(Γ) → S̄_k(Γ)`, `F₁ ↦ F₁ ∘ J` (`= conj ∘ (F₁ ∣[k] J)`). -/
def toAnti (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    CuspForm.antiholomorphicSpace Γ k :=
  ⟨fun τ => f (J • τ), conjStar hΓ f, funext fun τ => by simp [conjStar_apply]⟩

@[simp] theorem toAnti_apply (hΓ : JStable Γ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (τ : ℍ) : (toAnti hΓ f : ℍ → ℂ) τ = f (J • τ) :=
  rfl

/-- `S̄_k(Γ) → S_k(Γ)`, `F₂ ↦ F₂ ∘ J` (for `F₂ = f̄`, it is `f ∣[k] J`). -/
def fromAnti (hΓ : JStable Γ) (F : CuspForm.antiholomorphicSpace Γ k) :
    CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k :=
  conjStar hΓ F.2.choose

@[simp] theorem fromAnti_apply (hΓ : JStable Γ) (F : CuspForm.antiholomorphicSpace Γ k)
    (τ : ℍ) : fromAnti hΓ F τ = (F : ℍ → ℂ) (J • τ) := by
  have h := congrFun F.2.choose_spec (J • τ)
  rw [fromAnti, conjStar_apply, h]
  rfl

/-- The sign `(-1)^(k-2)` of `ι`. -/
def iotaSign (k : ℕ) : ℂ := (-1) ^ (k - 2)

theorem iotaSign_mul_self (k : ℕ) : iotaSign k * iotaSign k = 1 := by
  rw [iotaSign, ← mul_pow]; norm_num

/-- `ι (F₁, F₂) = (-1)^(k-2) (F₂ ∘ J, F₁ ∘ J)` on `S_k(Γ) ⊕ S̄_k(Γ)`. -/
def starAdjointMap (hΓ : JStable Γ) :
    Module.End ℂ (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k)
    where
  toFun F := (iotaSign k • fromAnti hΓ F.2, iotaSign k • toAnti hΓ F.1)
  map_add' F G := Prod.ext (CuspForm.ext fun τ => by simp [mul_add])
    (Subtype.ext (funext fun τ => by simp [mul_add]))
  map_smul' c F := Prod.ext (CuspForm.ext fun τ => by simp; ring)
    (Subtype.ext (funext fun τ => by simp; ring))

theorem starAdjointMap_fst (hΓ : JStable Γ)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k) (τ : ℍ) :
    (starAdjointMap hΓ F).1 τ = iotaSign k * (F.2 : ℍ → ℂ) (J • τ) := by
  simp [starAdjointMap]

theorem starAdjointMap_snd (hΓ : JStable Γ)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k) (τ : ℍ) :
    ((starAdjointMap hΓ F).2 : ℍ → ℂ) τ = iotaSign k * F.1 (J • τ) := by
  simp [starAdjointMap]

theorem starAdjointMap_involutive (hΓ : JStable Γ) :
    starAdjointMap (k := k) hΓ * starAdjointMap hΓ = 1 :=
  LinearMap.ext fun F => Prod.ext
    (CuspForm.ext fun τ => by
      rw [Module.End.mul_apply, starAdjointMap_fst, starAdjointMap_snd, J_smul_J_smul,
        ← mul_assoc, iotaSign_mul_self, one_mul]; rfl)
    (Subtype.ext (funext fun τ => by
      rw [Module.End.mul_apply, starAdjointMap_snd, starAdjointMap_fst, J_smul_J_smul,
        ← mul_assoc, iotaSign_mul_self, one_mul]; rfl))

theorem J_smul_ofComplex (a : ℚ) (t : ℝ) (ht : 0 < t) :
    J • ofComplex ((a : ℂ) + Complex.I * t) = ofComplex (((-a : ℚ) : ℂ) + Complex.I * t) := by
  have h1 : 0 < ((a : ℂ) + Complex.I * t).im := by simp [ht]
  have h2 : 0 < (((-a : ℚ) : ℂ) + Complex.I * t).im := by simp [ht]
  apply UpperHalfPlane.ext
  rw [coe_J_smul, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2]
  apply Complex.ext <;> simp

theorem periodIntegral_neg (F : ℍ → ℂ) (j : ℕ) (a : ℚ) :
    ModularSymbols.periodIntegral F j ((-a : ℚ) : OnePoint ℚ) =
      (-1) ^ (j + 1) * conjPeriodIntegral (fun τ => F (J • τ)) j (a : OnePoint ℚ) := by
  simp only [ModularSymbols.periodIntegral, conjPeriodIntegral, OnePoint.elim_some]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [J_smul_ofComplex a t ht, show ((-a : ℚ) : ℂ) + Complex.I * t = -((a : ℂ) - Complex.I * t)
    by push_cast; ring, neg_pow, pow_succ]
  ring

theorem conjPeriodIntegral_neg (F : ℍ → ℂ) (j : ℕ) (a : ℚ) :
    conjPeriodIntegral F j ((-a : ℚ) : OnePoint ℚ) =
      (-1) ^ (j + 1) *
        ModularSymbols.periodIntegral (fun τ => F (J • τ)) j (a : OnePoint ℚ) := by
  simp only [ModularSymbols.periodIntegral, conjPeriodIntegral, OnePoint.elim_some]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [J_smul_ofComplex a t ht, show ((-a : ℚ) : ℂ) - Complex.I * t = -((a : ℂ) + Complex.I * t)
    by push_cast; ring, neg_pow, pow_succ]
  ring

theorem periodIntegral_const_mul (c : ℂ) (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    ModularSymbols.periodIntegral (fun τ => c * F τ) j α =
      c * ModularSymbols.periodIntegral F j α := by
  induction α using OnePoint.rec with
  | infty => simp [ModularSymbols.periodIntegral]
  | coe a =>
    simp only [ModularSymbols.periodIntegral, OnePoint.elim_some]
    rw [← MeasureTheory.integral_const_mul]
    simp only [mul_assoc]

theorem conjPeriodIntegral_const_mul (c : ℂ) (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    conjPeriodIntegral (fun τ => c * F τ) j α = c * conjPeriodIntegral F j α := by
  induction α using OnePoint.rec with
  | infty => simp [conjPeriodIntegral]
  | coe a =>
    simp only [conjPeriodIntegral, OnePoint.elim_some]
    rw [← MeasureTheory.integral_const_mul]
    simp only [mul_assoc]

/-- `P ↦ ∫_α^{i∞} F₁(z) P(z, 1) dz + ∫_α^{i∞} F₂(z) P(z̄, 1) dz̄` on `ℤ[X, Y]`. -/
def bdryEval (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ) : MvPolynomial (Fin 2) ℤ →ₗ[ℤ] ℂ :=
  (basisMonomials (Fin 2) ℤ).constr ℤ fun m =>
    ModularSymbols.periodIntegral F₁ (m 0) α + conjPeriodIntegral F₂ (m 0) α

theorem bdryEval_monomial (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ) (m : Fin 2 →₀ ℕ) :
    bdryEval F₁ F₂ α (monomial m 1) =
      ModularSymbols.periodIntegral F₁ (m 0) α + conjPeriodIntegral F₂ (m 0) α := by
  rw [bdryEval, show (monomial m 1 : MvPolynomial (Fin 2) ℤ) = basisMonomials (Fin 2) ℤ m by
    rw [coe_basisMonomials], Module.Basis.constr_basis]

theorem bdryEval_infty (F₁ F₂ : ℍ → ℂ) : bdryEval F₁ F₂ OnePoint.infty = 0 :=
  (basisMonomials (Fin 2) ℤ).ext fun m => by
    rw [coe_basisMonomials, bdryEval_monomial]
    simp [ModularSymbols.periodIntegral, conjPeriodIntegral]

theorem boundaryPeriod_tmul_single (k : ℕ) (F₁ F₂ : ℍ → ℂ)
    (p : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α : OnePoint ℚ) (n : ℤ) :
    WeightBoundarySymbols.period k F₁ F₂ (p ⊗ₜ Finsupp.single α n) =
      n • bdryEval F₁ F₂ α p := by
  rw [WeightBoundarySymbols.period]
  erw [TensorProduct.lift.tmul]
  rw [LinearMap.flip_apply, Finsupp.linearCombination_single]
  rfl

/-- `(X, Y) ↦ (X, -Y)`. -/
def flipY : Fin 2 → MvPolynomial (Fin 2) ℤ := ![X 0, -X 1]

/-- `P(X, Y) ↦ P(X, -Y)` on `ℤ[X, Y]`. -/
def flipYHom : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := aeval flipY

theorem glPolyRep_eta_coe (n : ℕ) (p : homogeneousSubmodule (Fin 2) ℤ n) :
    ((glPolyRep ℤ n (ModularSymbols.eta ℤ) p : homogeneousSubmodule (Fin 2) ℤ n) :
      MvPolynomial (Fin 2) ℤ) = flipYHom (p : MvPolynomial (Fin 2) ℤ) := by
  have he : ((ModularSymbols.eta ℤ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-1, 0; 0, 1] := rfl
  simp only [glPolyRep, Representation.subrepresentation]
  simp [he, adjugate_fin_two, Fin.sum_univ_two, flipYHom]
  refine congrArg (fun f : Fin 2 → MvPolynomial (Fin 2) ℤ => bind₁ f (p : MvPolynomial (Fin 2) ℤ))
    (funext fun i => ?_)
  fin_cases i <;> simp [flipY]

theorem aeval_flip_monomial (m : Fin 2 →₀ ℕ) :
    flipYHom (monomial m (1 : ℤ)) = ((-1 : ℤ) ^ (m 1)) • monomial m (1 : ℤ) := by
  rw [flipYHom, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, flipY, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
    one_mul]
  rw [neg_pow, zsmul_eq_mul]
  simp
  ring

theorem bdryEval_star_monomial (k : ℕ) (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = k - 2) :
    bdryEval (fun τ => iotaSign k * F₂ (J • τ)) (fun τ => iotaSign k * F₁ (J • τ)) α
        (monomial m 1) =
      -bdryEval F₁ F₂ (ModularSymbols.eta ℚ • α) (flipYHom (monomial m (1 : ℤ))) := by
  induction α using OnePoint.rec with
  | infty =>
    rw [(ModularSymbols.ManinSanity.eta_smul 0).2, bdryEval_infty, bdryEval_infty]
    simp
  | coe a =>
    rw [(ModularSymbols.ManinSanity.eta_smul a).1]
    rw [aeval_flip_monomial, map_zsmul,
      bdryEval_monomial, bdryEval_monomial, periodIntegral_const_mul,
      conjPeriodIntegral_const_mul, periodIntegral_neg, conjPeriodIntegral_neg, iotaSign, ← hm]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [pow_add, pow_succ]
    ring

theorem bdryEval_star (k : ℕ) (F₁ F₂ : ℍ → ℂ) (α : OnePoint ℚ)
    (p : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
    bdryEval (fun τ => iotaSign k * F₂ (J • τ)) (fun τ => iotaSign k * F₁ (J • τ)) α p =
      -bdryEval F₁ F₂ (ModularSymbols.eta ℚ • α) (flipYHom (p : MvPolynomial (Fin 2) ℤ)) := by
  obtain ⟨P, hP⟩ := p
  change bdryEval _ _ α P = -bdryEval F₁ F₂ (ModularSymbols.eta ℚ • α) (flipYHom P)
  rw [P.as_sum]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := ((mem_homogeneousSubmodule _ _).1 hP) (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
  rw [show monomial m (coeff m P) = coeff m P • monomial m (1 : ℤ) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_zsmul, map_zsmul, map_zsmul, bdryEval_star_monomial k F₁ F₂ α m h, smul_neg]

theorem toBoundary_glRep (g : GL (Fin 2) ℚ) :
    ModularSymbols.toBoundary ∘ₗ ModularSymbols.glRep g =
      ModularSymbols.boundaryRep g ∘ₗ ModularSymbols.toBoundary :=
  Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p n => by
    simp only [ModularSymbols.toBoundary, ModularSymbols.glRep, Representation.quotient,
      ModularSymbols.boundaryRep, ModularSymbols.freeRep_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    change Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
        Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (g • p) n) =
      Finsupp.mapDomain (g • ·) (Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
        Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single p n))
    simp only [Finsupp.linearCombination_single, Prod.smul_snd, Prod.smul_fst,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]))

/-- `ι*` on boundary symbols, `P {α} ↦ -P(X, -Y) {-α}`. -/
def boundaryStar (k : ℕ) : Module.End ℤ (WeightBoundarySymbols k) :=
  TensorProduct.map (-glPolyRep ℤ (k - 2) (ModularSymbols.eta ℤ))
    (ModularSymbols.boundaryRep (ModularSymbols.eta ℚ))

theorem boundary_star (k : ℕ) :
    WeightModularSymbols.boundary k ∘ₗ WeightModularSymbols.star k =
      boundaryStar k ∘ₗ WeightModularSymbols.boundary k := by
  apply TensorProduct.ext'
  intro p s
  have h := LinearMap.congr_fun (toBoundary_glRep (ModularSymbols.eta ℚ)) s
  simp only [LinearMap.comp_apply] at h
  simp only [WeightModularSymbols.boundary, WeightModularSymbols.star, boundaryStar]
  erw [TensorProduct.map_tmul]
  simp only [h]
  rfl

theorem boundaryStar_tmul_single (k : ℕ) (p : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (α : OnePoint ℚ) (n : ℤ) :
    boundaryStar k (p ⊗ₜ Finsupp.single α n) =
      (-(glPolyRep ℤ (k - 2) (ModularSymbols.eta ℤ) p)) ⊗ₜ
        Finsupp.single (ModularSymbols.eta ℚ • α) n := by
  rw [boundaryStar]
  erw [TensorProduct.map_tmul]
  congr 1
  exact Finsupp.mapDomain_single

theorem boundaryPeriod_star_tmul_single (k : ℕ) (F₁ F₂ : ℍ → ℂ)
    (p : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α : OnePoint ℚ) (n : ℤ) :
    WeightBoundarySymbols.period k (fun τ => iotaSign k * F₂ (J • τ))
        (fun τ => iotaSign k * F₁ (J • τ)) (p ⊗ₜ Finsupp.single α n) =
      WeightBoundarySymbols.period k F₁ F₂ (boundaryStar k (p ⊗ₜ Finsupp.single α n)) := by
  rw [boundaryStar_tmul_single, boundaryPeriod_tmul_single, boundaryPeriod_tmul_single,
    Submodule.coe_neg, map_neg, glPolyRep_eta_coe, bdryEval_star, smul_neg]

theorem boundaryPeriod_star (k : ℕ) (F₁ F₂ : ℍ → ℂ) (x : WeightBoundarySymbols k) :
    WeightBoundarySymbols.period k (fun τ => iotaSign k * F₂ (J • τ))
        (fun τ => iotaSign k * F₁ (J • τ)) x =
      WeightBoundarySymbols.period k F₁ F₂ (boundaryStar k x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul p b =>
    induction b using Finsupp.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hb, hb']
    | single α n => exact boundaryPeriod_star_tmul_single k F₁ F₂ p α n

/-- `⟨(-1)^(k-2) (F₂ ∘ J, F₁ ∘ J), x⟩ = ⟨(F₁, F₂), ι* x⟩` on `M_k`, for any `F₁ F₂ : ℍ → ℂ`. -/
theorem period_star (k : ℕ) (F₁ F₂ : ℍ → ℂ) (x : WeightModularSymbols k) :
    WeightModularSymbols.period k (fun τ => iotaSign k * F₂ (J • τ))
        (fun τ => iotaSign k * F₁ (J • τ)) x =
      WeightModularSymbols.period k F₁ F₂ (WeightModularSymbols.star k x) := by
  simp only [WeightModularSymbols.period, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [boundaryPeriod_star]
  rw [show WeightModularSymbols.boundary k (WeightModularSymbols.star k x) =
    boundaryStar k (WeightModularSymbols.boundary k x) from
      LinearMap.congr_fun (boundary_star k) x]

/-- `ι (F₁, F₂) = (-1)^(k-2) (F₂ ∘ J, F₁ ∘ J)` on `S_k(Γ) ⊕ S̄_k(Γ)`, `J • τ = -τ̄`, for any
`Γ` with `η Γ η = Γ`: an involution adjoint to `ι*` for the integration pairing. -/
def starAdjoint (hΓ : JStable Γ) : CuspForm.StarAdjoint k Γ where
  toLinearMap := starAdjointMap hΓ
  involutive := starAdjointMap_involutive hΓ
  adjoint F x := by
    rw [show ⇑(starAdjointMap hΓ F).1 = fun τ => iotaSign k * (F.2 : ℍ → ℂ) (J • τ) from
        funext (starAdjointMap_fst hΓ F),
      show ((starAdjointMap hΓ F).2 : ℍ → ℂ) = fun τ => iotaSign k * F.1 (J • τ) from
        funext (starAdjointMap_snd hΓ F)]
    exact period_star k _ _ x

/-- The involution `ι` on `S_k(Γ₀(N)) ⊕ S̄_k(Γ₀(N))`, `(F₁, F₂) ↦ (-1)^(k-2) (F₂(-τ̄), F₁(-τ̄))`. -/
def starAdjointGamma0 (k N : ℕ) : CuspForm.StarAdjoint k (Gamma0 N) :=
  starAdjoint (jStable_gamma0 N)

/-- `ι` on `S₂(Γ₀(11)) ⊕ S̄₂(Γ₀(11))` (Stein's running level `11`, where `S₂` is spanned by
`q ∏ (1 - qⁿ)² (1 - q¹¹ⁿ)²`): `ι (F₁, F₂) = (F₂(-τ̄), F₁(-τ̄))`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 141. Catalogue: nt-def-the-involution-on-modular-forms -/
def starAdjointGamma0Eleven : CuspForm.StarAdjoint 2 (Gamma0 11) :=
  starAdjointGamma0 2 11

end NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Manin
