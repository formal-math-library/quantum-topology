import Canon.NumberTheory.Automorphic.JacquetLanglands.TraceFormula
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Instances.ZMod
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal NNReal RestrictedProduct TensorProduct Pointwise

noncomputable section

namespace AutomorphicForm

universe u

section Kernel

variable {G H : Type*} [Group G] [Group H] {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (comp : ∀ v, G →* L v) (ξ : ∀ v, L v → ℂ) (proj : G →* H) (f : H → ℂ)

/-- Degenerate case: for `S = ∅` the kernel is `g ↦ f(ĝ_S)` (the empty product is `1`).
Catalogue: nt-con-trace-formula-kernel-function. -/
theorem kernelFunction_empty : kernelFunction comp ∅ ξ proj f = f ∘ proj := by
  funext g; simp only [kernelFunction, Finset.prod_empty, one_mul, Function.comp_apply]

/-- For `S = {v}` the kernel is `ξ_v(g_v) f(ĝ_S)`, evaluated at `g_v` (not `g_v⁻¹`).
Catalogue: nt-con-trace-formula-kernel-function. -/
theorem kernelFunction_singleton (v : V) (g : G) :
    kernelFunction comp {v} ξ proj f g = ξ v (comp v g) * f (proj g) := by
  simp only [kernelFunction, Finset.prod_singleton]

/-- `Φ'(g) = 0` as soon as one local factor vanishes: `ξ_v(g_v) = 0` for some `v ∈ S`.
Catalogue: nt-con-trace-formula-kernel-function. -/
theorem kernelFunction_eq_zero_of_mem {S : Finset V} {v : V} (hv : v ∈ S) {g : G}
    (h : ξ v (comp v g) = 0) : kernelFunction comp S ξ proj f g = 0 := by
  rw [kernelFunction, Finset.prod_eq_zero hv h, zero_mul]

/-- For `G_F = 1` the automorphic kernel is `Φ(g, h) = Φ(g⁻¹ h)`.
Catalogue: nt-con-trace-formula-kernel-function. -/
theorem automorphicKernel_bot (Z : Subgroup (⊥ : Subgroup G)) (Φ : G → ℂ) (g h : G) :
    automorphicKernel ⊥ Z Φ g h = Φ (g⁻¹ * h) := by
  unfold automorphicKernel
  rw [tsum_eq_single (Quotient.mk _ 1) fun b hb =>
    (hb (Quotient.inductionOn b fun x => congrArg _ (Subsingleton.elim x 1))).elim]
  rw [Subgroup.mem_bot.1 (Quotient.out (Quotient.mk _ 1 : Quotient (QuotientGroup.rightRel Z))).2,
    mul_one]

/-- `Γ`-invariance: `Φ(γ g, h) = Φ(g, h)` for `γ ∈ Γ`, when `Z` is central and `Φ` is left
`Z`-invariant (the sum runs over the right cosets `Zγ'`, reindexed by `Zγ' ↦ Zγ⁻¹γ'`).
Catalogue: nt-con-trace-formula-kernel-function. -/
theorem automorphicKernel_mul_left (Γ : Subgroup G) (Z : Subgroup Γ)
    (hZ : ∀ z ∈ Z, ∀ x : G, ((z : Γ) : G) * x = x * ((z : Γ) : G)) (Φ : G → ℂ)
    (hΦ : ∀ z ∈ Z, ∀ x, Φ (((z : Γ) : G) * x) = Φ x) (γ : Γ) (g h : G) :
    automorphicKernel Γ Z Φ ((γ : G) * g) h = automorphicKernel Γ Z Φ g h := by
  have hZ' : ∀ z ∈ Z, ∀ x : Γ, z * x = x * z := fun z hz x => Subtype.ext (hZ z hz x)
  have hconj : ∀ w : Γ, γ⁻¹ * w * γ ∈ Z ↔ w ∈ Z := by
    intro w
    constructor
    · intro hw
      have h3 : γ⁻¹ * w * γ = w := mul_right_cancel ((hZ' _ hw γ).trans (by group))
      rwa [h3] at hw
    · intro hw
      rw [mul_assoc, hZ' w hw γ, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hw
  have hN : ∀ a b : Γ, QuotientGroup.rightRel Z a b ↔
      QuotientGroup.rightRel Z (Equiv.mulLeft γ⁻¹ a) (Equiv.mulLeft γ⁻¹ b) := by
    intro a b
    have h2 : γ⁻¹ * b * (γ⁻¹ * a)⁻¹ = γ⁻¹ * (b * a⁻¹) * γ := by group
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ Z ↔ γ⁻¹ * b * (γ⁻¹ * a)⁻¹ ∈ Z
    rw [h2, hconj]
  let e : Quotient (QuotientGroup.rightRel Z) ≃ Quotient (QuotientGroup.rightRel Z) :=
    Quotient.congr (Equiv.mulLeft γ⁻¹) hN
  unfold automorphicKernel
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun c => ?_
  have hc : e c = Quotient.mk _ (γ⁻¹ * Quotient.out c) := by
    conv_lhs => rw [← Quotient.out_eq c]
    exact Quotient.congr_mk _ _ _
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Z, Quotient.out (e c) = z * (γ⁻¹ * Quotient.out c) := by
    have hr := Quotient.mk_out (s := QuotientGroup.rightRel Z) (γ⁻¹ * Quotient.out c)
    rw [← hc] at hr
    refine ⟨(γ⁻¹ * Quotient.out c * (Quotient.out (e c))⁻¹)⁻¹,
      Z.inv_mem (QuotientGroup.rightRel_apply.mp hr), by group⟩
  rw [hzx, Subgroup.coe_mul, Subgroup.coe_mul, show g⁻¹ * ((z : G) * (((γ⁻¹ : Γ) : G) *
      ((Quotient.out c : Γ) : G))) * h = (z : G) * (((γ : G) * g)⁻¹ *
        ((Quotient.out c : Γ) : G) * h) by
    rw [← mul_assoc g⁻¹, ← hZ z hz g⁻¹, Subgroup.coe_inv, mul_inv_rev]; group, hΦ z hz]

variable [MeasurableSpace G] {Z B : Subgroup G}

/-- Total masses multiply: `ω₀(Z\G) = db(Z\B) · ω_B(B\G)`.
Catalogue: nt-con-the-quotient-measure-b-on-ba-g-a-and-the-evaluation-of-the-i. -/
theorem IsQuotientMeasure.measure_univ {ω₀ : Measure (Quotient (QuotientGroup.rightRel Z))}
    {db : Measure (Quotient (QuotientGroup.rightRel (Z.subgroupOf B)))}
    {ωB : Measure (Quotient (QuotientGroup.rightRel B))} (h : IsQuotientMeasure ω₀ db ωB) :
    ω₀ Set.univ = db Set.univ * ωB Set.univ := by
  simpa only [lintegral_const, one_mul] using h (fun _ => 1) measurable_const fun _ _ _ => rfl

/-- Degenerate case `B = Z`: `Z\B` is a point, and `ω₀` is its own quotient by a unit mass.
Catalogue: nt-con-the-quotient-measure-b-on-ba-g-a-and-the-evaluation-of-the-i. -/
theorem isQuotientMeasure_self (ω₀ : Measure (Quotient (QuotientGroup.rightRel Z)))
    (b₀ : Quotient (QuotientGroup.rightRel (Z.subgroupOf Z))) :
    IsQuotientMeasure ω₀ (Measure.dirac b₀) ω₀ := by
  intro f _ hZ
  refine lintegral_congr fun x => ?_
  have hb : ∀ b : Quotient (QuotientGroup.rightRel (Z.subgroupOf Z)),
      f (((Quotient.out b : Z) : G) * Quotient.out x) = f (Quotient.out x) :=
    fun b => hZ _ (Quotient.out b).2 _
  simp only [hb, lintegral_const, measure_univ, mul_one]

end Kernel

/-- `gl2Diagonal R t` is the matrix `diag(t₀, t₁)`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem gl2Diagonal_val (R : Type*) [CommRing R] (t : Fin 2 → Rˣ) :
    (gl2Diagonal R t : Matrix (Fin 2) (Fin 2) R) = !![(t 0 : R), 0; 0, (t 1 : R)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gl2Diagonal, RingHom.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_comp, MonoidHom.coe_coe, Function.comp_apply, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Units.coe_map, Matrix.diagonalRingHom_apply, Matrix.diagonal,
      MulEquiv.val_piUnits_symm_apply, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- `det diag(t₀, t₁) = t₀ t₁`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem det_gl2Diagonal (R : Type*) [CommRing R] (t : Fin 2 → Rˣ) :
    (gl2Diagonal R t : Matrix (Fin 2) (Fin 2) R).det = t 0 * t 1 := by
  rw [gl2Diagonal_val, Matrix.det_fin_two_of]; ring

/-- `diag(t, 1)⁻¹ n(x) diag(t, 1) = n(t⁻¹ x)`. -/
theorem gl2Diagonal_conj_upperRightHom {k : Type*} [Field k] (t : kˣ) (x : k) :
    (gl2Diagonal k ![t, 1])⁻¹ * upperRightHom x * gl2Diagonal k ![t, 1] =
      upperRightHom (((t⁻¹ : kˣ) : k) * x) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  simp only [Units.val_mul, gl2Diagonal_val, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Units.val_one, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Fin.sum_univ_two, one_mul, mul_zero, add_zero, Units.val_inv_eq_inv_val, mul_one, zero_add,
      ne_eq, Units.ne_zero, not_false_eq_true, mul_inv_cancel_left₀, zero_mul]

section Local

variable {k : Type*} [Field k] [MeasurableSpace (GL (Fin 2) k)] {Kv : Subgroup (GL (Fin 2) k)}

/-- With point masses `dk = δ₁`, `dn = δ₀`, (16.1.7) says `f` vanishes on the whole diagonal
torus `A_v` (not only at `a = 1`).
Catalogue: nt-def-vanishing-condition-16-1-7-on-a-local-test-function. -/
theorem isOrbitalVanishing_dirac_iff [MeasurableSpace k] [MeasurableSingletonClass k]
    [MeasurableSingletonClass (GL (Fin 2) k)] (f : GL (Fin 2) k → ℂ) :
    IsOrbitalVanishing (Measure.dirac (1 : Kv)) (Measure.dirac (0 : k)) f ↔
      ∀ t, f (gl2Diagonal k t) = 0 := by
  simp only [IsOrbitalVanishing, integral_dirac, AddChar.map_zero_eq_one, mul_one,
    OneMemClass.coe_one, inv_one, one_mul]

/-- Non-instance: the constant `1` fails (16.1.7) for probability measures.
Catalogue: nt-def-vanishing-condition-16-1-7-on-a-local-test-function. -/
theorem not_isOrbitalVanishing_one [MeasurableSpace k] (dk : Measure Kv) (dn : Measure k)
    [IsProbabilityMeasure dk] [IsProbabilityMeasure dn] :
    ¬ IsOrbitalVanishing dk dn fun _ => 1 := by
  intro h
  simpa using h 1

variable [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k] [MeasurableSpace kˣ]
  [MeasurableSingletonClass kˣ] [MeasurableSingletonClass (GL (Fin 2) k)]

/-- With `da = δ_{diag(t₀,1)}` and `dk = δ₁`, `θ(s, f) = L(1+s)⁻¹ f(n(t₀⁻¹)) |t₀|^{-1-s}`, as
`diag(t₀, 1)⁻¹ n₀ diag(t₀, 1) = n(t₀⁻¹)` for `n₀ = (1 1; 0 1)`.
Catalogue: nt-con-the-local-zeta-type-integral-s-fv. -/
theorem localZetaIntegral_dirac (Lv : ℂ → ℂ) (f : GL (Fin 2) k → ℂ) (t₀ : kˣ) (s : ℂ) :
    localZetaIntegral Lv (Measure.dirac t₀) (Measure.dirac (1 : Kv)) f s =
      (Lv (1 + s))⁻¹ * (f (upperRightHom ((t₀⁻¹ : kˣ) : k)) *
        ((distribHaarChar k t₀ : ℝ) : ℂ) ^ (-1 - s)) := by
  simp only [localZetaIntegral, integral_dirac, OneMemClass.coe_one, inv_one, one_mul, mul_one,
    gl2Diagonal_conj_upperRightHom]

/-- At `t₀ = 1`: `θ(s, f) = L(1+s, 1_v)⁻¹ f(n₀)`, `n₀ = (1 1; 0 1)` (the unipotent element is
`n(1)`, not `1`; the factor is `L(1+s)`, divided).
Catalogue: nt-con-the-local-zeta-type-integral-s-fv. -/
theorem localZetaIntegral_dirac_one (Lv : ℂ → ℂ) (f : GL (Fin 2) k → ℂ) (s : ℂ) :
    localZetaIntegral Lv (Measure.dirac 1) (Measure.dirac (1 : Kv)) f s =
      (Lv (1 + s))⁻¹ * f (upperRightHom 1) := by
  rw [localZetaIntegral_dirac]
  simp only [inv_one, Units.val_one, map_one, NNReal.coe_one, Complex.ofReal_one,
    Complex.one_cpow, mul_one]

end Local

section Quadratic

variable {F : Type u} [Field F] {M : Type*} [Ring M] [Algebra F M]
  {P : ∀ (E : Type u) [Field E] [Algebra F E], Prop}

/-- A quadratic `E ⊆ M` forces `dim_F M ≥ 2`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem QuadraticSubfieldData.two_le_finrank [FiniteDimensional F M] [Nontrivial M]
    (D : QuadraticSubfieldData F M P) (i : D.Q) : 2 ≤ Module.finrank F M := by
  rw [← D.finrank_eq i]
  exact LinearMap.finrank_le_finrank_of_injective (f := (D.embedding i).toLinearMap)
    ((D.embedding i : D.E i →+* M).injective)

/-- Non-instance: `F` itself contains no quadratic subfield, so `Q` is empty for `M = F`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem QuadraticSubfieldData.isEmpty_self (D : QuadraticSubfieldData F F P) : IsEmpty D.Q :=
  ⟨fun i => by simpa using D.two_le_finrank i⟩

/-- In characteristic zero `Q₁ = Q` (every quadratic extension is separable).
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem QuadraticSubfieldData.separableIndex_eq_univ [CharZero F]
    (D : QuadraticSubfieldData F M P) : D.separableIndex = Set.univ := by
  refine Set.eq_univ_of_forall fun i => ?_
  have := Module.finite_of_finrank_eq_succ (D.finrank_eq i)
  exact (inferInstance : Algebra.IsSeparable F (D.E i))

open Polynomial in
/-- Non-instance for `Q₁`: in characteristic `2`, an `x ∈ E_i` outside `F` with `x² ∈ F` makes
`E_i` inseparable (its minimal polynomial `X² - a` has derivative `0`), so `i ∉ Q₁`, `i ∈ Q₂`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr,
nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem QuadraticSubfieldData.notMem_separableIndex_of_sq_mem [CharP F 2]
    (D : QuadraticSubfieldData F M P) {i : D.Q} {x : D.E i}
    (hx : x ∉ (algebraMap F (D.E i)).range) (hx2 : x ^ 2 ∈ (algebraMap F (D.E i)).range) :
    i ∉ D.separableIndex := by
  intro hsep
  have : Algebra.IsSeparable F (D.E i) := hsep
  have := Module.finite_of_finrank_eq_succ (D.finrank_eq i)
  obtain ⟨a, ha⟩ := hx2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at ha
    exact hx ⟨0, by rw [map_zero, ha]⟩
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hroot : aeval x (X ^ 2 - C a) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]
  have hmon : (X ^ 2 - C a : F[X]).Monic := monic_X_pow_sub_C a two_ne_zero
  have hdeg : (X ^ 2 - C a : F[X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hdvd := minpoly.dvd F x hroot
  have hle := natDegree_le_of_dvd hdvd hmon.ne_zero
  have hne1 : (minpoly F x).natDegree ≠ 1 := fun h1 => hx (minpoly.natDegree_eq_one_iff.1 h1)
  have hpos := minpoly.natDegree_pos hint
  have heq : minpoly F x = X ^ 2 - C a :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd (by omega)).symm
  have hs : (minpoly F x).Separable := Algebra.IsSeparable.isSeparable F x
  rw [heq, X_pow_sub_C_separable_iff two_pos ha0] at hs
  exact hs (by exact_mod_cast CharP.cast_eq_zero F 2)

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] (ι : ∀ v, F →+* K v)
  (E : Type*) [Field E] [Algebra F E]

/-- Degenerate case: for `S = ∅` every `E` qualifies (`Q' = Q`).
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem isNonsplitAt_empty : IsNonsplitAt F K ι ∅ E := fun v hv => absurd hv (Finset.notMem_empty v)

/-- Shrinking `S` weakens the condition.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem IsNonsplitAt.mono {S T : Finset V} (hST : T ⊆ S) (h : IsNonsplitAt F K ι S E) :
    IsNonsplitAt F K ι T E := fun v hv => h v (hST hv)

/-- Non-instance: `E = ℂ` is not nonsplit at the real place (`F = F_v = ℝ`): `ℂ ⊗_ℝ ℂ` is not a
field, since multiplication `ℂ ⊗_ℝ ℂ → ℂ` would be injective from dimension `4` to dimension `2`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem not_isNonsplitAt_complex :
    ¬ IsNonsplitAt ℝ (fun _ : Unit => ℂ) (fun _ => algebraMap ℝ ℂ) {()} ℂ := by
  intro h
  have h' : IsField (ℂ ⊗[ℝ] ℂ) := h () (Finset.mem_singleton_self ())
  have hinj : Function.Injective (Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra hx0
    obtain ⟨y, hy⟩ := h'.mul_inv_cancel hx0
    have := congrArg (Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ) hy
    rw [map_mul, hx, zero_mul, map_one] at this
    exact zero_ne_one this
  have := LinearMap.finrank_le_finrank_of_injective
    (f := (Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ).toLinearMap) hinj
  rw [Module.finrank_tensorProduct, Complex.finrank_real_complex] at this
  omega

/-- Positive instance at a non-empty `S`: `E = ℂ` is nonsplit at `F_v = F = ℝ` with `ι v = id`,
since `ℂ ⊗_ℝ ℝ ≅ ℂ` is a field.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem isNonsplitAt_complex_real :
    IsNonsplitAt ℝ (fun _ : Unit => ℝ) (fun _ => RingHom.id ℝ) {()} ℂ :=
  fun _ _ => (Algebra.TensorProduct.rid ℝ ℝ ℂ).toMulEquiv.isField (Field.toIsField ℂ)

variable {E} (A : Type*) [CommRing A] [Algebra F A]

/-- `B_F(E)` is commutative (it is `E^×`, not all of `M^×`).
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem quadraticUnits_comm (ι : E →ₐ[F] M) {x y : Mˣ} (hx : x ∈ quadraticUnits ι)
    (hy : y ∈ quadraticUnits ι) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_mul, mul_comm, map_mul]

/-- `Z_F ⊆ B_F(E)`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem algebraMap_mem_quadraticUnits (ι : E →ₐ[F] M) (c : Fˣ) :
    Units.map (algebraMap F M).toMonoidHom c ∈ quadraticUnits ι :=
  ⟨Units.map (algebraMap F E).toMonoidHom c, Units.ext (ι.commutes c)⟩

/-- The adelic scalars `Z_A` lie in `B_A(E)` (so `B_A(E)` is not just the image of `B_F(E)`).
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem scalar_mem_gl2AdelicCentralizer (ι : E →ₐ[F] Matrix (Fin 2) (Fin 2) F) (z : Aˣ) :
    scalar (Fin 2) z ∈ gl2AdelicCentralizer A ι := by
  rw [gl2AdelicCentralizer, Subgroup.mem_centralizer_iff]
  rintro h -
  exact Units.ext ((Matrix.scalar_commute (z : A) (fun r => Commute.all _ r) _).symm.eq)

/-- `B_F(E) ⊆ B_A(E)` under `G_F → G_A`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
theorem map_mem_gl2AdelicCentralizer (ι : E →ₐ[F] Matrix (Fin 2) (Fin 2) F) (u : Eˣ) :
    map (algebraMap F A) (Units.map ι.toMonoidHom u) ∈ gl2AdelicCentralizer A ι := by
  rw [gl2AdelicCentralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨w, rfl⟩
  show (map (algebraMap F A)).comp (Units.map ι.toMonoidHom) w *
      (map (algebraMap F A)).comp (Units.map ι.toMonoidHom) u =
    (map (algebraMap F A)).comp (Units.map ι.toMonoidHom) u *
      (map (algebraMap F A)).comp (Units.map ι.toMonoidHom) w
  rw [← map_mul, mul_comm, map_mul]

/-- The adelic centre `A^× ⊗ 1` lies in `B_A(E) ⊆ G'_A`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem includeLeft_mem_innerFormAdelicCentralizer (ι : E →ₐ[F] M) (z : Aˣ) :
    Units.map (Algebra.TensorProduct.includeLeft (S := F) : A →ₐ[F] A ⊗[F] M).toMonoidHom z ∈
      innerFormAdelicCentralizer A ι := by
  rw [innerFormAdelicCentralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨e, rfl⟩
  ext
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
    Units.val_mul, Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `1 ⊗ B_F(E) ⊆ B_A(E) ⊆ G'_A`.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
theorem includeRight_mem_innerFormAdelicCentralizer (ι : E →ₐ[F] M) (u : Eˣ) :
    Units.map ((Algebra.TensorProduct.includeRight : M →ₐ[F] A ⊗[F] M).comp ι).toMonoidHom u ∈
      innerFormAdelicCentralizer A ι := by
  rw [innerFormAdelicCentralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨w, rfl⟩
  rw [← map_mul, mul_comm, map_mul]

variable {A} [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]

/-- `H` is a proper condition: when `F^×` has content `1` (the product formula), a class of
content `≠ 1` is not in `H`.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
theorem mk_notMem_iwasawaCompactSubgroup
    (hF : ∀ x : Fˣ, distribHaarChar A (Units.map (algebraMap F A).toMonoidHom x) = 1)
    {t : Aˣ} (ht : distribHaarChar A t ≠ 1) :
    (QuotientGroup.mk t : Aˣ ⧸ (Units.map (algebraMap F A).toMonoidHom).range) ∉
      iwasawaCompactSubgroup F A := by
  rintro ⟨u, hu, hut⟩
  obtain ⟨x, hx⟩ := QuotientGroup.eq.mp hut
  apply ht
  rw [show t = u * (u⁻¹ * t) by group, map_mul, ← hx, hF x, mul_one]
  exact hu

/-- `H` is non-trivial: the class of any unit of content `1` lies in `H`.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
theorem mk_mem_iwasawaCompactSubgroup {t : Aˣ} (ht : distribHaarChar A t = 1) :
    (QuotientGroup.mk t : Aˣ ⧸ (Units.map (algebraMap F A).toMonoidHom).range) ∈
      iwasawaCompactSubgroup F A :=
  ⟨t, ht, rfl⟩

variable [MeasurableSpace A] [MeasurableSpace Aˣ] [MeasurableSpace (GL (Fin 2) A)]
  {Kc : Subgroup (GL (Fin 2) A)}
  {ω₀ : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) A))))}

/-- `f = 1`: `vol(Z_A\G_A) = c · vol(Z_A\A_A) · vol(N_A)` (as `vol(K) = 1`).
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
theorem IwasawaNormalisation.measure_univ (N : IwasawaNormalisation F A Kc ω₀) :
    ω₀ Set.univ = N.c * (N.dn Set.univ * N.da Set.univ) := by
  simpa only [lintegral_const, N.dk_prob.measure_univ, one_mul] using
    N.lintegral_eq (fun _ => 1) measurable_const fun _ _ _ => rfl

/-- `c` is determined by the measures when `0 < vol(Z_A\G_A) < ∞`.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
theorem IwasawaNormalisation.c_eq (N₁ N₂ : IwasawaNormalisation F A Kc ω₀)
    (hdn : N₁.dn = N₂.dn) (hda : N₁.da = N₂.da) (h0 : ω₀ Set.univ ≠ 0)
    (htop : ω₀ Set.univ ≠ ∞) : N₁.c = N₂.c := by
  have h₁ := N₁.measure_univ
  have h₂ := N₂.measure_univ
  rw [← hdn, ← hda] at h₂
  have hX0 : N₁.dn Set.univ * N₁.da Set.univ ≠ 0 := fun h => h0 (by rw [h₁, h, mul_zero])
  have hXt : N₁.dn Set.univ * N₁.da Set.univ ≠ ∞ := fun h => by
    have hc : N₁.c ≠ 0 := fun hc => h0 (by rw [h₁, hc, zero_mul])
    exact htop (by rw [h₁, h, ENNReal.mul_top hc])
  exact (ENNReal.mul_left_inj hX0 hXt).1 (h₁.symm.trans h₂)

/-- `da ≠ 0`: the pushforward to `ℝ` is Lebesgue or a non-zero counting measure.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
theorem IwasawaNormalisation.da_ne_zero (N : IwasawaNormalisation F A Kc ω₀) : N.da ≠ 0 := by
  intro h
  obtain ⟨D, -, hD⟩ := N.da_quotient
  rw [h, Measure.restrict_zero, Measure.map_zero] at hD
  split_ifs at hD with hr
  · simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) hD
  · have := congrArg (fun μ : Measure ℝ => μ Set.univ) hD
    simp only [Measure.coe_zero, Pi.zero_apply, Measure.restrict_apply_univ] at this
    exact (Set.range_nonempty _).ne_empty (Measure.count_eq_zero_iff.1 this.symm)

end Quadratic

section Global

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] (O : ∀ v, Subring (K v)) (S : Finset V)
  (ζ ξ : ∀ v, GL (Fin 2) (K v) → ℂ) (f : gl2AwayFrom K O S → ℂ)

open scoped Classical in
/-- `(ĝ_S)_v = 1` for `v ∈ S` and `(ĝ_S)_v = g_v` for `v ∉ S`: the projection of `g` on `Ĝ_S`.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
theorem gl2Component_gl2ProjAway (g : GL (Fin 2) (Πʳ v, [K v, O v])) (v : V) :
    gl2Component K O v (gl2ProjAway K O S g : GL (Fin 2) (Πʳ v, [K v, O v])) =
      if v ∈ S then 1 else gl2Component K O v g := by
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    change RestrictedProduct.evalRingHom K v ((awayIdempotent K O S •
      (1 : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) + (1 - awayIdempotent K O S) •
        (g : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v]))) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (K v)) i j
    have he : RestrictedProduct.evalRingHom K v (awayIdempotent K O S) = 1 := if_pos hv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub,
      map_one, he, sub_self, zero_mul, add_zero, one_mul, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]
  · rw [if_neg hv]
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    change RestrictedProduct.evalRingHom K v ((awayIdempotent K O S •
      (1 : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) + (1 - awayIdempotent K O S) •
        (g : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v]))) i j) =
      RestrictedProduct.evalRingHom K v ((g : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) i j)
    have he : RestrictedProduct.evalRingHom K v (awayIdempotent K O S) = 0 := if_neg hv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub,
      map_one, he, zero_mul, zero_add, sub_zero, one_mul]

/-- `g ↦ ĝ_S` fixes `Ĝ_S`.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
theorem gl2ProjAway_coe (g : gl2AwayFrom K O S) : gl2ProjAway K O S g = g := by
  classical
  have hc : ∀ v, gl2Component K O v (gl2ProjAway K O S g : GL (Fin 2) (Πʳ v, [K v, O v])) =
      gl2Component K O v g := by
    intro v
    rw [gl2Component_gl2ProjAway]
    split_ifs with hv
    · exact ((Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp g.2 v) hv)).symm
    · rfl
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j =>
    RestrictedProduct.ext _ _ fun v => ?_)
  have := congrArg (fun x : GL (Fin 2) (K v) => (x : Matrix (Fin 2) (Fin 2) (K v)) i j) (hc v)
  simp only [Matrix.GeneralLinearGroup.map_apply] at this
  exact this

/-- All `σ'_v` one-dimensional (`S₂ = ∅`): `Φ` uses `ζ_v` at every `v ∈ S`.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
theorem mixedKernelFunction_of_one_dim :
    mixedKernelFunction K O S (fun _ => ℂ) ζ ξ f =
      kernelFunction (gl2Component K O) S ζ (gl2ProjAway K O S) f := by
  simp only [mixedKernelFunction, Module.finrank_self, ↓reduceIte]

/-- All `σ'_v` two-dimensional (`S₁ = ∅`): `Φ` uses `ξ_v` at every `v ∈ S`.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
theorem mixedKernelFunction_of_two_dim :
    mixedKernelFunction K O S (fun _ => Fin 2 → ℂ) ζ ξ f =
      kernelFunction (gl2Component K O) S ξ (gl2ProjAway K O S) f := by
  simp only [mixedKernelFunction, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    OfNat.ofNat_ne_one, ↓reduceIte]

variable (U' : V → Type*) [∀ v, AddCommGroup (U' v)] [∀ v, Module ℂ (U' v)]
  [∀ v, TopologicalSpace (K v)] [∀ v, MeasurableSpace (K v)]
  [∀ v, MeasurableSpace (GL (Fin 2) (K v))] [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]
  (η : ∀ v, (K v)ˣ →* ℂˣ) (Kv : ∀ v, Subgroup (GL (Fin 2) (K v)))
  (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ)) (dk : ∀ v, Measure (Kv v)) (dn : ∀ v, Measure (K v))
  (μ : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (gl2AwayFrom K O S)))))

/-- Non-instance: with `|S| ≤ 1` no `Φ` is the special test function.
Catalogue: nt-con-the-special-test-function-used-for-the-application. -/
theorem not_isSpecialTestFunction_of_card_le_one (hS : S.card ≤ 1)
    (Φ : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ) :
    ¬ IsSpecialTestFunction K O S U' ζ ξ η Kv smooth dk dn μ Φ :=
  fun h => by have := h.1; omega

/-- At `v ∈ S₁` the factor `ζ_v` satisfies (16.1.7).
Catalogue: nt-con-the-special-test-function-used-for-the-application. -/
theorem IsSpecialTestFunction.isOrbitalVanishing_of_one_dim
    {Φ : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ}
    (h : IsSpecialTestFunction K O S U' ζ ξ η Kv smooth dk dn μ Φ) {v : V} (hv : v ∈ S)
    (h1 : Module.finrank ℂ (U' v) = 1) : IsOrbitalVanishing (dk v) (dn v) (ζ v) := by
  have := h.2.1 v hv
  rwa [if_pos h1] at this

/-- A positive instance: `Φ = 0` is special for `ζ = ξ = 0` once `|S| ≥ 2` and some place
`v₀ ∉ S` exists (`f₁ = f₂ = 0`, `f_{v₀} = 0` and `f_v = 1` otherwise, a finite product).
Catalogue: nt-con-the-special-test-function-used-for-the-application. -/
theorem isSpecialTestFunction_zero (hS : 2 ≤ S.card) {v₀ : V} (hv₀ : v₀ ∉ S) :
    IsSpecialTestFunction K O S U' 0 0 η Kv smooth dk dn μ 0 := by
  classical
  have h1 : (Function.mulSupport fun v => (if v = v₀ then 0 else 1 : ℂ)).Finite :=
    (Set.finite_singleton v₀).subset fun v hv => by
      by_contra hne
      exact hv (if_neg hne)
  have h2 : (Function.mulSupport fun v => ∏ᶠ (_ : v ∉ S), (if v = v₀ then 0 else 1 : ℂ)).Finite :=
    (Set.finite_singleton v₀).subset fun v hv => by
      by_contra hne
      exact hv (by simp only [if_neg (show v ≠ v₀ from hne), finprod_one])
  refine ⟨hS, fun v _ t => ?_, 0, zero_mem _, 0, zero_mem _,
    fun v _ => if v = v₀ then 0 else 1, fun _ => h1, funext fun h => ?_, funext fun g => ?_⟩
  · simp only [Pi.zero_apply, ite_self, integral_zero]
  · simp only [centralCharConvolution, Pi.zero_apply, mul_zero, integral_zero]
    refine (finprod_eq_zero _ v₀ ?_ h2).symm
    simp only [if_pos, finprod_eq_if, hv₀, not_false_eq_true]
  · simp only [Pi.zero_apply, mixedKernelFunction, kernelFunction, centralCharConvolution,
      mul_zero, integral_zero]

/-- The factorisation clause: a special `Φ` is `Φ(g) = ∏_{v ∈ S} φ_v(g_v) · ∏_{v ∈ T} f_v(g_v)`
(`φ_v = ζ_v` on `S₁`, `ξ_v` on `S₂`) for a finite `T` disjoint from `S`; the factors away from `S`
are read at `g_v` itself (`ĝ_S` is the projection of `g`).
Catalogue: nt-con-the-special-test-function-used-for-the-application. -/
theorem IsSpecialTestFunction.exists_factorisation {Φ : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ}
    (h : IsSpecialTestFunction K O S U' ζ ξ η Kv smooth dk dn μ Φ) :
    ∃ fv : ∀ v, GL (Fin 2) (K v) → ℂ, ∀ g, ∃ T : Finset V, Disjoint S T ∧
      Φ g = (∏ v ∈ S, (if Module.finrank ℂ (U' v) = 1 then ζ v else ξ v)
        (gl2Component K O v g)) * ∏ v ∈ T, fv v (gl2Component K O v g) := by
  classical
  obtain ⟨-, -, f₁, -, f₂, -, fv, hfin, hf, rfl⟩ := h
  refine ⟨fv, fun g => ⟨(hfin (gl2ProjAway K O S g)).toFinset \ S, Finset.disjoint_sdiff, ?_⟩⟩
  have hc : ∀ v ∉ S, gl2Component K O v (gl2ProjAway K O S g : GL (Fin 2) (Πʳ v, [K v, O v])) =
      gl2Component K O v g := fun v hv => by rw [gl2Component_gl2ProjAway, if_neg hv]
  simp only [mixedKernelFunction, kernelFunction, hf]
  congr 1
  show ∏ᶠ v ∈ ((S : Set V)ᶜ), fv v (gl2Component K O v
    (gl2ProjAway K O S g : GL (Fin 2) (Πʳ v, [K v, O v]))) = _
  rw [finprod_mem_eq_prod_of_subset _ (s := (S : Set V)ᶜ)
    (t := (hfin (gl2ProjAway K O S g)).toFinset \ S)
    (fun v ⟨hv, hv'⟩ => Finset.mem_coe.2 (Finset.mem_sdiff.2
      ⟨(hfin (gl2ProjAway K O S g)).mem_toFinset.2 hv', hv⟩))
    (fun v hv => (Finset.mem_sdiff.1 (Finset.mem_coe.1 hv)).2)]
  exact Finset.prod_congr rfl fun v hv => by rw [hc v (Finset.mem_sdiff.mp hv).2]

end Global

section Inhabitants

/-- The regular representation `ℂ →ₐ[ℝ] M₂(ℝ)` on the basis `1, i`: `a + bi ↦ !![a, -b; b, a]`. -/
def complexToMatrix : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Algebra.leftMulMatrix Complex.basisOneI

/-- Every quadratic extension of `ℝ` is `ℝ`-isomorphic to `ℂ`: it is algebraic, so it embeds in
the algebraically closed `ℂ`, and an injection between 2-dimensional `ℝ`-spaces is onto. -/
theorem nonempty_algEquiv_complex (E : Type) [Field E] [Algebra ℝ E]
    (h : Module.finrank ℝ E = 2) : Nonempty (E ≃ₐ[ℝ] ℂ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h
  let φ : E →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hinj : Function.Injective φ.toLinearMap := (φ : E →+* ℂ).injective
  have hsurj : Function.Surjective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h, Complex.finrank_real_complex])).1 hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

/-- Instance: `Q = {ℂ}` with `ℂ ↪ M₂(ℝ)` the regular representation, the quadratic-subfield data
of `M₂(ℝ)` for the split group (`P = True`) over the real place: `ℂ` is the only quadratic
extension of `ℝ` up to isomorphism, so `Q` has exactly one class.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
def realQuadraticSubfieldData :
    QuadraticSubfieldData ℝ (Matrix (Fin 2) (Fin 2) ℝ) fun _ _ _ => True where
  Q := Unit
  E _ := ℂ
  finrank_eq _ := Complex.finrank_real_complex
  prop _ := trivial
  embedding _ := complexToMatrix
  pairwise_not_iso i j hij := (hij (Subsingleton.elim i j)).elim
  exists_iso E' _ _ h _ := ⟨(), nonempty_algEquiv_complex E' h⟩

/-- Over `ℝ` the only class is separable: `Q₁ = Q`, `Q₂ = ∅`. -/
theorem realQuadraticSubfieldData_separableIndex :
    realQuadraticSubfieldData.separableIndex = Set.univ :=
  Set.eq_univ_of_forall fun _ => (inferInstance : Algebra.IsSeparable ℝ ℂ)

/-- The discrete σ-algebra on `GL₂(𝔽₂)`. -/
abbrev gl2ZModTwoMeasurableSpace : MeasurableSpace (GL (Fin 2) (ZMod 2)) := ⊤

attribute [local instance] gl2ZModTwoMeasurableSpace

/-- `ω₀ = Σ_{x ∈ 𝔽₂} δ_{[n(x)]}` on `Z\GL₂(𝔽₂)`. -/
def iwasawaDegenerateMeasure :
    Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (ZMod 2))))) :=
  Measure.sum fun x : ZMod 2 => Measure.dirac (Quotient.mk _ (upperRightHom x))

/-- A left-`Z`-invariant `f` takes the same value at `g` and at the representative of `[g]`. -/
theorem iwasawaDegenerate_out {f : GL (Fin 2) (ZMod 2) → ℝ≥0∞}
    (hf : ∀ z ∈ Subgroup.center (GL (Fin 2) (ZMod 2)), ∀ g, f (z * g) = f g)
    (g : GL (Fin 2) (ZMod 2)) :
    f (Quotient.out (Quotient.mk (QuotientGroup.rightRel (Subgroup.center _)) g)) = f g := by
  have h := Quotient.exact (Quotient.out_eq (Quotient.mk
    (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (ZMod 2)))) g))
  replace h := QuotientGroup.rightRel_apply.mp h
  rw [← hf _ h, inv_mul_cancel_right]

/-- Every measure on a trivial group is left-invariant. -/
theorem isMulLeftInvariant_of_subsingleton {H : Type*} [Group H] [Subsingleton H]
    [MeasurableSpace H] (μ : Measure H) : μ.IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  have : (fun x : H => g * x) = id := funext fun x => Subsingleton.elim _ _
  rw [this, Measure.map_id]

/-- On a trivial group the unit mass `δ₁` is a Haar measure. -/
theorem isHaarMeasure_dirac_one_of_subsingleton {H : Type*} [Group H] [TopologicalSpace H]
    [Subsingleton H] [MeasurableSpace H] : (Measure.dirac (1 : H)).IsHaarMeasure where
  toIsMulLeftInvariant := isMulLeftInvariant_of_subsingleton _
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  open_pos U _ hU := by
    rw [hU.eq_univ, measure_univ]
    exact one_ne_zero

/-- Counting measure on a finite group with measurable singletons is a Haar measure (for any
topology: it is finite and charges every non-empty set). -/
theorem isHaarMeasure_count_of_finite {H : Type*} [Group H] [TopologicalSpace H] [Finite H]
    [MeasurableSpace H] [MeasurableSingletonClass H] :
    (Measure.count : Measure H).IsHaarMeasure := by
  have : MeasurableMul H := ⟨fun _ => measurable_of_finite _, fun _ => measurable_of_finite _⟩
  exact { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _,
          open_pos := fun _ _ hU => Measure.count_ne_zero_iff.2 hU }

/-- Counting measure on a finite additive group is an additive Haar measure. -/
theorem isAddHaarMeasure_count_of_finite {H : Type*} [AddGroup H] [TopologicalSpace H] [Finite H]
    [MeasurableSpace H] [MeasurableSingletonClass H] :
    (Measure.count : Measure H).IsAddHaarMeasure := by
  have : MeasurableAdd H := ⟨fun _ => measurable_of_finite _, fun _ => measurable_of_finite _⟩
  exact { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _,
          open_pos := fun _ _ hU => Measure.count_ne_zero_iff.2 hU }

/-- Over a finite (discrete) field the content is trivial: `distribHaarChar k = 1`. -/
theorem distribHaarChar_eq_one_of_finite (k : Type*) [Field k] [Finite k] [TopologicalSpace k]
    [DiscreteTopology k] (u : kˣ) : distribHaarChar k u = 1 := by
  borelize k
  have := isAddHaarMeasure_count_of_finite (H := k)
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.count) (s := Set.univ)
    (Measure.count_ne_zero_iff.2 Set.univ_nonempty) (measure_ne_top _ _) ?_
  rw [Set.smul_set_univ, ENNReal.coe_one, one_mul]

/-- Degenerate case: `F = A = 𝔽₂` (`F\A` a point), `|·| = distribHaarChar 𝔽₂ = 1`, `K = 1`,
`dn` counting measure, `da = δ₁` on `𝔽₂ˣ = 1`, `c = 1`, `ω₀ = Σ_x δ_{[n(x)]}`. It is not the adelic
normalisation (every adelic quotient is a point).
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
def iwasawaNormalisation_degenerate :
    IwasawaNormalisation (ZMod 2) (ZMod 2) ⊥ iwasawaDegenerateMeasure where
  dn := Measure.count
  dn_haar := isAddHaarMeasure_count_of_finite
  dn_quotient := by
    refine ⟨{0}, ⟨measurableSet_singleton _ |>.nullMeasurableSet, ?_, ?_⟩, ?_⟩
    · exact Filter.Eventually.of_forall fun x =>
        ⟨⟨-x, -x, rfl⟩, show -x + x = 0 from neg_add_cancel x⟩
    · intro g h hgh
      refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hy hy' => hgh (Subtype.ext ?_))
      dsimp only at hy hy'
      rw [Set.vadd_set_singleton, Set.mem_singleton_iff] at hy hy'
      have : (g : ZMod 2) + 0 = (h : ZMod 2) + 0 := hy.symm.trans hy'
      simpa using this
    · exact Measure.count_singleton _
  dk := Measure.dirac 1
  dk_haar := isHaarMeasure_dirac_one_of_subsingleton
  dk_prob := inferInstance
  da := Measure.dirac 1
  da_haar := isHaarMeasure_dirac_one_of_subsingleton
  da_quotient := by
    refine ⟨Set.univ, ⟨MeasurableSet.univ.nullMeasurableSet,
      Filter.Eventually.of_forall fun x => ⟨1, trivial⟩, fun g h hgh => ?_⟩, ?_⟩
    · exact (hgh (Subsingleton.elim g h)).elim
    · have hr : (Set.range fun t : (ZMod 2)ˣ => Real.log (distribHaarChar (ZMod 2) t) / 2) =
          {0} := by
        simp only [distribHaarChar_eq_one_of_finite, NNReal.coe_one, Real.log_one, zero_div,
          Set.range_const]
      rw [hr, if_neg (Set.singleton_ne_univ (0 : ℝ)), Measure.restrict_univ,
        Measure.map_dirac' (Subsingleton.measurable), Measure.restrict_singleton,
        Measure.count_singleton, one_smul, map_one, NNReal.coe_one, Real.log_one, zero_div]
  c := 1
  lintegral_eq f _ hf := by
    have hm : Measurable fun q : Quotient (QuotientGroup.rightRel
        (Subgroup.center (GL (Fin 2) (ZMod 2)))) => f (Quotient.out q) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    rw [iwasawaDegenerateMeasure, lintegral_sum_measure,
      lintegral_dirac' _ Subsingleton.measurable, lintegral_count, one_mul]
    refine tsum_congr fun x => ?_
    rw [lintegral_dirac' _ hm, lintegral_dirac' _ Subsingleton.measurable,
      iwasawaDegenerate_out hf]
    have h1 : (![1, 1] : Fin 2 → (ZMod 2)ˣ) = 1 := by
      funext i; fin_cases i <;> rfl
    rw [h1, map_one, one_mul, OneMemClass.coe_one, mul_one]

section FiniteField

variable (k : Type) [Field k] [Finite k] [TopologicalSpace k] [DiscreteTopology k]
  [MeasurableSpace k] [MeasurableSingletonClass k]
  [MeasurableSpace kˣ] [MeasurableSingletonClass kˣ]
  [MeasurableSpace (GL (Fin 2) k)] [MeasurableSingletonClass (GL (Fin 2) k)]

/-- `ω₀` on `Z\GL₂(k)`: counting measure on `GL₂(k)` pushed forward along `g ↦ [g]`. -/
def finiteFieldIwasawaMeasure :
    Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) k)))) :=
  Measure.count.map (Quotient.mk _)

omit [Finite k] [TopologicalSpace k] [DiscreteTopology k] [MeasurableSpace k]
  [MeasurableSingletonClass k] [MeasurableSpace kˣ]
  [MeasurableSingletonClass kˣ] [MeasurableSpace (GL (Fin 2) k)]
  [MeasurableSingletonClass (GL (Fin 2) k)] in
/-- A left-`Z`-invariant `f` takes the same value at `g` and at the representative of `[g]`. -/
theorem finiteField_out_mk {f : GL (Fin 2) k → ℝ≥0∞}
    (hf : ∀ z ∈ Subgroup.center (GL (Fin 2) k), ∀ g, f (z * g) = f g) (g : GL (Fin 2) k) :
    f (Quotient.out (Quotient.mk (QuotientGroup.rightRel (Subgroup.center _)) g)) = f g := by
  have h := Quotient.exact (Quotient.out_eq (Quotient.mk
    (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) k))) g))
  replace h := QuotientGroup.rightRel_apply.mp h
  rw [← hf _ h, inv_mul_cancel_right]

/-- Degenerate case: the Haar normalisation of §16.1 over a finite field `k` (`q = |k|`):
`F = A = k`, `|·| = distribHaarChar k = 1`,
`K = GL₂(k)`, `dn` counting measure (`F\A` is a point of mass 1), `dk` the uniform probability,
`da` counting measure on `kˣ` (fundamental domain `{1}`, pushed to `δ₀ = count|_{0}`),
`c = |GL₂(k)| / (q (q - 1))`. -/
def finiteFieldIwasawaNormalisation :
    IwasawaNormalisation k k ⊤ (finiteFieldIwasawaMeasure k) where
  dn := Measure.count
  dn_haar := isAddHaarMeasure_count_of_finite
  dn_quotient := by
    refine ⟨{0}, ⟨measurableSet_singleton _ |>.nullMeasurableSet, ?_, ?_⟩, ?_⟩
    · exact Filter.Eventually.of_forall fun x =>
        ⟨⟨-x, -x, rfl⟩, show -x + x = 0 from neg_add_cancel x⟩
    · intro g h hgh
      refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hy hy' => hgh (Subtype.ext ?_))
      dsimp only at hy hy'
      rw [Set.vadd_set_singleton, Set.mem_singleton_iff] at hy hy'
      have : (g : k) + 0 = (h : k) + 0 := hy.symm.trans hy'
      simpa using this
    · exact Measure.count_singleton _
  dk := (Nat.card (GL (Fin 2) k) : ℝ≥0∞)⁻¹ • Measure.count
  dk_haar := by
    have := isHaarMeasure_count_of_finite (H := ↥(⊤ : Subgroup (GL (Fin 2) k)))
    exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.card_pos.ne'))
  dk_prob := by
    constructor
    rw [Measure.smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_natCard,
      Subgroup.card_top, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.card_pos.ne')
      (ENNReal.natCast_ne_top _)
  da := Measure.count
  da_haar := isHaarMeasure_count_of_finite
  da_quotient := by
    refine ⟨{1}, ⟨measurableSet_singleton _ |>.nullMeasurableSet,
      Filter.Eventually.of_forall fun x => ⟨⟨x⁻¹, x⁻¹, rfl⟩, ?_⟩, fun g h hgh => ?_⟩, ?_⟩
    · exact Set.mem_singleton_of_eq (inv_mul_cancel x)
    · refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hy hy' => hgh (Subtype.ext ?_))
      dsimp only at hy hy'
      rw [Set.smul_set_singleton, Set.mem_singleton_iff] at hy hy'
      have : (g : kˣ) * 1 = (h : kˣ) * 1 := hy.symm.trans hy'
      simpa using this
    · have hr : (Set.range fun t : kˣ => Real.log (distribHaarChar k t) / 2) = {0} := by
        simp only [distribHaarChar_eq_one_of_finite, NNReal.coe_one, Real.log_one, zero_div,
          Set.range_const]
      rw [hr, if_neg (Set.singleton_ne_univ (0 : ℝ)), Measure.restrict_singleton,
        Measure.count_singleton, one_smul, Measure.map_dirac' (measurable_of_finite _),
        Measure.restrict_singleton, Measure.count_singleton, one_smul, map_one, NNReal.coe_one,
        Real.log_one, zero_div]
  c := Nat.card (GL (Fin 2) k) / (Nat.card k * Nat.card kˣ)
  lintegral_eq f _ hf := by
    have key : ∀ g : GL (Fin 2) k,
        ∫⁻ κ : ↥(⊤ : Subgroup (GL (Fin 2) k)), f (g * (κ : GL (Fin 2) k))
          ∂((Nat.card (GL (Fin 2) k) : ℝ≥0∞)⁻¹ • Measure.count) =
        (Nat.card (GL (Fin 2) k) : ℝ≥0∞)⁻¹ * ∑' h, f h := by
      intro g
      rw [lintegral_smul_measure, lintegral_count, smul_eq_mul]
      congr 1
      exact (Subgroup.topEquiv.toEquiv.trans (Equiv.mulLeft g)).tsum_eq f
    rw [finiteFieldIwasawaMeasure, lintegral_map
      (measurable_from_quotient.2 (measurable_of_finite _)) (measurable_of_finite _),
      lintegral_count, tsum_congr fun a => finiteField_out_mk k hf a]
    simp_rw [key, lintegral_const, Measure.count_univ, ENat.card_eq_coe_natCard,
      ENat.toENNReal_coe]
    have hN : (Nat.card (GL (Fin 2) k) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hq : (Nat.card k : ℝ≥0∞) * Nat.card kˣ ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')
    have hq' : (Nat.card k : ℝ≥0∞) * Nat.card kˣ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
    calc ∑' h, f h = (Nat.card (GL (Fin 2) k) * (Nat.card (GL (Fin 2) k) : ℝ≥0∞)⁻¹) *
          ((Nat.card k * Nat.card kˣ) * (Nat.card k * Nat.card kˣ : ℝ≥0∞)⁻¹) * ∑' h, f h := by
          rw [ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _),
            ENNReal.mul_inv_cancel hq hq', one_mul, one_mul]
      _ = _ := by rw [div_eq_mul_inv]; ring

end FiniteField

/-- The discrete σ-algebra on `GL₂(𝔽₃)`. -/
abbrev gl2ZModThreeMeasurableSpace : MeasurableSpace (GL (Fin 2) (ZMod 3)) := ⊤

attribute [local instance] gl2ZModThreeMeasurableSpace

/-- Units of a monoid with measurable singletons have measurable singletons. -/
theorem units_measurableSingletonClass (M : Type*) [Monoid M] [MeasurableSpace M]
    [MeasurableSingletonClass M] : MeasurableSingletonClass Mˣ :=
  ⟨fun u => ⟨{(u : M)}, measurableSet_singleton _, Set.ext fun v => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Units.ext_iff]⟩⟩

attribute [local instance] units_measurableSingletonClass

/-- Degenerate case: the Haar normalisation of §16.1 for `GL₂` over the finite field `𝔽₃`
(`F = A = 𝔽₃`, `K = GL₂(𝔽₃)`, `|·| = distribHaarChar 𝔽₃ = 1`): counting measures `dn` on `𝔽₃`
and `da` on `𝔽₃ˣ = {±1}`, `dk` uniform on the 48 elements of `K`, `ω₀` counting measure pushed
to `Z\G`, and `c = 48 / (3 · 2) = 8`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 273-274.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
def iwasawaNormalisationZModThree :
    IwasawaNormalisation (ZMod 3) (ZMod 3) ⊤ (finiteFieldIwasawaMeasure (ZMod 3)) :=
  finiteFieldIwasawaNormalisation (ZMod 3)

end Inhabitants

end AutomorphicForm

namespace AutomorphicForm.RatIwasawaPrep

open IsDedekindDomain NumberField
open scoped RestrictedProduct

/-- `p` is prime for the prime `p` of a height-one prime `v` of `ℤ`. -/
instance primesEquiv_fact (v : HeightOneSpectrum ℤ) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

/-- `ℚ_v` is locally compact, through the continuous isomorphism `ℚ_v ≃ ℚ_[p]`. -/
instance ratAdicCompletion_locallyCompactSpace (v : HeightOneSpectrum ℤ) :
    LocallyCompactSpace (v.adicCompletion ℚ) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph
    |>.isClosedEmbedding.locallyCompactSpace

/-- `z ∈ ℤ_v` iff its image in `ℚ_[p]` under `ℚ_v ≃ ℚ_[p]` has norm at most `1`. -/
theorem mem_ratAdicCompletionIntegers_iff (v : HeightOneSpectrum ℤ) (z : v.adicCompletion ℚ) :
    z ∈ v.adicCompletionIntegers ℚ ↔
      ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v z‖ ≤ 1 := by
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  refine ⟨fun hz => hb.mapsTo hz, fun hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hb.surjOn (show _ ∈ PadicInt.subring _ from hz)
  rwa [← (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).injective hzy]

/-- `ℤ_v` is compact: it is the preimage of the closed unit ball of `ℚ_[p]` under
`ℚ_v ≃ ℚ_[p]`. -/
instance ratAdicCompletionIntegers_compactSpace (v : HeightOneSpectrum ℤ) :
    CompactSpace (v.adicCompletionIntegers ℚ) := by
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  have hs : (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) =
      e.toHomeomorph ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact mem_ratAdicCompletionIntegers_iff v x
  have hc : IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
    rw [hs]
    exact e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
  exact isCompact_iff_compactSpace.mp hc

/-- The finite adèles `𝔸ᶠ_ℚ` are locally compact. -/
instance ratFiniteAdeleRing_locallyCompactSpace :
    LocallyCompactSpace (FiniteAdeleRing ℤ ℚ) :=
  haveI : Fact (∀ v : HeightOneSpectrum ℤ,
      IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  haveI : WeaklyLocallyCompactSpace (FiniteAdeleRing ℤ ℚ) :=
    inferInstanceAs (WeaklyLocallyCompactSpace
      (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))
  inferInstance

/-- The adèles `𝔸_ℚ = 𝔸_{ℚ,∞} × 𝔸ᶠ_ℚ` are locally compact. -/
instance ratAdeleRing_locallyCompactSpace : LocallyCompactSpace (AdeleRing ℤ ℚ) :=
  inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))

/-- In `ℚ_[p]` every `x` is within `1` of some `m / p ^ n` with `m ∈ ℤ`. -/
theorem padic_exists_sub_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ m : ℤ, ∃ n : ℕ, ‖x - ((m / (p : ℚ) ^ n : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set n := (-x.valuation).toNat
  have hy : ‖x * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx, ← zpow_add₀
      (by positivity)]
    exact zpow_le_one_of_nonpos₀ hp.le (by omega)
  let y : ℤ_[p] := ⟨_, hy⟩
  refine ⟨(PadicInt.appr y n : ℤ), n, ?_⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n y)
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hxz : x - (((PadicInt.appr y n : ℤ) / (p : ℚ) ^ n : ℚ) : ℚ_[p]) = (z : ℚ_[p]) := by
    have h := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at h
    push_cast
    field_simp
    linear_combination -h
  rw [hxz]
  exact z.2

/-- For primes `p ≠ q`, `m / p ^ n` is a `q`-adic integer. -/
theorem padic_norm_div_pow_le_one {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hpq : p ≠ q)
    (m : ℤ) (n : ℕ) : ‖((m / (p : ℚ) ^ n : ℚ) : ℚ_[q])‖ ≤ 1 := by
  have h1 : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hpq.symm)
  push_cast
  rw [norm_div, norm_pow, h1, one_pow, div_one]
  exact Padic.norm_int_le_one m

/-- The image of `r ∈ ℚ` in `ℚ_v` goes to `r ∈ ℚ_[p]`. -/
theorem padicEquiv_algebraMap (v : HeightOneSpectrum ℤ) (r : ℚ) :
    Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (algebraMap ℚ (v.adicCompletion ℚ) r) =
      (r : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) := by
  exact ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).commutes r).trans
    (eq_ratCast _ r)

/-- Strong approximation for `ℚ`, by induction on the finite set of places where `x` is not
integral: if `x_w ∈ ℤ_w` off `S`, then `x - r` is integral everywhere for some `r ∈ ℚ`. -/
theorem finiteAdele_exists_sub_mem_aux (S : Finset (HeightOneSpectrum ℤ)) :
    ∀ x : FiniteAdeleRing ℤ ℚ, (∀ w ∉ S, x w ∈ w.adicCompletionIntegers ℚ) →
      ∃ r : ℚ, ∀ w, x w - algebraMap ℚ _ r ∈ w.adicCompletionIntegers ℚ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨0, fun w => by simpa using hx w (Finset.notMem_empty w)⟩
  | insert v S hv ih =>
    intro x hx
    obtain ⟨m, n, hmn⟩ := padic_exists_sub_norm_le_one _
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (x v))
    set r₀ : ℚ := m / ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℚ) ^ n
    obtain ⟨r, hr⟩ := ih (x - algebraMap ℚ _ r₀) fun w hw => by
      change x w - algebraMap ℚ (w.adicCompletion ℚ) r₀ ∈ _
      by_cases hwv : w = v
      · subst hwv
        rw [mem_ratAdicCompletionIntegers_iff, map_sub, padicEquiv_algebraMap]
        exact hmn
      · refine sub_mem (hx w (by simp [hwv, hw])) ?_
        rw [mem_ratAdicCompletionIntegers_iff, padicEquiv_algebraMap]
        exact padic_norm_div_pow_le_one (Rat.HeightOneSpectrum.primesEquiv v).2
          (fun h => hwv ((Rat.HeightOneSpectrum.primesEquiv).injective
            (Nat.Primes.coe_nat_injective h)).symm) m n
    refine ⟨r₀ + r, fun w => ?_⟩
    have := hr w
    change x w - algebraMap ℚ (w.adicCompletion ℚ) r₀ - algebraMap ℚ _ r ∈ _ at this
    rwa [map_add, ← sub_sub]

/-- **Strong approximation for `ℚ`**: `𝔸ᶠ_ℚ = ℚ + ∏_p ℤ_p`. -/
theorem finiteAdele_exists_sub_mem (x : FiniteAdeleRing ℤ ℚ) :
    ∃ r : ℚ, ∀ w, x w - algebraMap ℚ _ r ∈ w.adicCompletionIntegers ℚ := by
  have hfin : {w | x w ∉ w.adicCompletionIntegers ℚ}.Finite := Filter.eventually_cofinite.1 x.2
  exact finiteAdele_exists_sub_mem_aux hfin.toFinset x fun w hw => by
    simpa using hw

/-- `ℚ ∩ ∏_p ℤ_p = ℤ`: a rational number integral at every finite place is an integer. -/
theorem rat_mem_range_intCast_of_forall_mem (r : ℚ)
    (h : ∀ w : HeightOneSpectrum ℤ, algebraMap ℚ (w.adicCompletion ℚ) r ∈
      w.adicCompletionIntegers ℚ) : ∃ m : ℤ, (m : ℚ) = r := by
  obtain ⟨m, hm⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ r fun w => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := ℤ) (v := w) r]
    exact h w
  exact ⟨m, by simpa using hm⟩

section SelfDual

open MeasureTheory Set
open scoped ENNReal

/-- The real place of `ℚ` as a ring homomorphism `𝔸_{ℚ,∞} → ℝ`. -/
noncomputable def infiniteAdeleToReal : InfiniteAdeleRing ℚ →+* ℝ :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
    (Pi.evalRingHom (fun v : InfinitePlace ℚ => v.Completion) default)

/-- The real place of `ℚ` as a homeomorphism `𝔸_{ℚ,∞} ≃ₜ ℝ`. -/
noncomputable def infiniteAdeleHomeomorphReal : InfiniteAdeleRing ℚ ≃ₜ ℝ :=
  (Homeomorph.piUnique fun v : InfinitePlace ℚ => v.Completion).trans
    (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph

theorem infiniteAdeleHomeomorphReal_apply (x : InfiniteAdeleRing ℚ) :
    infiniteAdeleHomeomorphReal x = infiniteAdeleToReal x := rfl

theorem infiniteAdeleToReal_algebraMap (r : ℚ) :
    infiniteAdeleToReal (algebraMap ℚ (InfiniteAdeleRing ℚ) r) = r :=
  eq_ratCast (infiniteAdeleToReal.comp (algebraMap ℚ (InfiniteAdeleRing ℚ))) r

/-- The integral finite adèles `∏_p ℤ_p ⊆ 𝔸ᶠ_ℚ`. -/
def finiteIntegralAdeles : Set (FiniteAdeleRing ℤ ℚ) :=
  {y | ∀ w, y w ∈ w.adicCompletionIntegers ℚ}

theorem isOpen_finiteIntegralAdeles : IsOpen finiteIntegralAdeles :=
  RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun _ ↦ Valued.isOpen_valuationSubring _)

theorem isCompact_finiteIntegralAdeles : IsCompact finiteIntegralAdeles := by
  have : ∀ v : HeightOneSpectrum ℤ,
      CompactSpace (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) :=
    fun v => ratAdicCompletionIntegers_compactSpace v
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    (𝓕 := Filter.cofinite)).continuous
  rwa [RestrictedProduct.range_structureMap] at h

/-- The fundamental domain `[0, 1) × ∏_p ℤ_p` for `ℚ` in `𝔸_ℚ`. -/
def adeleFundamentalDomain : Set (AdeleRing ℤ ℚ) :=
  {x | infiniteAdeleToReal x.1 ∈ Ico 0 1 ∧ x.2 ∈ finiteIntegralAdeles}

/-- Two points of the fundamental domain differing by `q ∈ ℚ` coincide: `ℚ ∩ ∏_p ℤ_p = ℤ`
and `ℤ ∩ (-1, 1) = 0`. -/
theorem eq_zero_of_mem_adeleFundamentalDomain (q : ℚ) {y : AdeleRing ℤ ℚ}
    (hy : y ∈ adeleFundamentalDomain) (hqy : algebraMap ℚ _ q + y ∈ adeleFundamentalDomain) :
    q = 0 := by
  obtain ⟨m, rfl⟩ := rat_mem_range_intCast_of_forall_mem q fun w => by
    have h := sub_mem (hqy.2 w) (hy.2 w)
    change algebraMap ℚ (w.adicCompletion ℚ) q + y.2 w - y.2 w ∈ _ at h
    rwa [add_sub_cancel_right] at h
  have h1 := hqy.1
  change infiniteAdeleToReal (algebraMap ℚ _ (m : ℚ) + y.1) ∈ Ico 0 1 at h1
  rw [map_add, infiniteAdeleToReal_algebraMap] at h1
  have h2 := hy.1
  have hlt : ((m : ℚ) : ℝ) < 1 := by linarith [h1.2, h2.1]
  have hgt : -1 < ((m : ℚ) : ℝ) := by linarith [h1.1, h2.2]
  push_cast at hlt hgt ⊢
  have : m = 0 := by
    have := (Int.cast_lt (R := ℝ)).1 (by simpa using hlt : (m : ℝ) < ((1 : ℤ) : ℝ))
    have := (Int.cast_lt (R := ℝ)).1 (by simpa using hgt : ((-1 : ℤ) : ℝ) < (m : ℝ))
    omega
  simp [this]

theorem existsUnique_vadd_mem_adeleFundamentalDomain (x : AdeleRing ℤ ℚ) :
    ∃! g : (algebraMap ℚ (AdeleRing ℤ ℚ)).range.toAddSubgroup,
      g +ᵥ x ∈ adeleFundamentalDomain := by
  obtain ⟨r, hr⟩ := finiteAdele_exists_sub_mem x.2
  set n : ℤ := ⌊infiniteAdeleToReal x.1 - r⌋
  set q₀ : ℚ := -(r + n)
  have hg₀ : algebraMap ℚ _ q₀ + x ∈ adeleFundamentalDomain := by
    refine ⟨?_, fun w => ?_⟩
    · change infiniteAdeleToReal (algebraMap ℚ _ q₀ + x.1) ∈ Ico 0 1
      rw [map_add, infiniteAdeleToReal_algebraMap]
      have h0 := Int.fract_nonneg (infiniteAdeleToReal x.1 - r)
      have h1 := Int.fract_lt_one (infiniteAdeleToReal x.1 - r)
      rw [Int.fract] at h0 h1
      simp only [q₀]
      push_cast
      constructor <;> linarith
    · change algebraMap ℚ (w.adicCompletion ℚ) q₀ + x.2 w ∈ _
      have : algebraMap ℚ (w.adicCompletion ℚ) q₀ + x.2 w =
          (x.2 w - algebraMap ℚ _ r) - (n : w.adicCompletion ℚ) := by
        simp only [q₀]
        rw [map_neg, map_add, map_intCast]; ring
      rw [this]
      exact sub_mem (hr w) (intCast_mem _ n)
  refine ⟨⟨algebraMap ℚ _ q₀, q₀, rfl⟩, hg₀, ?_⟩
  rintro ⟨_, q, rfl⟩ hq
  have key := eq_zero_of_mem_adeleFundamentalDomain (q - q₀) hg₀ (by
    change algebraMap ℚ _ q + x ∈ _ at hq
    convert hq using 1
    rw [map_sub]; abel)
  exact Subtype.ext (by rw [sub_eq_zero.1 key])

/-- The Borel σ-algebra on `𝔸_ℚ`. -/
noncomputable abbrev ratAdeleMeasurableSpace : MeasurableSpace (AdeleRing ℤ ℚ) := borel _

attribute [local instance] ratAdeleMeasurableSpace

instance ratAdele_borelSpace : BorelSpace (AdeleRing ℤ ℚ) := ⟨rfl⟩

theorem measurableSet_adeleFundamentalDomain : MeasurableSet adeleFundamentalDomain := by
  have hc : Continuous fun x : AdeleRing ℤ ℚ => infiniteAdeleToReal x.1 :=
    infiniteAdeleHomeomorphReal.continuous.comp continuous_fst
  have ho : IsOpen {x : AdeleRing ℤ ℚ | x.2 ∈ finiteIntegralAdeles} :=
    isOpen_finiteIntegralAdeles.preimage continuous_snd
  exact (hc.measurable measurableSet_Ico).inter ho.measurableSet

theorem adeleFundamentalDomain_measure_pos_lt_top (μ : Measure (AdeleRing ℤ ℚ))
    [μ.IsAddHaarMeasure] : 0 < μ adeleFundamentalDomain ∧ μ adeleFundamentalDomain < ∞ := by
  have hc : Continuous fun x : AdeleRing ℤ ℚ => infiniteAdeleToReal x.1 :=
    infiniteAdeleHomeomorphReal.continuous.comp continuous_fst
  constructor
  · have hO : IsOpen ({x : AdeleRing ℤ ℚ | infiniteAdeleToReal x.1 ∈ Ioo 0 1} ∩
        {x | x.2 ∈ finiteIntegralAdeles}) :=
      (isOpen_Ioo.preimage hc).inter (isOpen_finiteIntegralAdeles.preimage continuous_snd)
    refine lt_of_lt_of_le (hO.measure_pos μ ⟨(infiniteAdeleHomeomorphReal.symm (1 / 2), 0),
      ?_, fun w => zero_mem _⟩) (measure_mono fun x hx => ⟨Ioo_subset_Ico_self hx.1, hx.2⟩)
    change infiniteAdeleHomeomorphReal (infiniteAdeleHomeomorphReal.symm (1 / 2)) ∈ Ioo 0 1
    rw [Homeomorph.apply_symm_apply]
    norm_num
  · have hK : IsCompact ((infiniteAdeleHomeomorphReal ⁻¹' Icc 0 1) ×ˢ finiteIntegralAdeles) :=
      (infiniteAdeleHomeomorphReal.isCompact_preimage.2 isCompact_Icc).prod
        isCompact_finiteIntegralAdeles
    have hK' : IsCompact ({x : AdeleRing ℤ ℚ | infiniteAdeleToReal x.1 ∈ Icc 0 1 ∧
        x.2 ∈ finiteIntegralAdeles}) := hK
    have hsub : adeleFundamentalDomain ⊆ {x : AdeleRing ℤ ℚ |
        infiniteAdeleToReal x.1 ∈ Icc 0 1 ∧ x.2 ∈ finiteIntegralAdeles} :=
      fun x hx => ⟨Ico_subset_Icc_self hx.1, hx.2⟩
    exact lt_of_le_of_lt (measure_mono hsub) (hK'.measure_lt_top (μ := μ))

/-- The normalisation of §16.1 for `F = ℚ`, `A = 𝔸_ℚ`: the Haar measure `dn` on `𝔸_ℚ` for
which `ℚ\𝔸_ℚ` (fundamental domain `[0, 1) × ∏_p ℤ_p`) has measure `1`. -/
noncomputable def ratAdeleSelfDualMeasure : Measure (AdeleRing ℤ ℚ) :=
  (Measure.addHaar adeleFundamentalDomain)⁻¹ • Measure.addHaar

instance : ratAdeleSelfDualMeasure.IsAddHaarMeasure := by
  obtain ⟨h0, h1⟩ := adeleFundamentalDomain_measure_pos_lt_top
    (Measure.addHaar : Measure (AdeleRing ℤ ℚ))
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 h1.ne) (ENNReal.inv_ne_top.2 h0.ne')

/-- `dn_quotient` at `F = ℚ`, `A = 𝔸_ℚ`. -/
theorem ratAdeleSelfDualMeasure_quotient :
    ∃ D, IsAddFundamentalDomain (algebraMap ℚ (AdeleRing ℤ ℚ)).range.toAddSubgroup D
      ratAdeleSelfDualMeasure ∧ ratAdeleSelfDualMeasure D = 1 := by
  obtain ⟨h0, h1⟩ := adeleFundamentalDomain_measure_pos_lt_top
    (Measure.addHaar : Measure (AdeleRing ℤ ℚ))
  refine ⟨adeleFundamentalDomain, IsAddFundamentalDomain.mk'
    measurableSet_adeleFundamentalDomain.nullMeasurableSet
    existsUnique_vadd_mem_adeleFundamentalDomain, ?_⟩
  rw [ratAdeleSelfDualMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0.ne' h1.ne

end SelfDual

instance ratAdicCompletion_t2Space (v : HeightOneSpectrum ℤ) : T2Space (v.adicCompletion ℚ) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.isEmbedding.t2Space

instance ratAdicCompletion_secondCountableTopology (v : HeightOneSpectrum ℤ) :
    SecondCountableTopology (v.adicCompletion ℚ) :=
  haveI := secondCountable_of_proper (α := ℚ_[Rat.HeightOneSpectrum.primesEquiv v])
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.isEmbedding
    |>.secondCountableTopology

instance ratInfiniteAdeleRing_t2Space : T2Space (InfiniteAdeleRing ℚ) :=
  infiniteAdeleHomeomorphReal.isEmbedding.t2Space

instance ratInfiniteAdeleRing_secondCountableTopology :
    SecondCountableTopology (InfiniteAdeleRing ℚ) :=
  infiniteAdeleHomeomorphReal.isEmbedding.secondCountableTopology

instance ratFiniteAdeleRing_t2Space : T2Space (FiniteAdeleRing ℤ ℚ) :=
  T2Space.of_injective_continuous (f := fun x : FiniteAdeleRing ℤ ℚ =>
    (x : ∀ v : HeightOneSpectrum ℤ, v.adicCompletion ℚ))
    (fun _ _ h => RestrictedProduct.ext _ _ (congrFun h)) RestrictedProduct.continuous_coe

instance ratAdeleRing_t2Space : T2Space (AdeleRing ℤ ℚ) :=
  inferInstanceAs (T2Space (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))

instance heightOneSpectrumInt_countable : Countable (HeightOneSpectrum ℤ) :=
  Countable.of_equiv _ (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm

theorem cofinite_le_principal_compl (S : Finset (HeightOneSpectrum ℤ)) :
    Filter.cofinite ≤ Filter.principal ((S : Set (HeightOneSpectrum ℤ))ᶜ) :=
  Filter.le_principal_iff.2 S.finite_toSet.compl_mem_cofinite

instance ratFiniteAdeleRing_secondCountableTopology :
    SecondCountableTopology (FiniteAdeleRing ℤ ℚ) := by
  let R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ
  let A := fun v : HeightOneSpectrum ℤ =>
    (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))
  have hA : ∀ v, IsOpen (A v) := fun v => Valued.isOpen_valuationSubring _
  let U : Finset (HeightOneSpectrum ℤ) → Set (Πʳ v, [R v, A v]) := fun S =>
    Set.range (RestrictedProduct.inclusion R A (cofinite_le_principal_compl S))
  have hU : ∀ S, SecondCountableTopology (U S) := fun S => by
    have : SecondCountableTopology (Πʳ v, [R v, A v]_[Filter.principal ((S : Set _)ᶜ)]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (RestrictedProduct.isOpenEmbedding_inclusion_principal hA
      (cofinite_le_principal_compl S)).isEmbedding.toHomeomorph.symm.isEmbedding
      |>.secondCountableTopology
  change SecondCountableTopology (Πʳ v, [R v, A v])
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun S => (RestrictedProduct.isOpenEmbedding_inclusion_principal hA
      (cofinite_le_principal_compl S)).isOpen_range) ?_
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  have hfin : {v | x v ∉ A v}.Finite := Filter.eventually_cofinite.1 x.2
  refine ⟨hfin.toFinset, ⟨fun v => x v, Filter.eventually_principal.2 fun v hv => ?_⟩, rfl⟩
  by_contra h
  exact hv (by simpa using h)

instance ratAdeleRing_secondCountableTopology : SecondCountableTopology (AdeleRing ℤ ℚ) :=
  inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))

section Idele

open MeasureTheory

local notation "padicE" => Rat.HeightOneSpectrum.adicCompletion.padicEquiv

theorem norm_padicEquiv_algebraMap_mul (v : HeightOneSpectrum ℤ) (r : ℚ)
    (z : v.adicCompletion ℚ) :
    ‖padicE v (algebraMap ℚ _ r * z)‖ =
      ‖(r : ℚ_[Rat.HeightOneSpectrum.primesEquiv v])‖ * ‖padicE v z‖ := by
  rw [map_mul, padicEquiv_algebraMap, norm_mul]

theorem padic_norm_prime_zpow_eq_one {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hpq : p ≠ q)
    (n : ℤ) : ‖(((p : ℚ) ^ n : ℚ) : ℚ_[q])‖ = 1 := by
  have h1 : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hpq.symm)
  push_cast
  rw [norm_zpow, h1, one_zpow]

theorem finiteAdele_exists_rat_norm_eq_one_aux (S : Finset (HeightOneSpectrum ℤ)) :
    ∀ x : FiniteAdeleRing ℤ ℚ, (∀ w, x w ≠ 0) →
      (∀ w ∉ S, ‖padicE w (x w)‖ = 1) →
      ∃ q : ℚ, q ≠ 0 ∧ ∀ w, ‖padicE w (algebraMap ℚ _ q * x w)‖ = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hx
    exact ⟨1, one_ne_zero, fun w => by simpa using hx w (Finset.notMem_empty w)⟩
  | insert v S hv ih =>
    intro x hx0 hx
    set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    set n := (padicE v (x v)).valuation
    set r₀ : ℚ := (p : ℚ) ^ (-n)
    have hr₀ : r₀ ≠ 0 :=
      zpow_ne_zero _ (by exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
    obtain ⟨r, hr0, hr⟩ := ih (algebraMap ℚ _ r₀ * x) (fun w => by
      change algebraMap ℚ (w.adicCompletion ℚ) r₀ * x w ≠ 0
      exact mul_ne_zero ((map_ne_zero _).2 hr₀) (hx0 w)) fun w hw => by
      change ‖padicE w (algebraMap ℚ (w.adicCompletion ℚ) r₀ * x w)‖ = 1
      rw [norm_padicEquiv_algebraMap_mul]
      by_cases hwv : w = v
      · subst hwv
        have hxv : padicE w (x w) ≠ 0 := by simpa using hx0 w
        rw [Padic.norm_eq_zpow_neg_valuation hxv]
        simp only [r₀]
        push_cast
        rw [norm_zpow, Padic.norm_p, ← zpow_neg_one, ← zpow_mul, ← zpow_add₀]
        · simp [n]
        · exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv w).2.ne_zero
      · rw [padic_norm_prime_zpow_eq_one (Rat.HeightOneSpectrum.primesEquiv v).2
          (fun h => hwv ((Rat.HeightOneSpectrum.primesEquiv).injective
            (Nat.Primes.coe_nat_injective h)).symm), one_mul]
        exact hx w (by simp [hwv, hw])
    refine ⟨r * r₀, mul_ne_zero hr0 hr₀, fun w => ?_⟩
    have := hr w
    change ‖padicE w (algebraMap ℚ (w.adicCompletion ℚ) r *
      (algebraMap ℚ _ r₀ * x w))‖ = 1 at this
    rwa [← mul_assoc, ← map_mul] at this

theorem finiteAdele_exists_rat_norm_eq_one (x : FiniteAdeleRing ℤ ℚ) (hx0 : ∀ w, x w ≠ 0)
    (hfin : ∀ᶠ w in Filter.cofinite, ‖padicE w (x w)‖ = 1) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ w, ‖padicE w (algebraMap ℚ _ q * x w)‖ = 1 := by
  have h : {w | ¬ ‖padicE w (x w)‖ = 1}.Finite := Filter.eventually_cofinite.1 hfin
  exact finiteAdele_exists_rat_norm_eq_one_aux h.toFinset x hx0 fun w hw => by
    by_contra hc; exact hw (by simpa using hc)

/-- The idèle fundamental domain `ℝ_{>0} × ∏_p ℤ_pˣ`. -/
def ideleDomain : Set (AdeleRing ℤ ℚ)ˣ :=
  {t | 0 < infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ∧
    (t : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles ∧
    ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles}

theorem idele_snd_inv_mul (t : (AdeleRing ℤ ℚ)ˣ) (w : HeightOneSpectrum ℤ) :
    ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w * (t : AdeleRing ℤ ℚ).2 w = 1 :=
  congrArg (fun y : AdeleRing ℤ ℚ => y.2 w) (Units.inv_mul t)

theorem idele_fst_inv_mul (t : (AdeleRing ℤ ℚ)ˣ) :
    infiniteAdeleToReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 *
      infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 = 1 := by
  rw [← map_mul]
  exact (congrArg (fun y : AdeleRing ℤ ℚ => infiniteAdeleToReal y.1) (Units.inv_mul t)).trans
    (map_one _)

theorem mem_ideleDomain_iff (t : (AdeleRing ℤ ℚ)ˣ) : t ∈ ideleDomain ↔
    0 < infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ∧
      ∀ w, ‖padicE w ((t : AdeleRing ℤ ℚ).2 w)‖ = 1 := by
  have key : ∀ w, ‖padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ *
      ‖padicE w ((t : AdeleRing ℤ ℚ).2 w)‖ = 1 := fun w => by
    rw [← norm_mul, ← map_mul, idele_snd_inv_mul, map_one, norm_one]
  refine and_congr_right fun _ =>
    ⟨fun ⟨h1, h2⟩ w => ?_, fun h => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have a := (mem_ratAdicCompletionIntegers_iff w _).1 (h1 w)
    have b := (mem_ratAdicCompletionIntegers_iff w _).1 (h2 w)
    have := key w
    nlinarith [norm_nonneg (padicE w ((t : AdeleRing ℤ ℚ).2 w)),
      norm_nonneg (padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w))]
  · exact (mem_ratAdicCompletionIntegers_iff w _).2 (h w).le
  · have := key w
    rw [h w, mul_one] at this
    exact (mem_ratAdicCompletionIntegers_iff w _).2 this.le

/-- `ℚˣ` inside `𝔸_ℚˣ`. -/
noncomputable abbrev ratIdeleUnits : Subgroup (AdeleRing ℤ ℚ)ˣ :=
  (Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom).range

theorem ratUnits_mul_fst (u : ℚˣ) (t : (AdeleRing ℤ ℚ)ˣ) :
    infiniteAdeleToReal ((Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom u * t :
      (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 =
        (u : ℚ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 := by
  change infiniteAdeleToReal
    (algebraMap ℚ (InfiniteAdeleRing ℚ) u * (t : AdeleRing ℤ ℚ).1) = _
  rw [map_mul, infiniteAdeleToReal_algebraMap]

theorem ratUnits_mul_snd (u : ℚˣ) (t : (AdeleRing ℤ ℚ)ˣ) (w : HeightOneSpectrum ℤ) :
    ((Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom u * t :
      (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w =
        algebraMap ℚ (w.adicCompletion ℚ) u * (t : AdeleRing ℤ ℚ).2 w := rfl

theorem eq_one_of_mem_ideleDomain (u : ℚˣ) {y : (AdeleRing ℤ ℚ)ˣ} (hy : y ∈ ideleDomain)
    (huy : Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom u * y ∈ ideleDomain) :
    u = 1 := by
  rw [mem_ideleDomain_iff] at hy huy
  have hnorm : ∀ w : HeightOneSpectrum ℤ,
      ‖((u : ℚ) : ℚ_[Rat.HeightOneSpectrum.primesEquiv w])‖ = 1 := by
    intro w
    have := huy.2 w
    rw [ratUnits_mul_snd, norm_padicEquiv_algebraMap_mul, hy.2 w, mul_one] at this
    exact this
  obtain ⟨m, hm⟩ := rat_mem_range_intCast_of_forall_mem (u : ℚ) fun w => by
    rw [mem_ratAdicCompletionIntegers_iff, padicEquiv_algebraMap]; exact (hnorm w).le
  obtain ⟨m', hm'⟩ := rat_mem_range_intCast_of_forall_mem ((u : ℚ)⁻¹) fun w => by
    rw [mem_ratAdicCompletionIntegers_iff, padicEquiv_algebraMap]
    push_cast; rw [norm_inv, hnorm w, inv_one]
  have hpos : (0 : ℝ) < (u : ℚ) := by
    have := huy.1
    rw [ratUnits_mul_fst] at this
    exact pos_of_mul_pos_left this hy.1.le
  have hmm : m * m' = 1 := by
    have : ((m * m' : ℤ) : ℚ) = 1 := by
      push_cast; rw [hm, hm']; exact mul_inv_cancel₀ u.ne_zero
    exact_mod_cast this
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := by rw [hm]; exact_mod_cast hpos
    exact_mod_cast this
  have : m = 1 := Int.eq_one_of_mul_eq_one_right hm0.le hmm
  ext; rw [← hm, this]; rfl

theorem existsUnique_smul_mem_ideleDomain (t : (AdeleRing ℤ ℚ)ˣ) :
    ∃! g : ratIdeleUnits, g • t ∈ ideleDomain := by
  set x := (t : AdeleRing ℤ ℚ).2
  have hx0 : ∀ w, x w ≠ 0 := fun w h => by
    have := idele_snd_inv_mul t w
    rw [show (t : AdeleRing ℤ ℚ).2 w = 0 from h, mul_zero] at this
    exact zero_ne_one this
  have hfin : ∀ᶠ w in Filter.cofinite, ‖padicE w (x w)‖ = 1 := by
    filter_upwards [(t : AdeleRing ℤ ℚ).2.2,
      ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2.2] with w h1 h2
    have a : ‖padicE w (x w)‖ ≤ 1 := (mem_ratAdicCompletionIntegers_iff w (x w)).1 h1
    have b : ‖padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ ≤ 1 :=
      (mem_ratAdicCompletionIntegers_iff w _).1 h2
    have key :
        ‖padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ *
          ‖padicE w (x w)‖ = 1 := by
      rw [← norm_mul, ← map_mul, idele_snd_inv_mul, map_one, norm_one]
    nlinarith [norm_nonneg (padicE w (x w)),
      norm_nonneg (padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w))]
  obtain ⟨q, hq0, hq⟩ := finiteAdele_exists_rat_norm_eq_one x hx0 hfin
  have htinf : infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ≠ 0 := fun h => by
    have := idele_fst_inv_mul t; rw [h, mul_zero] at this; exact zero_ne_one this
  set q' : ℚ := if 0 < (q : ℝ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 then q else -q
  have hq'0 : q' ≠ 0 := by simp only [q']; split_ifs <;> simp [hq0]
  have hq'pos : 0 < (q' : ℝ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 := by
    simp only [q']
    split_ifs with h
    · exact h
    · push_cast
      have : (q : ℝ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hq0) htinf
      rw [neg_mul]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) this)
  have hq'n : ∀ w, ‖padicE w (algebraMap ℚ _ q' * x w)‖ = 1 := fun w => by
    simp only [q']; split_ifs
    · exact hq w
    · rw [map_neg, neg_mul, map_neg, norm_neg]; exact hq w
  have hmem : Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom (Units.mk0 q' hq'0) * t ∈
      ideleDomain := by
    rw [mem_ideleDomain_iff, ratUnits_mul_fst]
    exact ⟨hq'pos, fun w => by rw [ratUnits_mul_snd]; exact hq'n w⟩
  refine ⟨⟨_, Units.mk0 q' hq'0, rfl⟩, hmem, ?_⟩
  rintro ⟨_, u, rfl⟩ hu
  have h1 : u * (Units.mk0 q' hq'0)⁻¹ = 1 := by
    refine eq_one_of_mem_ideleDomain _ hmem ?_
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
    exact hu
  exact Subtype.ext (by rw [mul_inv_eq_one.1 h1])

/-- The Borel σ-algebra on `𝔸_ℚˣ`. -/
noncomputable abbrev ratIdeleMeasurableSpace : MeasurableSpace (AdeleRing ℤ ℚ)ˣ := borel _

attribute [local instance] ratIdeleMeasurableSpace

instance ratIdele_borelSpace : BorelSpace (AdeleRing ℤ ℚ)ˣ := ⟨rfl⟩

theorem isOpen_ideleDomain : IsOpen ideleDomain := by
  have h1 : Continuous fun t : (AdeleRing ℤ ℚ)ˣ => (t : AdeleRing ℤ ℚ) :=
    Units.continuous_val
  have h2 : Continuous fun t : (AdeleRing ℤ ℚ)ˣ =>
      ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ) :=
    Units.continuous_coe_inv
  have hc1 : Continuous fun t : (AdeleRing ℤ ℚ)ˣ =>
      infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 :=
    (infiniteAdeleHomeomorphReal.continuous.comp continuous_fst).comp h1
  exact (isOpen_Ioi.preimage hc1).inter ((isOpen_finiteIntegralAdeles.preimage
    (continuous_snd.comp h1)).inter (isOpen_finiteIntegralAdeles.preimage (continuous_snd.comp h2)))

theorem ideleDomain_isFundamentalDomain (μ : Measure (AdeleRing ℤ ℚ)ˣ) :
    IsFundamentalDomain ratIdeleUnits ideleDomain μ :=
  IsFundamentalDomain.mk' isOpen_ideleDomain.measurableSet.nullMeasurableSet
    existsUnique_smul_mem_ideleDomain

end Idele

section Content

open MeasureTheory Set
open scoped Pointwise ENNReal NNReal

attribute [local instance] ratAdeleMeasurableSpace

/-- `x ↦ x_∞ ∈ ℝ` on `𝔸_ℚ`. -/
noncomputable def adeleReal (x : AdeleRing ℤ ℚ) : ℝ := infiniteAdeleToReal x.1

theorem continuous_adeleReal : Continuous adeleReal :=
  infiniteAdeleHomeomorphReal.continuous.comp continuous_fst

/-- The adèles with integral finite part, `ℝ × ∏_p ℤ_p`. -/
def adeleIntegralSet : Set (AdeleRing ℤ ℚ) := {x | x.2 ∈ finiteIntegralAdeles}

theorem isOpen_adeleIntegralSet : IsOpen adeleIntegralSet :=
  isOpen_finiteIntegralAdeles.preimage continuous_snd

/-- The `ℝ`-marginal `B ↦ μ(B × ∏_p ℤ_p)` of a Haar measure `μ` on `𝔸_ℚ`. -/
noncomputable def adeleRealMarginal (μ : Measure (AdeleRing ℤ ℚ)) : Measure ℝ :=
  (μ.restrict adeleIntegralSet).map adeleReal

theorem adeleRealMarginal_apply (μ : Measure (AdeleRing ℤ ℚ)) {B : Set ℝ}
    (hB : MeasurableSet B) :
    adeleRealMarginal μ B = μ {x | adeleReal x ∈ B ∧ x.2 ∈ finiteIntegralAdeles} := by
  rw [adeleRealMarginal, Measure.map_apply continuous_adeleReal.measurable hB,
    Measure.restrict_apply (continuous_adeleReal.measurable hB)]
  rfl

instance (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] :
    (adeleRealMarginal μ).IsAddLeftInvariant := by
  refine ⟨fun r => ?_⟩
  set a : AdeleRing ℤ ℚ := (infiniteAdeleHomeomorphReal.symm r, 0)
  have hπ : ∀ x, adeleReal (a + x) = r + adeleReal x := fun x => by
    change infiniteAdeleToReal (a.1 + x.1) = _
    rw [map_add, ← infiniteAdeleHomeomorphReal_apply, Homeomorph.apply_symm_apply]; rfl
  have hpre : (a + ·) ⁻¹' adeleIntegralSet = adeleIntegralSet := by
    ext x; change (0 + x.2) ∈ finiteIntegralAdeles ↔ x.2 ∈ finiteIntegralAdeles; rw [zero_add]
  have hinv : (μ.restrict adeleIntegralSet).map (a + ·) = μ.restrict adeleIntegralSet := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map (measurable_const_add a) isOpen_adeleIntegralSet.measurableSet,
      map_add_left_eq_self]
  rw [adeleRealMarginal, Measure.map_map (measurable_const_add r)
    continuous_adeleReal.measurable]
  conv_rhs => rw [← hinv]
  rw [Measure.map_map continuous_adeleReal.measurable (measurable_const_add a)]
  congr 1
  funext x
  exact (hπ x).symm

instance (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] :
    IsFiniteMeasureOnCompacts (adeleRealMarginal μ) := by
  refine ⟨fun K hK => ?_⟩
  rw [adeleRealMarginal_apply μ hK.isClosed.measurableSet]
  have hC : IsCompact ((infiniteAdeleHomeomorphReal ⁻¹' K) ×ˢ finiteIntegralAdeles) :=
    (infiniteAdeleHomeomorphReal.isCompact_preimage.2 hK).prod isCompact_finiteIntegralAdeles
  have hC' : IsCompact {x : AdeleRing ℤ ℚ | adeleReal x ∈ K ∧ x.2 ∈ finiteIntegralAdeles} :=
    hC
  exact hC'.measure_lt_top

theorem adeleRealMarginal_eq_smul (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] :
    adeleRealMarginal μ = (adeleRealMarginal μ).addHaarScalarFactor volume • volume :=
  Measure.isAddLeftInvariant_eq_smul _ _

theorem measure_adeleReal_Ico (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] (r : ℝ) :
    μ {x | adeleReal x ∈ Ico 0 r ∧ x.2 ∈ finiteIntegralAdeles} =
      ((adeleRealMarginal μ).addHaarScalarFactor volume : ℝ≥0∞) * ENNReal.ofReal r := by
  rw [← adeleRealMarginal_apply μ measurableSet_Ico]
  refine (congrArg (fun ν : Measure ℝ => ν (Ico 0 r)) (adeleRealMarginal_eq_smul μ)).trans ?_
  simp only [Measure.smul_apply, Real.volume_Ico, sub_zero, ENNReal.smul_def, smul_eq_mul]

/-- The content of an idèle of `ℝ_{>0} × ∏_p ℤ_pˣ` is its real component. -/
theorem distribHaarChar_of_mem_ideleDomain {t : (AdeleRing ℤ ℚ)ˣ} (ht : t ∈ ideleDomain) :
    (distribHaarChar (AdeleRing ℤ ℚ) t : ℝ) =
      infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 := by
  obtain ⟨h0, h1, h2⟩ := ht
  set s := {x : AdeleRing ℤ ℚ | adeleReal x ∈ Ico 0 1 ∧ x.2 ∈ finiteIntegralAdeles}
  have hs : s = adeleFundamentalDomain := rfl
  set T := infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1
  have hts : t • s = {x | adeleReal x ∈ Ico 0 T ∧ x.2 ∈ finiteIntegralAdeles} := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem, Units.smul_def]
    have hT :
        infiniteAdeleToReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 = T⁻¹ :=
      eq_inv_of_mul_eq_one_left (idele_fst_inv_mul t)
    change (infiniteAdeleToReal
      (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 * x.1) ∈ Ico 0 1 ∧ _) ↔ _
    rw [map_mul, hT]
    refine and_congr ?_ ⟨fun h w => ?_, fun h w => ?_⟩
    · change T⁻¹ * adeleReal x ∈ Ico 0 1 ↔ adeleReal x ∈ Ico 0 T
      simp only [mem_Ico, ← div_eq_inv_mul, le_div_iff₀ h0, div_lt_iff₀ h0, zero_mul, one_mul]
    · have := mul_mem (h1 w) (h w)
      change (t : AdeleRing ℤ ℚ).2 w *
        (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w * x.2 w) ∈ _ at this
      rwa [← mul_assoc, mul_comm ((t : AdeleRing ℤ ℚ).2 w), idele_snd_inv_mul,
        one_mul] at this
    · exact mul_mem (h2 w) (h w)
  obtain ⟨hp, hf⟩ := adeleFundamentalDomain_measure_pos_lt_top
    (Measure.addHaar : Measure (AdeleRing ℤ ℚ))
  have key := distribHaarChar_eq_of_measure_smul_eq_mul (g := t) (μ := Measure.addHaar)
    (s := s) hp.ne' hf.ne (r := T.toNNReal) (by
      have hs1 : Measure.addHaar s = _ := measure_adeleReal_Ico Measure.addHaar 1
      rw [hts, measure_adeleReal_Ico, hs1, ENNReal.ofReal_one, mul_one, mul_comm]
      rfl)
  rw [key, Real.coe_toNNReal _ h0.le]

attribute [local instance] ratIdeleMeasurableSpace

theorem infiniteAdeleToReal_injective : Function.Injective infiniteAdeleToReal := fun a b h => by
  rw [← infiniteAdeleHomeomorphReal_apply, ← infiniteAdeleHomeomorphReal_apply] at h
  exact infiniteAdeleHomeomorphReal.injective h

/-- The idèle `(r, 1, 1, …)` for `r ≠ 0`. -/
noncomputable def realIdele (r : ℝ) (hr : r ≠ 0) : (AdeleRing ℤ ℚ)ˣ where
  val := (infiniteAdeleHomeomorphReal.symm r, 1)
  inv := (infiniteAdeleHomeomorphReal.symm r⁻¹, 1)
  val_inv := Prod.ext (infiniteAdeleToReal_injective (by
    change infiniteAdeleToReal (infiniteAdeleHomeomorphReal.symm r *
      infiniteAdeleHomeomorphReal.symm r⁻¹) = infiniteAdeleToReal 1
    rw [map_mul, ← infiniteAdeleHomeomorphReal_apply, ← infiniteAdeleHomeomorphReal_apply,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, mul_inv_cancel₀ hr, map_one]))
    (mul_one _)
  inv_val := Prod.ext (infiniteAdeleToReal_injective (by
    change infiniteAdeleToReal (infiniteAdeleHomeomorphReal.symm r⁻¹ *
      infiniteAdeleHomeomorphReal.symm r) = infiniteAdeleToReal 1
    rw [map_mul, ← infiniteAdeleHomeomorphReal_apply, ← infiniteAdeleHomeomorphReal_apply,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, inv_mul_cancel₀ hr, map_one]))
    (mul_one _)

theorem realIdele_fst (r : ℝ) (hr : r ≠ 0) :
    infiniteAdeleToReal ((realIdele r hr : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 = r := by
  change infiniteAdeleHomeomorphReal (infiniteAdeleHomeomorphReal.symm r) = r
  exact Homeomorph.apply_symm_apply _ _

theorem realIdele_mem_ideleDomain {r : ℝ} (hr : 0 < r) : realIdele r hr.ne' ∈ ideleDomain := by
  rw [mem_ideleDomain_iff, realIdele_fst]
  refine ⟨hr, fun w => ?_⟩
  change ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w (1 : w.adicCompletion ℚ)‖ = 1
  rw [map_one, norm_one]

theorem mul_mem_ideleDomain_iff {d : (AdeleRing ℤ ℚ)ˣ} (hd : d ∈ ideleDomain)
    (t : (AdeleRing ℤ ℚ)ˣ) : d * t ∈ ideleDomain ↔ t ∈ ideleDomain := by
  rw [mem_ideleDomain_iff] at hd
  rw [mem_ideleDomain_iff, mem_ideleDomain_iff]
  have h1 : infiniteAdeleToReal ((d * t : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 =
      infiniteAdeleToReal (d : AdeleRing ℤ ℚ).1 *
        infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 :=
    map_mul _ _ _
  have h2 : ∀ w, ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
      (((d * t : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ =
      ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w ((t : AdeleRing ℤ ℚ).2 w)‖ := by
    intro w
    change ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
      ((d : AdeleRing ℤ ℚ).2 w * (t : AdeleRing ℤ ℚ).2 w)‖ = _
    rw [map_mul, norm_mul, hd.2 w, one_mul]
  simp only [h1, h2]
  exact and_congr_left' (mul_pos_iff_of_pos_left hd.1)

/-- `L(t) = log t_∞ / 2`; it agrees with `log |t|^{1/2}` on the idèle domain. -/
noncomputable def ideleLog (t : (AdeleRing ℤ ℚ)ˣ) : ℝ :=
  Real.log (infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1) / 2

theorem measurable_ideleLog : Measurable ideleLog :=
  (Real.measurable_log.comp (continuous_adeleReal.comp Units.continuous_val).measurable).div_const _

theorem measurableSet_ideleDomain : MeasurableSet ideleDomain := isOpen_ideleDomain.measurableSet

/-- The pushforward of a Haar measure of `𝔸_ℚˣ`, restricted to the idèle domain, along
`L`. -/
noncomputable def ideleLogMeasure (μ : Measure (AdeleRing ℤ ℚ)ˣ) : Measure ℝ :=
  (μ.restrict ideleDomain).map ideleLog

instance (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    (ideleLogMeasure μ).IsAddLeftInvariant := by
  refine ⟨fun r => ?_⟩
  have hd := realIdele_mem_ideleDomain (Real.exp_pos (2 * r))
  set d := realIdele _ (Real.exp_pos (2 * r)).ne'
  have hpre : (d * ·) ⁻¹' ideleDomain = ideleDomain := by
    ext t; exact mul_mem_ideleDomain_iff hd t
  have hinv : (μ.restrict ideleDomain).map (d * ·) = μ.restrict ideleDomain := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map (measurable_const_mul d) measurableSet_ideleDomain,
      map_mul_left_eq_self]
  rw [ideleLogMeasure, Measure.map_map (measurable_const_add r) measurable_ideleLog]
  conv_rhs => rw [← hinv]
  rw [Measure.map_map measurable_ideleLog (measurable_const_mul d)]
  refine Measure.map_congr ((ae_restrict_iff' measurableSet_ideleDomain).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  have ht0 := ht.1
  change r + Real.log _ / 2 = Real.log (infiniteAdeleToReal ((d * t : (AdeleRing ℤ ℚ)ˣ) :
    AdeleRing ℤ ℚ).1) / 2
  rw [show infiniteAdeleToReal ((d * t : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 =
      infiniteAdeleToReal (d : AdeleRing ℤ ℚ).1 *
        infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 from
      map_mul _ _ _, realIdele_fst, Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_exp]
  ring

theorem isCompact_ideleBox (a b : ℝ) : IsCompact {t : (AdeleRing ℤ ℚ)ˣ |
    (adeleReal t ∈ Icc a b ∧ (t : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles) ∧
    (adeleReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ) ∈ Icc b⁻¹ a⁻¹ ∧
      ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles)} := by
  have hC : ∀ a b : ℝ, IsCompact {x : AdeleRing ℤ ℚ | adeleReal x ∈ Icc a b ∧
      x.2 ∈ finiteIntegralAdeles} := fun a b =>
    (infiniteAdeleHomeomorphReal.isCompact_preimage.2 isCompact_Icc).prod
      isCompact_finiteIntegralAdeles
  have := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hC a b).prod ((hC b⁻¹ a⁻¹).image MulOpposite.continuous_op))
  refine this.of_isClosed_subset ?_ ?_
  · have hv := Units.continuous_val (M := AdeleRing ℤ ℚ)
    have hi := Units.continuous_coe_inv (M := AdeleRing ℤ ℚ)
    have hZ := isCompact_finiteIntegralAdeles.isClosed
    exact ((isClosed_Icc.preimage (continuous_adeleReal.comp hv)).inter
      (hZ.preimage (continuous_snd.comp hv))).inter ((isClosed_Icc.preimage
      (continuous_adeleReal.comp hi)).inter (hZ.preimage (continuous_snd.comp hi)))
  · intro t ht
    exact ⟨ht.1, ⟨_, ht.2, rfl⟩⟩

instance (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    IsFiniteMeasureOnCompacts (ideleLogMeasure μ) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  rw [ideleLogMeasure, Measure.map_apply measurable_ideleLog hK.isClosed.measurableSet,
    Measure.restrict_apply (measurable_ideleLog hK.isClosed.measurableSet)]
  refine lt_of_le_of_lt (measure_mono fun t ht => ?_)
    ((isCompact_ideleBox (Real.exp (2 * a)) (Real.exp (2 * b))).measure_lt_top (μ := μ))
  obtain ⟨htK, h0, h1, h2⟩ := ht
  have hL : Real.exp (2 * ideleLog t) = adeleReal t := by
    rw [ideleLog, mul_div_cancel₀ _ two_ne_zero, Real.exp_log h0]; rfl
  have hinv :
      adeleReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ) = (adeleReal t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (idele_fst_inv_mul t)
  have hla := ha htK
  have hlb := hb htK
  have e1 : Real.exp (2 * a) ≤ adeleReal t := hL ▸ Real.exp_le_exp.2 (by linarith)
  have e2 : adeleReal t ≤ Real.exp (2 * b) := hL ▸ Real.exp_le_exp.2 (by linarith)
  refine ⟨⟨⟨e1, e2⟩, h1⟩, ⟨?_, ?_⟩, h2⟩ <;> rw [hinv]
  · exact inv_anti₀ h0 e2
  · exact inv_anti₀ (Real.exp_pos _) e1

theorem ideleLogMeasure_Ioo_pos (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    0 < ideleLogMeasure μ (Ioo 0 1) := by
  rw [ideleLogMeasure, Measure.map_apply measurable_ideleLog measurableSet_Ioo,
    Measure.restrict_apply (measurable_ideleLog measurableSet_Ioo)]
  have hO : IsOpen (ideleDomain ∩
      {t : (AdeleRing ℤ ℚ)ˣ | adeleReal t ∈ Ioo 1 (Real.exp 2)}) :=
    isOpen_ideleDomain.inter (isOpen_Ioo.preimage (continuous_adeleReal.comp Units.continuous_val))
  have hmem := realIdele_mem_ideleDomain (Real.exp_pos 1)
  refine lt_of_lt_of_le (hO.measure_pos μ ⟨_, hmem, ?_⟩)
    (measure_mono fun t ht => ⟨?_, ht.1⟩)
  · show infiniteAdeleToReal ((realIdele (Real.exp 1) (Real.exp_pos 1).ne' :
      (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 ∈ Ioo 1 (Real.exp 2)
    rw [realIdele_fst]
    exact ⟨by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero], Real.exp_lt_exp.2 one_lt_two⟩
  · obtain ⟨h1, h2⟩ := ht.2
    change Real.log (adeleReal t) / 2 ∈ Ioo 0 1
    have := Real.log_lt_log (by linarith) h2
    rw [Real.log_exp] at this
    exact ⟨by linarith [Real.log_pos h1], by linarith⟩

/-- The idèle Haar scale: `L_*(μ|_D) = k_μ · Lebesgue`. -/
noncomputable def ideleLogScale (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] : ℝ≥0 :=
  (ideleLogMeasure μ).addHaarScalarFactor volume

theorem ideleLogScale_ne_zero (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    ideleLogScale μ ≠ 0 := fun h => by
  have h1 := Measure.isAddLeftInvariant_eq_smul (ideleLogMeasure μ) volume
  have h2 := ideleLogMeasure_Ioo_pos μ
  rw [h1, show (ideleLogMeasure μ).addHaarScalarFactor volume = 0 from h, zero_smul] at h2
  exact lt_irrefl _ h2

/-- The measure `da` on `Z_A\A_A ≅ 𝔸_ℚˣ` of §16.1. -/
noncomputable def ratIdeleMeasure : Measure (AdeleRing ℤ ℚ)ˣ :=
  ((ideleLogScale Measure.haar : ℝ≥0∞))⁻¹ • Measure.haar

instance : ratIdeleMeasure.IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (ideleLogScale_ne_zero _)))

theorem ideleLogMeasure_ratIdeleMeasure : ideleLogMeasure ratIdeleMeasure = volume := by
  have h1 := Measure.isAddLeftInvariant_eq_smul (ideleLogMeasure (Measure.haar :
    Measure (AdeleRing ℤ ℚ)ˣ)) volume
  rw [ratIdeleMeasure, ideleLogMeasure, Measure.restrict_smul, Measure.map_smul,
    ← ideleLogMeasure, h1, ← ideleLogScale]
  ext s hs
  rw [Measure.smul_apply, Measure.coe_nnreal_smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (ideleLogScale_ne_zero _)) ENNReal.coe_ne_top,
    one_mul]

/-- `da_quotient` at `F = ℚ`, `A = 𝔸_ℚ`. -/
theorem ratIdeleMeasure_quotient :
    ∃ D, IsFundamentalDomain (Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom).range D
      ratIdeleMeasure ∧
    (ratIdeleMeasure.restrict D).map
        (fun t : (AdeleRing ℤ ℚ)ˣ => Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) =
      if Set.range (fun t : (AdeleRing ℤ ℚ)ˣ =>
          Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) = Set.univ then volume
      else Measure.count.restrict
        (Set.range fun t : (AdeleRing ℤ ℚ)ˣ =>
          Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) := by
  have hrange : Set.range (fun t : (AdeleRing ℤ ℚ)ˣ =>
      Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ⟨realIdele _ (Real.exp_pos (2 * y)).ne', ?_⟩
    change Real.log (distribHaarChar (AdeleRing ℤ ℚ) (realIdele _ _) : ℝ) / 2 = y
    rw [distribHaarChar_of_mem_ideleDomain (realIdele_mem_ideleDomain (Real.exp_pos _)),
      realIdele_fst, Real.log_exp]
    ring
  refine ⟨ideleDomain, ideleDomain_isFundamentalDomain _, ?_⟩
  rw [if_pos hrange, ← ideleLogMeasure_ratIdeleMeasure, ideleLogMeasure]
  refine Measure.map_congr ((ae_restrict_iff' measurableSet_ideleDomain).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  change Real.log (distribHaarChar (AdeleRing ℤ ℚ) t : ℝ) / 2 = ideleLog t
  rw [distribHaarChar_of_mem_ideleDomain ht]; rfl

end Content

section MaximalCompact

open MeasureTheory Set Matrix
open scoped ENNReal NNReal

/-- `∏_p ℤ_p` as a subring of `𝔸ᶠ_ℚ`. -/
def finiteIntegralSubring : Subring (FiniteAdeleRing ℤ ℚ) where
  carrier := finiteIntegralAdeles
  mul_mem' ha hb := fun w => mul_mem (ha w) (hb w)
  one_mem' := fun _ => one_mem _
  add_mem' ha hb := fun w => add_mem (ha w) (hb w)
  zero_mem' := fun _ => zero_mem _
  neg_mem' ha w := neg_mem (ha w)

/-- `x ↦ x_∞` as a ring homomorphism `𝔸_ℚ → ℝ`. -/
noncomputable def adeleRealHom : AdeleRing ℤ ℚ →+* ℝ :=
  infiniteAdeleToReal.comp (RingHom.fst _ _)

/-- `x ↦ x_f` as a ring homomorphism `𝔸_ℚ → 𝔸ᶠ_ℚ`. -/
noncomputable def adeleFiniteHom : AdeleRing ℤ ℚ →+* FiniteAdeleRing ℤ ℚ :=
  RingHom.snd _ _

/-- A matrix over `𝔸_ℚ` with all finite parts of entries in `∏_p ℤ_p`. -/
def IsIntegralMatrix (M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) : Prop :=
  ∀ i j, adeleFiniteHom (M i j) ∈ finiteIntegralSubring

theorem IsIntegralMatrix.mul {M N : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)}
    (hM : IsIntegralMatrix M) (hN : IsIntegralMatrix N) : IsIntegralMatrix (M * N) := fun i j => by
  rw [Matrix.mul_apply, map_sum]
  exact Subring.sum_mem _ fun k _ => by rw [map_mul]; exact mul_mem (hM i k) (hN k j)

theorem isIntegralMatrix_one : IsIntegralMatrix 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · rw [map_one]; exact one_mem _
  · rw [map_zero]; exact zero_mem _

/-- The real component of a matrix over `𝔸_ℚ`. -/
noncomputable abbrev adeleRealMatrix (M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) :
    Matrix (Fin 2) (Fin 2) ℝ := M.map adeleRealHom

theorem realPart_mul (M N : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) :
    adeleRealMatrix (M * N) = adeleRealMatrix M * adeleRealMatrix N := Matrix.map_mul

theorem adeleRealMatrix_inv_eq_transpose {g : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (h : (adeleRealMatrix g)ᵀ * adeleRealMatrix g = 1) :
    adeleRealMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) :
      Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) = (adeleRealMatrix g)ᵀ := by
  have h1 : adeleRealMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) : Matrix (Fin 2) (Fin 2) _) *
      adeleRealMatrix g = 1 := by
    rw [← realPart_mul, Units.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have h2 : adeleRealMatrix g * (adeleRealMatrix g)ᵀ = 1 := mul_eq_one_comm.1 h
  calc _ = adeleRealMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) : Matrix (Fin 2) (Fin 2) _) *
        (adeleRealMatrix g * (adeleRealMatrix g)ᵀ) := by rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The maximal compact subgroup `K = O(2) × ∏_p GL₂(ℤ_p)` of `GL₂(𝔸_ℚ)`. -/
def ratAdelicMaximalCompact : Subgroup (GL (Fin 2) (AdeleRing ℤ ℚ)) where
  carrier := {g | IsIntegralMatrix g ∧
    IsIntegralMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) :
      Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) ∧ (adeleRealMatrix g)ᵀ * adeleRealMatrix g = 1}
  one_mem' := ⟨isIntegralMatrix_one, by rw [inv_one]; exact isIntegralMatrix_one, by
    change (Matrix.map 1 adeleRealHom)ᵀ * Matrix.map 1 adeleRealHom = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.one_mul]⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2, hg3⟩ ⟨hh1, hh2, hh3⟩
    refine ⟨hg1.mul hh1, ?_, ?_⟩
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact hh2.mul hg2
    · rw [Units.val_mul, realPart_mul, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (adeleRealMatrix g)ᵀ, hg3, Matrix.one_mul, hh3]
  inv_mem' := by
    rintro g ⟨hg1, hg2, hg3⟩
    refine ⟨hg2, by rw [inv_inv]; exact hg1, ?_⟩
    rw [adeleRealMatrix_inv_eq_transpose hg3, Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hg3

theorem orthogonal_entry_le {O : Matrix (Fin 2) (Fin 2) ℝ} (h : Oᵀ * O = 1) (i j : Fin 2) :
    O i j ∈ Icc (-1 : ℝ) 1 := by
  have hj := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    at hj
  have : O i j ^ 2 ≤ 1 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (O 0 j), sq_nonneg (O 1 j)]
  exact ⟨by nlinarith [sq_nonneg (O i j + 1)], by nlinarith [sq_nonneg (O i j - 1)]⟩

theorem continuous_adeleRealMatrix : Continuous adeleRealMatrix :=
  continuous_id.matrix_map continuous_adeleReal

theorem isClosed_isIntegralMatrix : IsClosed {M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ) |
    IsIntegralMatrix M} := by
  simp only [IsIntegralMatrix, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isCompact_finiteIntegralAdeles.isClosed.preimage
      (continuous_snd.comp ((continuous_apply j).comp (continuous_apply i)))

theorem isClosed_ratAdelicMaximalCompact :
    IsClosed (ratAdelicMaximalCompact : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) := by
  have hv := Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ))
  have hi := Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ))
  have ho : Continuous fun g : GL (Fin 2) (AdeleRing ℤ ℚ) =>
      (adeleRealMatrix g)ᵀ * adeleRealMatrix g :=
    ((continuous_adeleRealMatrix.comp hv).matrix_transpose).matrix_mul
      (continuous_adeleRealMatrix.comp hv)
  exact (isClosed_isIntegralMatrix.preimage hv).inter
    ((isClosed_isIntegralMatrix.preimage hi).inter (isClosed_singleton.preimage ho))

/-- The box `[-1, 1] × ∏_p ℤ_p` in `𝔸_ℚ`. -/
def adeleUnitBox : Set (AdeleRing ℤ ℚ) :=
  {x | adeleReal x ∈ Icc (-1) 1 ∧ x.2 ∈ finiteIntegralAdeles}

theorem isCompact_adeleUnitBox : IsCompact adeleUnitBox :=
  (infiniteAdeleHomeomorphReal.isCompact_preimage.2 isCompact_Icc).prod
    isCompact_finiteIntegralAdeles

theorem isCompact_matrixUnitBox : IsCompact {M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ) |
    ∀ i j, M i j ∈ adeleUnitBox} := by
  have h : {M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ) | ∀ i j, M i j ∈ adeleUnitBox} =
      Set.univ.pi fun _ => Set.univ.pi fun _ => adeleUnitBox := by
    ext M; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_adeleUnitBox

theorem isCompact_ratAdelicMaximalCompact :
    IsCompact (ratAdelicMaximalCompact : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) := by
  have hS := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (isCompact_matrixUnitBox.prod (isCompact_matrixUnitBox.image MulOpposite.continuous_op))
  refine hS.of_isClosed_subset isClosed_ratAdelicMaximalCompact ?_
  rintro g ⟨hg1, hg2, hg3⟩
  have hg3' : (adeleRealMatrix g)ᵀᵀ * (adeleRealMatrix g)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hg3
  refine ⟨fun i j => ⟨orthogonal_entry_le hg3 i j, hg1 i j⟩,
    ⟨_, fun i j => ⟨?_, hg2 i j⟩, rfl⟩⟩
  have := orthogonal_entry_le hg3' i j
  rwa [← adeleRealMatrix_inv_eq_transpose hg3] at this

/-- The Borel σ-algebra on `GL₂(𝔸_ℚ)`. -/
noncomputable abbrev ratAdelicGLMeasurableSpace :
    MeasurableSpace (GL (Fin 2) (AdeleRing ℤ ℚ)) :=
  borel _

attribute [local instance] ratAdelicGLMeasurableSpace

instance ratAdelicGL_borelSpace : BorelSpace (GL (Fin 2) (AdeleRing ℤ ℚ)) := ⟨rfl⟩

instance ratAdelicMaximalCompact_compactSpace : CompactSpace ratAdelicMaximalCompact :=
  isCompact_iff_compactSpace.1 isCompact_ratAdelicMaximalCompact

/-- The normalised Haar measure `dk` on `K = O(2) × ∏_p GL₂(ℤ_p)`. -/
noncomputable def ratAdelicMaximalCompactMeasure : Measure ratAdelicMaximalCompact :=
  Measure.haarMeasure ⊤

instance : ratAdelicMaximalCompactMeasure.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

instance : IsProbabilityMeasure ratAdelicMaximalCompactMeasure :=
  ⟨by
    show Measure.haarMeasure ⊤ univ = 1
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
      ratAdelicMaximalCompact))⟩

instance mulOpposite_secondCountableTopology {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology

instance units_secondCountableTopology {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  Units.isEmbedding_embedProduct.secondCountableTopology

theorem continuous_upperRightHom : Continuous fun x : AdeleRing ℤ ℚ =>
    (Matrix.GeneralLinearGroup.upperRightHom x : GL (Fin 2) (AdeleRing ℤ ℚ)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom] <;> fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom] <;> fun_prop

end MaximalCompact

section Iwasawa

open MeasureTheory Set Matrix
open scoped ENNReal NNReal

attribute [local instance] ratAdeleMeasurableSpace ratIdeleMeasurableSpace
  ratAdelicGLMeasurableSpace

/-- `t ↦ diag(t, 1)` (the module's `gl2Diagonal`) is continuous on `𝔸_ℚˣ`. -/
theorem continuous_gl2Diagonal_one : Continuous fun t : (AdeleRing ℤ ℚ)ˣ =>
    AutomorphicForm.gl2Diagonal (AdeleRing ℤ ℚ) ![t, 1] := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [AutomorphicForm.gl2Diagonal, Matrix.diagonal] <;> fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [AutomorphicForm.gl2Diagonal, Matrix.diagonal] <;> fun_prop

/-- The Iwasawa map `(t, x, κ) ↦ diag(t, 1) n(x) κ`. -/
noncomputable def iwasawaMap
    (p : (AdeleRing ℤ ℚ)ˣ × AdeleRing ℤ ℚ × ratAdelicMaximalCompact) :
    GL (Fin 2) (AdeleRing ℤ ℚ) :=
  AutomorphicForm.gl2Diagonal (AdeleRing ℤ ℚ) ![p.1, 1] *
    Matrix.GeneralLinearGroup.upperRightHom p.2.1 * p.2.2

theorem continuous_iwasawaMap : Continuous iwasawaMap :=
  ((continuous_gl2Diagonal_one.comp continuous_fst).mul
    (continuous_upperRightHom.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

/-- The product measure `da ⊗ dn ⊗ dk` on `𝔸_ℚˣ × 𝔸_ℚ × K`. -/
noncomputable def iwasawaProductMeasure :
    Measure ((AdeleRing ℤ ℚ)ˣ × AdeleRing ℤ ℚ × ratAdelicMaximalCompact) :=
  ratIdeleMeasure.prod (ratAdeleSelfDualMeasure.prod ratAdelicMaximalCompactMeasure)

/-- The measure `ω₀` on `Z_A\G_A` that the Iwasawa coordinates define: the image of
`da ⊗ dn ⊗ dk` under `(t, x, κ) ↦ Z_A · diag(t, 1) n(x) κ`, so that `c = 1`. -/
noncomputable def ratAdelicIwasawaMeasure : Measure (Quotient (QuotientGroup.rightRel
    (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ))))) :=
  (iwasawaProductMeasure.map iwasawaMap).map Quotient.mk''

/-- The integration formula of §16.1 for `ω₀ = ratAdelicIwasawaMeasure` with `c = 1`. -/
theorem lintegral_ratAdelicIwasawaMeasure (f : GL (Fin 2) (AdeleRing ℤ ℚ) → ℝ≥0∞)
    (hf : Measurable f)
    (hZ : ∀ z ∈ Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)), ∀ g, f (z * g) = f g) :
    ∫⁻ q, f (Quotient.out q) ∂ratAdelicIwasawaMeasure =
      1 * ∫⁻ t, ∫⁻ x, ∫⁻ κ,
        f (AutomorphicForm.gl2Diagonal (AdeleRing ℤ ℚ) ![t, 1] *
          Matrix.GeneralLinearGroup.upperRightHom x * κ)
          ∂ratAdelicMaximalCompactMeasure ∂ratAdeleSelfDualMeasure ∂ratIdeleMeasure := by
  have hout : (fun g => f (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ))))))) =
        f := by
    funext g
    have h := Quotient.mk_out (s := QuotientGroup.rightRel
      (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)))) g
    rw [QuotientGroup.rightRel_apply] at h
    have := hZ _ h (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ))))))
    rw [inv_mul_cancel_right] at this
    exact this.symm
  have hmeas : Measurable fun q : Quotient (QuotientGroup.rightRel
      (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)))) => f (Quotient.out q) :=
    measurable_from_quotient.2 (by
      rw [show ((fun q : Quotient (QuotientGroup.rightRel
        (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)))) => f (Quotient.out q)) ∘
          Quotient.mk'') = f from hout]
      exact hf)
  rw [one_mul, ratAdelicIwasawaMeasure, lintegral_map hmeas measurable_quotient_mk'', hout,
    lintegral_map hf continuous_iwasawaMap.measurable, iwasawaProductMeasure,
    lintegral_prod (fun p => f (iwasawaMap p))
      (hf.comp continuous_iwasawaMap.measurable).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [lintegral_prod (fun p => f (iwasawaMap (t, p))) (hf.comp (continuous_iwasawaMap.comp
    (Continuous.prodMk_right t)).measurable).aemeasurable]
  rfl

end Iwasawa

end AutomorphicForm.RatIwasawaPrep

namespace AutomorphicForm

section RatIwasawa

open IsDedekindDomain NumberField RatIwasawaPrep

attribute [local instance] RatIwasawaPrep.ratAdeleMeasurableSpace
  RatIwasawaPrep.ratIdeleMeasurableSpace RatIwasawaPrep.ratAdelicGLMeasurableSpace

/-- Instance: the Haar normalisation of §16.1 at `F = ℚ`, `A = 𝔸_ℚ`,
`K = O(2) × ∏_p GL₂(ℤ_p)`: `dn` is the Haar measure of `𝔸_ℚ` giving `ℚ\𝔸_ℚ` (fundamental domain
`[0, 1) × ∏_p ℤ_p`) measure `1`, `dk` is the normalised Haar measure of `K`, `da` is the Haar
measure of `𝔸_ℚˣ` with `L_*(da|_D) = dx` on the fundamental domain `D = ℝ_{>0} × ∏_p ℤ_pˣ` of
`ℚˣ` (`L = log |·|^{1/2}`, onto `ℝ`, so the Lebesgue branch of `da_quotient` is the one used),
`ω₀` is the measure the Iwasawa coordinates `diag(t, 1) n(x) κ` define and `c = 1`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 273-274.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
def ratIwasawaNorm_prepWitness :
    IwasawaNormalisation ℚ (AdeleRing ℤ ℚ) ratAdelicMaximalCompact ratAdelicIwasawaMeasure where
  dn := ratAdeleSelfDualMeasure
  dn_haar := inferInstance
  dn_quotient := ratAdeleSelfDualMeasure_quotient
  dk := ratAdelicMaximalCompactMeasure
  dk_haar := inferInstance
  dk_prob := inferInstance
  da := ratIdeleMeasure
  da_haar := inferInstance
  da_quotient := ratIdeleMeasure_quotient
  c := 1
  lintegral_eq := lintegral_ratAdelicIwasawaMeasure

end RatIwasawa

end AutomorphicForm
