/-
The quantum dimension of the simple modules of a quantum group as a function of the highest
weight.
-/
import Canon.Lemmas.QHolonomic.ProperSum
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.WeightForm
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Polynomial.Roots

/-!
# The quantum dimension is a `q`-proper function of the highest weight

Let `C` be a Cartan datum of finite type and `s` a unit of a field `K` that is not a root of
unity; the quantum group has the parameter `v = s ^ D`.  The quantum dimension of the simple
module `V_λ` of dominant highest weight `λ` is the trace of `K_{-2ρ}` on `V_λ`.  By Weyl's
character formula it is the quotient of two alternating sums over the Weyl group,

`trace K_{-2ρ} = (∑ w, sgn w * s ^ (-D (2ρ, w (λ + ρ)))) / (∑ w, sgn w * s ^ (-D (2ρ, w ρ)))`,

and the numerator is a finite sum of exponentials of linear forms in `λ`, hence `q`-proper.

## Main results

* `QuantumGroup.trace_K_eq_finsum`: the trace of `K_ν` on a module that is the sum of its weight
  spaces.
* `QuantumGroup.finrank_weightVectors_eq_coeff_weylCharacter`: the dimensions of the weight
  spaces of `V_λ` in matrix form are the coefficients of the Weyl character.
* `QuantumGroup.trace_K_eq_expEval_weylCharacter`: the trace of `K_ν` on `V_λ` is the value of
  the Weyl character at `e^μ ↦ v ^ (ν, μ)`.
* `QuantumGroup.expEval_weylAlternant_rho_ne_zero`: the denominator is not zero, for every field
  and every `s` that is not a root of unity.
* `QuantumGroup.exists_quantumDim`: the quantum dimension of `V_λ` is the value at `λ` of a
  `q`-proper function on the weight lattice.
-/

open QuantumInvariant

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-! ### The trace of `K_ν` -/

variable {C s ρ} in
/-- The trace of `K_ν` on a module that is the sum of its weight spaces: the sum over the
weights `μ` of the dimension of the weight space times the eigenvalue `v ^ (ν, μ)`. -/
theorem trace_K_eq_finsum (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (ν : I →₀ ℤ) :
    Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) =
      ∑ᶠ μ : I → ℤ, (Module.finrank K (weightVectors C s ρ μ) : K) *
        (((s ^ C.index) ^ C.form ν μ : Kˣ) : K) := by
  classical
  have hint : DirectSum.IsInternal (weightVectors C s ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightVectors hq) hW
  have hfin := finite_setOf_weightVectors_ne_bot (C := C) (s := s) (ρ := ρ) hq
  have hK : ∀ μ, ∀ x ∈ weightVectors C s ρ μ,
      Matrix.toLin' (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) x =
        (((s ^ C.index) ^ C.form ν μ : Kˣ) : K) • x := fun μ x hx => by
    rw [Matrix.toLin'_apply]
    exact K_mulVec_of_mem_weightVectors hx ν
  have hmaps : ∀ μ,
      Set.MapsTo (Matrix.toLin' (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)))
        (weightVectors C s ρ μ) (weightVectors C s ρ μ) := fun μ x hx => by
    rw [SetLike.mem_coe] at hx ⊢
    rw [hK μ x hx]
    exact Submodule.smul_mem _ _ hx
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps]
  have hsub : (Function.support fun μ : I → ℤ =>
      (Module.finrank K (weightVectors C s ρ μ) : K) *
        (((s ^ C.index) ^ C.form ν μ : Kˣ) : K)) ⊆ ↑hfin.toFinset := by
    intro μ hμ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hb
    apply hμ
    show (Module.finrank K (weightVectors C s ρ μ) : K) * _ = 0
    rw [hb, finrank_bot, Nat.cast_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hres : (Matrix.toLin' (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν))).restrict
      (hmaps μ) = (((s ^ C.index) ^ C.form ν μ : Kˣ) : K) • LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hK μ x x.2)
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

variable {C s ρ} in
/-- The dimensions of the weight spaces of the irreducible module of dominant highest weight
`wt`, in matrix form, are the coefficients of the Weyl character of `wt`. -/
theorem finrank_weightVectors_eq_coeff_weylCharacter (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) [Nonempty ι] {wt : I → ℤ}
    (hwt : C.IsDominant wt) (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt)
    (μ : I → ℤ) :
    (Module.finrank K (weightVectors C s ρ μ) : ℤ) = (C.weylCharacter wt).coeff μ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_simpleModule C s ρ hC hq wt hρ
  rw [hC.coeff_weylCharacter hq hwt μ]
  have hmap : (weightVectors C s ρ μ).map (e : (ι → K) →ₗ[K] _) =
      weightSpace (s ^ C.index) (RootDatum.rootLattice C)
        (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight wt)) (C.weight μ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_weightSpace_rootLattice_iff]
      intro i
      have h1 := hx i
      rw [LinearEquiv.coe_coe, ← he, h1, map_smul, CartanDatum.weight_single, one_mul]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      intro i
      apply e.injective
      have h1 := (mem_weightSpace_rootLattice_iff.mp hy) i
      rw [CartanDatum.weight_single, one_mul] at h1
      rw [he, e.apply_symm_apply, map_smul, e.apply_symm_apply]
      exact h1
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-! ### Evaluation of formal characters -/

/-- The additive form `μ ↦ D * (ν, μ)` on the weight lattice, for an element `ν` of the root
lattice: the exponent of `s` in the eigenvalue `v ^ (ν, μ)` of `K_ν` on a vector of weight
`μ`. -/
def CartanDatum.scaledPairing (ν : I → ℤ) : (I → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun μ => C.index * C.form ν μ) fun x y => by
    rw [CartanDatum.form_add_right, mul_add]

@[simp] theorem CartanDatum.scaledPairing_apply (ν μ : I → ℤ) :
    C.scaledPairing ν μ = C.index * C.form ν μ :=
  rfl

/-- The ring homomorphism from the group ring of the weight lattice to `K` that sends `e^μ` to
`s ^ f μ`, for an additive form `f` on the weight lattice. -/
noncomputable def expEval (f : (I → ℤ) →+ ℤ) : AddMonoidAlgebra ℤ (I → ℤ) →ₐ[ℤ] K :=
  AddMonoidAlgebra.lift ℤ K (I → ℤ)
    ((Units.coeHom K).comp ((zpowersHom Kˣ s).comp (AddMonoidHom.toMultiplicative f)))

omit [Fintype I] [DecidableEq I] in
/-- The value of `expEval` on a multiple of a basis element. -/
theorem expEval_single (f : (I → ℤ) →+ ℤ) (μ : I → ℤ) (n : ℤ) :
    expEval s f (AddMonoidAlgebra.single μ n) = (n : K) * ((s ^ f μ : Kˣ) : K) := by
  rw [expEval, AddMonoidAlgebra.lift_single, zsmul_eq_mul]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The value of a formal character under `expEval`, as a sum over the weights. -/
theorem expEval_apply (f : (I → ℤ) →+ ℤ) (a : AddMonoidAlgebra ℤ (I → ℤ)) :
    expEval s f a = ∑ᶠ μ : I → ℤ, (a.coeff μ : K) * ((s ^ f μ : Kˣ) : K) := by
  classical
  have hsub : (Function.support fun μ : I → ℤ => (a.coeff μ : K) * ((s ^ f μ : Kˣ) : K)) ⊆
      ↑a.coeff.support := by
    intro μ hμ
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hμ
    show (a.coeff μ : K) * _ = 0
    rw [h0, Int.cast_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsub, expEval, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [zsmul_eq_mul]
  rfl

variable {C s ρ} in
/-- The trace of `K_ν` on the irreducible module of dominant highest weight `wt` is the value
of the Weyl character of `wt` at `e^μ ↦ v ^ (ν, μ) = s ^ (D * (ν, μ))`. -/
theorem trace_K_eq_expEval_weylCharacter (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) [Nonempty ι] {wt : I → ℤ}
    (hwt : C.IsDominant wt) (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt)
    (ν : I →₀ ℤ) :
    Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) =
      expEval s (C.scaledPairing ν) (C.weylCharacter wt) := by
  rw [trace_K_eq_finsum hq (hρ.iSup_weightVectors_eq_top hq) ν, expEval_apply]
  refine finsum_congr fun μ => ?_
  rw [← finrank_weightVectors_eq_coeff_weylCharacter hC hq hwt hρ μ, Int.cast_natCast,
    CartanDatum.scaledPairing_apply, zpow_mul]

omit [Fintype I] [DecidableEq I] in
/-- The value of a Weyl alternant under `expEval`, when the Weyl group is finite: an
alternating sum of powers of `s` over the Weyl group. -/
theorem expEval_weylAlternant [Fintype C.weylGroup] (f : (I → ℤ) →+ ℤ) (x : I → ℤ) :
    expEval s f (C.weylAlternant x) =
      ∑ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : K) *
        ((s ^ f ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) : Kˣ) : K) := by
  rw [CartanDatum.weylAlternant, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun w _ => expEval_single s f _ _

/-- The value under `expEval` of the Weyl alternant of `x + x₀` is a `q`-proper function of
`x`: a finite sum of exponentials of affine forms. -/
theorem isQProper_expEval_weylAlternant (hC : C.IsFiniteType) (f : (I → ℤ) →+ ℤ)
    (x₀ : I → ℤ) :
    QHolonomic.IsQProper s fun x : I → ℤ => expEval s f (C.weylAlternant (x + x₀)) := by
  classical
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have h : (fun x : I → ℤ => expEval s f (C.weylAlternant (x + x₀))) =
      ∑ w : C.weylGroup, fun x : I → ℤ =>
        (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : K) *
          ((s ^ f ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x + x₀)) : Kˣ) : K) := by
    funext x
    rw [expEval_weylAlternant, Finset.sum_apply]
  rw [h]
  refine QHolonomic.isQProper_sum _ _ fun w _ => QHolonomic.IsQProper.const_mul _ ?_
  refine QHolonomic.isQProper_exp_aff s ⟨f.comp
    ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : (I → ℤ) →ₗ[ℤ] (I → ℤ)).toAddMonoidHom,
    f ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x₀), fun x => ?_⟩
  beta_reduce
  rw [map_add, map_add]
  rfl


/-! ### The denominator is not zero -/

/-- The exponents of `s` in the value of the alternant of `ρ` at `e^μ ↦ v ^ (-2ρ, μ)`: the
exponent of the term of `w` is that of the identity plus a natural number, which is zero only
for the identity. -/
theorem exists_scaledPairing_apply_rho (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) :
    ∃ m : ℕ, C.scaledPairing (⇑(-C.twoRho)) (w C.rho) =
        C.scaledPairing (⇑(-C.twoRho)) C.rho + m ∧ (m = 0 → w = 1) := by
  obtain ⟨ν, hν, hwρ⟩ := hC.weylLowers C.rho (fun _ => zero_le_one) w hw
  have hD := C.index_pos hC
  have h1 : C.form (⇑(-C.twoRho)) (C.toWeight ν) = -(2 * C.form ν C.rho) := by
    rw [Finsupp.coe_neg, CartanDatum.form_neg_left, CartanDatum.form_toWeight_comm,
      hC.toWeight_twoRho, two_nsmul, CartanDatum.form_add_right]
    ring
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ ν i * ((C.d i : ℤ) * C.rho i) := fun i _ =>
    mul_nonneg (hν i) (mul_nonneg (Int.natCast_nonneg _) zero_le_one)
  have h2 : 0 ≤ C.form ν C.rho := Finset.sum_nonneg hterm
  refine ⟨(C.index * (2 * C.form ν C.rho)).toNat, ?_, fun hm => ?_⟩
  · rw [CartanDatum.scaledPairing_apply, CartanDatum.scaledPairing_apply, hwρ,
      CartanDatum.form_sub_right, h1, Int.toNat_of_nonneg (by positivity)]
    ring
  · have h3 : C.form ν C.rho = 0 := by
      have h4 : C.index * (2 * C.form ν C.rho) ≤ 0 := Int.toNat_eq_zero.mp hm
      nlinarith
    have h5 : ν = 0 := by
      funext i
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h3 i (Finset.mem_univ i)
      have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      rcases mul_eq_zero.mp h6 with h7 | h7
      · exact h7
      · simp [CartanDatum.rho] at h7
        omega
    rw [h5, CartanDatum.toWeight_zero, sub_zero] at hwρ
    exact CartanDatum.eq_one_of_apply_eq hC hC.weylLowers hw (fun _ => one_pos) hwρ

/-- The value of the alternant of `ρ` at `e^μ ↦ v ^ (-2ρ, μ)`, the denominator of the quantum
dimensions, is not zero when `s` is not a root of unity.  If it vanished at `s`, it would
vanish at every power `s ^ (n + 1)`, since the alternant of `ρ` divides that of `(n + 1) ρ`;
but it is a power of `s` times a polynomial in `s` with constant coefficient `1`. -/
theorem expEval_weylAlternant_rho_ne_zero (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) :
    expEval s (C.scaledPairing (⇑(-C.twoRho))) (C.weylAlternant C.rho) ≠ 0 := by
  classical
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  choose m hm hm1 using fun w : C.weylGroup => exists_scaledPairing_apply_rho C hC w.2
  let p : Polynomial K := ∑ w : C.weylGroup,
    Polynomial.C ((((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : K)) *
      Polynomial.X ^ m w
  have hp0 : p.coeff 0 = 1 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (1 : C.weylGroup)]
    · have h1 : m 1 = 0 := by
        have h2 := hm 1
        simp only [OneMemClass.coe_one, LinearEquiv.coe_one, id_eq] at h2
        omega
      simp [h1]
    · intro w _ hw
      rw [if_neg]
      intro h
      exact hw (Subtype.ext (hm1 w h.symm))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heval : ∀ t : Kˣ, expEval t (C.scaledPairing (⇑(-C.twoRho))) (C.weylAlternant C.rho) =
      ((t ^ C.scaledPairing (⇑(-C.twoRho)) C.rho : Kˣ) : K) * p.eval (t : K) := by
    intro t
    rw [expEval_weylAlternant, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hm w, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hpow : ∀ n : ℕ,
      expEval (s ^ (n + 1)) (C.scaledPairing (⇑(-C.twoRho))) (C.weylAlternant C.rho) =
        expEval s (C.scaledPairing (⇑(-C.twoRho))) (C.weylAlternant (n • C.rho + C.rho)) := by
    intro n
    rw [expEval_weylAlternant, expEval_weylAlternant]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2
    rw [map_add, map_nsmul, map_add, map_nsmul, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    rw [nsmul_eq_mul]
    ring
  intro h0
  have hroot : ∀ n : ℕ, p.IsRoot ((s ^ (n + 1) : Kˣ) : K) := by
    intro n
    have h1 := hpow n
    rw [← hC.weylAlternant_rho_mul_weylCharacter (n • C.rho), map_mul, h0, zero_mul, heval] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Units.ne_zero _)
  have hinj : Function.Injective fun n : ℕ => ((s ^ (n + 1) : Kˣ) : K) := by
    intro a b hab
    have h1 : s ^ (a + 1) = s ^ (b + 1) := Units.ext hab
    have h2 := (injective_pow_iff_not_isOfFinOrder.mpr hs) h1
    omega
  have hp : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p (Set.infinite_of_injective_forall_mem hinj hroot)
  rw [hp] at hp0
  simp at hp0


/-! ### The quantum dimension -/

/-- The quantum dimension of the simple module of highest weight `wt`, by Weyl's formula: the
quotient of the values at `e^μ ↦ v ^ (-2ρ, μ)` of the alternants of `wt + ρ` and of `ρ`. -/
noncomputable def weylQuantumDim (wt : I → ℤ) : K :=
  (expEval s (C.scaledPairing (⇑(-C.twoRho))) (C.weylAlternant C.rho))⁻¹ *
    expEval s (C.scaledPairing (⇑(-C.twoRho))) (C.weylAlternant (wt + C.rho))

/-- The quantum dimension is a `q`-proper function of the highest weight. -/
theorem isQProper_weylQuantumDim (hC : C.IsFiniteType) :
    QHolonomic.IsQProper s (weylQuantumDim C s) :=
  (isQProper_expEval_weylAlternant C s hC _ C.rho).const_mul _

variable {C s ρ} in
/-- **The quantum dimension of a simple module.**  The trace of `K_{-2ρ}` on the irreducible
module of dominant highest weight `wt` of the quantum group of a Cartan datum of finite type,
at a parameter that is not a root of unity, is given by Weyl's formula. -/
theorem trace_K_neg_twoRho_eq_weylQuantumDim (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    [Nonempty ι] {wt : I → ℤ} (hwt : C.IsDominant wt)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) :
    Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) =
      weylQuantumDim C s wt := by
  have hq := QuantumInvariant.pow_index_pow_ne_one C s hC hs
  rw [trace_K_eq_expEval_weylCharacter hC hq hwt hρ, weylQuantumDim,
    ← hC.weylAlternant_rho_mul_weylCharacter wt, map_mul,
    inv_mul_cancel_left₀ (expEval_weylAlternant_rho_ne_zero C s hC hs)]

/-- The quantum dimensions of the simple modules of the quantum group of a Cartan datum of
finite type, at a parameter that is not a root of unity, are the values of a `q`-proper
function on the weight lattice at the dominant weights. -/
theorem exists_quantumDim (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) :
    ∃ Dq : (I → ℤ) → K, QHolonomic.IsQProper s Dq ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (wt : I → ℤ),
        C.IsDominant wt → IsLinkValue.IsHighestWeightSum C s ρ (fun _ => wt) →
          Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) =
            Dq wt :=
  ⟨weylQuantumDim C s, isQProper_weylQuantumDim C s hC, fun _ _ hwt hρ =>
    trace_K_neg_twoRho_eq_weylQuantumDim hC hs hwt hρ⟩


end QuantumGroup
