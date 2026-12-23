import Canon.NumberTheory.LocalField.ClassFieldTheory.Cohomological
import Canon.NumberTheory.LocalField.BrauerGroup.Sanity
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section

open CategoryTheory WithZero IsNonarchimedeanLocalField

namespace LocalCFTCohomologicalSanity

section Cochains

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Agreement: the `H²` of `galoisUnitsCochains K L` is `H²(L/K) = galoisH2 K L`. -/
theorem galoisUnitsCochains_homology_two :
    (galoisUnitsCochains K L).homology 2 = galoisH2 K L := rfl

/-- Agreement: the differential `C¹ → C²` is `(d f)(σ, τ) = σ f(τ) - f(στ) + f(σ)`, with the
Galois action on `L^×`. -/
theorem galoisUnitsCochains_d_one_apply :
    letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
    ∀ (f : C(Fin 1 → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L)) (σ τ : L ≃ₐ[K] L),
      (show C(Fin 2 → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L) from
        ((galoisUnitsCochains K L).d 1 2).hom f) ![σ, τ] =
        (Rep.ofAlgebraAutOnUnits K L).ρ σ (f ![τ]) - f ![σ * τ] + f ![σ] := by
  intro f σ τ
  change (inhomogeneousCochains.d (Rep.ofAlgebraAutOnUnits K L) 1).hom f ![σ, τ] = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
  have h0 : (fun i : Fin 1 => (![σ, τ] : Fin 2 → L ≃ₐ[K] L) i.succ) = ![τ] := by
    funext i; fin_cases i; rfl
  have h1 : Fin.contractNth 0 (· * ·) (![σ, τ] : Fin 2 → L ≃ₐ[K] L) = ![σ * τ] := by
    funext i; fin_cases i; rfl
  have h2 : Fin.contractNth 1 (· * ·) (![σ, τ] : Fin 2 → L ≃ₐ[K] L) = ![σ] := by
    funext i; fin_cases i; rfl
  rw [h0, h1, h2]
  simp only [Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_smul]
  abel

/-- The value in `L^×` of a degree-`n` cycle of `galoisUnitsCochains K L` at `g`. -/
abbrev cyc {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] {n : ℕ}
    (z : (galoisUnitsCochains K L).cycles n) (g : Fin n → L ≃ₐ[K] L) : Lˣ :=
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  (Additive.toMul : Additive Lˣ ≃ Lˣ) ((show C(Fin n → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L)
    from ((galoisUnitsCochains K L).iCycles n).hom z) g)

end Cochains

section Invariant

variable (K : Type) [Field K] [ValuativeRel K] (L : Type) [Field L] [Algebra K L] [IsGalois K L]

/-- Characterisation (well-definedness): for a Galois-invariant `w`, if `ord_L ∘ z = d c` for a
locally constant `c : G → ℚ`, then `inv_{L/K}[z] = c(Frob_{L/K}) mod ℤ`, whichever cocycle and
cochain the definition chose. -/
theorem unramifiedInvariant_homologyπ (w : Valuation L ℤᵐ⁰)
    (hw : ∀ (σ : L ≃ₐ[K] L) (y : L), w (σ y) = w y)
    (z : (galoisUnitsCochains K L).cycles 2) (c : (L ≃ₐ[K] L) → ℚ) (hc : IsLocallyConstant c)
    (hz : ∀ σ τ : L ≃ₐ[K] L, -((log (w (cyc z ![σ, τ] : L)) : ℤ) : ℚ) = c τ - c (σ * τ) + c σ) :
    unramifiedInvariant K L w ((galoisUnitsCochains K L).homologyπ 2 z) =
      (c (frobenius K L) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  classical
  let _ : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  have : DiscreteTopology (Rep.ofAlgebraAutOnUnits K L) := ⟨rfl⟩
  unfold unramifiedInvariant
  split_ifs with h
  swap
  · exact absurd ⟨z, c, hc, rfl, hz⟩ h
  obtain ⟨hc', hπ, hz'⟩ := h.choose_spec.choose_spec
  set z' := h.choose
  set c' := h.choose_spec.choose
  have hπ0 : (galoisUnitsCochains K L).homologyπ 2 (z' - z) = 0 := by
    rw [map_sub, hπ, sub_self]
  obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk ((galoisUnitsCochains K L).toCycles 1 2)
        ((galoisUnitsCochains K L).homologyπ 2)
        (by simp only [HomologicalComplex.toCycles_comp_homologyπ]))
      ((galoisUnitsCochains K L).homologyIsCokernel 1 2
        (by simp only [CochainComplex.prev_nat_succ]))) (z' - z) hπ0
  let f₁ : C(Fin 1 → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L) := x₁
  let F' : C(Fin 2 → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L) :=
    ((galoisUnitsCochains K L).iCycles 2).hom z'
  let F : C(Fin 2 → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L) :=
    ((galoisUnitsCochains K L).iCycles 2).hom z
  let Fd : C(Fin 2 → L ≃ₐ[K] L, Rep.ofAlgebraAutOnUnits K L) :=
    ((galoisUnitsCochains K L).d 1 2).hom x₁
  have hd : Fd = F' - F := by
    show ((galoisUnitsCochains K L).d 1 2).hom x₁ = ((galoisUnitsCochains K L).iCycles 2).hom z' -
      ((galoisUnitsCochains K L).iCycles 2).hom z
    rw [← map_sub, ← hx₁, ← (galoisUnitsCochains K L).toCycles_i 1 2]
    rfl
  let O : Rep.ofAlgebraAutOnUnits K L →+ ℤ :=
    { toFun := fun y => -log (w (((Additive.toMul : Additive Lˣ ≃ Lˣ) y : Lˣ) : L))
      map_zero' := by
        show -log (w ((1 : Lˣ) : L)) = 0
        simp only [Units.val_one, map_one, log_one, neg_zero]
      map_add' := fun y y' => by
        show -log (w (((Additive.toMul : Additive Lˣ ≃ Lˣ) y *
          (Additive.toMul : Additive Lˣ ≃ Lˣ) y' : Lˣ) : L)) = _
        rw [Units.val_mul, map_mul, log_mul ((Valuation.ne_zero_iff w).2 (Units.ne_zero _))
          ((Valuation.ne_zero_iff w).2 (Units.ne_zero _))]
        ring }
  have hO : ∀ (σ : L ≃ₐ[K] L) (y : Rep.ofAlgebraAutOnUnits K L),
      O ((Rep.ofAlgebraAutOnUnits K L).ρ σ y) = O y := by
    intro σ y
    show -log (w (((σ • (Additive.toMul : Additive Lˣ ≃ Lˣ) y : Lˣ)) : L)) =
      -log (w (((Additive.toMul : Additive Lˣ ≃ Lˣ) y : Lˣ) : L))
    rw [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe, hw]
  let e : (L ≃ₐ[K] L) → ℚ := fun σ => c' σ - c σ - ((O (f₁ ![σ]) : ℤ) : ℚ)
  have hhom : ∀ σ τ, e (σ * τ) = e σ + e τ := by
    intro σ τ
    have e1 := (galoisUnitsCochains_d_one_apply K L f₁ σ τ).symm.trans
      (DFunLike.congr_fun hd ![σ, τ])
    rw [ContinuousMap.sub_apply] at e1
    have e2 := congrArg O e1
    simp only [map_add, map_sub, hO] at e2
    have e3 : ((O (f₁ ![τ]) : ℚ) - O (f₁ ![σ * τ]) + O (f₁ ![σ])) =
        (O (F' ![σ, τ]) : ℚ) - O (F ![σ, τ]) := by exact_mod_cast e2
    have k' : ((O (F' ![σ, τ]) : ℤ) : ℚ) = c' τ - c' (σ * τ) + c' σ := by
      show ((-log (w (((Additive.toMul : Additive Lˣ ≃ Lˣ) (F' ![σ, τ]) : Lˣ) : L)) : ℤ) : ℚ) = _
      rw [Int.cast_neg]; exact hz' σ τ
    have k : ((O (F ![σ, τ]) : ℤ) : ℚ) = c τ - c (σ * τ) + c σ := by
      show ((-log (w (((Additive.toMul : Additive Lˣ ≃ Lˣ) (F ![σ, τ]) : Lˣ) : L)) : ℤ) : ℚ) = _
      rw [Int.cast_neg]; exact hz σ τ
    simp only [e]
    linarith
  have hb : IsLocallyConstant fun σ : L ≃ₐ[K] L => ((O (f₁ ![σ]) : ℤ) : ℚ) := by
    have hf : IsLocallyConstant fun σ : L ≃ₐ[K] L => f₁ ![σ] :=
      (IsLocallyConstant.iff_continuous _).2 (f₁.continuous.comp (continuous_pi fun i => by
        simp only [Matrix.cons_val_fin_one]; exact continuous_id))
    exact hf.comp fun y => ((O y : ℤ) : ℚ)
  have he : IsLocallyConstant e := (hc'.sub hc).sub hb
  have he0 : ∀ σ, e σ = 0 := by
    intro σ
    by_contra hne
    have hpow : ∀ k : ℕ, e (σ ^ k) = k * e σ := by
      intro k
      induction k with
      | zero =>
        have h1 := hhom 1 1
        rw [mul_one] at h1
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ k ih => rw [pow_succ, hhom, ih]; push_cast; ring
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => e (σ ^ k))
      (fun k m hkm => ?_) (fun k => Set.mem_range_self _) he.range_finite
    simp only [hpow] at hkm
    exact_mod_cast mul_right_cancel₀ hne hkm
  have hF := he0 (frobenius K L)
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  refine ⟨O (f₁ ![frobenius K L]), ?_⟩
  rw [zsmul_one]
  simp only [e] at hF
  linarith

/-- Degenerate: for a Galois-invariant `w`, `inv_{L/K}(0) = 0`. -/
theorem unramifiedInvariant_zero (w : Valuation L ℤᵐ⁰)
    (hw : ∀ (σ : L ≃ₐ[K] L) (y : L), w (σ y) = w y) : unramifiedInvariant K L w 0 = 0 := by
  have := unramifiedInvariant_homologyπ K L w hw 0 0 (IsLocallyConstant.const 0)
    (fun σ τ => by
      simp only [cyc, Rep.ofAlgebraAutOnUnits, map_zero, Pi.zero_apply, sub_self, add_zero,
        neg_eq_zero, Int.cast_eq_zero]
      show log (w (((Additive.toMul : Additive Lˣ ≃ Lˣ) 0 : Lˣ) : L)) = 0
      simp only [toMul_zero, Units.val_one, map_one, log_one])
  rwa [map_zero, Pi.zero_apply, QuotientAddGroup.mk_zero] at this

/-- Test, first half: for `L/K` finite Galois of degree `n`, every value of `inv_{L/K}` lies in
`(1/n)ℤ/ℤ`, i.e. `n · inv_{L/K}(x) = 0`, for every valuation `w` (`c mod ℤ` is a homomorphism
`G → ℚ/ℤ` and `Frob^n = 1`). -/
theorem finrank_nsmul_unramifiedInvariant [FiniteDimensional K L] (w : Valuation L ℤᵐ⁰)
    (x : (galoisUnitsCochains K L).homology 2) :
    Module.finrank K L • unramifiedInvariant K L w x = 0 := by
  classical
  unfold unramifiedInvariant
  split_ifs with h
  · obtain ⟨-, -, hz⟩ := h.choose_spec.choose_spec
    set c := h.choose_spec.choose
    have hmul : ∀ σ τ : L ≃ₐ[K] L, ((c (σ * τ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
        (c σ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) +
          (c τ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
      intro σ τ
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
      rw [show c (σ * τ) - (c σ + c τ) = -(c τ - c (σ * τ) + c σ) by ring, ← hz σ τ, neg_neg]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨_, zsmul_one _⟩
    let f : (L ≃ₐ[K] L) →* Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
      MonoidHom.mk' (fun σ => Multiplicative.ofAdd (c σ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))
        fun σ τ => by simp only [hmul, ofAdd_add]
    have hf : f (frobenius K L) ^ Module.finrank K L = 1 := by
      rw [← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', map_one]
    change Multiplicative.ofAdd (c (frobenius K L) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ^
      Module.finrank K L = 1 at hf
    rw [← ofAdd_nsmul] at hf
    exact Multiplicative.ofAdd.injective (hf.trans ofAdd_zero.symm)
  · exact smul_zero _

/-- Test, the value `1/n`: let `Frob_{L/K}` generate `Gal(L/K)` (as it does for `L/K`
unramified), `n = [L:K]`, `w` Galois-invariant and `π ∈ L^×` with `ord_L(π) = 1`. A cycle `z` with
`z(Frob^i, Frob^j) = π^⌊(i+j)/n⌋` for `0 ≤ i, j < n` (the factor set of the cyclic algebra
`⊕ L e^i`, `e^n = π`) has `inv_{L/K}[z] = 1/n`, through `c(Frob^i) = i/n`. -/
theorem unramifiedInvariant_cyclic [FiniteDimensional K L] (w : Valuation L ℤᵐ⁰)
    (hw : ∀ (σ : L ≃ₐ[K] L) (y : L), w (σ y) = w y)
    (hgen : ∀ σ : L ≃ₐ[K] L, σ ∈ Subgroup.zpowers (frobenius K L))
    (π : Lˣ) (hπ : w π = exp (-1)) (z : (galoisUnitsCochains K L).cycles 2)
    (hz : ∀ i j : ℕ, i < Module.finrank K L → j < Module.finrank K L →
      cyc z ![frobenius K L ^ i, frobenius K L ^ j] = π ^ ((i + j) / Module.finrank K L)) :
    unramifiedInvariant K L w ((galoisUnitsCochains K L).homologyπ 2 z) =
      (((Module.finrank K L : ℚ)⁻¹ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  classical
  set F := frobenius K L with hF
  set n := Module.finrank K L with hn_def
  have hn : orderOf F = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, IsGalois.card_aut_eq_finrank]
  have hfin : IsOfFinOrder F := isOfFinOrder_of_finite F
  have hnpos : 0 < n := Module.finrank_pos
  let idx : (L ≃ₐ[K] L) → ℕ := fun σ => ((finEquivZPowers hfin).symm ⟨σ, hgen σ⟩ : ℕ)
  have hidx : ∀ i : ℕ, idx (F ^ i) = i % n := by
    intro i
    simp only [idx]
    rw [finEquivZPowers_symm_apply hfin i]
    show i % orderOf F = i % n
    rw [hn]
  have hidx_lt : ∀ σ, idx σ < n := fun σ => hn ▸ ((finEquivZPowers hfin).symm _).2
  have hidx_pow : ∀ σ, F ^ idx σ = σ := by
    intro σ
    have := congrArg Subtype.val ((finEquivZPowers hfin).apply_symm_apply ⟨σ, hgen σ⟩)
    rwa [finEquivZPowers_apply] at this
  let c : (L ≃ₐ[K] L) → ℚ := fun σ => (idx σ : ℚ) / n
  have hc : ∀ σ τ : L ≃ₐ[K] L,
      -((log (w (cyc z ![σ, τ] : L)) : ℤ) : ℚ) = c τ - c (σ * τ) + c σ := by
    intro σ τ
    obtain ⟨i, hi, rfl⟩ : ∃ i < n, F ^ i = σ := ⟨idx σ, hidx_lt σ, hidx_pow σ⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j < n, F ^ j = τ := ⟨idx τ, hidx_lt τ, hidx_pow τ⟩
    rw [hz i j hi hj, ← pow_add]
    simp only [c, hidx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Units.val_pow_eq_pow_val,
      map_pow, hπ, log_pow, log_exp]
    have hdm := Nat.div_add_mod (i + j) n
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hnpos.ne'
    rw [← sub_div, ← add_div, eq_div_iff hn0]
    have hq : ((n * ((i + j) / n) + (i + j) % n : ℕ) : ℚ) = ((i + j : ℕ) : ℚ) := by rw [hdm]
    simp only [smul_neg, nsmul_eq_mul, mul_one, Int.cast_neg, neg_neg, Int.cast_natCast]
    push_cast at hq
    linarith
  rw [unramifiedInvariant_homologyπ K L w hw z c (IsLocallyConstant.of_discrete c) hc]
  simp only [c]
  have h1F : idx F = 1 % n := by rw [← hidx 1, pow_one]
  rw [show idx (frobenius K L) = 1 % n from h1F]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, Nat.cast_one, one_div]
  · rw [show n = 1 by omega]
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by norm_num⟩

open ValuativeRel in
/-- Test (stated, not proved): for `L/K` finite unramified of degree `n` and `w` normalised and
Galois-invariant, the image of `inv_{L/K}` is all of `(1/n)ℤ/ℤ`. `⊆` is
`finrank_nsmul_unramifiedInvariant`; -/
def UnramifiedInvariantRange : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L],
    Algebra.FormallyUnramified 𝒪[K] (integralClosure 𝒪[K] L) →
    ∀ w : Valuation L ℤᵐ⁰, Function.Surjective w → (∀ (σ : L ≃ₐ[K] L) (y : L), w (σ y) = w y) →
    Set.range (unramifiedInvariant K L w) =
      {x | ∃ k : ℤ, x = (((k : ℚ) / Module.finrank K L : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))}

end Invariant

section Finite

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]

/-- Characterisation: if some `A ∈ A(L/k)` has `inv_K[A] = 1/[L:K]`, then `u_{L/K} = ζ(B)` for
some `B ∈ A(L/k)` with `inv_K[B] = 1/[L:K]`. -/
theorem fundamentalClass_spec (v : Valuation K ℤᵐ⁰)
    (hA : ∃ A : CSA.WithMaximalSubfield.{0, 0, 0} K L, BrauerGroup.localInvariant v
      (Quotient.mk _ A.toCSA) = (((Module.finrank K L : ℚ)⁻¹ : ℚ) : ℚ ⧸ _)) :
    ∃ B : CSA.WithMaximalSubfield.{0, 0, 0} K L, BrauerGroup.localInvariant v
      (Quotient.mk _ B.toCSA) = (((Module.finrank K L : ℚ)⁻¹ : ℚ) : ℚ ⧸ _) ∧
      fundamentalClass L v = B.factorSetClass := by
  unfold fundamentalClass
  rw [dif_pos hA]
  exact ⟨hA.choose, hA.choose_spec, rfl⟩

/-- Degenerate (decided convention): with no algebra of invariant `1/[L:K]`, `u_{L/K} = 0`. -/
theorem fundamentalClass_of_not_exists (v : Valuation K ℤᵐ⁰)
    (hA : ¬ ∃ A : CSA.WithMaximalSubfield.{0, 0, 0} K L, BrauerGroup.localInvariant v
      (Quotient.mk _ A.toCSA) = (((Module.finrank K L : ℚ)⁻¹ : ℚ) : ℚ ⧸ _)) :
    fundamentalClass L v = 0 := by
  unfold fundamentalClass
  rw [dif_neg hA]

/-- Degenerate (through the normalisation guard of `inv_K`): for a non-surjective `v`, such as
`v²`, and `[L:K] > 1`, every algebra has invariant `0 ≠ 1/[L:K]`, so `u_{L/K} = 0`. -/
theorem fundamentalClass_of_not_surjective (v : Valuation K ℤᵐ⁰) (hv : ¬ Function.Surjective v)
    (hL : 1 < Module.finrank K L) : fundamentalClass L v = 0 := by
  apply fundamentalClass_of_not_exists
  rintro ⟨A, hA⟩
  rw [BrauerGroupSanity.localInvariant_of_not_surjective v hv] at hA
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hA.symm)
  rw [zsmul_one] at hk
  have h1 : (0 : ℚ) < (Module.finrank K L : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega))
  have h2 : (Module.finrank K L : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hL)
  rw [← hk] at h1 h2
  norm_cast at h1 h2
  omega

variable [FiniteDimensional K L]

/-- Characterisation: `σ = 1` goes to the trivial class, `∏_τ u(τ, 1) = Nm(u(1, 1))`. -/
theorem cupFundamentalClass_one [IsGalois K L] (v : Valuation K ℤᵐ⁰) :
    cupFundamentalClass L v 1 = 1 := by
  unfold cupFundamentalClass
  split_ifs with h
  · obtain ⟨-, ha⟩ := h.choose_spec.choose_spec
    set z := h.choose
    set a := h.choose_spec.choose
    have key : ∀ τ : L ≃ₐ[K] L, (((Additive.toMul : Additive Lˣ ≃ Lˣ) (z (τ, 1)) : Lˣ) : L) =
        τ (((Additive.toMul : Additive Lˣ ≃ Lˣ) (z (1, 1)) : Lˣ) : L) := by
      intro τ
      have hc := (groupCohomology.mem_cocycles₂_iff (A := Rep.ofAlgebraAutOnUnits K L) z).1 z.2
        τ 1 1
      simp only [mul_one] at hc
      have h2 : z (τ, 1) = (Rep.ofAlgebraAutOnUnits K L).ρ τ (z (1, 1)) := add_right_cancel hc
      rw [h2]
      show ((τ • (Additive.toMul : Additive Lˣ ≃ Lˣ) (z (1, 1)) : Lˣ) : L) = _
      rw [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe]
    rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range]
    refine ⟨(Additive.toMul : Additive Lˣ ≃ Lˣ) (z (1, 1)),
      Units.ext ((algebraMap K L).injective ?_)⟩
    have hA := congrArg Units.val ha
    rw [Units.coe_map, Units.coe_prod] at hA
    change (algebraMap K L) (a : K) = _ at hA
    simp only [Units.coe_map]
    rw [Algebra.norm_eq_prod_automorphisms, hA]
    exact Finset.prod_congr rfl fun τ _ => (key τ).symm
  · rfl

/-- Characterisation (well-definedness modulo norms): any cocycle `z` representing `u_{L/K}` and
any `a ∈ K^×` with `a = ∏_τ z(τ, σ)` give the value. A coboundary changes the product by a norm
only for the order `u(τ, σ)`. -/
theorem cupFundamentalClass_eq [IsGalois K L] (v : Valuation K ℤᵐ⁰) (σ : L ≃ₐ[K] L)
    (z : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L))
    (hz : groupCohomology.H2π _ z = fundamentalClass L v) (a : Kˣ)
    (ha : Units.map (algebraMap K L).toMonoidHom a =
      ∏ τ, (Additive.toMul : Additive Lˣ ≃ Lˣ) (z (τ, σ))) :
    cupFundamentalClass L v σ = a := by
  unfold cupFundamentalClass
  split_ifs with h
  swap
  · exact absurd ⟨z, a, hz, ha⟩ h
  obtain ⟨hz', ha'⟩ := h.choose_spec.choose_spec
  set z' := h.choose
  set a' := h.choose_spec.choose
  obtain ⟨b, hb⟩ := LinearMap.mem_range.1 ((groupCohomology.H2π_eq_iff z' z).1 (hz'.trans hz.symm))
  let B : (L ≃ₐ[K] L) → Lˣ := fun g => (Additive.toMul : Additive Lˣ ≃ Lˣ) (b g)
  have hpt : ∀ τ, (Additive.toMul : Additive Lˣ ≃ Lˣ) (z' (τ, σ)) =
      (Additive.toMul : Additive Lˣ ≃ Lˣ) (z (τ, σ)) * ((τ • B σ) / B (τ * σ) * B τ) := by
    intro τ
    have h1 := congrFun hb (τ, σ)
    simp only [groupCohomology.d₁₂_hom_apply, Pi.sub_apply] at h1
    have h2 : z' (τ, σ) = z (τ, σ) +
        ((Rep.ofAlgebraAutOnUnits K L).ρ τ (b σ) - b (τ * σ) + b τ) := by
      rw [h1]; abel
    rw [h2]; rfl
  have hre : ∏ τ : L ≃ₐ[K] L, B (τ * σ) = ∏ τ, B τ :=
    Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun _ => rfl
  have hprod : ∏ τ, (Additive.toMul : Additive Lˣ ≃ Lˣ) (z' (τ, σ)) =
      (∏ τ, (Additive.toMul : Additive Lˣ ≃ Lˣ) (z (τ, σ))) * ∏ τ : L ≃ₐ[K] L, τ • B σ := by
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    rw [hre, div_mul_cancel]
  have hnorm : Units.map (algebraMap K L).toMonoidHom (Units.map (Algebra.norm K : L →* K) (B σ)) =
      ∏ τ : L ≃ₐ[K] L, τ • B σ := by
    ext
    simp only [Units.coe_map, Units.coe_prod, AlgEquiv.smul_units_def, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe]
    exact Algebra.norm_eq_prod_automorphisms K _
  have inj : Function.Injective (Units.map (algebraMap K L).toMonoidHom) := fun x y hxy =>
    Units.ext ((algebraMap K L).injective (congrArg Units.val hxy))
  have hfin : a' = a * Units.map (Algebra.norm K : L →* K) (B σ) :=
    inj (by rw [map_mul, hnorm, ha', ha, hprod])
  rw [hfin, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨_, rfl⟩)]
  exact mul_one (a : Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range)

/-- Characterisation: `φ_{L/K}` inverts the cup-product map on its image:
`φ_{L/K}(θ(σ)) = [σ']` with `θ(σ') = θ(σ)`. -/
theorem localArtinMap_cupFundamentalClass (v : Valuation K ℤᵐ⁰) (σ : L ≃ₐ[K] L) :
    ∃ σ', localArtinMap L v (cupFundamentalClass L v σ) = Abelianization.of σ' ∧
      cupFundamentalClass L v σ' = cupFundamentalClass L v σ := by
  unfold localArtinMap
  split_ifs with h
  · exact ⟨h.choose, rfl, h.choose_spec⟩
  · exact absurd ⟨σ, rfl⟩ h

/-- Degenerate: `φ_{L/K}(1)` is the class of an element with trivial cup-product image. -/
theorem localArtinMap_one [IsGalois K L] (v : Valuation K ℤᵐ⁰) :
    ∃ σ', localArtinMap L v 1 = Abelianization.of σ' ∧ cupFundamentalClass L v σ' = 1 := by
  obtain ⟨σ', h1, h2⟩ := localArtinMap_cupFundamentalClass L v 1
  rw [cupFundamentalClass_one] at h1 h2
  exact ⟨σ', h1, h2⟩

end Finite

section Oracles

open ValuativeRel

/-- Test of `u_{L/K}` (stated, not proved): `u_{L/K}` has exact order `[L:K]` in `H²(L/K)`. -/
def FundamentalClassAddOrder : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (v : Valuation K ℤᵐ⁰), Function.Surjective v →
    addOrderOf (fundamentalClass L v) = Module.finrank K L

/-- Test of `u_{L/K}` against `inv_{L/K}` (stated, not proved): for `L/K` unramified and `w`
extending `v`, any continuous cycle with the values of a 2-cocycle representing `u_{L/K}` has
`inv_{L/K} = 1/[L:K]`. The proof needs the existence of an algebra of invariant `1/[L:K]` (cyclic
algebra, Hasse invariant) and the comparison of `inv_{L/K}` with `inv_K` on `A(L/K)`
(nt-cor-the-local-invariant-map-agrees-with-the-cohomological-one-an, statements
stage). -/
def UnramifiedInvariantFundamentalClass : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L],
    Algebra.FormallyUnramified 𝒪[K] (integralClosure 𝒪[K] L) →
    ∀ (v : Valuation K ℤᵐ⁰), Function.Surjective v → ∀ (w : Valuation L ℤᵐ⁰),
    (∀ a : K, w (algebraMap K L a) = v a) →
    ∀ (z : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L)),
    groupCohomology.H2π _ z = fundamentalClass L v →
    ∀ (z' : (galoisUnitsCochains K L).cycles 2),
    (∀ σ τ, cyc z' ![σ, τ] = (Additive.toMul : Additive Lˣ ≃ Lˣ) (z (σ, τ))) →
    unramifiedInvariant K L w ((galoisUnitsCochains K L).homologyπ 2 z') =
      (((Module.finrank K L : ℚ)⁻¹ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))

/-- Test of `φ_{L/K}` (stated, not proved): for `L/K` unramified and `π` a uniformiser of the
normalised `v`, `φ_{L/K}(π) = Frob_{L/K}` (arithmetic Frobenius). -/
def LocalArtinMapUniformiser : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L],
    Algebra.FormallyUnramified 𝒪[K] (integralClosure 𝒪[K] L) →
    ∀ (v : Valuation K ℤᵐ⁰), Function.Surjective v → ∀ (π : Kˣ), v π = exp (-1) →
    localArtinMap L v (π : Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) =
      Abelianization.of (frobenius K L)

/-- Test of `φ_K` (stated, not proved): for a separable closure `Ks` and `π` a uniformiser of
the normalised `v`, `φ_K(π)` restricted to `K^un` is the arithmetic Frobenius `Frob_K`: on every
`x ∈ K^un ∩ K^ab`, `φ_K(π)(x) = Frob_K(x)`. -/
def LocalArtinMapAbelianUniformiser : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Ks : Type) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    (v : Valuation K ℤᵐ⁰), Function.Surjective v → ∀ (π : Kˣ), v π = exp (-1) →
    ∀ (x : Ks) (hxun : x ∈ IntermediateField.maxUnramified 𝒪[K] K Ks)
      (hxab : x ∈ maximalAbelianSubextension K Ks),
    ((localArtinMapAbelian K Ks v π ⟨x, hxab⟩ : maximalAbelianSubextension K Ks) : Ks) =
      (frobeniusMaxUnramified K Ks ⟨x, hxun⟩ : Ks)

end Oracles

section Abelian

variable (K : Type) [Field K] (Ks : Type) [Field Ks] [Algebra K Ks]

/-- Characterisation: when an element of `Gal(K^ab/K)` compatible with every `φ_{E/K}(a)`
exists, `φ_K(a)` restricts to `φ_{E/K}(a)` on every finite Galois `E ⊆ K^ab`. -/
theorem localArtinMapAbelian_restrict (v : Valuation K ℤᵐ⁰) (a : Kˣ)
    (h : ∃ σ : maximalAbelianSubextension K Ks ≃ₐ[K] maximalAbelianSubextension K Ks,
      ∀ (E : IntermediateField K (maximalAbelianSubextension K Ks)) [FiniteDimensional K E]
        [IsGalois K E], Abelianization.of (σ.restrictNormal E) = localArtinMap E v a)
    (E : IntermediateField K (maximalAbelianSubextension K Ks)) [FiniteDimensional K E]
    [IsGalois K E] :
    Abelianization.of ((localArtinMapAbelian K Ks v a).restrictNormal E) = localArtinMap E v a := by
  unfold localArtinMapAbelian
  split_ifs with h'
  · exact h'.choose_spec E
  · exact absurd h h'

/-- Degenerate (decided convention): with no compatible element, `φ_K(a) = 1`. -/
theorem localArtinMapAbelian_of_not_exists (v : Valuation K ℤᵐ⁰) (a : Kˣ)
    (h : ¬ ∃ σ : maximalAbelianSubextension K Ks ≃ₐ[K] maximalAbelianSubextension K Ks,
      ∀ (E : IntermediateField K (maximalAbelianSubextension K Ks)) [FiniteDimensional K E]
        [IsGalois K E], Abelianization.of (σ.restrictNormal E) = localArtinMap E v a) :
    localArtinMapAbelian K Ks v a = 1 := by
  unfold localArtinMapAbelian
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- For a separable closure `Ks`, `K^ab/K` is normal (the fixed field of the normal
subgroup `[G, G]`). -/
theorem normal_maximalAbelianSubextension [IsSepClosure K Ks] :
    Normal K (maximalAbelianSubextension K Ks) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro g x hx
  obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
  rw [maximalAbelianSubextension, IntermediateField.mem_fixedField_iff] at hy ⊢
  intro h hh
  have hc : g⁻¹ * h * g ∈ commutator (Ks ≃ₐ[K] Ks) := by
    simpa only [inv_inv] using (inferInstance : (commutator (Ks ≃ₐ[K] Ks)).Normal).conj_mem h hh g⁻¹
  have hy' := hy _ hc
  calc h (g y) = g ((g⁻¹ * h * g) y) := by
        simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    _ = g y := by rw [hy']

open scoped commutatorElement in
/-- For a separable closure `Ks`, `Gal(K^ab/K)` is commutative. -/
theorem maximalAbelianSubextension_mul_comm [IsSepClosure K Ks]
    (σ τ : maximalAbelianSubextension K Ks ≃ₐ[K] maximalAbelianSubextension K Ks) :
    σ * τ = τ * σ := by
  have := normal_maximalAbelianSubextension K Ks
  obtain ⟨σ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := maximalAbelianSubextension K Ks) Ks σ
  obtain ⟨τ', rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := maximalAbelianSubextension K Ks) Ks τ
  rw [← map_mul, ← map_mul]
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  have c1 := AlgEquiv.restrictNormal_commutes (σ' * τ') (maximalAbelianSubextension K Ks) x
  have c2 := AlgEquiv.restrictNormal_commutes (τ' * σ') (maximalAbelianSubextension K Ks) x
  have hc : ⁅σ'⁻¹, τ'⁻¹⁆ ∈ commutator (Ks ≃ₐ[K] Ks) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hx := (IntermediateField.mem_fixedField_iff _ _).1 x.2 _ hc
  refine c1.trans (Eq.trans ?_ c2.symm)
  calc (σ' * τ') (x : Ks) = (τ' * σ') (⁅σ'⁻¹, τ'⁻¹⁆ (x : Ks)) := by
        simp only [commutatorElement_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
          AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm]
    _ = (τ' * σ') (x : Ks) := by rw [hx]

/-- Characterisation (well-definedness): for a separable closure `Ks`, any `σ ∈ Gal(K^ab/K)` whose
restriction to every finite Galois `E ⊆ K^ab` has class `φ_{E/K}(a)` is `φ_K(a)`. (`K^ab` is the
union of such `E`, and `Gal(E/K)` is abelian, so `Gal(E/K) → Gal(E/K)^ab` is injective.) -/
theorem localArtinMapAbelian_eq [IsSepClosure K Ks] (v : Valuation K ℤᵐ⁰) (a : Kˣ)
    (σ : maximalAbelianSubextension K Ks ≃ₐ[K] maximalAbelianSubextension K Ks)
    (hσ : ∀ (E : IntermediateField K (maximalAbelianSubextension K Ks)) [FiniteDimensional K E]
      [IsGalois K E], Abelianization.of (σ.restrictNormal E) = localArtinMap E v a) :
    σ = localArtinMapAbelian K Ks v a := by
  classical
  unfold localArtinMapAbelian
  split_ifs with h
  swap
  · exact absurd ⟨σ, hσ⟩ h
  have := normal_maximalAbelianSubextension K Ks
  have : IsGalois K (maximalAbelianSubextension K Ks) := IsGalois.mk
  refine AlgEquiv.ext fun x => ?_
  let E := FiniteGaloisIntermediateField.adjoin K ({x} : Set (maximalAbelianSubextension K Ks))
  have hxE : x ∈ E.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton x)
  have hcomm : ∀ g₁ g₂ : E ≃ₐ[K] E, g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂
    obtain ⟨g₁', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E)
      (maximalAbelianSubextension K Ks) g₁
    obtain ⟨g₂', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E)
      (maximalAbelianSubextension K Ks) g₂
    rw [← map_mul, ← map_mul, maximalAbelianSubextension_mul_comm]
  have hbot : commutator (E ≃ₐ[K] E) = ⊥ := le_bot_iff.1 (Subgroup.commutator_le.2
    fun g₁ _ g₂ _ => (commutatorElement_eq_one_iff_mul_comm.2 (hcomm g₁ g₂)).symm ▸
      Subgroup.one_mem _)
  have hof : Abelianization.of (σ.restrictNormal E) =
      Abelianization.of (h.choose.restrictNormal E) := (hσ E).trans (h.choose_spec E).symm
  have hres : σ.restrictNormal E = h.choose.restrictNormal E := by
    have hk : σ.restrictNormal E * (h.choose.restrictNormal E)⁻¹ ∈ commutator (E ≃ₐ[K] E) := by
      rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, hof, mul_inv_cancel]
    rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at hk
    exact hk
  have c1 := AlgEquiv.restrictNormal_commutes σ E ⟨x, hxE⟩
  have c2 := AlgEquiv.restrictNormal_commutes h.choose E ⟨x, hxE⟩
  rw [hres] at c1
  exact c1.symm.trans c2

end Abelian

section Kummer

variable (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

private lemma kummerPairing_eq_zero_of_val (n : ℕ) (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n))
    (b : Kˣ) (hχ : ∀ σ, (Multiplicative.toAdd (χ σ)).val = 0) : kummerPairing K Ks n χ b = 0 := by
  classical
  let _ : TopologicalSpace (Rep.ofAlgebraAutOnUnits K Ks) := ⊥
  unfold kummerPairing
  split_ifs with h
  · obtain ⟨-, hz⟩ := h.choose_spec.choose_spec
    have h0 : h.choose_spec.choose = 0 := by
      apply (ModuleCat.mono_iff_injective ((galoisUnitsCochains K Ks).iCycles 2)).1 inferInstance
      rw [map_zero]
      refine ContinuousMap.ext fun g => ?_
      have hg : g = ![g 0, g 1] := by funext i; fin_cases i <;> rfl
      have h1 := hz (g 0) (g 1)
      rw [hχ, pow_zero, ← hg] at h1
      exact (Additive.toMul : Additive Ksˣ ≃ Ksˣ).injective (h1.trans toMul_zero.symm)
    rw [h0, map_zero]
  · rfl

/-- Degenerate: the trivial character pairs to `0`: `(1, b) = 0 ∈ H²(G, (K^s)^×)`. -/
theorem kummerPairing_one (n : ℕ) (b : Kˣ) : kummerPairing K Ks n 1 b = 0 :=
  kummerPairing_eq_zero_of_val K Ks n 1 b fun σ => by simp only [MonoidHom.one_apply, toAdd_one,
    ZMod.val_zero]

/-- Degenerate: for `n = 1` (`μ_1 = 1`, `ℤ/1 = 0`) the pairing is `0`. -/
theorem kummerPairing_n_one (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod 1)) (b : Kˣ) :
    kummerPairing K Ks 1 χ b = 0 :=
  kummerPairing_eq_zero_of_val K Ks 1 χ b fun _ => Nat.lt_one_iff.1 (ZMod.val_lt _)

variable {K Ks}

/-- `(E, A, z, z')` witnesses the local pairing of `(χ, b)`: `z` represents `ζ(A)`, and `z'`
is its inflation along `σ ↦ σ|_E` and represents `χ ∪ δ(b)` (the predicate of
`localKummerPairing`). -/
abbrev IsLocalKummerWitness (n : ℕ) (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) (b : Kˣ)
    (E : IntermediateField K Ks) [FiniteDimensional K E] [IsGalois K E]
    (A : CSA.WithMaximalSubfield.{0, 0, 0} K E)
    (z : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E))
    (z' : (galoisUnitsCochains K Ks).cycles 2) : Prop :=
  groupCohomology.H2π _ z = A.factorSetClass ∧
    (∀ σ τ : Ks ≃ₐ[K] Ks, ((cyc z' ![σ, τ] : Ksˣ) : Ks) =
      ((((Additive.toMul : Additive Eˣ ≃ Eˣ) (z (σ.restrictNormal E, τ.restrictNormal E)) : Eˣ)
        : E) : Ks)) ∧
    (galoisUnitsCochains K Ks).homologyπ 2 z' = kummerPairing K Ks n χ b

/-- Well-definedness of the local pairing (stated, not proved): any two witnesses
`(E₁, A₁, z₁, z'₁)` and `(E₂, A₂, z₂, z'₂)` of `(χ, b)` give the same `inv_K[A₁] = inv_K[A₂]`. -/
def LocalKummerPairingWellDefined (v : Valuation K ℤᵐ⁰) (n : ℕ)
    (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) (b : Kˣ) : Prop :=
  ∀ (E₁ E₂ : IntermediateField K Ks) (_ : FiniteDimensional K E₁) (_ : IsGalois K E₁)
    (_ : FiniteDimensional K E₂) (_ : IsGalois K E₂)
    (A₁ : CSA.WithMaximalSubfield.{0, 0, 0} K E₁) (A₂ : CSA.WithMaximalSubfield.{0, 0, 0} K E₂)
    (z₁ : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E₁))
    (z₂ : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E₂))
    (z'₁ z'₂ : (galoisUnitsCochains K Ks).cycles 2),
    IsLocalKummerWitness n χ b E₁ A₁ z₁ z'₁ → IsLocalKummerWitness n χ b E₂ A₂ z₂ z'₂ →
    BrauerGroup.localInvariant v (Quotient.mk _ A₁.toCSA) =
      BrauerGroup.localInvariant v (Quotient.mk _ A₂.toCSA)

/-- Characterisation (well-definedness): granted `LocalKummerPairingWellDefined`, the pairing is
`inv_K[A]` for any witness `(E, A, z, z')` of `(χ, b)`, whichever one the definition chose. -/
theorem localKummerPairing_eq (v : Valuation K ℤᵐ⁰) (n : ℕ)
    (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) (b : Kˣ)
    (hwd : LocalKummerPairingWellDefined v n χ b)
    (E : IntermediateField K Ks) [FiniteDimensional K E] [IsGalois K E]
    (A : CSA.WithMaximalSubfield.{0, 0, 0} K E)
    (z : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E))
    (z' : (galoisUnitsCochains K Ks).cycles 2) (h : IsLocalKummerWitness n χ b E A z z') :
    localKummerPairing v n χ b = BrauerGroup.localInvariant v (Quotient.mk _ A.toCSA) := by
  classical
  unfold localKummerPairing
  split_ifs with h'
  · exact hwd h'.choose E h'.choose_spec.choose h'.choose_spec.choose_spec.choose
      inferInstance inferInstance h'.choose_spec.choose_spec.choose_spec.choose A
      h'.choose_spec.choose_spec.choose_spec.choose_spec.choose z
      h'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose z'
      h'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec h
  · exact absurd ⟨E, inferInstance, inferInstance, A, z, z', h⟩ h'

/-- `K` as the algebra of `A(E/K)` for `E = ⊥ ≅ K`. -/
abbrev botWithMaximalSubfield :
    CSA.WithMaximalSubfield.{0, 0, 0} K (⊥ : IntermediateField K Ks) where
  toCSA := ⟨AlgCat.of K K⟩
  ι := (IntermediateField.botEquiv K Ks).toAlgHom
  finrank_eq := by
    show Module.finrank K K = _
    rw [IntermediateField.finrank_bot, Module.finrank_self, one_pow]

omit [IsSepClosure K Ks] in
/-- `ζ` vanishes on `K ∈ A(E/K)` for `E = ⊥`, whose Galois group is trivial. -/
theorem factorSetClass_botWithMaximalSubfield :
    (botWithMaximalSubfield (K := K) (Ks := Ks)).factorSetClass = 0 := by
  classical
  unfold CSA.WithMaximalSubfield.factorSetClass
  split_ifs with hex
  · have hcard :
        Nat.card ((⊥ : IntermediateField K Ks) ≃ₐ[K] (⊥ : IntermediateField K Ks)) = 1 := by
      rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
    have := (Nat.card_eq_one_iff_unique.1 hcard).1
    have hG : ∀ σ : (⊥ : IntermediateField K Ks) ≃ₐ[K] (⊥ : IntermediateField K Ks), σ = 1 :=
      fun σ => Subsingleton.elim _ _
    exact (groupCohomology.H2π_eq_zero_iff (A := Rep.ofAlgebraAutOnUnits K _) _).2
      (groupCohomology.coboundariesOfIsMulCoboundary₂ (f := hex.choose_spec.choose)
        ⟨fun _ => hex.choose_spec.choose (1, 1), fun g h => by
          rw [hG g, hG h]
          simp only [AlgEquiv.coe_toAlgHom, Units.val_mul, one_smul, div_self', one_mul]⟩).2
  · rfl

/-- The trivial character is witnessed at `E = ⊥ ≅ K` by `A = K`, `z = 0`, `z' = 0`. -/
theorem isLocalKummerWitness_one (n : ℕ) (b : Kˣ) :
    IsLocalKummerWitness n 1 b (⊥ : IntermediateField K Ks) botWithMaximalSubfield 0 0 := by
  refine ⟨?_, fun σ τ => ?_, ?_⟩
  · rw [map_zero, factorSetClass_botWithMaximalSubfield]
  · simp only [cyc, Rep.ofAlgebraAutOnUnits, map_zero]
    exact (congrArg Units.val toMul_zero).trans (congrArg (fun u : (⊥ : IntermediateField K Ks)ˣ =>
      ((u : (⊥ : IntermediateField K Ks)) : Ks)) toMul_zero).symm
  · rw [map_zero, kummerPairing_one]

/-- Degenerate: granted `LocalKummerPairingWellDefined`, the trivial character pairs to `0`,
`(1, b) = inv_K[K] = 0`, through the witness `E = K`, `A = K`, `z = 0`, `z' = 0`. -/
theorem localKummerPairing_one (v : Valuation K ℤᵐ⁰) (n : ℕ) (b : Kˣ)
    (hwd : LocalKummerPairingWellDefined v n (1 : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) b) :
    localKummerPairing v n (1 : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) b = 0 := by
  rw [localKummerPairing_eq v n 1 b hwd (⊥ : IntermediateField K Ks) botWithMaximalSubfield 0 0
    (isLocalKummerWitness_one n b)]
  exact BrauerGroupSanity.localInvariant_trivial v

end Kummer

end LocalCFTCohomologicalSanity
