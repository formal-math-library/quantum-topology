import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Bst
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Instances.TrivSqZeroExt

universe u

open TensorProduct WittVector PAdicHodge Filter Topology

noncomputable section

namespace BstSanity

section ACris

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)
set_option quotPrecheck false in
local notation "𝔹" => Localization (M := BDeRhamPlus O p)
  (Submonoid.closure (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP O p))
    (Localization.Away (p : WittVector p (PreTilt O p))) ''
      {a | RingHom.ker (fontaineThetaInvertP O p) = Ideal.span {a}}))

/-- `α^m/m! ∈ A⁰_cris` for `α ∈ ker θ`: any `y` with `m! y = α^m`. -/
theorem envelopeZero_dpow_mem {α : WittVector p (PreTilt O p)}
    (hα : α ∈ RingHom.ker (fontaineTheta O p)) (m : ℕ)
    {y : Localization.Away (p : WittVector p (PreTilt O p))}
    (hy : (m.factorial : Localization.Away (p : WittVector p (PreTilt O p))) * y =
      algebraMap _ _ α ^ m) :
    y ∈ ACrys.envelopeZero O p :=
  Algebra.subset_adjoin ⟨α, hα, m, hy⟩

/-- `c^m (α^m/m!) = (cα)^m/m! ∈ A⁰_cris` for `c ∈ W(R)`, `α ∈ ker θ` (one generator suffices). -/
theorem envelopeZero_pow_mul_dpow_mem {α : WittVector p (PreTilt O p)}
    (hα : α ∈ RingHom.ker (fontaineTheta O p)) (c : WittVector p (PreTilt O p)) (m : ℕ)
    {y : Localization.Away (p : WittVector p (PreTilt O p))}
    (hy : (m.factorial : Localization.Away (p : WittVector p (PreTilt O p))) * y =
      algebraMap _ _ α ^ m) :
    algebraMap _ (Localization.Away (p : WittVector p (PreTilt O p))) c ^ m * y ∈
      ACrys.envelopeZero O p :=
  Algebra.subset_adjoin ⟨c * α, Ideal.mul_mem_left _ c hα, m, by
    rw [mul_left_comm, hy, map_mul, mul_pow]⟩

/-- Degenerate case: `W(R) ⊆ A⁰_cris` (the image of `W(R)` in `W(R)[1/p]`). -/
theorem envelopeZero_algebraMap_mem (c : WittVector p (PreTilt O p)) :
    algebraMap _ (Localization.Away (p : WittVector p (PreTilt O p))) c ∈
      ACrys.envelopeZero O p :=
  Subalgebra.algebraMap_mem _ c

omit [Fact p.Prime] [Fact ¬IsUnit (p : O)] in
/-- An integer prime to `p` is a unit of `O` (`p` lies in the Jacobson radical). -/
theorem isUnit_natCast_of_coprime {n : ℕ} (hn : n.Coprime p) : IsUnit (n : O) := by
  have hjac := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : O)})
    (Ideal.subset_span (Set.mem_singleton _))
  have hb := Nat.gcd_eq_gcd_ab n p
  rw [hn] at hb
  have h := Ideal.mem_jacobson_bot.mp hjac (-(Nat.gcdB n p : O))
  have e : (p : O) * -(Nat.gcdB n p : O) + 1 = (n : O) * (Nat.gcdA n p : O) := by
    have := congrArg (Int.cast : ℤ → O) hb
    push_cast at this
    linear_combination this
  rw [e] at h
  exact isUnit_of_mul_isUnit_left h

omit [Fact ¬IsUnit (p : O)] in
/-- `m!` is a unit of `O[1/p]`. -/
theorem isUnit_factorial (m : ℕ) : IsUnit (m.factorial : Localization.Away (p : O)) := by
  induction m with
  | zero => rw [Nat.factorial_zero, Nat.cast_one]; exact isUnit_one
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine IsUnit.mul ?_ ih
    obtain ⟨e, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.succ_ne_zero p
      (Fact.out : p.Prime).one_lt.ne'
    rw [show m + 1 = p ^ e * n from he, Nat.cast_mul, Nat.cast_pow]
    refine IsUnit.mul (IsUnit.pow _ ?_) ?_
    · rw [← map_natCast (algebraMap O (Localization.Away (p : O)))]
      exact IsLocalization.Away.algebraMap_isUnit _
    · rw [← map_natCast (algebraMap O (Localization.Away (p : O)))]
      exact (isUnit_natCast_of_coprime O p
        ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hn).symm).map _

/-- `θ[1/p]` restricts to `θ` on `W(R)`. -/
theorem fontaineThetaInvertP_algebraMap (c : WittVector p (PreTilt O p)) :
    fontaineThetaInvertP O p (algebraMap _ 𝕃 c) = algebraMap O _ (fontaineTheta O p c) := by
  simp only [fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply]

/-- `θ[1/p]` maps `A⁰_cris` into `O`: it kills every `α^m/m!` with `m ≥ 1` (`m!` is a unit of
`O[1/p]`), so `θ[1/p](A⁰_cris) = θ(W(R))`. -/
theorem fontaineThetaInvertP_mem_range_of_mem_envelopeZero {y : 𝕃}
    (hy : y ∈ ACrys.envelopeZero O p) :
    fontaineThetaInvertP O p y ∈ (algebraMap O (Localization.Away (p : O))).range := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨α, hα, m, hm⟩ := hy
    rcases m with _ | m
    · rw [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero] at hm
      rw [hm, map_one]
      exact Subring.one_mem _
    · have h := congrArg (fontaineThetaInvertP O p) hm
      rw [map_mul, map_natCast, map_pow, fontaineThetaInvertP_algebraMap, RingHom.mem_ker.mp hα,
        map_zero, zero_pow m.succ_ne_zero] at h
      rw [(isUnit_factorial O p _).mul_right_eq_zero.mp h]
      exact Subring.zero_mem _
  | algebraMap c => exact ⟨_, (fontaineThetaInvertP_algebraMap O p c).symm⟩
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

/-- Exclusion: `1/p ∉ A⁰_cris` when `O` is `p`-torsion-free (`A⁰_cris ≠ W(R)[1/p]`). -/
theorem invSelf_not_mem_envelopeZero (hO : (p : O) ∈ nonZeroDivisors O) :
    IsLocalization.Away.invSelf (S := 𝕃) (p : WittVector p (PreTilt O p)) ∉
      ACrys.envelopeZero O p := by
  intro h
  obtain ⟨x, hx⟩ := fontaineThetaInvertP_mem_range_of_mem_envelopeZero O p h
  have h1 := congrArg (fontaineThetaInvertP O p)
    (IsLocalization.Away.mul_invSelf (S := 𝕃) (p : WittVector p (PreTilt O p)))
  rw [map_mul, ← hx, fontaineThetaInvertP_algebraMap, map_one, map_natCast, ← map_mul,
    ← map_one (algebraMap O (Localization.Away (p : O))),
    IsLocalization.eq_iff_exists (Submonoid.powers (p : O))] at h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h1
  have h2 : ((p : O) * x - 1) * (p : O) ^ k = 0 := by linear_combination hk
  rw [mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hO k), sub_eq_zero] at h2
  exact (Fact.out : ¬IsUnit (p : O)) (IsUnit.of_mul_eq_one _ h2)

/-- `1 ∈ Fil⁰ B_cris`. -/
theorem one_mem_fil_zero (t : ACrys O p) (ι : ACrys.BCris O p t →+* 𝔹) :
    (1 : ACrys.BCris O p t) ∈ ACrys.BCris.fil O p t ι 0 := by
  rw [ACrys.BCris.fil, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup]
  intro n _ y hy
  exact ⟨y, by simpa only [zero_add, Int.toNat_natCast] using hy,
    by simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one, one_mul]⟩

/-- `x ∈ Fil^n B_dR⁺` iff its component `x_n ∈ 𝕃/𝕀ⁿ` vanishes. -/
theorem mem_bDeRhamPlus_fil_iff (n : ℕ) (x : AdicCompletion 𝕀 𝕃) :
    (x : BDeRhamPlus O p) ∈ BDeRhamPlus.fil O p n ↔ x.val n = 0 := by
  have h₁ : 𝕀 ^ n ≤ 𝕀 ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have h₂ : 𝕀 ^ n • ⊤ ≤ 𝕀 ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  change AdicCompletion.evalₐ 𝕀 n x = 0 ↔ x.val n = 0
  constructor
  · intro h
    rw [← AdicCompletion.eval_apply, ← AdicCompletion.factor_evalₐ_eq_eval 𝕀 x h₁, h, map_zero]
  · intro h
    rw [← AdicCompletion.factor_eval_eq_evalₐ 𝕀 x h₂, AdicCompletion.eval_apply, h, map_zero]

/-- `Fil^• B_dR⁺` is decreasing. -/
theorem bDeRhamPlus_fil_antitone : Antitone (BDeRhamPlus.fil O p) := by
  intro k l hkl x hx
  let y : AdicCompletion 𝕀 𝕃 := x
  have hy : y.val l = 0 := (mem_bDeRhamPlus_fil_iff O p l y).1 hx
  refine (mem_bDeRhamPlus_fil_iff O p k y).2 ?_
  rw [← y.property hkl, hy, map_zero]

/-- `Fil^• B_cris` is decreasing in `i ∈ ℤ` (an index of the wrong sign makes it increasing). -/
theorem fil_antitone (t : ACrys O p) (ι : ACrys.BCris O p t →+* 𝔹) :
    Antitone (ACrys.BCris.fil O p t ι) := by
  intro m' m hm b hb n hn y hy
  obtain ⟨z, hz, e⟩ := hb n (by omega) y hy
  exact ⟨z, bDeRhamPlus_fil_antitone O p (Int.toNat_le_toNat (by omega)) hz, e⟩

end ACris

section Sym

variable {Γ B : Type*} [AddCommGroup Γ] [CommRing B] [Algebra ℚ B] (lam : Γ →+ B)

/-- `Sym_ℚ(λ)(1 ⊗ g) = λ(g)`. -/
theorem symLambda_ι_one_tmul (g : Γ) :
    symLambda lam (SymmetricAlgebra.ι ℚ _ (1 ⊗ₜ g)) = lam g := by
  rw [symLambda, SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_tmul, one_smul,
    AddMonoidHom.coe_toIntLinearMap]

/-- `Sym_ℚ(λ)(q ⊗ g) = q λ(g)`. -/
theorem symLambda_ι_tmul (q : ℚ) (g : Γ) :
    symLambda lam (SymmetricAlgebra.ι ℚ _ (q ⊗ₜ g)) = q • lam g := by
  rw [symLambda, SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap]

/-- Degenerate case: `Sym_ℚ(0)` (the augmentation) kills every generator `v ∈ ℚ ⊗ Γ`. -/
theorem symLambda_zero_ι (v : ℚ ⊗[ℤ] Γ) :
    symLambda (0 : Γ →+ B) (SymmetricAlgebra.ι ℚ _ v) = 0 := by
  rw [symLambda, SymmetricAlgebra.lift_ι_apply]
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul q g =>
    rw [LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.zero_apply, smul_zero]
  | add v w hv hw => rw [map_add, hv, hw, add_zero]

end Sym

section Bst

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra ℚ B] {lam : Additive Rˣ →+ B}

/-- `λ⁺_st` extends `λ`: `λ⁺_st(r) = λ(r) ⊗ 1` for `r ∈ R^×`. -/
theorem lambdaSt_units (r : Rˣ) :
    SemistablePeriodRingPlus.lambdaSt (lam := lam)
      (Additive.ofMul (Units.map (algebraMap R (FractionRing R)).toMonoidHom r)) =
      Ideal.Quotient.mk (semistableRelations R B lam) (lam (Additive.ofMul r) ⊗ₜ 1) := by
  change Ideal.Quotient.mk _ (1 ⊗ₜ SymmetricAlgebra.ι ℚ _ (1 ⊗ₜ _)) = _
  rw [Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem (Ideal.subset_span ⟨r, rfl⟩)

/-- `B⁺_st → B_st` is a map of rings that sends the class of `t ⊗ 1` to a unit. -/
theorem isUnit_algebraMap_semistablePeriodRing (t : B) :
    IsUnit (algebraMap (SemistablePeriodRingPlus R B lam) (SemistablePeriodRing R B lam t)
      (Ideal.Quotient.mk (semistableRelations R B lam) (t ⊗ₜ 1))) :=
  IsLocalization.Away.algebraMap_isUnit (algebraMap B (SemistablePeriodRingPlus R B lam) t)

/-- `t = 0` gives the zero ring: `B⁺_st[1/0] = 0`. -/
theorem semistablePeriodRing_zero_subsingleton :
    Subsingleton (SemistablePeriodRing R B lam 0) :=
  IsLocalization.subsingleton (S := SemistablePeriodRing R B lam 0)
    (M := Submonoid.powers (algebraMap B (SemistablePeriodRingPlus R B lam) 0))
    ((Submonoid.mem_powers_iff _ _).mpr ⟨1, by rw [pow_one, map_zero]⟩)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- `φ(λ⁺_st(x)) = p λ⁺_st(x)`. -/
theorem frobenius_lambdaSt (φ : B →ₐ[ℚ] B) (hφ : ∀ r, φ (lam r) = p * lam r)
    (h : Additive (FractionRing R)ˣ) :
    SemistablePeriodRingPlus.frobenius p φ hφ (SemistablePeriodRingPlus.lambdaSt h) =
      (p : ℚ) • SemistablePeriodRingPlus.lambdaSt (lam := lam) h := by
  change Ideal.Quotient.mk _ (Algebra.TensorProduct.map φ _ (1 ⊗ₜ SymmetricAlgebra.ι ℚ _
    (1 ⊗ₜ h))) = (p : ℚ) • Ideal.Quotient.mk _ (1 ⊗ₜ SymmetricAlgebra.ι ℚ _ (1 ⊗ₜ h))
  rw [Algebra.TensorProduct.map_tmul, map_one, SymmetricAlgebra.lift_ι_apply, LinearMap.smul_apply,
    TensorProduct.tmul_smul, ← Ideal.Quotient.mkₐ_eq_mk ℚ, map_smul]
  rfl

omit [Fact p.Prime] in
/-- `φ` on `B⁺_st` extends `φ` on `B⁺_cris`: `φ(b ⊗ 1) = φ(b) ⊗ 1`. -/
theorem frobenius_algebraMap (φ : B →ₐ[ℚ] B) (hφ : ∀ r, φ (lam r) = p * lam r) (b : B) :
    SemistablePeriodRingPlus.frobenius p φ hφ (Ideal.Quotient.mk (semistableRelations R B lam)
      (b ⊗ₜ 1)) = Ideal.Quotient.mk (semistableRelations R B lam) (φ b ⊗ₜ 1) := by
  change Ideal.Quotient.mk _ (Algebra.TensorProduct.map φ _ (b ⊗ₜ 1)) = _
  rw [Algebra.TensorProduct.map_tmul, map_one]

/-- `φ` on `B_st` extends `φ` on `B⁺_st`. -/
theorem semistablePeriodRing_frobenius_algebraMap {t : B} (φ : B →ₐ[ℚ] B)
    (hφ : ∀ r, φ (lam r) = p * lam r) (ht : φ t = p * t) (x : SemistablePeriodRingPlus R B lam) :
    SemistablePeriodRing.frobenius p φ hφ ht
      (algebraMap (SemistablePeriodRingPlus R B lam) (SemistablePeriodRing R B lam t) x) =
      algebraMap _ (SemistablePeriodRing R B lam t)
        (SemistablePeriodRingPlus.frobenius p φ hφ x) := by
  rw [SemistablePeriodRing.frobenius, RingHom.toRatAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- Boundary case: `φ(1/t) = p⁻¹ (1/t)` in `B_st`, since `φ(t) = p t`. -/
theorem semistablePeriodRing_frobenius_invSelf {t : B} (φ : B →ₐ[ℚ] B)
    (hφ : ∀ r, φ (lam r) = p * lam r) (ht : φ t = p * t) :
    SemistablePeriodRing.frobenius p φ hφ ht
      (IsLocalization.Away.invSelf (S := SemistablePeriodRing R B lam t)
        (algebraMap B (SemistablePeriodRingPlus R B lam) t)) =
      (p : ℚ)⁻¹ • IsLocalization.Away.invSelf (S := SemistablePeriodRing R B lam t)
        (algebraMap B (SemistablePeriodRingPlus R B lam) t) := by
  set i := IsLocalization.Away.invSelf (S := SemistablePeriodRing R B lam t)
    (algebraMap B (SemistablePeriodRingPlus R B lam) t)
  set u := algebraMap (SemistablePeriodRingPlus R B lam) (SemistablePeriodRing R B lam t)
    (algebraMap B (SemistablePeriodRingPlus R B lam) t) with hu
  set Φ := SemistablePeriodRing.frobenius p φ hφ ht with hΦ
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h2 : u * i = 1 := IsLocalization.Away.mul_invSelf _
  have h : SemistablePeriodRingPlus.frobenius p φ hφ
      (algebraMap B (SemistablePeriodRingPlus R B lam) t) =
      algebraMap B (SemistablePeriodRingPlus R B lam) (φ t) := frobenius_algebraMap p φ hφ t
  have hΦu : Φ u = algebraMap ℚ _ (p : ℚ) * u := by
    rw [hΦ, hu, SemistablePeriodRing.frobenius, RingHom.toRatAlgHom_apply,
      IsLocalization.Away.lift_eq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, h, ht, map_mul, map_mul, map_natCast, map_natCast, map_natCast]
  have h1 : algebraMap ℚ _ (p : ℚ) * u * Φ i = 1 := by
    rw [← hΦu, ← map_mul, h2, map_one]
  have h3 : algebraMap ℚ (SemistablePeriodRing R B lam t) (p : ℚ)⁻¹ *
      algebraMap ℚ _ (p : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hp, map_one]
  rw [Algebra.smul_def]
  linear_combination (algebraMap ℚ _ (p : ℚ)⁻¹ * i) * h1 - Φ i * h2 - (Φ i * u * i) * h3

variable {D : Type*} [CommRing D] [Algebra ℚ D]

/-- The universal map sends `λ⁺_st(h)` to `μ(h)`. -/
theorem lift_lambdaSt (ι : B →ₐ[ℚ] D) (μ : Additive (FractionRing R)ˣ →+ D)
    (hμ : ∀ r : Rˣ, μ (Additive.ofMul (Units.map (algebraMap R (FractionRing R)).toMonoidHom r)) =
      ι (lam (Additive.ofMul r))) (h : Additive (FractionRing R)ˣ) :
    SemistablePeriodRingPlus.lift ι μ hμ (SemistablePeriodRingPlus.lambdaSt h) = μ h := by
  change Algebra.TensorProduct.lift ι _ (fun _ _ => Commute.all _ _)
    (1 ⊗ₜ SymmetricAlgebra.ι ℚ _ (1 ⊗ₜ h)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, SymmetricAlgebra.lift_ι_apply,
    LinearMap.liftBaseChange_tmul, one_smul, AddMonoidHom.coe_toIntLinearMap]

/-- The universal map is `ι` on `B⁺_cris`. -/
theorem lift_algebraMap (ι : B →ₐ[ℚ] D) (μ : Additive (FractionRing R)ˣ →+ D)
    (hμ : ∀ r : Rˣ, μ (Additive.ofMul (Units.map (algebraMap R (FractionRing R)).toMonoidHom r)) =
      ι (lam (Additive.ofMul r))) (b : B) :
    SemistablePeriodRingPlus.lift ι μ hμ (Ideal.Quotient.mk (semistableRelations R B lam)
      (b ⊗ₜ 1)) = ι b := by
  change Algebra.TensorProduct.lift ι _ (fun _ _ => Commute.all _ _) (b ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]

variable [TopologicalSpace D] {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar]
  [Algebra Kbar D] {G : Type*} [Group G] [MulSemiringAction G Kbar] {C : Type*} [CommRing C]
  [Nontrivial C] [Algebra ℚ_[p] C] {ι : B →ₐ[ℚ] D} {log : GaloisLogarithm p Kbar G}
  {teich : (FractionRing R)ˣ →* Dˣ} {sharp : (FractionRing R)ˣ →* Cˣ}

/-- The embedding sends `λ⁺_st(y)` to `log_dR([y]/q) + log_K(q)` when `y⁽⁰⁾ = q ∈ ℚ_p^×`. -/
theorem embedding_lambdaSt_of_sharp (Λ : SemistableDeRhamLambda p lam ι log teich sharp)
    (y : (FractionRing R)ˣ) (q : ℚ_[p]ˣ)
    (hy : sharp y = Units.map (algebraMap ℚ_[p] C).toMonoidHom q) :
    Λ.embedding (SemistablePeriodRingPlus.lambdaSt (Additive.ofMul y)) =
      deRhamLog ((teich y : D) * algebraMap Kbar D (algebraMap ℚ_[p] Kbar ↑q⁻¹)) +
        algebraMap Kbar D (log.toFun (algebraMap ℚ_[p] Kbar q)) := by
  rw [SemistableDeRhamLambda.embedding, lift_lambdaSt, Λ.map_of_sharp y q hy]

/-- Degenerate case: if `[y] = y⁽⁰⁾ = q` (so `[y]/q = 1`), the embedding sends `λ⁺_st(y)` to
`log_K(q)`. -/
theorem embedding_lambdaSt_of_teich_eq (Λ : SemistableDeRhamLambda p lam ι log teich sharp)
    (y : (FractionRing R)ˣ) (q : ℚ_[p]ˣ)
    (hy : sharp y = Units.map (algebraMap ℚ_[p] C).toMonoidHom q)
    (hteich : (teich y : D) = algebraMap Kbar D (algebraMap ℚ_[p] Kbar q)) :
    Λ.embedding (SemistablePeriodRingPlus.lambdaSt (Additive.ofMul y)) =
      algebraMap Kbar D (log.toFun (algebraMap ℚ_[p] Kbar q)) := by
  rw [embedding_lambdaSt_of_sharp p Λ y q hy, hteich, ← map_mul, ← map_mul, Units.mul_inv,
    map_one, map_one, deRhamLog, sub_self]
  simp only [ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
    tsum_zero, zero_add]

/-- The embedding is `ι` on `B⁺_cris`. -/
theorem embedding_algebraMap (Λ : SemistableDeRhamLambda p lam ι log teich sharp) (b : B) :
    Λ.embedding (Ideal.Quotient.mk (semistableRelations R B lam) (b ⊗ₜ 1)) = ι b := by
  rw [SemistableDeRhamLambda.embedding, lift_algebraMap]

end Bst

section Log

variable (p : ℕ) [Fact p.Prime] {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar]
  {G : Type} [Group G] [MulSemiringAction G Kbar] (log : GaloisLogarithm p Kbar G)

/-- `log_K(1) = 0`. -/
theorem galoisLogarithm_one : log.toFun 1 = 0 := by
  have h := log.map_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  linear_combination -h

/-- `log_K(x^n) = n log_K(x)`. -/
theorem galoisLogarithm_pow {x : Kbar} (hx : x ≠ 0) (n : ℕ) :
    log.toFun (x ^ n) = n • log.toFun x := by
  induction n with
  | zero => rw [pow_zero, zero_smul, galoisLogarithm_one]
  | succ n ih => rw [pow_succ, log.map_mul _ _ (pow_ne_zero _ hx) hx, ih, succ_nsmul]

/-- `log_K` vanishes on roots of unity (it is trivial on the Teichmüller part `k^×`). -/
theorem galoisLogarithm_eq_zero_of_pow_eq_one {ζ : Kbar} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) :
    log.toFun ζ = 0 := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hζ
    exact zero_ne_one hζ
  have h := galoisLogarithm_pow p log hζ0 n
  rw [hζ, galoisLogarithm_one, nsmul_eq_mul, eq_comm, mul_eq_zero] at h
  refine h.resolve_left ?_
  rw [← map_natCast (algebraMap ℚ_[p] Kbar)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn)

end Log

section Series

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `k`-th term `(-1)^k z^(k+1)/(k+1)` of `log(1+z)`. -/
def logTerm (z : ℚ_[p]) (k : ℕ) : ℚ_[p] := (-1) ^ k * z ^ (k + 1) / ((k : ℚ_[p]) + 1)

/-- The series `log(1+z) = Σ (-1)^k z^(k+1)/(k+1)`. -/
def logSeries (z : ℚ_[p]) : ℚ_[p] := ∑' k, logTerm z k

theorem norm_natCast_inv_le (m : ℕ) (hm : 0 < m) : ‖(m : ℚ_[p])‖⁻¹ ≤ m := by
  have hne : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast, ← zpow_neg, neg_neg,
    zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hm pow_padicValNat_dvd

theorem norm_le_inv_of_lt_one {z : ℚ_[p]} (hz : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one z (-1)).mpr (by simpa only [Int.reduceNeg,
      neg_add_cancel, zpow_ofNat, pow_zero] using hz)
  simpa only [ge_iff_le, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one] using this

theorem sq_le_two_mul_two_pow (m : ℕ) : m ^ 2 ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, mul_one,
      zero_le]
  | succ m ih =>
    rcases (show m ≤ 2 ∨ 3 ≤ m by omega) with h | h
    · interval_cases m <;> norm_num
    · calc (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        _ ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * (2 * 2 ^ m) := by omega
        _ = 2 * 2 ^ (m + 1) := by ring

theorem sq_le_two_mul_pow (m : ℕ) : ((m : ℝ)) ^ 2 ≤ 2 * (p : ℝ) ^ m := by
  have h1 : ((m : ℝ)) ^ 2 ≤ 2 * 2 ^ m := by exact_mod_cast sq_le_two_mul_two_pow m
  have h2 : (2 : ℝ) ^ m ≤ (p : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.out.two_le) m
  linarith

theorem norm_logTerm_le {z : ℚ_[p]} (hz : ‖z‖ < 1) (k : ℕ) :
    ‖logTerm z k‖ ≤ (k + 1) / (p : ℝ) ^ (k + 1) := by
  have hk : ((k : ℚ_[p]) + 1) = ((k + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
  rw [logTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hk,
    div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine mul_le_mul (by exact_mod_cast norm_natCast_inv_le (k + 1) k.succ_pos) ?_
    (by positivity) (by positivity)
  rw [← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_inv_of_lt_one hz) _

theorem norm_logTerm_le' {z : ℚ_[p]} (hz : ‖z‖ < 1) (k : ℕ) :
    ‖logTerm z k‖ ≤ 2 / (k + 1) := by
  refine (norm_logTerm_le hz k).trans ?_
  have hp0 : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have := sq_le_two_mul_pow (p := p) (k + 1)
  push_cast at this
  rw [div_le_div_iff₀ hp0 (by positivity)]
  nlinarith

theorem summable_logTerm {z : ℚ_[p]} (hz : ‖z‖ < 1) : Summable (logTerm z) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (norm_logTerm_le' hz) ?_
  have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

theorem logSeries_zero : logSeries (0 : ℚ_[p]) = 0 := by
  simp only [logSeries, logTerm, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, zero_div, tsum_zero]

end Series

section Limit

variable {p : ℕ} [hp : Fact p.Prime]

theorem choose_succ_mul (N k : ℕ) : (N.choose (k + 2) : ℚ_[p]) * ((k : ℚ_[p]) + 2) =
    N.choose (k + 1) * ((N : ℚ_[p]) - (k + 1)) := by
  rcases le_or_gt (k + 1) N with h | h
  · have := Nat.choose_succ_right_eq N (k + 1)
    have h' : ((N - (k + 1) : ℕ) : ℚ_[p]) = (N : ℚ_[p]) - (k + 1) := by push_cast [h]; ring
    rw [← h']
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp only [CharP.cast_eq_zero, zero_mul]

/-- `C(N, k+1) = N/(k+1) · (-1)^k ∏_{j<k} (1 - N/(j+1))`. -/
theorem choose_eq_prod (N k : ℕ) : (N.choose (k + 1) : ℚ_[p]) =
    N / ((k : ℚ_[p]) + 1) *
      ((-1) ^ k * ∏ j ∈ Finset.range k, (1 - (N : ℚ_[p]) / (j + 1))) := by
  induction k with
  | zero => simp only [zero_add, Nat.choose_one_right, CharP.cast_eq_zero, div_one, pow_zero,
      Finset.range_zero, Finset.prod_empty, mul_one]
  | succ k ih =>
    have h2 : ((k : ℚ_[p]) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    have h1 : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have := choose_succ_mul (p := p) N k
    rw [ih] at this
    rw [eq_div_of_mul_eq h2 this, Finset.prod_range_succ]
    generalize ∏ j ∈ Finset.range k, (1 - (N : ℚ_[p]) / (j + 1)) = P
    push_cast
    rw [show ((k : ℚ_[p]) + 1 + 1) = k + 2 by ring]
    field_simp
    ring

/-- `((1+z)^N - 1)/N`. -/
def powQuot (N : ℕ) (z : ℚ_[p]) : ℚ_[p] := ((1 + z) ^ N - 1) / N

theorem hasSum_powQuot (N : ℕ) (z : ℚ_[p]) :
    HasSum (fun k => (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1)) (powQuot N z) := by
  have hfin : ∀ k ∉ Finset.range N, (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [CharP.cast_eq_zero, zero_div, zero_mul]
  have h : HasSum (fun k => (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1))
      (∑ k ∈ Finset.range N, (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1)) :=
    hasSum_sum_of_ne_finset_zero hfin
  convert h using 1
  rw [powQuot, add_comm, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem choose_div_mul_pow (N : ℕ) (hN : N ≠ 0) (z : ℚ_[p]) (k : ℕ) :
    (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1) =
      logTerm z k * ∏ j ∈ Finset.range k, (1 - (N : ℚ_[p]) / (j + 1)) := by
  have hN' : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hk : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [choose_eq_prod, logTerm]
  field_simp

theorem norm_prod_one_sub_sub_one_le (k : ℕ) (a : ℕ → ℚ_[p]) {C : ℝ} (hC0 : 0 ≤ C)
    (hC1 : C ≤ 1) (ha : ∀ j < k, ‖a j‖ ≤ C) :
    ‖∏ j ∈ Finset.range k, (1 - a j) - 1‖ ≤ C := by
  induction k with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty, sub_self, norm_zero] using hC0
  | succ k ih =>
    have ih' := ih fun j hj => ha j (by omega)
    have hX : ‖∏ j ∈ Finset.range k, (1 - a j)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (∏ j ∈ Finset.range k, (1 - a j) - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (ih'.trans hC1) le_rfl)
    rw [Finset.prod_range_succ, show ∀ X : ℚ_[p], X * (1 - a k) - 1 = (X - 1) + -(X * a k) from
      fun X => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih' ?_)
    rw [norm_neg, norm_mul]
    calc _ ≤ 1 * C := mul_le_mul hX (ha k (by omega)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C

theorem norm_powQuot_sub_logSeries_le {z : ℚ_[p]} (hz : ‖z‖ < 1) (n : ℕ) :
    ‖powQuot (p ^ n) z - logSeries z‖ ≤ 2 / (p : ℝ) ^ n := by
  have hN : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hsum := (hasSum_powQuot (p ^ n) z).sub (summable_logTerm hz).hasSum
  rw [logSeries, ← hsum.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rw [choose_div_mul_pow _ hN z k, ← mul_sub_one, norm_mul]
  have hNnorm : ‖((p ^ n : ℕ) : ℚ_[p])‖ = ((p : ℝ) ^ n)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  have hsq := sq_le_two_mul_pow (p := p) (k + 1)
  push_cast at hsq
  have hPk : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by positivity
  rcases lt_or_ge k (p ^ n) with hk | hk
  · have hC : ‖∏ j ∈ Finset.range k, (1 - ((p ^ n : ℕ) : ℚ_[p]) / (j + 1)) - 1‖ ≤
        k / (p : ℝ) ^ n := by
      refine norm_prod_one_sub_sub_one_le k _ (by positivity) ?_ fun j hj => ?_
      · rw [div_le_one hNpos]
        exact_mod_cast hk.le
      · have hj1 : ((j : ℚ_[p]) + 1) = ((j + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
        rw [norm_div, hNnorm, hj1, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ((norm_natCast_inv_le _ j.succ_pos).trans
          (by exact_mod_cast Nat.succ_le_of_lt hj)) hNpos.le
    calc _ ≤ (k + 1) / (p : ℝ) ^ (k + 1) * (k / (p : ℝ) ^ n) :=
          mul_le_mul (norm_logTerm_le hz k) hC (norm_nonneg _) (by positivity)
      _ = ((k + 1) * k / (p : ℝ) ^ (k + 1)) * (1 / (p : ℝ) ^ n) := by ring
      _ ≤ 2 * (1 / (p : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hPk]
          nlinarith
      _ = 2 / (p : ℝ) ^ n := by ring
  · have h0 : ∏ j ∈ Finset.range k, (1 - ((p ^ n : ℕ) : ℚ_[p]) / (j + 1)) = 0 := by
      refine Finset.prod_eq_zero (i := p ^ n - 1) (Finset.mem_range.mpr (by omega)) ?_
      have hc : (((p ^ n - 1 : ℕ) : ℚ_[p]) + 1) = ((p ^ n : ℕ) : ℚ_[p]) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)]
      rw [hc, div_self (Nat.cast_ne_zero.mpr hN), sub_self]
    rw [h0, zero_sub, norm_neg, norm_one, mul_one]
    refine (norm_logTerm_le' hz k).trans ?_
    have : ((p ^ n : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at this
    exact div_le_div_of_nonneg_left (by norm_num) hNpos (by linarith)

theorem tendsto_powQuot {z : ℚ_[p]} (hz : ‖z‖ < 1) :
    Tendsto (fun n => powQuot (p ^ n) z) atTop (𝓝 (logSeries z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_powQuot_sub_logSeries_le hz n) ?_
  have : Tendsto (fun n : ℕ => ((p : ℝ) ^ n)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt)
  exact tendsto_const_nhds.div_atTop this

/-- `log((1+a)(1+b)) = log(1+a) + log(1+b)` on the open unit disc. -/
theorem logSeries_add_add_mul {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    logSeries (a + b + a * b) = logSeries a + logSeries b := by
  have hab : ‖a + b + a * b‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)) ?_)
    rw [norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hp0 : Tendsto (fun n : ℕ => ((p ^ n : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
    simp only [Nat.cast_pow]
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have key : ∀ n, powQuot (p ^ n) (a + b + a * b) = powQuot (p ^ n) a + powQuot (p ^ n) b +
      ((p ^ n : ℕ) : ℚ_[p]) * (powQuot (p ^ n) a * powQuot (p ^ n) b) := by
    intro n
    have hN : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)
    simp only [powQuot]
    rw [show 1 + (a + b + a * b) = (1 + a) * (1 + b) by ring, mul_pow]
    field_simp
    ring
  have hlim := ((tendsto_powQuot ha).add (tendsto_powQuot hb)).add
    (hp0.mul ((tendsto_powQuot ha).mul (tendsto_powQuot hb)))
  rw [zero_mul, add_zero] at hlim
  exact tendsto_nhds_unique (tendsto_powQuot hab) (hlim.congr fun n => (key n).symm)

end Limit

section Two

/-- The unit part `x 2^(-v(x))` of `x ∈ ℚ₂`. -/
def unitPart (x : ℚ_[2]) : ℚ_[2] := x * (2 : ℚ_[2]) ^ (-x.valuation)

theorem norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa only [Nat.cast_ofNat] using Padic.norm_p (p := 2)

theorem norm_unitPart {x : ℚ_[2]} (hx : x ≠ 0) : ‖unitPart x‖ = 1 := by
  rw [unitPart, norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation hx, norm_two, inv_zpow',
    neg_neg, Nat.cast_ofNat, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]

/-- A unit of `ℤ₂` is `≡ 1 mod 2`. -/
theorem norm_sub_one_lt_one {u : ℚ_[2]} (hu : ‖u‖ = 1) : ‖u - 1‖ < 1 := by
  let v : ℤ_[2] := ⟨u, hu.le⟩
  have hvu : (v : ℚ_[2]) = u := rfl
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range v
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem
  interval_cases n
  · have : ‖v - ((0 : ℕ) : ℤ_[2])‖ = 1 := by
      rw [Nat.cast_zero, sub_zero, PadicInt.norm_def, hvu]
      exact hu
    linarith
  · have : ‖u - 1‖ = ‖v - ((1 : ℕ) : ℤ_[2])‖ := by
      rw [Nat.cast_one, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, hvu]
    rw [this]
    exact hmem

theorem unitPart_mul {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitPart (x * y) = unitPart x * unitPart y := by
  rw [unitPart, unitPart, unitPart, Padic.valuation_mul hx hy, neg_add,
    zpow_add₀ (by norm_num)]
  ring

theorem unitPart_of_norm_eq_one {x : ℚ_[2]} (hx : ‖x‖ = 1) : unitPart x = x := by
  have h1 := (Padic.norm_le_one_iff_val_nonneg x).mp hx.le
  have h2 := (Padic.norm_le_one_iff_val_nonneg x⁻¹).mp (by rw [norm_inv, hx, inv_one])
  rw [Padic.valuation_inv] at h2
  rw [unitPart, show x.valuation = 0 by omega, neg_zero, zpow_zero, mul_one]

/-- The `2`-adic logarithm `log x = log(1 + (x 2^(-v(x)) - 1))` (so `log 2 = 0`). -/
def log2 (x : ℚ_[2]) : ℚ_[2] := logSeries (unitPart x - 1)

theorem log2_mul {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  have hu := norm_sub_one_lt_one (norm_unitPart hx)
  have hv := norm_sub_one_lt_one (norm_unitPart hy)
  rw [log2, log2, log2, ← logSeries_add_add_mul hu hv, unitPart_mul hx hy]
  congr 1
  ring

theorem log2_one : log2 1 = 0 := by
  rw [log2, unitPart_of_norm_eq_one norm_one, sub_self, logSeries_zero]

/-- The `2`-adic logarithm (`log 2 = 0`) as a `GaloisLogarithm` for `Aut(ℚ₂/ℚ₂)`. -/
def galoisLog : PAdicHodge.GaloisLogarithm 2 ℚ_[2] (ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) where
  toFun := log2
  map_mul _ _ hx hy := log2_mul hx hy
  map_smul g x := by
    have h : ∀ y : ℚ_[2], g • y = y := fun y => by
      rw [AlgEquiv.smul_def]
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using g.commutes y
    rw [h, h]
  hasSum x hx := by
    have hx1 : ‖x‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
        (by rw [norm_one]; exact hx.ne)
      rwa [sub_add_cancel, norm_one, max_eq_right hx.le] at this
    show HasSum _ (logSeries (unitPart x - 1))
    rw [unitPart_of_norm_eq_one hx1]
    exact (summable_logTerm hx).hasSum

/-- `log : ℚ₂^× → ℚ₂` as an additive homomorphism. -/
def logHom : Additive ℚ_[2]ˣ →+ ℚ_[2] where
  toFun u := log2 ((Additive.toMul u : ℚ_[2]ˣ) : ℚ_[2])
  map_zero' := by simpa only [toMul_zero, Units.val_one] using log2_one
  map_add' u v := by
    simp only [toMul_add, Units.val_mul]
    exact log2_mul (Additive.toMul u).ne_zero (Additive.toMul v).ne_zero

/-- `Frac(ℤ₂) ≅ ℚ₂`. -/
def fracEquiv : FractionRing ℤ_[2] ≃ₐ[ℤ_[2]] ℚ_[2] :=
  IsLocalization.algEquiv (nonZeroDivisors ℤ_[2]) _ _

/-- `[·] = ·⁽⁰⁾ : Frac(ℤ₂)^× ≅ ℚ₂^×`. -/
def fracUnits : (FractionRing ℤ_[2])ˣ →* ℚ_[2]ˣ :=
  Units.map fracEquiv.toRingEquiv.toRingHom.toMonoidHom

/-- `λ = log` on `ℤ₂^×`. -/
def lamLog : Additive ℤ_[2]ˣ →+ ℚ_[2] :=
  logHom.comp (Units.map (algebraMap ℤ_[2] ℚ_[2]).toMonoidHom).toAdditive

end Two

section DualModel

open TrivSqZeroExt

local notation "𝔻" => TrivSqZeroExt ℚ_[2] ℚ_[2]

/-- `v(y)` of `y ∈ Frac(ℤ₂)^× ≅ ℚ₂^×`, as an element of `ℚ₂`. -/
def valHom : Additive (FractionRing ℤ_[2])ˣ →+ ℚ_[2] where
  toFun y := (((fracUnits (Additive.toMul y) : ℚ_[2]ˣ) : ℚ_[2]).valuation : ℚ_[2])
  map_zero' := by rw [toMul_zero, map_one, Units.val_one, Padic.valuation_one, Int.cast_zero]
  map_add' y z := by
    rw [toMul_add, map_mul, Units.val_mul, Padic.valuation_mul (Units.ne_zero _)
      (Units.ne_zero _), Int.cast_add]

theorem one_add_inr_mul_one_sub_inr (a : ℚ_[2]) : (1 + inr a : 𝔻) * (1 - inr a) = 1 := by
  linear_combination (-1 : 𝔻) * inr_mul_inr ℚ_[2] a a

/-- `a ↦ 1 + a ε`, from `(ℚ₂, +)` to `(ℚ₂[ε]/(ε²))^×`. -/
def oneAddEps : Multiplicative ℚ_[2] →* 𝔻ˣ where
  toFun a := ⟨1 + inr (Multiplicative.toAdd a), 1 - inr (Multiplicative.toAdd a),
    one_add_inr_mul_one_sub_inr _, by rw [mul_comm]; exact one_add_inr_mul_one_sub_inr _⟩
  map_one' := Units.ext (by
    change (1 + inr (Multiplicative.toAdd 1) : 𝔻) = 1
    rw [toAdd_one, inr_zero, add_zero])
  map_mul' a b := Units.ext (by
    change (1 + inr (Multiplicative.toAdd (a * b)) : 𝔻) =
      (1 + inr (Multiplicative.toAdd a)) * (1 + inr (Multiplicative.toAdd b))
    rw [toAdd_mul, inr_add]
    linear_combination (-1 : 𝔻) * inr_mul_inr ℚ_[2] (Multiplicative.toAdd a)
      (Multiplicative.toAdd b))

/-- `[y] = y (1 + v(y) ε)` on `Frac(ℤ₂)^× ≅ ℚ₂^×`. -/
def teichDual : (FractionRing ℤ_[2])ˣ →* 𝔻ˣ where
  toFun y := Units.map (inlHom ℚ_[2] ℚ_[2]).toMonoidHom (fracUnits y) *
    oneAddEps (Multiplicative.ofAdd (valHom (Additive.ofMul y)))
  map_one' := by rw [map_one, map_one, one_mul, ofMul_one, map_zero, ofAdd_zero, map_one]
  map_mul' y z := by
    rw [map_mul, map_mul, ofMul_mul, map_add, ofAdd_add, map_mul]
    apply Units.ext
    simp only [Units.val_mul]
    ring

theorem teichDual_apply (y : (FractionRing ℤ_[2])ˣ) :
    (teichDual y : 𝔻) =
      inl ((fracUnits y : ℚ_[2]ˣ) : ℚ_[2]) * (1 + inr (valHom (Additive.ofMul y))) :=
  rfl

/-- `ι = inl : ℚ₂ → ℚ₂[ε]/(ε²)`. -/
def inlDual : ℚ_[2] →ₐ[ℚ] 𝔻 := (inlHom ℚ_[2] ℚ_[2]).toRatAlgHom

theorem valuation_eq_zero_of_norm_eq_one {x : ℚ_[2]} (hx : ‖x‖ = 1) : x.valuation = 0 := by
  have h1 := (Padic.norm_le_one_iff_val_nonneg x).mp hx.le
  have h2 := (Padic.norm_le_one_iff_val_nonneg x⁻¹).mp (by rw [norm_inv, hx, inv_one])
  rw [Padic.valuation_inv] at h2
  omega

theorem fracUnits_map (r : ℤ_[2]ˣ) :
    ((fracUnits (Units.map (algebraMap ℤ_[2] (FractionRing ℤ_[2])).toMonoidHom r) : ℚ_[2]ˣ) :
      ℚ_[2]) = algebraMap ℤ_[2] ℚ_[2] r :=
  fracEquiv.commutes (r : ℤ_[2])

/-- `log_dR(1 + a ε) = a ε` in `ℚ₂[ε]/(ε²)`. -/
theorem deRhamLog_one_add_inr (a : ℚ_[2]) : deRhamLog (1 + inr a : 𝔻) = inr a := by
  rw [deRhamLog, add_sub_cancel_left, tsum_eq_single 0]
  · rw [zero_add, pow_one, Nat.cast_zero, zero_add, pow_zero, div_one, map_one, one_mul]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ (inr a), pow_succ (inr a), mul_assoc, inr_mul_inr, mul_zero, mul_zero]

/--
`λ_dR(y) = log₂(y) + v(y) ε` for `R = ℤ₂`, `B⁺_cris = K̄ = C = ℚ₂`, `B⁺_dR = ℚ₂[ε]/(ε²)`,
`ι = inl`, `λ = log₂` on `ℤ₂^×`, `y⁽⁰⁾ = y`, `[y] = y (1 + v(y) ε)`: here `[y]/y⁽⁰⁾ = 1 + v(y) ε`
is not `1`, and `log_dR([y]/y⁽⁰⁾) = v(y) ε` (`dualModel_two`). -/
def dualModel :
    SemistableDeRhamLambda 2 lamLog inlDual galoisLog teichDual fracUnits where
  toAddMonoidHom := (inlHom ℚ_[2] ℚ_[2]).toAddMonoidHom.comp (logHom.comp fracUnits.toAdditive) +
    (inrHom ℚ_[2] ℚ_[2]).toAddMonoidHom.comp valHom
  map_units r := by
    have hn : ‖algebraMap ℤ_[2] ℚ_[2] r‖ = 1 := PadicInt.isUnit_iff.mp r.isUnit
    have hv : valHom (Additive.ofMul
        (Units.map (algebraMap ℤ_[2] (FractionRing ℤ_[2])).toMonoidHom r)) = 0 := by
      change ((((fracUnits _ : ℚ_[2]ˣ) : ℚ_[2])).valuation : ℚ_[2]) = 0
      rw [toMul_ofMul, fracUnits_map, valuation_eq_zero_of_norm_eq_one hn, Int.cast_zero]
    change inl (log2 ((fracUnits _ : ℚ_[2]ˣ) : ℚ_[2])) + inr (valHom _) =
      inl (log2 (algebraMap ℤ_[2] ℚ_[2] r))
    rw [hv, inr_zero, add_zero, toMul_ofMul, fracUnits_map]
  map_of_sharp y q hy := by
    have hq : ((fracUnits y : ℚ_[2]ˣ) : ℚ_[2]) = q := by rw [hy]; rfl
    have key : (teichDual y : 𝔻) * algebraMap ℚ_[2] 𝔻 (algebraMap ℚ_[2] ℚ_[2] ↑q⁻¹) =
        1 + inr (valHom (Additive.ofMul y)) := by
      rw [teichDual_apply, Algebra.algebraMap_self, RingHom.id_apply, algebraMap_eq_inl,
        mul_right_comm, inl_mul_inl, hq, Units.mul_inv, inl_one, one_mul]
    change inl (log2 ((fracUnits y : ℚ_[2]ˣ) : ℚ_[2])) + inr (valHom (Additive.ofMul y)) = _
    rw [key, deRhamLog_one_add_inr, Algebra.algebraMap_self, RingHom.id_apply,
      algebraMap_eq_inl, hq, add_comm (inl _)]
    rfl

/-- `2 ∈ Frac(ℤ₂)^×`. -/
def two : (FractionRing ℤ_[2])ˣ :=
  Units.map fracEquiv.symm.toRingEquiv.toRingHom.toMonoidHom (Units.mk0 2 two_ne_zero)

theorem fracUnits_two : ((fracUnits two : ℚ_[2]ˣ) : ℚ_[2]) = 2 :=
  fracEquiv.apply_symm_apply 2

theorem valHom_two : valHom (Additive.ofMul two) = 1 := by
  have h : (2 : ℚ_[2]).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using Padic.valuation_p (p := 2)
  change (((fracUnits two : ℚ_[2]ˣ) : ℚ_[2]).valuation : ℚ_[2]) = 1
  rw [fracUnits_two, h, Int.cast_one]

theorem log2_two : log2 2 = 0 := by
  have h : (2 : ℚ_[2]).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using Padic.valuation_p (p := 2)
  rw [log2, unitPart, h, zpow_neg, zpow_one, mul_inv_cancel₀ two_ne_zero, sub_self,
    logSeries_zero]

/-- Non-degeneracy: `[2]/2⁽⁰⁾ = 1 + ε ≠ 1`, and `λ_dR(2) = ε`, all of it the `log_dR` term. -/
theorem dualModel_two :
    (teichDual two : 𝔻) * algebraMap ℚ_[2] 𝔻 ((fracUnits two : ℚ_[2]ˣ) : ℚ_[2])⁻¹ =
      1 + inr 1 ∧ dualModel.toAddMonoidHom (Additive.ofMul two) = inr 1 := by
  refine ⟨?_, ?_⟩
  · rw [teichDual_apply, valHom_two, fracUnits_two, algebraMap_eq_inl, mul_right_comm,
      inl_mul_inl, mul_inv_cancel₀ two_ne_zero, inl_one, one_mul]
  · change inl (log2 ((fracUnits two : ℚ_[2]ˣ) : ℚ_[2])) + inr (valHom _) = _
    rw [fracUnits_two, log2_two, valHom_two, inl_zero, zero_add]

/-- `[2]/2⁽⁰⁾ ≠ 1` in the model (`ε ≠ 0`). -/
theorem dualModel_two_ne_one :
    (teichDual two : 𝔻) * algebraMap ℚ_[2] 𝔻 ((fracUnits two : ℚ_[2]ˣ) : ℚ_[2])⁻¹ ≠ 1 := by
  rw [dualModel_two.1]
  intro h
  have h2 := congrArg TrivSqZeroExt.snd h
  rw [snd_add, snd_one, snd_inr, zero_add] at h2
  exact one_ne_zero h2

end DualModel

end BstSanity
