import Canon.NumberTheory.PAdicHodge.Kisin.Robba
import Canon.NumberTheory.PAdicHodge.EtalePhiModule.CharP
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section

open Filter Topology TensorProduct CategoryTheory Module

universe u

/-- Degenerate case: a `φ`-module whose Frobenius is `0` is the zero module.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
theorem PhiModuleOver.subsingleton_of_phi_eq_zero {A : Type u} [CommRing A] {φ : A →+* A}
    (M : PhiModuleOver A φ) (h : M.phi = 0) : Subsingleton M.carrier := by
  have hle : Submodule.span A (Set.range M.phi) ≤ ⊥ :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; simp [h])
  rw [M.span_range_phi] at hle
  exact ⟨fun a b => by
    rw [(Submodule.mem_bot A).1 (hle (Submodule.mem_top (x := a))),
      (Submodule.mem_bot A).1 (hle (Submodule.mem_top (x := b)))]⟩

/-- Non-instance: for a non-unit `a`, `m ↦ a m` (with `φ = id`) is injective on a free module but
its linearization is not surjective, so it is a Frobenius only on the zero module.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
theorem PhiModuleOver.subsingleton_of_phi_eq_smul {A : Type u} [CommRing A] (a : A)
    (ha : ¬ IsUnit a) (M : PhiModuleOver A (RingHom.id A)) (h : ∀ m, M.phi m = a • m) :
    Subsingleton M.carrier := by
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  let b := Module.Free.chooseBasis A M.carrier
  obtain ⟨i⟩ := b.index_nonempty
  have hle : Submodule.span A (Set.range M.phi) ≤ Submodule.comap (b.coord i) (Ideal.span {a}) :=
    Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Ideal.mem_span_singleton, h, map_smul,
        smul_eq_mul]
      exact dvd_mul_right _ _)
  rw [M.span_range_phi] at hle
  have h1 := Ideal.mem_span_singleton.1 (hle (Submodule.mem_top (x := b i)))
  exact ha (isUnit_of_dvd_one (by simpa using h1))

/-- Agreement with the library's étaleness: the Frobenius of an object of `Mod^φ_{/A}` is étale in
the sense of `PhiModule.IsEtale` (its linearization `φ^*M → M` is an isomorphism). With
`span_range_eq_top_of_isEtale`, `Mod^φ_{/A}` is the full subcategory of `EtalePhiModuleCat A φ` on
free carriers.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
theorem PhiModuleOver.isEtale_phi {A : Type u} [CommRing A] {φ : A →+* A}
    (M : PhiModuleOver A φ) : PhiModule.IsEtale M.phi := by
  intro N _ _ g
  let b := Module.Free.chooseBasis A M.carrier
  let L : M.carrier →ₗ[A] M.carrier := b.constr A fun i => M.phi (b i)
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← M.span_range_phi, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [← b.sum_repr m, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ ⟨b i, b.constr_basis A _ i⟩
  let e := LinearEquiv.ofBijective L (OrzechProperty.bijective_of_surjective_endomorphism L hL)
  have hf : ((b.constr A fun i => g (b i)) ∘ₗ e.symm.toLinearMap).comp M.phi = g :=
    b.ext fun i => by
      have he : e.symm (M.phi (b i)) = b i :=
        e.symm_apply_eq.2 (b.constr_basis A (fun i => M.phi (b i)) i).symm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, Basis.constr_basis]
  refine ⟨_, hf, fun f hf' => LinearMap.ext_on_range M.span_range_phi fun m => ?_⟩
  exact (LinearMap.congr_fun hf' m).trans (LinearMap.congr_fun hf m).symm

/-- Agreement with the library's étaleness, converse: if `ψ` is étale (`PhiModule.IsEtale`), then
`A · ψ(M) = M`, so a finite free `M` with an étale `ψ` is an object of `Mod^φ_{/A}`. Freeness is
not needed for this direction: `M ⧸ A · ψ(M)` receives `mk ∘ ψ = 0 ∘ ψ`, so `mk = 0`.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
theorem PhiModuleOver.span_range_eq_top_of_isEtale {A : Type u} [CommRing A] {φ : A →+* A}
    {M : Type u} [AddCommGroup M] [Module A M] (ψ : M →ₛₗ[φ] M) (h : PhiModule.IsEtale ψ) :
    Submodule.span A (Set.range ψ) = ⊤ := by
  set S := Submodule.span A (Set.range ψ)
  have hq : S.mkQ = 0 := (h (M ⧸ S) 0).unique
    (LinearMap.ext fun m => (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨m, rfl⟩))
    (LinearMap.zero_comp _)
  exact eq_top_iff.2 fun x _ => (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun hq x)

namespace PowerSeries.openUnitDiscAlgebra

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀]

local notation "𝒪" => openUnitDiscAlgebra K₀

omit [IsUltrametricDist K₀] in
/-- `uᵐ` (the series `δ_m`) lies in `robbaSeries` for every `m ∈ ℤ`, in particular `u⁻¹`.
Catalogue: nt-con-robba-ring. -/
theorem single_mem_robbaSeries (m : ℤ) : (Pi.single m 1 : ℤ → K₀) ∈ robbaSeries K₀ := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ _ => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(Set.finite_singleton m).compl_mem_cofinite] with n hn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
  simp [hn]

omit [IsUltrametricDist K₀] in
/-- Non-instance: `Σ_{n ≥ 0} u⁻ⁿ` converges on no annulus `r < |u| < 1`.
Catalogue: nt-con-robba-ring. -/
theorem not_mem_robbaSeries_nonpos :
    (fun n : ℤ => if n ≤ 0 then (1 : K₀) else 0) ∉ robbaSeries K₀ := by
  rintro ⟨r, hr, h⟩
  have hρ : (r + 1) / 2 ∈ Set.Ioo r 1 := ⟨by linarith [hr.2], by linarith [hr.2]⟩
  have hlt := (h _ hρ).eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_cofinite] at hlt
  refine Set.Iic_infinite (0 : ℤ) (hlt.subset fun n hn => not_lt.2 ?_)
  show 1 ≤ ‖(if n ≤ 0 then (1 : K₀) else 0)‖ * ((r + 1) / 2) ^ n
  rw [if_pos (Set.mem_Iic.1 hn), norm_one, one_mul]
  exact one_le_zpow_of_nonpos₀ (by linarith [hr.1]) (by linarith [hr.2]) (Set.mem_Iic.1 hn)

namespace RobbaRing

variable (R : RobbaRing K₀)

/-- In every model, the unit has coefficients `δ₀`.
Catalogue: nt-con-robba-ring. -/
theorem coeff_one : R.coeff 1 = Pi.single 0 1 := by
  ext n
  rw [← map_one (algebraMap 𝒪 R.carrier), R.coeff_algebraMap, OneMemClass.coe_one,
    Pi.single_apply]
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [not_le.2 h, h.ne]
  · simp
  · simp [h.le, h.ne', PowerSeries.coeff_one, Int.toNat_eq_zero, not_le.2 h]

/-- In every model, `u ∈ 𝒪` has coefficients `δ₁` in `R`. -/
private theorem coeff_algebraMap_coordinate :
    R.coeff (algebraMap 𝒪 R.carrier (coordinate K₀)) = Pi.single 1 1 := by
  ext i
  rw [R.coeff_algebraMap, Pi.single_apply]
  change (if 0 ≤ i then PowerSeries.coeff i.toNat (X : K₀⟦X⟧) else 0) = _
  rw [PowerSeries.coeff_X]
  by_cases h : i = 1
  · subst h; simp
  · have : ¬ (0 ≤ i ∧ i.toNat = 1) := by omega
    rw [if_neg h]
    split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ this

/-- In every model, `u` has the inverse `u⁻¹ = δ_{-1}`.
Catalogue: nt-con-robba-ring. -/
theorem exists_inv_coordinate : ∃ y, R.coeff y = Pi.single (-1) 1 ∧
    algebraMap 𝒪 R.carrier (coordinate K₀) * y = 1 := by
  have hmem : (Pi.single (-1) 1 : ℤ → K₀) ∈ LinearMap.range R.coeff := by
    rw [R.range_coeff]; exact single_mem_robbaSeries (-1)
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hmem
  refine ⟨y, hy, R.coeff_injective (funext fun n => ?_)⟩
  have hn : n - 1 = -1 ↔ n = 0 := by omega
  rw [← (R.hasSum_coeff_mul _ y n).tsum_eq, R.coeff_one, hy, R.coeff_algebraMap_coordinate,
    tsum_eq_single 1 fun i hi => by simp [Pi.single_apply, hi]]
  simp [Pi.single_apply, hn]

/-- `u` is a unit of `R` (unlike in `𝒪`).
Catalogue: nt-con-robba-ring. -/
theorem isUnit_algebraMap_coordinate : IsUnit (algebraMap 𝒪 R.carrier (coordinate K₀)) :=
  let ⟨y, _, hy⟩ := R.exists_inv_coordinate
  ⟨⟨_, y, hy, (mul_comm _ _).trans hy⟩, rfl⟩

/-- `u⁻¹` is a bounded function near `|u| = 1`: it lies in `R_b`.
Catalogue: nt-con-bounded-robba-ring. -/
theorem exists_inv_coordinate_mem_bounded :
    ∃ y ∈ R.bounded, algebraMap 𝒪 R.carrier (coordinate K₀) * y = 1 := by
  obtain ⟨y, hy, h⟩ := R.exists_inv_coordinate
  refine ⟨y, show ∃ C : ℝ, ∀ n, ‖R.coeff y n‖ ≤ C from ⟨1, fun n => ?_⟩, h⟩
  rw [hy, Pi.single_apply]
  split_ifs <;> simp

/-- A constant `c ∈ K₀` lies in `R^int` iff `|c| ≤ 1`; so `p⁻¹ ∉ R^int` while `p⁻¹ ∈ R_b`.
Catalogue: nt-con-the-integral-robba-ring-r-int. -/
theorem algebraMap_mem_integral_iff (c : K₀) :
    algebraMap K₀ R.carrier c ∈ R.integral ↔ ‖c‖ ≤ 1 := by
  have h : ∀ n, R.coeff (algebraMap K₀ R.carrier c) n = c * (Pi.single 0 1 : ℤ → K₀) n :=
    fun n => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, R.coeff_one, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun hc => by simpa [h] using hc 0, fun hc n => ?_⟩
  rw [h, norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) (by rw [Pi.single_apply]; split_ifs <;> simp)

/-- `u⁻¹ ∈ R^int`: its coefficients `δ_{-1}` have norm `≤ 1`, although `u⁻¹ ∉ 𝒪`.
Catalogue: nt-con-the-integral-robba-ring-r-int. -/
theorem exists_inv_coordinate_mem_integral :
    ∃ y ∈ R.integral, algebraMap 𝒪 R.carrier (coordinate K₀) * y = 1 := by
  obtain ⟨y, hy, h⟩ := R.exists_inv_coordinate
  refine ⟨y, fun n => ?_, h⟩
  rw [hy, Pi.single_apply]
  split_ifs <;> simp

/-- Non-instance: for `0 < ‖p‖ < 1`, `p` is not a unit of `R^int` (it is one of `R`): its inverse
`p⁻¹` has norm `> 1`.
Catalogue: nt-con-the-integral-robba-ring-r-int. -/
theorem natCast_not_isUnit_integral (p : ℕ) (hp0 : (p : K₀) ≠ 0) (hp1 : ‖(p : K₀)‖ < 1) :
    ¬ IsUnit (p : R.integral) := by
  rintro ⟨w, hw⟩
  set y : R.carrier := (((w⁻¹ : R.integralˣ) : R.integral) : R.carrier)
  have h1 : (p : R.carrier) * y = 1 := by
    have := congrArg Subtype.val w.mul_inv
    simpa [hw] using this
  have h2 : (p : R.carrier) * algebraMap K₀ R.carrier (p : K₀)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap K₀ R.carrier), ← map_mul, mul_inv_cancel₀ hp0, map_one]
  have hy : y = algebraMap K₀ R.carrier (p : K₀)⁻¹ := by
    calc y = y * ((p : R.carrier) * algebraMap K₀ R.carrier (p : K₀)⁻¹) := by rw [h2, mul_one]
      _ = ((p : R.carrier) * y) * algebraMap K₀ R.carrier (p : K₀)⁻¹ := by ring
      _ = _ := by rw [h1, one_mul]
  have hyint : y ∈ R.integral := ((w⁻¹ : R.integralˣ) : R.integral).2
  rw [hy, R.algebraMap_mem_integral_iff, norm_inv] at hyint
  have := (one_lt_inv₀ (norm_pos_iff.2 hp0)).2 hp1
  linarith

omit [IsUltrametricDist K₀] in
private theorem zpow_le_zpow_of_nonpos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {i : ℤ} (hi : i ≤ 0) :
    b ^ i ≤ a ^ i := by
  have h := zpow_le_zpow_left₀ (neg_nonneg.2 hi) ha.le hab
  calc b ^ i = (b ^ (-i))⁻¹ := by rw [zpow_neg, inv_inv]
    _ ≤ (a ^ (-i))⁻¹ := inv_anti₀ (zpow_pos ha _) h
    _ = a ^ i := by rw [zpow_neg, inv_inv]

/-- In every model, multiplying by a constant `c ∈ K₀` scales every coefficient by `c`. -/
private theorem coeff_algebraMap_mul (c : K₀) (f : R.carrier) (n : ℤ) :
    R.coeff (algebraMap K₀ R.carrier c * f) n = c * R.coeff f n := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, Pi.smul_apply,
    smul_eq_mul]

variable {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime]

/-- `φ_R(u⁻¹) = u^{-p}`.
Catalogue: nt-con-robba-ring. -/
theorem Frobenius.coeff_apply_single (φ : R.Frobenius σ hσ p) {y : R.carrier}
    (hy : R.coeff y = Pi.single (-1) 1) : R.coeff (φ.toRingHom y) = Pi.single (-(p : ℤ)) 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  ext n
  rw [φ.coeff_apply, hy, Pi.single_apply, Pi.single_apply]
  by_cases hn : n = -(p : ℤ)
  · subst hn
    rw [if_pos (dvd_neg.2 (dvd_refl _)), show -(p : ℤ) = p * (-1) by ring,
      Int.mul_ediv_cancel_left _ hp]
    simp
  · rw [if_neg hn]
    split_ifs with h1 h2
    · exact absurd (by rw [← Int.ediv_mul_cancel h1, h2]; ring) hn
    · simp
    · rfl

omit [Fact p.Prime] in
/-- A rank-one `R`-module whose twisted Frobenius has matrix `[1]` is pure of that slope. -/
private theorem isPureOfSlope_of_twistMatrix_eq_one {N : Type*} [AddCommGroup N]
    [Module R.carrier N] [Nontrivial N] (ψ : N →+ N) (s : ℚ) (b : Basis (Fin 1) R.carrier N)
    (h : R.twistMatrix p ψ s b 0 0 = 1) : R.IsPureOfSlope p ψ s := by
  have hA : R.twistMatrix p ψ s b = Matrix.of fun _ _ => 1 := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
  refine ⟨inferInstance, 1, b, fun i j => ?_, 1, ?_⟩
  · rw [hA]; exact one_mem _
  · rw [hA, Matrix.det_unique]; simp

private theorem nontrivial_carrier : Nontrivial R.carrier :=
  ⟨⟨1, 0, fun h => by simpa [R.coeff_one] using congrFun (congrArg R.coeff h) 0⟩⟩

/-- The unit object `(R, φ_R)` of `Mod^φ_{/R}` is pure of slope `0`.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem isPureOfSlope_zero_self (φ : R.Frobenius σ hσ p) :
    R.IsPureOfSlope p φ.toRingHom.toAddMonoidHom 0 := by
  have := R.nontrivial_carrier
  exact R.isPureOfSlope_of_twistMatrix_eq_one _ _ (Basis.singleton (Fin 1) R.carrier)
    (by simp [RobbaRing.twistMatrix])

/-- `(R, p φ_R)` is pure of slope `1` (the twist is by `p^{-1}`, not `p`).
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem isPureOfSlope_one_p_smul (φ : R.Frobenius σ hσ p) (hp : (p : K₀) ≠ 0) :
    R.IsPureOfSlope p ((DistribSMul.toAddMonoidHom R.carrier
      (algebraMap K₀ R.carrier p)).comp φ.toRingHom.toAddMonoidHom) 1 := by
  have := R.nontrivial_carrier
  refine R.isPureOfSlope_of_twistMatrix_eq_one _ _ (Basis.singleton (Fin 1) R.carrier) ?_
  simp only [RobbaRing.twistMatrix, Matrix.of_apply, Basis.singleton_apply, Basis.singleton_repr,
    Rat.num_one, Rat.den_one, Function.iterate_one, AddMonoidHom.comp_apply,
    DistribSMul.toAddMonoidHom_apply, smul_smul, ← map_mul, zpow_neg_one, inv_mul_cancel₀ hp,
    map_one, one_smul]
  exact map_one φ.toRingHom

omit [Fact p.Prime] in
/-- Degenerate case: the zero module is pure of no slope.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem not_isPureOfSlope_punit (ψ : PUnit.{u + 1} →+ PUnit) (s : ℚ) :
    ¬ R.IsPureOfSlope p ψ s :=
  fun h => not_nontrivial PUnit h.1

/-- No nonzero `w ∈ R` satisfies `w = p m φ_R(w)` with `m ∈ R^int`, when `‖p‖ < 1`: the weighted
sups `sup_n |wₙ| ρⁿ` would shrink by a factor `< 1` along `ρ ↦ ρ^{1/p}`. -/
theorem Frobenius.eq_zero_of_eq_mul (φ : R.Frobenius σ hσ p) (hp : ‖(p : K₀)‖ < 1)
    {m w : R.carrier} (hm : m ∈ R.integral)
    (hw : w = algebraMap K₀ R.carrier (p : K₀) * (m * φ.toRingHom w)) : w = 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set q₀ := ‖(p : K₀)‖ with hq₀
  set K : ℝ := 2 / (1 + q₀) with hK
  have hq₀0 : 0 ≤ q₀ := norm_nonneg _
  have hK1 : 1 < K := by rw [hK, lt_div_iff₀ (by linarith)]; linarith
  have hq : q₀ * K < 1 := by
    rw [hK, mul_div_assoc', div_lt_one (by linarith)]; linarith
  have hq0 : 0 ≤ q₀ * K := mul_nonneg hq₀0 (by linarith)
  have hmem : ∀ f : R.carrier, R.coeff f ∈ robbaSeries K₀ := fun f => by
    rw [← R.range_coeff]; exact LinearMap.mem_range_self _ f
  obtain ⟨rm, hrm, hmT⟩ := hmem m
  obtain ⟨rw', hrw, hwT⟩ := hmem w
  set ρ₀ := (max rm rw' + 1) / 2 with hρ₀
  have hρ₀m : rm < ρ₀ := by rw [hρ₀]; linarith [le_max_left rm rw', max_lt hrm.2 hrw.2]
  have hρ₀w : rw' < ρ₀ := by rw [hρ₀]; linarith [le_max_right rm rw', max_lt hrm.2 hrw.2]
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀]; linarith [max_lt hrm.2 hrw.2]
  have hρ₀0 : 0 < ρ₀ := hrm.1.trans hρ₀m
  have hfin := (hmT ρ₀ ⟨hρ₀m, hρ₀1⟩).eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_cofinite] at hfin
  obtain ⟨L₀, hL₀⟩ := hfin.bddBelow
  set L := min L₀ 0 with hL
  have hcont : Tendsto (fun ρ : ℝ => ρ ^ L) (𝓝[<] 1) (𝓝 1) := by
    have := ((continuousAt_zpow₀ (1 : ℝ) L (Or.inl one_ne_zero)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa only [one_zpow] using this
  obtain ⟨ρ₁, hρ₁K, hρ₁0⟩ :=
    (Filter.Eventually.and (hcont.eventually (gt_mem_nhds hK1)) (Ioo_mem_nhdsLT hρ₀1)).exists
  have hρ₁0' : 0 < ρ₁ := hρ₀0.trans hρ₁0.1
  have hmK : ∀ ρ, ρ₁ ≤ ρ → ρ < 1 → ∀ i, ‖R.coeff m i‖ * ρ ^ i ≤ K := by
    intro ρ h1 h2 i
    have hρ0 : 0 < ρ := hρ₁0'.trans_le h1
    rcases le_or_gt 0 i with hi | hi
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      calc ‖R.coeff m k‖ * ρ ^ (k : ℤ) ≤ 1 * 1 := by
            rw [zpow_natCast]
            exact mul_le_mul (hm _) (pow_le_one₀ hρ0.le h2.le) (by positivity) zero_le_one
        _ ≤ K := by linarith
    · by_cases hS : i ∈ {x | ¬ ‖R.coeff m x‖ * ρ₀ ^ x < 1}
      · have hLi : L ≤ i := (min_le_left _ _).trans (hL₀ hS)
        calc ‖R.coeff m i‖ * ρ ^ i ≤ 1 * ρ ^ L :=
              mul_le_mul (hm i) (zpow_le_zpow_right_of_le_one₀ hρ0 h2.le hLi) (zpow_nonneg hρ0.le _)
                zero_le_one
          _ ≤ ρ₁ ^ L := by
              rw [one_mul]; exact zpow_le_zpow_of_nonpos hρ₁0' h1 (min_le_right _ _)
          _ ≤ K := hρ₁K.le
      · have h3 : ‖R.coeff m i‖ * ρ₀ ^ i < 1 := not_not.1 hS
        calc ‖R.coeff m i‖ * ρ ^ i ≤ ‖R.coeff m i‖ * ρ₀ ^ i :=
              mul_le_mul_of_nonneg_left
                (zpow_le_zpow_of_nonpos hρ₀0 (hρ₁0.1.le.trans h1) hi.le) (norm_nonneg _)
          _ ≤ K := by linarith
  have hstep : ∀ ρ, ρ₁ ≤ ρ → ρ < 1 → ∀ B : ℝ, (∀ k, ‖R.coeff w k‖ * (ρ ^ p) ^ k ≤ B) →
      ∀ n, ‖R.coeff w n‖ * ρ ^ n ≤ q₀ * K * B := by
    intro ρ h1 h2 B hB n
    have hρ0 : 0 < ρ := hρ₁0'.trans_le h1
    have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (zpow_nonneg (by positivity) 0)).trans (hB 0)
    have hφ : ∀ j, ‖R.coeff (φ.toRingHom w) j‖ * ρ ^ j ≤ B := by
      intro j
      rw [φ.coeff_apply]
      split_ifs with hj
      · obtain ⟨k, rfl⟩ := hj
        rw [hσ, Int.mul_ediv_cancel_left _ hp0.ne', zpow_mul, zpow_natCast]
        exact hB k
      · rw [norm_zero, zero_mul]; exact hB0
    have hsum : ‖R.coeff (m * φ.toRingHom w) n‖ ≤ K * B * (ρ ^ n)⁻¹ := by
      rw [← (R.hasSum_coeff_mul m (φ.toRingHom w) n).tsum_eq]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (by have := zpow_pos hρ0 n; positivity) fun i => ?_
      rw [norm_mul, le_mul_inv_iff₀ (zpow_pos hρ0 n)]
      have e : ρ ^ n = ρ ^ i * ρ ^ (n - i) := by rw [← zpow_add₀ hρ0.ne']; ring_nf
      calc ‖R.coeff m i‖ * ‖R.coeff (φ.toRingHom w) (n - i)‖ * ρ ^ n
          = (‖R.coeff m i‖ * ρ ^ i) * (‖R.coeff (φ.toRingHom w) (n - i)‖ * ρ ^ (n - i)) := by
            rw [e]; ring
        _ ≤ K * B := mul_le_mul (hmK ρ h1 h2 i) (hφ _)
            (mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _)) (by linarith)
    have hwn : ‖R.coeff w n‖ = q₀ * ‖R.coeff (m * φ.toRingHom w) n‖ := by
      conv_lhs => rw [hw]
      rw [coeff_algebraMap_mul, norm_mul]
    rw [hwn]
    calc q₀ * ‖R.coeff (m * φ.toRingHom w) n‖ * ρ ^ n
        ≤ q₀ * (K * B * (ρ ^ n)⁻¹) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hq₀0) (zpow_nonneg hρ0.le n)
      _ = q₀ * K * B := by
          rw [mul_assoc, mul_assoc (K * B), inv_mul_cancel₀ (zpow_pos hρ0 n).ne', mul_one,
            ← mul_assoc]
  obtain ⟨M₀, hM₀⟩ := (hwT ρ₁ ⟨hρ₀w.trans hρ₁0.1, hρ₁0.2⟩).bddAbove_range_of_cofinite
  have hiter : ∀ k : ℕ, ∀ ρ, 0 < ρ → ρ < 1 → ρ ^ (p ^ k) = ρ₁ →
      ∀ n, ‖R.coeff w n‖ * ρ ^ n ≤ (q₀ * K) ^ k * M₀ := by
    intro k
    induction k with
    | zero =>
      intro ρ _ _ h n
      rw [pow_zero, pow_one] at h
      subst h
      rw [pow_zero, one_mul]
      exact hM₀ ⟨n, rfl⟩
    | succ k ih =>
      intro ρ h0 h1 h n
      have h' : (ρ ^ p) ^ (p ^ k) = ρ₁ := by rw [← pow_mul, ← pow_succ']; exact h
      have hle : ρ₁ ≤ ρ := h ▸ pow_le_of_le_one h0.le h1.le
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      have := hstep ρ hle h1 _ (fun k' => ih (ρ ^ p) (by positivity)
        (pow_lt_one₀ h0.le h1 (Fact.out : p.Prime).ne_zero) h' k') n
      rw [pow_succ]
      linarith [this]
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n, R.coeff w n ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (R.coeff_injective (by rw [map_zero]; exact funext h))
  set c := ‖R.coeff w n‖ * min 1 (ρ₁ ^ n)
  have hc : 0 < c := mul_pos (norm_pos_iff.2 hn) (lt_min one_pos (zpow_pos hρ₁0' n))
  have hlow : ∀ k : ℕ, c ≤ (q₀ * K) ^ k * M₀ := by
    intro k
    have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    set t := ρ₁ ^ ((p ^ k : ℕ) : ℝ)⁻¹
    have ht0 : 0 < t := Real.rpow_pos_of_pos hρ₁0' _
    have htp : t ^ (p ^ k) = ρ₁ := Real.rpow_inv_natCast_pow hρ₁0'.le hpk
    have ht1 : t < 1 := Real.rpow_lt_one hρ₁0'.le hρ₁0.2 (by positivity)
    have htρ : ρ₁ ≤ t := htp ▸ pow_le_of_le_one ht0.le ht1.le hpk
    refine le_trans ?_ (hiter k t ht0 ht1 htp n)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_or_gt 0 n with h | h
    · exact (min_le_right _ _).trans (zpow_le_zpow_left₀ h hρ₁0'.le htρ)
    · exact (min_le_left _ _).trans (one_le_zpow_of_nonpos₀ ht0 ht1.le h.le)
  have hlim : Tendsto (fun k : ℕ => (q₀ * K) ^ k * M₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const M₀
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact absurd (hlow k) (not_le.2 hk)

/-- Non-instance (rank one): if `ψ` is `φ_R`-semilinear and `ψ e = p e` for an `R`-basis `e` of
`N`, then `(N, ψ)` is not pure of slope `0` (`‖p‖ < 1`). Every basis is `w e` with `w ∈ Rˣ`, where
the matrix is `p φ_R(w) / w`; it is never in `(R^int)^×` by `Frobenius.eq_zero_of_eq_mul`.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem Frobenius.not_isPureOfSlope_zero_of_rank_one (φ : R.Frobenius σ hσ p)
    (hp : ‖(p : K₀)‖ < 1) {N : Type*} [AddCommGroup N] [Module R.carrier N] (ψ : N →+ N)
    (hψ : ∀ (r : R.carrier) x, ψ (r • x) = φ.toRingHom r • ψ x) (e : Basis (Fin 1) R.carrier N)
    (he : ψ (e 0) = algebraMap K₀ R.carrier (p : K₀) • e 0) : ¬ R.IsPureOfSlope p ψ 0 := by
  have := R.nontrivial_carrier
  rintro ⟨-, n, b, -, v, hv⟩
  obtain rfl : n = 1 := by
    have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis e)
    simpa only [Fintype.card_fin] using h
  have h1 : ∀ (c : Basis (Fin 1) R.carrier N) x, c.repr x 0 • c 0 = x := fun c x => by
    simpa only [Fin.sum_univ_one] using c.sum_repr x
  have hrepr : ∀ a c : R.carrier, a • e 0 = c • e 0 → a = c := fun a c h => by
    simpa only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using congrArg (fun x => e.repr x 0) h
  set w := e.repr (b 0) 0
  set m := R.twistMatrix p ψ 0 b 0 0 with hm
  have hmb : m • b 0 = ψ (b 0) := by
    rw [hm]
    simp only [twistMatrix, Matrix.of_apply, Rat.num_zero, neg_zero, zpow_zero, map_one,
      one_smul, Rat.den_zero, Function.iterate_one]
    exact h1 b _
  have hwb : w • e 0 = b 0 := h1 e (b 0)
  have hcw : b.repr (e 0) 0 * w = 1 :=
    hrepr _ _ (by rw [mul_smul, hwb, h1 b, one_smul])
  have hmw : m * w = φ.toRingHom w * algebraMap K₀ R.carrier (p : K₀) :=
    hrepr _ _ (by rw [mul_smul, hwb, hmb, ← hwb, hψ, he, mul_smul])
  have hdet : (R.twistMatrix p ψ 0 b).det = m := Matrix.det_unique _
  set m' : R.carrier := (((v⁻¹ : (R.integral)ˣ) : R.integral) : R.carrier)
  have hm'm : m' * m = 1 := by
    rw [← hdet, ← hv]
    exact congrArg Subtype.val v.inv_mul
  have hw0 := Frobenius.eq_zero_of_eq_mul R φ hp (m := m') (w := w)
    ((v⁻¹ : (R.integral)ˣ) : R.integral).2
    (by
      calc w = m' * m * w := by rw [hm'm, one_mul]
        _ = _ := by rw [mul_assoc, hmw]; ring)
  rw [hw0, mul_zero] at hcw
  exact zero_ne_one hcw

/-- Non-instance: for `‖p‖ < 1`, the nonzero module `(R, p φ_R)` (pure of slope `1`) is not pure
of slope `0`.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem not_isPureOfSlope_zero_p_smul (φ : R.Frobenius σ hσ p) (hp : ‖(p : K₀)‖ < 1) :
    ¬ R.IsPureOfSlope p ((DistribSMul.toAddMonoidHom R.carrier
      (algebraMap K₀ R.carrier p)).comp φ.toRingHom.toAddMonoidHom) 0 := by
  refine Frobenius.not_isPureOfSlope_zero_of_rank_one R φ hp _ (fun r x => ?_)
    (Basis.singleton (Fin 1) R.carrier) ?_
  · simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_eq_mul]
    change algebraMap K₀ R.carrier p * φ.toRingHom (r * x) =
      φ.toRingHom r * (algebraMap K₀ R.carrier p * φ.toRingHom x)
    rw [map_mul]; ring
  · simp only [Basis.singleton_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    change algebraMap K₀ R.carrier p • φ.toRingHom 1 = _
    rw [map_one]

/-- `φ_R ⊗ φ_M` on `M_R = R ⊗_𝒪 M` is `φ_R`-semilinear.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem Frobenius.baseChange_smul (φ : R.Frobenius σ hσ p) {E : Polynomial K₀}
    (M : openUnitDiscAlgebra.PhiModule σ hσ p E) (r : R.carrier) (x : R.carrier ⊗[𝒪] M.carrier) :
    φ.baseChange M (r • x) = φ.toRingHom r • φ.baseChange M x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul r' m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    change φ.toRingHom (r * r') ⊗ₜ M.phi m = φ.toRingHom r • (φ.toRingHom r' ⊗ₜ M.phi m)
    rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- `φ_{M_R}(r ⊗ m) = φ_R(r) ⊗ φ_M(m)` on `M_R = R ⊗_𝒪 M`.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
theorem Frobenius.baseChange_tmul (φ : R.Frobenius σ hσ p) {E : Polynomial K₀}
    (M : openUnitDiscAlgebra.PhiModule σ hσ p E) (r : R.carrier) (m : M.carrier) :
    φ.baseChange M (r ⊗ₜ m) = φ.toRingHom r ⊗ₜ M.phi m :=
  rfl

/-- Non-instance: over `ℚ_[2]`, `Σ_{n ≥ 1} 2^{-⌊log₂ n⌋} uⁿ` lies in `R` but not in `R_b`, so
`R_b ≠ R` in every model.
Catalogue: nt-con-bounded-robba-ring. -/
theorem exists_not_mem_bounded_padic_two (R : RobbaRing ℚ_[2]) :
    ∃ f : R.carrier, f ∉ R.bounded := by
  set a : ℤ → ℚ_[2] := fun n =>
    if 0 < n then ((2 : ℕ) : ℚ_[2]) ^ (-(Nat.log 2 n.toNat : ℤ)) else 0 with ha
  have hnorm : ∀ m : ℕ, 0 < m → ‖a m‖ = (2 : ℝ) ^ Nat.log 2 m := by
    intro m hm
    simp only [ha, if_pos (by exact_mod_cast hm : (0 : ℤ) < m), Int.toNat_natCast]
    rw [Padic.norm_p_zpow, neg_neg, zpow_natCast]
    norm_num
  have hmem : a ∈ robbaSeries ℚ_[2] := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ hρ => ?_⟩
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    rw [Int.cofinite_eq]
    apply Tendsto.sup
    · refine tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun n hn => ?_)
      simp [ha, not_lt.2 hn]
    · have ht : Tendsto (fun n : ℤ => n.toNat) atTop atTop :=
        tendsto_atTop.2 fun b => (eventually_ge_atTop (b : ℤ)).mono fun n hn => by omega
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
        ((eventually_gt_atTop 0).mono fun n hn => ?_)
        ((tendsto_self_mul_const_pow_of_lt_one hρ0.le hρ.2).comp ht)
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
      have hm : 0 < m := by exact_mod_cast hn
      simp only [Function.comp_apply, Int.toNat_natCast, zpow_natCast]
      rw [hnorm m hm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_log_le_self 2 hm.ne')
        (by positivity)
  obtain ⟨f, hf⟩ : ∃ f, R.coeff f = a := by
    rw [← LinearMap.mem_range, R.range_coeff]
    exact hmem
  refine ⟨f, fun hb => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖R.coeff f n‖ ≤ C := hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have h1 := hC ((2 ^ k : ℕ) : ℤ)
  rw [hf, hnorm _ (by positivity), Nat.log_pow (by norm_num)] at h1
  linarith

end RobbaRing

variable (σ : K₀ →+* K₀) (hσ : ∀ a, ‖σ a‖ = ‖a‖) (p : ℕ) [Fact p.Prime] (E : Polynomial K₀)

/-- Every object of `Mod^φ_{/𝒪}` carries the monodromy `N = 0`.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
theorem exists_fiberPhiNModule_zero (M : PhiModule σ hσ p E) :
    ∃ N : FiberPhiNModule σ hσ p E, N.toPhiModule = M ∧ N.monodromy = 0 :=
  ⟨⟨M, 0, fun x => by simp⟩, rfl, rfl⟩

variable {σ hσ p E}

/-- Only `N = 0` among scalar monodromies: if `N = c · id` on `D(M)` and `φ mod u ≠ 0`, then
`N φ = p φ N` reads `c = p σ(c)`, so `c = 0` when `‖p‖ ≠ 1` (e.g. on the unit object, `σ = id`).
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
theorem FiberPhiNModule.eq_zero_of_monodromy_eq_smul (M : FiberPhiNModule σ hσ p E) (c : K₀)
    (hN : ∀ x, M.monodromy x = c • x) (hp : ‖(p : K₀)‖ ≠ 1)
    (hφ : ∃ x, fiberPhi σ hσ p E M.toPhiModule x ≠ 0) : c = 0 := by
  obtain ⟨x, hx⟩ := hφ
  have h := M.monodromy_fiberPhi x
  rw [hN, hN, map_smulₛₗ, smul_smul] at h
  have h0 : (c - (p : K₀) * σ c) • fiberPhi σ hσ p E M.toPhiModule x = 0 := by
    rw [sub_smul, h, sub_self]
  have hc : c = (p : K₀) * σ c := by
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 hx
  have hn : ‖c‖ = ‖(p : K₀)‖ * ‖c‖ := by
    conv_lhs => rw [hc]
    rw [norm_mul, hσ]
  by_contra hc0
  exact hp (by
    have := norm_pos_iff.2 hc0
    field_simp at hn
    linarith [hn])

/-- Non-instance: `N` lowers the slope. If `φ x = x` and `φ(N x) = p N x` on `D(M)` (`N` from the
slope-`0` to the slope-`1` line: `φe₁ = e₁`, `φe₂ = pe₂`, `Ne₁ = e₂`), then `N φ = p φ N` forces
`N x = 0` when `p² ≠ 1`.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
theorem FiberPhiNModule.monodromy_eq_zero_of_raises_slope (M : FiberPhiNModule σ hσ p E)
    (hp : (p : K₀) ^ 2 ≠ 1) (x : fiber σ hσ p E M.toPhiModule)
    (hx : fiberPhi σ hσ p E M.toPhiModule x = x)
    (hy : fiberPhi σ hσ p E M.toPhiModule (M.monodromy x) = (p : K₀) • M.monodromy x) :
    M.monodromy x = 0 := by
  have h := M.monodromy_fiberPhi x
  rw [hx, hy, smul_smul, ← sq] at h
  have h0 : ((p : K₀) ^ 2 - 1) • M.monodromy x = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hp
  · exact h1

/-- `Mod^{φ,N_∇,0}_{/𝒪}` consists of the objects that, when nonzero, are pure of slope `0`.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem PhiNablaModule.pureSlopeZero_iff {R : RobbaRing K₀} (φ : R.Frobenius σ hσ p)
    (M : PhiNablaModule σ hσ p E) :
    PhiNablaModule.pureSlopeZero σ hσ p E φ M ↔
      (Nontrivial M.toPhiModule.carrier → M.toPhiModule.IsPureOfSlope φ 0) := by
  refine ⟨fun h hn => h.resolve_left (not_subsingleton_iff_nontrivial.2 hn), fun h => ?_⟩
  by_cases hs : Subsingleton M.toPhiModule.carrier
  · exact Or.inl hs
  · exact Or.inr (h (not_subsingleton_iff_nontrivial.1 hs))

/-- `Mod^{φ,N,0}_{/𝒪}` consists of the objects that, when nonzero, are pure of slope `0`.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem FiberPhiNModule.pureSlopeZero_iff {R : RobbaRing K₀} (φ : R.Frobenius σ hσ p)
    (M : FiberPhiNModule σ hσ p E) :
    FiberPhiNModule.pureSlopeZero σ hσ p E φ M ↔
      (Nontrivial M.toPhiModule.carrier → M.toPhiModule.IsPureOfSlope φ 0) := by
  refine ⟨fun h hn => h.resolve_left (not_subsingleton_iff_nontrivial.2 hn), fun h => ?_⟩
  by_cases hs : Subsingleton M.toPhiModule.carrier
  · exact Or.inl hs
  · exact Or.inr (h (not_subsingleton_iff_nontrivial.1 hs))

/-- An object of `Mod^{φ,N}_{/𝒪}` whose `M_R` has a basis vector `e` with
`(φ_R ⊗ φ_M) e = e` (e.g. the unit object) lies in `Mod^{φ,N,0}_{/𝒪}` through the slope disjunct.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem FiberPhiNModule.pureSlopeZero_of_baseChange_eq {R : RobbaRing K₀}
    (φ : R.Frobenius σ hσ p) (M : FiberPhiNModule σ hσ p E)
    (e : Basis (Fin 1) R.carrier (R.carrier ⊗[𝒪] M.toPhiModule.carrier))
    (he : φ.baseChange M.toPhiModule (e 0) = e 0) :
    FiberPhiNModule.pureSlopeZero σ hσ p E φ M := by
  have := R.nontrivial_carrier
  have : Nontrivial (R.carrier ⊗[𝒪] M.toPhiModule.carrier) := ⟨⟨e 0, 0, e.ne_zero 0⟩⟩
  refine Or.inr (R.isPureOfSlope_of_twistMatrix_eq_one _ _ e ?_)
  simp only [RobbaRing.twistMatrix, Matrix.of_apply, Rat.num_zero, neg_zero, zpow_zero, map_one,
    one_smul, Rat.den_zero, Function.iterate_one, he, Basis.repr_self, Finsupp.single_eq_same]

/-- Non-instance: for `‖p‖ < 1`, an object of `Mod^{φ,N}_{/𝒪}` whose `M_R` has a basis vector `e`
with `(φ_R ⊗ φ_M) e = p e` (slope `1`, e.g. `(𝒪, p φ_𝒪)` with `N = 0`) is not in
`Mod^{φ,N,0}_{/𝒪}`.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem FiberPhiNModule.not_pureSlopeZero_of_baseChange_eq_smul {R : RobbaRing K₀}
    (φ : R.Frobenius σ hσ p) (hp : ‖(p : K₀)‖ < 1) (M : FiberPhiNModule σ hσ p E)
    (e : Basis (Fin 1) R.carrier (R.carrier ⊗[𝒪] M.toPhiModule.carrier))
    (he : φ.baseChange M.toPhiModule (e 0) = algebraMap K₀ R.carrier (p : K₀) • e 0) :
    ¬ FiberPhiNModule.pureSlopeZero σ hσ p E φ M := by
  have := R.nontrivial_carrier
  rintro (h | h)
  · refine e.ne_zero 0 ?_
    induction e 0 using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · exact RobbaRing.Frobenius.not_isPureOfSlope_zero_of_rank_one R φ hp _
      (RobbaRing.Frobenius.baseChange_smul R φ M.toPhiModule) e he h

/-- An object of `Mod^{φ,N_∇}_{/𝒪}` whose `M_R` has a basis vector `e` with
`(φ_R ⊗ φ_M) e = e` (e.g. the unit object) lies in `Mod^{φ,N_∇,0}_{/𝒪}` through the slope disjunct.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem PhiNablaModule.pureSlopeZero_of_baseChange_eq {R : RobbaRing K₀}
    (φ : R.Frobenius σ hσ p) (M : PhiNablaModule σ hσ p E)
    (e : Basis (Fin 1) R.carrier (R.carrier ⊗[𝒪] M.toPhiModule.carrier))
    (he : φ.baseChange M.toPhiModule (e 0) = e 0) :
    PhiNablaModule.pureSlopeZero σ hσ p E φ M := by
  have := R.nontrivial_carrier
  have : Nontrivial (R.carrier ⊗[𝒪] M.toPhiModule.carrier) := ⟨⟨e 0, 0, e.ne_zero 0⟩⟩
  refine Or.inr (R.isPureOfSlope_of_twistMatrix_eq_one _ _ e ?_)
  simp only [RobbaRing.twistMatrix, Matrix.of_apply, Rat.num_zero, neg_zero, zpow_zero, map_one,
    one_smul, Rat.den_zero, Function.iterate_one, he, Basis.repr_self, Finsupp.single_eq_same]

/-- Non-instance: for `‖p‖ < 1`, an object of `Mod^{φ,N_∇}_{/𝒪}` whose `M_R` has a basis vector `e`
with `(φ_R ⊗ φ_M) e = p e` (slope `1`) is not in `Mod^{φ,N_∇,0}_{/𝒪}`.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem PhiNablaModule.not_pureSlopeZero_of_baseChange_eq_smul {R : RobbaRing K₀}
    (φ : R.Frobenius σ hσ p) (hp : ‖(p : K₀)‖ < 1) (M : PhiNablaModule σ hσ p E)
    (e : Basis (Fin 1) R.carrier (R.carrier ⊗[𝒪] M.toPhiModule.carrier))
    (he : φ.baseChange M.toPhiModule (e 0) = algebraMap K₀ R.carrier (p : K₀) • e 0) :
    ¬ PhiNablaModule.pureSlopeZero σ hσ p E φ M := by
  have := R.nontrivial_carrier
  rintro (h | h)
  · refine e.ne_zero 0 ?_
    induction e 0 using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · exact RobbaRing.Frobenius.not_isPureOfSlope_zero_of_rank_one R φ hp _
      (RobbaRing.Frobenius.baseChange_smul R φ M.toPhiModule) e he h

variable (σ hσ p E) [Fact (lambdaSeries σ hσ p E ∈ openUnitDiscAlgebra K₀)]

/-- The functor (10.4.1) is faithful: it is the identity on underlying morphisms.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem toFiberPhiNModule_faithful (hE : E.coeff 0 ≠ 0) :
    (PhiNablaModule.toFiberPhiNModule σ hσ p E hE).Faithful :=
  ⟨fun h => PhiNablaModule.Hom.ext (congrArg FiberPhiNModule.Hom.hom h)⟩

/-- The functor (10.4.1) puts `N_∇ mod u` on `D(M)`: the image's `N` vanishes iff
`N_∇(M) ⊆ uM`.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
theorem toFiberPhiNModule_monodromy_eq_zero_iff (hE : E.coeff 0 ≠ 0)
    (M : PhiNablaModule σ hσ p E) :
    ((PhiNablaModule.toFiberPhiNModule σ hσ p E hE).obj M).monodromy = 0 ↔
      ∀ m, M.monodromy m ∈
        (Ideal.span {coordinate K₀} • ⊤ : Submodule 𝒪 M.toPhiModule.carrier) := by
  constructor
  · intro h m
    have := LinearMap.congr_fun h (Submodule.Quotient.mk m)
    change Submodule.Quotient.mk (M.monodromy m) = 0 at this
    rwa [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem] at this
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (M.monodromy m) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    exact h m

end PowerSeries.openUnitDiscAlgebra

namespace PowerSeries.openUnitDiscAlgebra

section KerMonodromy

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] {σ : K₀ →+* K₀}
  {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime] {E : Polynomial K₀}

/-- `ker N` is a `φ`-stable `K₀`-subspace of `D(M)`: `N x = 0` gives `N(φ x) = p φ(N x) = 0`.
Catches a monodromy that is only additive (not `K₀`-linear), whose kernel is no `K₀`-subspace.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
theorem FiberPhiNModule.fiberPhi_mem_ker_monodromy (M : FiberPhiNModule σ hσ p E)
    {x : fiber σ hσ p E M.toPhiModule} (hx : x ∈ LinearMap.ker M.monodromy) :
    fiberPhi σ hσ p E M.toPhiModule x ∈ LinearMap.ker M.monodromy := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [M.monodromy_fiberPhi, hx, map_zero, smul_zero]

end KerMonodromy

local notation "𝒪" => openUnitDiscAlgebra ℚ_[2]

namespace RobbaPrep

/-- `σ = id`, the Frobenius of `ℚ_2 = W(𝔽_2)[1/2]`. -/
abbrev σ₂ : ℚ_[2] →+* ℚ_[2] := RingHom.id ℚ_[2]

theorem hσ₂ : ∀ a : ℚ_[2], ‖σ₂ a‖ = ‖a‖ := fun _ => rfl

/-- The Eisenstein polynomial `E(u) = u - 2` of the uniformiser `π = 2` of `K = ℚ_2`. -/
abbrev E₂ : Polynomial ℚ_[2] := Polynomial.X - Polynomial.C 2

/-- A product of two null families is null on the product index. -/
theorem tendsto_mul_prod {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}
    (hx : Tendsto x cofinite (𝓝 0)) (hy : Tendsto y cofinite (𝓝 0)) :
    Tendsto (fun q : ι × κ => x q.1 * y q.2) cofinite (𝓝 0) := by
  obtain ⟨A, hA⟩ := hx.norm.bddAbove_range_of_cofinite
  obtain ⟨B, hB⟩ := hy.norm.bddAbove_range_of_cofinite
  rw [← Filter.coprod_cofinite, Filter.coprod, Filter.tendsto_sup]
  constructor
  · exact (hx.comp tendsto_comap).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨B, fun q => hB ⟨q.2, rfl⟩⟩)
  · exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨A, fun q => hA ⟨q.1, rfl⟩⟩)
      (hy.comp tendsto_comap)

/-- `‖aₙ‖ ρⁿ → 0` as `|n| → ∞`. -/
def NullAt (a : ℤ → ℚ_[2]) (ρ : ℝ) : Prop :=
  Tendsto (fun n : ℤ => ‖a n‖ * ρ ^ n) cofinite (𝓝 0)

theorem summable_of_norm_le {ι : Type*} {f : ι → ℚ_[2]} {g : ι → ℝ}
    (hg : Tendsto g cofinite (𝓝 0)) (h : ∀ i, ‖f i‖ ≤ g i) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm h hg)

theorem norm_mul_sub (a b : ℚ_[2]) {ρ : ℝ} (hρ : 0 < ρ) (i n : ℤ) :
    ‖a * b‖ = ‖a‖ * ρ ^ i * (‖b‖ * ρ ^ (n - i)) / ρ ^ n := by
  rw [norm_mul, zpow_sub₀ hρ.ne']
  have h1 : ρ ^ i ≠ 0 := (zpow_pos hρ i).ne'
  have h2 : ρ ^ n ≠ 0 := (zpow_pos hρ n).ne'
  field_simp

/-- The convolution `(ab)ₙ = Σᵢ aᵢ b_{n-i}`. -/
def conv (a b : ℤ → ℚ_[2]) (n : ℤ) : ℚ_[2] := ∑' i, a i * b (n - i)

theorem tendsto_conv_terms {a b : ℤ → ℚ_[2]} {ρ : ℝ} (ha : NullAt a ρ) (hb : NullAt b ρ)
    (n : ℤ) : Tendsto (fun i => ‖a i‖ * ρ ^ i * (‖b (n - i)‖ * ρ ^ (n - i)) / ρ ^ n) cofinite
      (𝓝 0) := by
  have hinj : Function.Injective fun i : ℤ => (i, n - i) := fun i j h => (Prod.ext_iff.1 h).1
  have h := ((tendsto_mul_prod ha hb).comp hinj.tendsto_cofinite).div_const (ρ ^ n)
  rw [zero_div] at h
  exact h

theorem conv_comm (a b : ℤ → ℚ_[2]) (n : ℤ) : conv a b n = conv b a n := by
  refine Eq.trans ?_ ((Equiv.subLeft n).tsum_eq fun i => b i * a (n - i))
  refine tsum_congr fun i => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  ring

theorem conv_one_left (b : ℤ → ℚ_[2]) (n : ℤ) : conv (Pi.single 0 1) b n = b n := by
  rw [conv, tsum_eq_single 0 fun i hi => by simp [hi]]
  simp

/-- The coefficients of `φ_R(f)`: `Σ aₙ uⁿ ↦ Σ aₙ u^{2n}`. -/
def frobSeq (a : ℤ → ℚ_[2]) (n : ℤ) : ℚ_[2] := if (2 : ℤ) ∣ n then a (n / 2) else 0

theorem frobSeq_one (n : ℤ) : frobSeq (Pi.single 0 1) n = (Pi.single 0 1 : ℤ → ℚ_[2]) n := by
  simp only [frobSeq, Pi.single_apply]
  split_ifs <;> first | rfl | omega

theorem conv_frobSeq (a b : ℤ → ℚ_[2]) (n : ℤ) :
    conv (frobSeq a) (frobSeq b) n = frobSeq (conv a b) n := by
  unfold conv
  by_cases hn : (2 : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [frobSeq, if_pos (dvd_mul_right 2 m), Int.mul_ediv_cancel_left m two_ne_zero]
    have hinj : Function.Injective fun k : ℤ => 2 * k := fun x y h => by simpa using h
    have hsupp : Function.support (fun i => frobSeq a i * frobSeq b (2 * m - i)) ⊆
        Set.range fun k : ℤ => 2 * k := by
      intro i hi
      rw [Function.mem_support] at hi
      by_cases h1 : (2 : ℤ) ∣ i
      · obtain ⟨k, rfl⟩ := h1
        exact ⟨k, rfl⟩
      · simp only [frobSeq, if_neg h1, zero_mul] at hi
        exact absurd rfl hi
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun k => ?_
    simp only [frobSeq]
    rw [if_pos (dvd_mul_right 2 k), if_pos ⟨m - k, by ring⟩,
      Int.mul_ediv_cancel_left k two_ne_zero, show (2 * m - 2 * k) / 2 = m - k by omega]
  · rw [frobSeq, if_neg hn]
    refine (tsum_congr fun i => ?_).trans tsum_zero
    simp only [frobSeq]
    split_ifs <;> first | omega | simp

theorem exists_nullAt {a b c : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) (hc : c ∈ robbaSeries ℚ_[2]) :
    ∃ ρ : ℝ, 0 < ρ ∧ NullAt a ρ ∧ NullAt b ρ ∧ NullAt c ρ := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  obtain ⟨t, ht, hc⟩ := hc
  have hrm : r ≤ max (max r s) t := (le_max_left r s).trans (le_max_left _ t)
  have hsm : s ≤ max (max r s) t := (le_max_right r s).trans (le_max_left _ t)
  have htm : t ≤ max (max r s) t := le_max_right _ t
  have hm1 : max (max r s) t < 1 := max_lt (max_lt hr.2 hs.2) ht.2
  refine ⟨(max (max r s) t + 1) / 2, by linarith [hr.1], ha _ ⟨?_, ?_⟩, hb _ ⟨?_, ?_⟩,
    hc _ ⟨?_, ?_⟩⟩ <;> linarith

theorem summable_conv {a b : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) (n : ℤ) : Summable fun i => a i * b (n - i) := by
  obtain ⟨ρ, hρ, hx, hy, -⟩ := exists_nullAt ha hb hb
  exact summable_of_norm_le (tendsto_conv_terms hx hy n) fun i => (norm_mul_sub _ _ hρ i n).le

theorem conv_mem {a b : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) : conv a b ∈ robbaSeries ℚ_[2] := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  refine ⟨max r s, ⟨lt_max_of_lt_left hr.1, max_lt hr.2 hs.2⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hr.1.trans ((le_max_left r s).trans_lt hρ.1)
  have hx := ha ρ ⟨(le_max_left r s).trans_lt hρ.1, hρ.2⟩
  have hy := hb ρ ⟨(le_max_right r s).trans_lt hρ.1, hρ.2⟩
  have hF := tendsto_mul_prod hx hy
  rw [Metric.tendsto_nhds] at hF ⊢
  intro ε hε
  have hS : {q : ℤ × ℤ | ε / 2 ≤ ‖a q.1‖ * ρ ^ q.1 * (‖b q.2‖ * ρ ^ q.2)}.Finite := by
    have := hF (ε / 2) (by linarith)
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun q hq => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hq ⊢
    exact hq.trans (le_abs_self _)
  rw [Filter.eventually_cofinite]
  refine (hS.image fun q => q.1 + q.2).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
  by_contra hnot
  have hpow : 0 < ρ ^ n := zpow_pos hρ0 n
  have hb' : ∀ i, ‖a i * b (n - i)‖ ≤ ε / 2 / ρ ^ n := fun i => by
    rw [norm_mul_sub _ _ hρ0 i n, div_le_div_iff_of_pos_right hpow]
    by_contra h
    exact hnot ⟨(i, n - i), (not_le.1 h).le, by simp⟩
  have ht := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (by linarith) hpow.le) hb'
  have hle : ‖conv a b n‖ * ρ ^ n ≤ ε / 2 := by
    calc ‖conv a b n‖ * ρ ^ n ≤ ε / 2 / ρ ^ n * ρ ^ n :=
          mul_le_mul_of_nonneg_right ht hpow.le
      _ = ε / 2 := div_mul_cancel₀ _ hpow.ne'
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) hpow.le)] at hn
  linarith

theorem conv_add {a b c : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2]) (hb : b ∈ robbaSeries ℚ_[2])
    (hc : c ∈ robbaSeries ℚ_[2]) (n : ℤ) : conv a (b + c) n = conv a b n + conv a c n := by
  simp only [conv, Pi.add_apply, mul_add]
  exact (summable_conv ha hb n).tsum_add (summable_conv ha hc n)

theorem conv_assoc {a b c : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) (hc : c ∈ robbaSeries ℚ_[2]) (n : ℤ) :
    conv (conv a b) c n = conv a (conv b c) n := by
  obtain ⟨ρ, hρ, hx, hy, hz⟩ := exists_nullAt ha hb hc
  set G : ℤ → ℤ → ℚ_[2] := fun j i => a i * b (j - i) * c (n - j) with hGdef
  have hinj : Function.Injective fun q : ℤ × ℤ => ((q.2, q.1 - q.2), n - q.1) := by
    intro q q' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hG : Tendsto (fun q : ℤ × ℤ => ‖a q.2‖ * ρ ^ q.2 * (‖b (q.1 - q.2)‖ * ρ ^ (q.1 - q.2)) *
      (‖c (n - q.1)‖ * ρ ^ (n - q.1)) / ρ ^ n) cofinite (𝓝 0) := by
    have h := ((tendsto_mul_prod (tendsto_mul_prod hx hy) hz).comp
      hinj.tendsto_cofinite).div_const (ρ ^ n)
    rw [zero_div] at h
    exact h
  have hGn : ∀ q : ℤ × ℤ, ‖Function.uncurry G q‖ ≤ ‖a q.2‖ * ρ ^ q.2 *
      (‖b (q.1 - q.2)‖ * ρ ^ (q.1 - q.2)) * (‖c (n - q.1)‖ * ρ ^ (n - q.1)) / ρ ^ n := by
    intro q
    refine le_of_eq ?_
    simp only [Function.uncurry, hGdef, norm_mul]
    rw [zpow_sub₀ hρ.ne', zpow_sub₀ hρ.ne']
    have h1 : ρ ^ q.1 ≠ 0 := (zpow_pos hρ _).ne'
    have h2 : ρ ^ q.2 ≠ 0 := (zpow_pos hρ _).ne'
    have h3 : ρ ^ n ≠ 0 := (zpow_pos hρ _).ne'
    field_simp
  have hsum : Summable (Function.uncurry G) := summable_of_norm_le hG hGn
  have hrow : ∀ j, Summable (G j) := fun j =>
    hsum.comp_injective (i := fun i : ℤ => (j, i)) fun i i' h => (Prod.ext_iff.1 h).2
  have hcol : ∀ i, Summable fun j => G j i := fun i =>
    hsum.comp_injective (i := fun j : ℤ => (j, i)) fun j j' h => (Prod.ext_iff.1 h).1
  have hL : conv (conv a b) c n = ∑' j, ∑' i, G j i := by
    refine tsum_congr fun j => ?_
    rw [conv, ← tsum_mul_right]
  have hR : conv a (conv b c) n = ∑' i, ∑' j, G j i := by
    refine tsum_congr fun i => ?_
    rw [conv, ← tsum_mul_left]
    refine ((Equiv.subRight i).tsum_eq fun k => a i * (b k * c (n - i - k))).symm.trans ?_
    refine tsum_congr fun j => ?_
    simp only [hGdef, Equiv.subRight_apply, show n - i - (j - i) = n - j by ring]
    ring
  rw [hL, hR]
  exact (hsum.tsum_comm' hrow hcol).symm

/-- The carrier of the Robba ring over `ℚ_2`: the series of `robbaSeries`. -/
abbrev Rob : Type := ↥(robbaSeries ℚ_[2])

scoped instance : Mul Rob := ⟨fun a b => ⟨conv a.1 b.1, conv_mem a.2 b.2⟩⟩

scoped instance : One Rob := ⟨⟨Pi.single 0 1, single_mem_robbaSeries 0⟩⟩

theorem mul_val (a b : Rob) : (a * b).1 = conv a.1 b.1 := rfl

scoped instance : CommRing Rob :=
  { (inferInstance : AddCommGroup Rob) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun a b c => Subtype.ext (funext fun n => conv_assoc a.2 b.2 c.2 n)
    one_mul := fun a => Subtype.ext (funext fun n => conv_one_left a.1 n)
    mul_one := fun a => Subtype.ext (funext fun n => by
      change conv a.1 (Pi.single 0 1) n = a.1 n
      rw [conv_comm]
      exact conv_one_left a.1 n)
    zero_mul := fun a => Subtype.ext (funext fun n => by
      change conv 0 a.1 n = 0
      simp [conv])
    mul_zero := fun a => Subtype.ext (funext fun n => by
      change conv a.1 0 n = 0
      simp [conv])
    left_distrib := fun a b c => Subtype.ext (funext fun n => conv_add a.2 b.2 c.2 n)
    right_distrib := fun a b c => Subtype.ext (funext fun n => by
      change conv (a.1 + b.1) c.1 n = conv a.1 c.1 n + conv b.1 c.1 n
      rw [conv_comm, conv_add c.2 a.2 b.2, conv_comm, conv_comm c.1])
    mul_comm := fun a b => Subtype.ext (funext fun n => conv_comm a.1 b.1 n) }

scoped instance : Algebra ℚ_[2] Rob :=
  Algebra.ofModule
    (fun r x y => Subtype.ext (funext fun n => by
      change ∑' i, r * x.1 i * y.1 (n - i) = r * ∑' i, x.1 i * y.1 (n - i)
      rw [← tsum_mul_left]
      exact tsum_congr fun i => mul_assoc _ _ _))
    (fun r x y => Subtype.ext (funext fun n => by
      change ∑' i, x.1 i * (r * y.1 (n - i)) = r * ∑' i, x.1 i * y.1 (n - i)
      rw [← tsum_mul_left]
      exact tsum_congr fun i => mul_left_comm _ _ _))

/-- The coefficients of `f ∈ 𝒪` as a bi-infinite series. -/
def ofDisc (f : 𝒪) : ℤ → ℚ_[2] := fun n =>
  if 0 ≤ n then PowerSeries.coeff n.toNat (f : ℚ_[2]⟦X⟧) else 0

theorem ofDisc_mem (f : 𝒪) : ofDisc f ∈ robbaSeries ℚ_[2] := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have h := (isRestricted_iff' ρ _).1 (f.2 ρ hρ0 hρ.2)
  rw [← Nat.cofinite_eq_atTop] at h
  have hnat : Tendsto Int.natAbs cofinite cofinite :=
    Filter.Tendsto.cofinite_of_finite_preimage_singleton fun m =>
      ((Set.toFinite {(m : ℤ), -(m : ℤ)}).subset fun n hn => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff] at hn ⊢
        omega).to_subtype
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
    (fun n => ?_) (h.comp hnat)
  simp only [ofDisc, Function.comp_apply]
  split_ifs with hn
  · lift n to ℕ using hn
    simp
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _)

theorem ofDisc_one (n : ℤ) : ofDisc 1 n = (Pi.single 0 1 : ℤ → ℚ_[2]) n := by
  simp only [ofDisc, OneMemClass.coe_one, PowerSeries.coeff_one, Pi.single_apply]
  split_ifs <;> first | rfl | omega

theorem ofDisc_mul (f g : 𝒪) (n : ℤ) : ofDisc (f * g) n = conv (ofDisc f) (ofDisc g) n := by
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [show ofDisc (f * g) n = 0 from if_neg (not_le.2 hn)]
    refine (tsum_congr fun i => ?_).trans tsum_zero |>.symm
    simp only [ofDisc]
    split_ifs <;> first | omega | simp
  · lift n to ℕ using hn with N
    have hs : ∀ i ∉ (Finset.range (N + 1)).map Nat.castEmbedding,
        ofDisc f i * ofDisc g (N - i) = 0 := by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists,
        not_and] at hi
      simp only [ofDisc]
      split_ifs with h1 h2
      · exact absurd (by omega : ((i.toNat : ℕ) : ℤ) = i) (hi i.toNat (by omega))
      · simp
      · simp
      · simp
    rw [tsum_eq_sum hs, Finset.sum_map]
    simp only [ofDisc, Nat.castEmbedding_apply, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      MulMemClass.coe_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega)]
    exact congrArg (fun m => PowerSeries.coeff k (f : ℚ_[2]⟦X⟧) *
      PowerSeries.coeff m (g : ℚ_[2]⟦X⟧)) (by omega)

/-- The inclusion `𝒪 → R`, `Σ aₙ uⁿ ↦ Σ aₙ uⁿ`. -/
def discHom : 𝒪 →+* Rob where
  toFun f := ⟨ofDisc f, ofDisc_mem f⟩
  map_one' := Subtype.ext (funext fun n => ofDisc_one n)
  map_mul' f g := Subtype.ext (funext fun n => ofDisc_mul f g n)
  map_zero' := Subtype.ext (funext fun n => by
    change ofDisc 0 n = 0
    simp [ofDisc])
  map_add' f g := Subtype.ext (funext fun n => by
    change ofDisc (f + g) n = ofDisc f n + ofDisc g n
    simp only [ofDisc, AddMemClass.coe_add, map_add]
    split_ifs <;> simp)

scoped instance : Algebra 𝒪 Rob := discHom.toAlgebra

/-- A constant `c ∈ ℚ_2` has the same coefficients in `R` as its image in `𝒪`. -/
theorem smul_single_eq_ofDisc (c : ℚ_[2]) (n : ℤ) :
    c * (Pi.single 0 1 : ℤ → ℚ_[2]) n = ofDisc (algebraMap ℚ_[2] 𝒪 c) n := by
  simp only [ofDisc, Pi.single_apply, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_eq,
    PowerSeries.coeff_C]
  split_ifs <;> first | omega | simp

scoped instance : IsScalarTower ℚ_[2] 𝒪 Rob :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (funext fun n => by
    rw [Algebra.algebraMap_eq_smul_one]
    change c * (Pi.single 0 1 : ℤ → ℚ_[2]) n = ofDisc (algebraMap ℚ_[2] 𝒪 c) n
    exact smul_single_eq_ofDisc c n)

end RobbaPrep

open RobbaPrep

/-- The Robba ring `R` over `K₀ = ℚ_2`: the bi-infinite series `Σ_{n ∈ ℤ} aₙ uⁿ` over `ℚ_2`
converging on some annulus `r < |u| < 1`, with the convolution product and `𝒪 ⊆ R`.
Catalogue: nt-con-robba-ring. -/
def robba_prepWitness : RobbaRing ℚ_[2] where
  carrier := Rob
  coeff := (robbaSeries ℚ_[2]).subtype
  coeff_injective := Subtype.val_injective
  range_coeff := Submodule.range_subtype _
  hasSum_coeff_mul f g n := (summable_conv f.2 g.2 n).hasSum
  coeff_algebraMap _ _ := rfl

namespace RobbaPrep

local notation "φ₂" => openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2

theorem frobSeq_mem {a : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2]) :
    frobSeq a ∈ robbaSeries ℚ_[2] := by
  obtain ⟨r, hr, ha⟩ := ha
  have hr0 := hr.1
  have hr1 := hr.2
  refine ⟨1 - (1 - r) / 2, ⟨by linarith, by linarith⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hsq : r ≤ (1 - (1 - r) / 2) ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have hlt : (1 - (1 - r) / 2) ^ 2 < ρ ^ 2 := by
    have h0 : 0 ≤ 1 - (1 - r) / 2 := by linarith
    nlinarith [hρ.1]
  have hρ2 : ρ ^ 2 ∈ Set.Ioo r 1 := ⟨hsq.trans_lt hlt, by nlinarith [hρ.2]⟩
  have h := ha _ hρ2
  have hdiv : Tendsto (fun n : ℤ => n / 2) cofinite cofinite :=
    Filter.Tendsto.cofinite_of_finite_preimage_singleton fun m =>
      ((Set.toFinite {2 * m, 2 * m + 1}).subset fun n hn => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff] at hn ⊢
        omega).to_subtype
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
    (fun n => ?_) (h.comp hdiv)
  simp only [frobSeq, Function.comp_apply]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [Int.mul_ediv_cancel_left m two_ne_zero, zpow_mul]
    norm_num
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (zpow_nonneg (pow_nonneg hρ0.le 2) _)

/-- The Frobenius `φ_R` of the Robba ring over `ℚ_2`, as a ring endomorphism. -/
def frobR : Rob →+* Rob where
  toFun a := ⟨frobSeq a.1, frobSeq_mem a.2⟩
  map_one' := Subtype.ext (funext fun n => frobSeq_one n)
  map_mul' a b := Subtype.ext (funext fun n => (conv_frobSeq a.1 b.1 n).symm)
  map_zero' := Subtype.ext (funext fun n => by
    change frobSeq 0 n = 0
    simp [frobSeq])
  map_add' a b := Subtype.ext (funext fun n => by
    change frobSeq (a.1 + b.1) n = frobSeq a.1 n + frobSeq b.1 n
    simp only [frobSeq, Pi.add_apply]
    split_ifs <;> simp)

theorem frobSeq_ofDisc (f : 𝒪) (n : ℤ) : frobSeq (ofDisc f) n = ofDisc (φ₂ f) n := by
  simp only [frobSeq, ofDisc]
  rw [show ((φ₂ f : 𝒪) : ℚ_[2]⟦X⟧) = expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧) from rfl]
  simp only [coeff_expand]
  split_ifs <;> first
    | rfl
    | omega
    | exact congrArg (fun k => PowerSeries.coeff k (f : ℚ_[2]⟦X⟧)) (by omega)

theorem frobR_mem_bounded (x : robba_prepWitness.carrier) (hx : x ∈ robba_prepWitness.bounded) :
    frobR x ∈ robba_prepWitness.bounded := by
  obtain ⟨C, hC⟩ := hx
  refine show ∃ C : ℝ, ∀ n, ‖robba_prepWitness.coeff (frobR x) n‖ ≤ C from ⟨C, fun n => ?_⟩
  change ‖frobSeq x.1 n‖ ≤ C
  simp only [frobSeq]
  split_ifs
  · exact hC _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hC 0)

end RobbaPrep

/-- The Frobenius `φ_R : Σ aₙ uⁿ ↦ Σ aₙ u^{2n}` of the Robba ring over `K₀ = ℚ_2` (`σ = id`,
`p = 2`), with its restriction to `R_b`.
Catalogue: nt-con-robba-ring. -/
def frob_prepWitness : robba_prepWitness.Frobenius σ₂ hσ₂ 2 where
  toRingHom := frobR
  coeff_apply _ _ := rfl
  apply_algebraMap f := Subtype.ext (funext fun n => frobSeq_ofDisc f n)
  bounded := frobR.restrict robba_prepWitness.bounded robba_prepWitness.bounded frobR_mem_bounded
  coe_bounded _ := rfl

/-- The unit object `(R, φ_R)` of `Mod^φ_{/R}` over the Robba ring of `ℚ_2`: `R` free of rank one,
with `φ_R(1) = 1` generating.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
def unitRobba_prepWitness : PhiModuleOver robba_prepWitness.carrier frob_prepWitness.toRingHom where
  carrier := robba_prepWitness.carrier
  phi := frob_prepWitness.toRingHom.toSemilinearMap
  span_range_phi := by
    rw [eq_top_iff]
    intro m _
    have h1 : (1 : robba_prepWitness.carrier) ∈
        Submodule.span robba_prepWitness.carrier
          (Set.range frob_prepWitness.toRingHom.toSemilinearMap) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ m h1

/-- Multiplication by `2` is an endomorphism of the unit object `(R, φ_R)` of `Mod^φ_{/R}`
(`φ_R(2) = 2`).
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
def twoRobba_prepWitness : PhiModuleOver.Hom unitRobba_prepWitness unitRobba_prepWitness where
  toLinearMap := (2 : robba_prepWitness.carrier) • LinearMap.id
  map_phi := fun (m : robba_prepWitness.carrier) => by
    change (2 : robba_prepWitness.carrier) * frob_prepWitness.toRingHom m =
      frob_prepWitness.toRingHom (2 * m)
    rw [map_mul, map_ofNat]

namespace RobbaPrep

local notation "φ₂" => openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2

theorem frobenius_injective : Function.Injective φ₂ := by
  intro f g h
  apply Subtype.ext
  ext n
  have := congrArg (fun x : 𝒪 => PowerSeries.coeff (2 * n) (x : ℚ_[2]⟦X⟧)) h
  change PowerSeries.coeff (2 * n) (expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧)) =
    PowerSeries.coeff (2 * n) (expand 2 two_ne_zero (g : ℚ_[2]⟦X⟧)) at this
  rwa [coeff_expand_mul, coeff_expand_mul] at this

theorem isUnit_two : IsUnit (2 : 𝒪) := by
  have := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℚ_[2]) ≠ 0)).map (algebraMap ℚ_[2] 𝒪)
  rwa [map_ofNat] at this

/-- `φ(a e₁ + b e₂) = φ_𝒪(a) e₁ + 2 φ_𝒪(b) e₂` on `𝒪 e₁ ⊕ 𝒪 e₂`. -/
def tatePhi : (𝒪 × 𝒪) →ₛₗ[φ₂] (𝒪 × 𝒪) where
  toFun m := (φ₂ m.1, 2 * φ₂ m.2)
  map_add' a b := Prod.ext (by simp) (by simp [mul_add])
  map_smul' c m := Prod.ext (by simp) (by simp; ring)

/-- The object `𝒪 e₁ ⊕ 𝒪 e₂` of `Mod^φ_{/𝒪}` with `φ(e₁) = e₁`, `φ(e₂) = 2 e₂`; `E`-height `0`. -/
def tatePhiModule : PhiModule σ₂ hσ₂ 2 E₂ where
  carrier := 𝒪 × 𝒪
  phi := tatePhi
  phi_injective x y h := Prod.ext (frobenius_injective (congrArg Prod.fst h))
    (frobenius_injective (isUnit_two.mul_left_cancel (congrArg Prod.snd h)))
  exists_pow_smul_mem := ⟨0, fun m => by
    rw [pow_zero, one_smul]
    have hv : (2 : 𝒪) * ↑isUnit_two.unit⁻¹ = 1 := isUnit_two.mul_val_inv
    have e : m = m.1 • tatePhi (1, 0) + (m.2 * ↑isUnit_two.unit⁻¹) • tatePhi (0, 1) :=
      Prod.ext (by simp [tatePhi]) (by
        simp only [tatePhi, LinearMap.coe_mk, AddHom.coe_mk, map_one, map_zero, mul_zero,
          mul_one, Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add]
        linear_combination (-m.2) * hv)
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))⟩

/-- `N(a e₁ + b e₂) = b e₁` on `𝒪 e₁ ⊕ 𝒪 e₂`. -/
def tateN : (𝒪 × 𝒪) →ₗ[𝒪] (𝒪 × 𝒪) := (LinearMap.inl 𝒪 𝒪 𝒪).comp (LinearMap.snd 𝒪 𝒪 𝒪)

/-- The monodromy `N(e₂) = e₁`, `N(e₁) = 0` on `D(M) = M/uM`. -/
def tateFiberN : fiber σ₂ hσ₂ 2 E₂ tatePhiModule →ₗ[ℚ_[2]] fiber σ₂ hσ₂ 2 E₂ tatePhiModule :=
  Submodule.mapQ _ _ (tateN.restrictScalars ℚ_[2]) fun _ hm =>
    Submodule.smul_top_le_comap_smul_top _ tateN hm

/-- `Nφ = 2φN` already on `M = 𝒪 e₁ ⊕ 𝒪 e₂`. -/
theorem tateN_tatePhi (m : 𝒪 × 𝒪) :
    tateN (tatePhi m) = ((2 : ℕ) : ℚ_[2]) • tatePhi (tateN m) := by
  obtain ⟨a, b⟩ := m
  refine Prod.ext ?_ ?_ <;> simp [tateN, tatePhi, two_smul, two_mul]

/-- Multiplication by `2` on `𝒪 e₁ ⊕ 𝒪 e₂`, an endomorphism in `Mod^φ_{/𝒪}`. -/
def tateTwoPhiHom : tatePhiModule ⟶ tatePhiModule :=
  (⟨(2 : 𝒪) • LinearMap.id, fun (m : 𝒪 × 𝒪) => by
    change (2 : 𝒪) • tatePhi m = tatePhi ((2 : 𝒪) • m)
    rw [map_smulₛₗ, map_ofNat]⟩ : PhiModule.Hom σ₂ hσ₂ 2 E₂ tatePhiModule tatePhiModule)

end RobbaPrep

/-- The `(φ, N)`-module of the Tate curve as an object of `Mod^{φ,N}_{/𝒪}` over `K₀ = ℚ_2`
(`σ = id`, `p = 2`, `E = u - 2`): `M = 𝒪 e₁ ⊕ 𝒪 e₂`, `φ(e₁) = e₁`, `φ(e₂) = 2 e₂`, and on
`D(M) = M/uM` the monodromy `N(e₂) = e₁`, `N(e₁) = 0`, so `Nφ = 2φN`.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
def tateFiber_prepWitness : FiberPhiNModule σ₂ hσ₂ 2 E₂ where
  toPhiModule := tatePhiModule
  monodromy := tateFiberN
  monodromy_fiberPhi x := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (tateN_tatePhi m)

/-- Multiplication by `2` is an endomorphism of the `(φ, N)`-module of the Tate curve in
`Mod^{φ,N}_{/𝒪}` (it commutes with `φ` and with `N` on `D(M)`).
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
def tateTwo_prepWitness :
    FiberPhiNModule.Hom σ₂ hσ₂ 2 E₂ tateFiber_prepWitness tateFiber_prepWitness where
  hom := tateTwoPhiHom
  map_monodromy x := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (map_smul tateN (2 : 𝒪) m).symm

end PowerSeries.openUnitDiscAlgebra

