import Canon.NumberTheory.PAdicHodge.Kisin.PhiNabla
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Algebra.TrivSqZeroExt.Basic

noncomputable section

open PowerSeries PowerSeries.openUnitDiscAlgebra TensorProduct

namespace NT.Witnesses.NumberTheory.PAdicHodge.Kisin.PhiNabla

/-- `σ = id`, the Frobenius of `ℚ_2 = W(𝔽_2)[1/2]`. -/
abbrev σ₂ : ℚ_[2] →+* ℚ_[2] := RingHom.id ℚ_[2]

theorem hσ₂ : ∀ a : ℚ_[2], ‖σ₂ a‖ = ‖a‖ := fun _ => rfl

/-- The Eisenstein polynomial `E(u) = u - 2` of the uniformiser `π = 2` of `K = ℚ_2`. -/
abbrev E₂ : Polynomial ℚ_[2] := Polynomial.X - Polynomial.C 2

local notation "𝒪" => openUnitDiscAlgebra ℚ_[2]

theorem frobenius_injective : Function.Injective (frobenius σ₂ hσ₂ 2) := by
  intro f g h
  apply Subtype.ext
  ext n
  have := congrArg (fun x : 𝒪 => coeff (2 * n) (x : ℚ_[2]⟦X⟧)) h
  change coeff (2 * n) (expand 2 two_ne_zero (map σ₂ (f : ℚ_[2]⟦X⟧))) =
    coeff (2 * n) (expand 2 two_ne_zero (map σ₂ (g : ℚ_[2]⟦X⟧))) at this
  rw [coeff_expand_mul, coeff_expand_mul, coeff_map, coeff_map] at this
  exact this

/-- The unit object `(𝒪, φ_𝒪)` of `Mod^φ_{/𝒪}` for `K = ℚ_2`, `E = u - 2`; `E`-height `0`.
See more: Brinon–Conrad, Definition 10.1.3. -/
def unitPhiModule : PhiModule σ₂ hσ₂ 2 E₂ where
  carrier := 𝒪
  phi := (frobenius σ₂ hσ₂ 2).toSemilinearMap
  phi_injective := frobenius_injective
  exists_pow_smul_mem := ⟨0, fun m => by
    have h1 : (1 : 𝒪) ∈ Submodule.span 𝒪 (Set.range (frobenius σ₂ hσ₂ 2).toSemilinearMap) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ m h1⟩

/-- Multiplication by `2` is an endomorphism of the unit object `(𝒪, φ_𝒪)` of `Mod^φ_{/𝒪}`
(`φ_𝒪(2) = 2`). See more: Brinon–Conrad, Definition 10.1.3. -/
def twoHom : PhiModule.Hom σ₂ hσ₂ 2 E₂ unitPhiModule unitPhiModule where
  toLinearMap := (2 : 𝒪) • LinearMap.id
  map_phi := fun (m : 𝒪) => by
    change (2 : 𝒪) * openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 m =
      openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (2 * m)
    rw [map_mul, map_ofNat]

/-- Division by `u` in `𝒪`: the series `Σ a_{n+1} uⁿ` of `f = Σ aₙ uⁿ ∈ 𝒪`. -/
def divX (f : 𝒪) : 𝒪 :=
  ⟨mk fun n => coeff (n + 1) (f : ℚ_[2]⟦X⟧), fun r h0 h1 => by
    refine (isRestricted_iff' r _).2 ?_
    have h := ((isRestricted_iff' r _).1 (f.2 r h0 h1)).comp (Filter.tendsto_add_atTop_nat 1)
    have h' := h.div_const r
    rw [zero_div] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, coeff_mk, pow_succ]
    field_simp⟩

theorem coordinate_mul_divX (f : 𝒪) (hf : coeff 0 (f : ℚ_[2]⟦X⟧) = 0) :
    coordinate ℚ_[2] * divX f = f := by
  apply Subtype.ext
  ext n
  change coeff n (X * mk fun n => coeff (n + 1) (f : ℚ_[2]⟦X⟧)) = _
  cases n with
  | zero => rw [coeff_zero_X_mul, hf]
  | succ n => rw [coeff_succ_X_mul, coeff_mk]

/-- The constant term `𝒪 → ℚ_2`, evaluation at the origin. -/
def constTerm : 𝒪 →ₗ[ℚ_[2]] ℚ_[2] :=
  coeff 0 ∘ₗ (openUnitDiscAlgebra ℚ_[2]).val.toLinearMap

theorem constTerm_algebraMap (a : ℚ_[2]) : constTerm (algebraMap ℚ_[2] 𝒪 a) = a := by
  change coeff 0 (algebraMap ℚ_[2] ℚ_[2]⟦X⟧ a) = a
  simp

theorem ker_constTerm : LinearMap.ker constTerm =
    (Ideal.span {coordinate ℚ_[2]} • ⊤ : Submodule 𝒪 𝒪).restrictScalars ℚ_[2] := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton']
  constructor
  · intro hf
    exact ⟨divX f, by rw [mul_comm]; exact coordinate_mul_divX f hf⟩
  · rintro ⟨a, rfl⟩
    change coeff 0 ((a : ℚ_[2]⟦X⟧) * X) = 0
    simp

/-- The fibre `D(𝒪) = 𝒪/u𝒪` of the unit object is `ℚ_2`, by the constant term. -/
def fiberEquiv : fiber σ₂ hσ₂ 2 E₂ unitPhiModule ≃ₗ[ℚ_[2]] ℚ_[2] :=
  (Submodule.quotEquivOfEq _ _ ker_constTerm.symm).trans
    (constTerm.quotKerEquivOfSurjective fun a => ⟨_, constTerm_algebraMap a⟩)

/-- Lemma 10.2.5's `ξ : R ⊗_{K₀} D(M) → R ⊗_𝒪 M` for the unit object `M = (𝒪, φ_𝒪)` over
`K = ℚ_2`, `E = u - 2`, with `R = 𝒪`: the identification `𝒪 ⊗ D(𝒪) = 𝒪 = 𝒪 ⊗_𝒪 𝒪`, whose image
is `𝒪 · φ_𝒪(𝒪)`.
See more: Brinon–Conrad, §10.2, (10.2.2)–(10.2.3), p. 162. -/
def unitComparisonMap : ComparisonMap σ₂ hσ₂ 2 E₂ unitPhiModule 𝒪 :=
  let e : 𝒪 ⊗[ℚ_[2]] fiber σ₂ hσ₂ 2 E₂ unitPhiModule ≃ₗ[𝒪] 𝒪 ⊗[𝒪] unitPhiModule.carrier :=
    ((AlgebraTensorModule.congr (LinearEquiv.refl 𝒪 𝒪) fiberEquiv).trans
      (AlgebraTensorModule.rid ℚ_[2] 𝒪 𝒪)).trans (AlgebraTensorModule.rid 𝒪 𝒪 𝒪).symm
  { toLinearMap := e.toLinearMap
    injective := e.injective
    range_eq := by
      rw [LinearMap.range_eq_top.2 e.surjective, eq_comm, eq_top_iff]
      intro x _
      have h1 : (1 : 𝒪) ⊗ₜ[𝒪] (1 : 𝒪) ∈ Submodule.span 𝒪
          (Set.range fun m => (1 : 𝒪) ⊗ₜ[𝒪] unitPhiModule.phi m) :=
        Submodule.subset_span ⟨(1 : 𝒪), by
          change (1 : 𝒪) ⊗ₜ[𝒪] openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 1 = _
          rw [map_one]⟩
      obtain ⟨y, rfl⟩ := (AlgebraTensorModule.rid 𝒪 𝒪 𝒪).symm.surjective x
      have : (AlgebraTensorModule.rid 𝒪 𝒪 𝒪).symm y = y • ((1 : 𝒪) ⊗ₜ[𝒪] (1 : 𝒪)) := by
        change y ⊗ₜ[𝒪] (1 : 𝒪) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ y h1 }

/-- The coefficients of `λ = ∏_{n ≥ 0} (1 - u^{2ⁿ}/2)`: `c_j = (-1/2)^{s(j)}`, `s(j)` the binary
digit sum, i.e. `c_0 = 1`, `c_{2j} = c_j`, `c_{2j+1} = -c_j/2`. -/
def lamCoeff : ℕ → ℚ_[2]
  | 0 => 1
  | n + 1 => (if (n + 1) % 2 = 0 then 1 else -2⁻¹) * lamCoeff ((n + 1) / 2)

theorem lamCoeff_zero : lamCoeff 0 = 1 := by
  rw [lamCoeff]

theorem lamCoeff_two_mul (j : ℕ) : lamCoeff (2 * j) = lamCoeff j := by
  rcases j with _ | j
  · rfl
  · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, lamCoeff, if_pos (by omega),
      show (2 * j + 1 + 1) / 2 = j + 1 by omega, one_mul]

theorem lamCoeff_two_mul_add_one (j : ℕ) : lamCoeff (2 * j + 1) = -2⁻¹ * lamCoeff j := by
  rw [lamCoeff, if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

theorem norm_lamCoeff_le (j : ℕ) : ‖lamCoeff j‖ ≤ 2 * j + 1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rcases k with _ | k
      · simp [lamCoeff_zero]
      · rw [lamCoeff_two_mul]
        have := ih (k + 1) (by omega)
        push_cast at this ⊢
        linarith
    · rw [lamCoeff_two_mul_add_one, norm_mul, norm_neg, norm_inv]
      have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
        simpa using (Padic.norm_p (p := 2))
      rw [h2, inv_inv]
      have := ih k (by omega)
      push_cast at this ⊢
      linarith

/-- `λ` as a power series. -/
def lamSeries : ℚ_[2]⟦X⟧ := mk lamCoeff

theorem lamSeries_mem : lamSeries ∈ openUnitDiscAlgebra ℚ_[2] := fun r h0 h1 => by
  refine (isRestricted_iff' r _).2 (squeeze_zero (fun _ => by positivity) (fun n => ?_)
    (g := fun n : ℕ => 2 * (n * r ^ n) + r ^ n) ?_)
  · simp only [lamSeries, coeff_mk]
    have := norm_lamCoeff_le n
    have hr : 0 ≤ r ^ n := by positivity
    nlinarith
  · simpa using ((tendsto_self_mul_const_pow_of_lt_one h0.le h1).const_mul 2).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)

theorem eisensteinRatio_coe :
    (eisensteinRatio E₂ : ℚ_[2]⟦X⟧) = 1 - C (2⁻¹ : ℚ_[2]) * X := by
  have h : E₂.coeff 0 = -2 := by simp [E₂]
  rw [eisensteinRatio, h]
  simp only [E₂, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
  change C _ * (X - C _) = _
  rw [mul_sub, ← map_mul]
  have : (-2 : ℚ_[2])⁻¹ * 2 = -1 := by norm_num
  rw [this]
  have : (-2 : ℚ_[2])⁻¹ = -2⁻¹ := by norm_num
  rw [this, map_neg, map_neg, map_one]
  ring

theorem frobenius_coe (f : 𝒪) :
    (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 f : ℚ_[2]⟦X⟧) = expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧) :=
  rfl

theorem coeff_one_sub_mul (a : ℚ_[2]) (g : ℚ_[2]⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - C a * X) * g) = coeff (n + 1) g - a * coeff n g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem coeff_zero_one_sub_mul (a : ℚ_[2]) (g : ℚ_[2]⟦X⟧) :
    coeff 0 ((1 - C a * X) * g) = coeff 0 g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

/-- The functional equation `λ = (E(u)/E(0)) φ_𝒪(λ)`. -/
theorem lamSeries_eq : lamSeries = (1 - C (2⁻¹ : ℚ_[2]) * X) * expand 2 two_ne_zero lamSeries := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_one_sub_mul, coeff_expand, if_pos (dvd_zero 2)]
  · rw [coeff_one_sub_mul, coeff_expand, coeff_expand]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [if_neg (by omega), if_pos (by omega), show 2 * k / 2 = k by omega]
      simp [lamSeries, lamCoeff_two_mul_add_one]
    · rw [if_pos (by omega), if_neg (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
      simp [lamSeries, lamCoeff_two_mul]

/-- The partial products `∏_{n < k} φ_𝒪ⁿ(E(u)/E(0))`. -/
def partialProd (k : ℕ) : 𝒪 :=
  ∏ n ∈ Finset.range k, (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 ^ n) (eisensteinRatio E₂)

theorem partialProd_succ (k : ℕ) : partialProd (k + 1) =
    eisensteinRatio E₂ * openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (partialProd k) := by
  rw [partialProd, Finset.prod_range_succ', partialProd, map_prod, pow_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [pow_succ']
  rfl

theorem X_pow_dvd_lamSeries_sub (k : ℕ) :
    (X : ℚ_[2]⟦X⟧) ^ (2 ^ k) ∣ lamSeries - (partialProd k : ℚ_[2]⟦X⟧) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one, X_dvd_iff, partialProd, Finset.prod_range_zero, Subalgebra.coe_one,
      map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, lamSeries, coeff_mk, lamCoeff_zero,
      sub_self]
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨(1 - C (2⁻¹ : ℚ_[2]) * X) * expand 2 two_ne_zero d, ?_⟩
    rw [partialProd_succ, Subalgebra.coe_mul, frobenius_coe, eisensteinRatio_coe]
    conv_lhs => rw [lamSeries_eq]
    rw [← mul_sub, ← map_sub, hd, map_mul, map_pow, expand_X, ← pow_mul, pow_succ,
      mul_comm (2 ^ k) 2]
    ring

theorem lambdaSeries_eq : lambdaSeries σ₂ hσ₂ 2 E₂ = lamSeries := by
  ext m
  have h := X_pow_dvd_iff.1 (X_pow_dvd_lamSeries_sub (m + 1)) m
    (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self))
  rw [map_sub, sub_eq_zero] at h
  rw [h, lambdaSeries, coeff_mk, partialProd]

instance lambda_mem : Fact (lambdaSeries σ₂ hσ₂ 2 E₂ ∈ openUnitDiscAlgebra ℚ_[2]) :=
  ⟨lambdaSeries_eq ▸ lamSeries_mem⟩

theorem derivative_mem (f : 𝒪) : d⁄dX ℚ_[2] (f : ℚ_[2]⟦X⟧) ∈ openUnitDiscAlgebra ℚ_[2] :=
  fun r h0 h1 => by
    refine (isRestricted_iff' r _).2 ?_
    have h := ((isRestricted_iff' r _).1 (f.2 r h0 h1)).comp (Filter.tendsto_add_atTop_nat 1)
    have h' := h.div_const r
    rw [zero_div] at h'
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h'
    simp only [Function.comp_apply, coeff_derivative, norm_mul, pow_succ]
    have hn : ‖((n : ℚ_[2]) + 1)‖ ≤ 1 := by
      exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[2] (n + 1)
    rw [mul_div_assoc, mul_div_cancel_right₀ _ h0.ne']
    calc ‖coeff (n + 1) (f : ℚ_[2]⟦X⟧)‖ * ‖(n : ℚ_[2]) + 1‖ * r ^ n
        ≤ ‖coeff (n + 1) (f : ℚ_[2]⟦X⟧)‖ * 1 * r ^ n := by gcongr
      _ = _ := by ring

theorem monodromyDerivation_mem (f : 𝒪) :
    monodromyDerivation σ₂ hσ₂ 2 E₂ (f : ℚ_[2]⟦X⟧) ∈ openUnitDiscAlgebra ℚ_[2] := by
  rw [monodromyDerivation, Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (neg_mem (mul_mem (Fact.out) (coordinate ℚ_[2]).2)) (derivative_mem f)

/-- `N_∇ = -λ u d/du` on `𝒪`, as a `ℚ_2`-linear endomorphism. -/
def nablaOp : 𝒪 →ₗ[ℚ_[2]] 𝒪 where
  toFun f := ⟨_, monodromyDerivation_mem f⟩
  map_add' f g := Subtype.ext (by simp)
  map_smul' a f := Subtype.ext (by simp)

theorem derivative_expand_two (f : ℚ_[2]⟦X⟧) :
    d⁄dX ℚ_[2] (expand 2 two_ne_zero f) = C 2 * X * expand 2 two_ne_zero (d⁄dX ℚ_[2] f) := by
  ext n
  rw [coeff_derivative, mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_expand, if_neg (by omega)]
    simp
  · rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show 2 * k / 2 = k by omega, coeff_derivative]
      push_cast
      ring
    · rw [if_neg (by omega), if_neg (by omega)]
      simp

/-- The unit object `(𝒪, φ_𝒪, N_∇)` of `Mod^{φ,N_∇}_{/𝒪}` for `K = ℚ_2`, `E = u - 2`: the
monodromy is `N_∇ = -λ u d/du` itself, and `N_∇ φ_𝒪 = p (E(u)/E(0)) φ_𝒪 N_∇` is the functional
equation `λ = (E(u)/E(0)) φ_𝒪(λ)`.
See more: Brinon–Conrad, Definition 10.1.4. -/
def unitPhiNablaModule : PhiNablaModule σ₂ hσ₂ 2 E₂ where
  toPhiModule := unitPhiModule
  monodromy := nablaOp
  monodromy_smul := fun (f g : 𝒪) hg (m : 𝒪) => by
    apply Subtype.ext
    change monodromyDerivation σ₂ hσ₂ 2 E₂ ((f : ℚ_[2]⟦X⟧) * m) =
      (g : ℚ_[2]⟦X⟧) * m + f * monodromyDerivation σ₂ hσ₂ 2 E₂ m
    rw [Derivation.leibniz, hg, smul_eq_mul, smul_eq_mul]
    ring
  monodromy_phi := fun (m : 𝒪) => by
    apply Subtype.ext
    change monodromyDerivation σ₂ hσ₂ 2 E₂ (expand 2 two_ne_zero (m : ℚ_[2]⟦X⟧)) =
      (2 * (eisensteinRatio E₂ : ℚ_[2]⟦X⟧)) *
        expand 2 two_ne_zero (monodromyDerivation σ₂ hσ₂ 2 E₂ m)
    simp only [monodromyDerivation, Derivation.smul_apply, smul_eq_mul, derivative_expand_two,
      map_mul, map_neg, expand_X, eisensteinRatio_coe, lambdaSeries_eq]
    conv_lhs => rw [lamSeries_eq]
    rw [show (C (2 : ℚ_[2])) = 2 from map_ofNat C 2]
    ring

/-- The endomorphism `2` of the unit object of `Mod^{φ,N_∇}_{/𝒪}` (`N_∇` is `ℚ_2`-linear).
See more: Brinon–Conrad, Definition 10.1.4. -/
def twoNablaHom : PhiNablaModule.Hom σ₂ hσ₂ 2 E₂ unitPhiNablaModule unitPhiNablaModule where
  hom := twoHom
  map_monodromy := fun (m : 𝒪) => by
    change (2 : 𝒪) * nablaOp m = nablaOp (2 * m)
    rw [two_mul, two_mul, map_add]

theorem tendsto_shift (F : 𝒪) (a : ℚ_[2]) (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun i => coeff (i + k) (F : ℚ_[2]⟦X⟧) * a ^ i) Filter.cofinite
      (nhds 0) := by
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have h := (((isRestricted_iff' _ _).1 (F.2 ‖a‖ ha0 ha1)).comp
    (Filter.tendsto_add_atTop_nat k)).div_const (‖a‖ ^ k)
  rw [zero_div] at h
  have ha : ‖a‖ ≠ 0 := ha0.ne'
  refine h.congr fun i => ?_
  simp only [Function.comp_apply, norm_mul, norm_pow, pow_add]
  field_simp

/-- The tail coefficients `h_k = Σ_i a_{i+k+1} aⁱ` of `(f - f(a))/(u - a)`. -/
def tailCoeff (F : 𝒪) (a : ℚ_[2]) (k : ℕ) : ℚ_[2] :=
  ∑' i, coeff (i + (k + 1)) (F : ℚ_[2]⟦X⟧) * a ^ i

/-- The value `f(a) = Σ aᵢ aⁱ`. -/
def evalAt (F : 𝒪) (a : ℚ_[2]) : ℚ_[2] := ∑' i, coeff (i + 0) (F : ℚ_[2]⟦X⟧) * a ^ i

theorem tsum_shift_eq (F : 𝒪) (a : ℚ_[2]) (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (k : ℕ) :
    ∑' i, coeff (i + k) (F : ℚ_[2]⟦X⟧) * a ^ i =
      coeff k (F : ℚ_[2]⟦X⟧) + a * tailCoeff F a k := by
  rw [(NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_shift F a ha0 ha1 k)).tsum_eq_zero_add, tailCoeff, ← tsum_mul_left]
  congr 1
  · simp
  · congr 1
    ext i
    rw [show i + 1 + k = i + (k + 1) by omega, pow_succ]
    ring

theorem tailCoeff_mem (F : 𝒪) (a : ℚ_[2]) (ha1 : ‖a‖ < 1) :
    mk (tailCoeff F a) ∈ openUnitDiscAlgebra ℚ_[2] := fun r h0 h1 => by
  set s := max r ‖a‖ with hs
  have hs0 : 0 < s := lt_max_of_lt_left h0
  have hs1 : s < 1 := max_lt h1 ha1
  have key : Filter.Tendsto (fun k => ‖tailCoeff F a k‖ * s ^ k) Filter.atTop (nhds 0) := by
    have hF := (isRestricted_iff' s _).1 (F.2 s hs0 hs1)
    rw [Metric.tendsto_atTop] at hF ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hF (ε * s / 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have hb : ∀ i, ‖coeff (i + (k + 1)) (F : ℚ_[2]⟦X⟧) * a ^ i‖ ≤ ε * s / 2 / s ^ (k + 1) := by
      intro i
      have := hN (i + (k + 1)) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      rw [norm_mul, norm_pow, le_div_iff₀ (by positivity)]
      calc ‖coeff (i + (k + 1)) (F : ℚ_[2]⟦X⟧)‖ * ‖a‖ ^ i * s ^ (k + 1)
          ≤ ‖coeff (i + (k + 1)) (F : ℚ_[2]⟦X⟧)‖ * s ^ i * s ^ (k + 1) := by
            gcongr
            exact le_max_right _ _
        _ = ‖coeff (i + (k + 1)) (F : ℚ_[2]⟦X⟧)‖ * s ^ (i + (k + 1)) := by ring
        _ ≤ ε * s / 2 := this.le
    have ht := IsUltrametricDist.norm_tsum_le_of_forall_le hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc ‖tailCoeff F a k‖ * s ^ k ≤ ε * s / 2 / s ^ (k + 1) * s ^ k := by
          gcongr
          exact ht
      _ = ε / 2 := by
          rw [pow_succ]
          field_simp
      _ < ε := by linarith
  refine (isRestricted_iff' r _).2 (squeeze_zero (fun _ => by positivity) (fun k => ?_) key)
  simp only [coeff_mk]
  gcongr
  exact le_max_left _ _

theorem eq_C_add (F : 𝒪) (a : ℚ_[2]) (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1) :
    (F : ℚ_[2]⟦X⟧) = C (evalAt F a) + (X - C a) * mk (tailCoeff F a) := by
  ext k
  rcases k with _ | k
  · rw [map_add, coeff_C, if_pos rfl, sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, evalAt,
      tsum_shift_eq F a ha0 ha1 0, coeff_mk]
    ring
  · rw [map_add, coeff_C, if_neg (Nat.succ_ne_zero k), sub_mul, map_sub, coeff_succ_X_mul,
      coeff_C_mul, coeff_mk, coeff_mk, tailCoeff, tsum_shift_eq F a ha0 ha1 (k + 1)]
    ring

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

theorem norm_four : ‖(4 : ℚ_[2])‖ = 4⁻¹ := by
  rw [show (4 : ℚ_[2]) = 2 ^ 2 by norm_num, norm_pow, norm_two]
  norm_num

/-- `λ(4) ∈ ℚ_2`. -/
def lamVal : ℚ_[2] := evalAt (lambda σ₂ hσ₂ 2 E₂) 4

theorem lamVal_ne_zero : lamVal ≠ 0 := by
  have h4 : 0 < ‖(4 : ℚ_[2])‖ := by rw [norm_four]; norm_num
  have h4' : ‖(4 : ℚ_[2])‖ < 1 := by rw [norm_four]; norm_num
  have hcoe : ((lambda σ₂ hσ₂ 2 E₂ : 𝒪) : ℚ_[2]⟦X⟧) = lamSeries := lambdaSeries_eq
  have hv : lamVal = 1 + 4 * tailCoeff (lambda σ₂ hσ₂ 2 E₂) 4 0 := by
    rw [lamVal, evalAt, tsum_shift_eq _ _ h4 h4', hcoe, lamSeries, coeff_mk, lamCoeff_zero]
  have ht : ‖tailCoeff (lambda σ₂ hσ₂ 2 E₂) 4 0‖ ≤ 3 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
    rw [hcoe, lamSeries, coeff_mk, norm_mul, norm_pow, norm_four]
    have hc := norm_lamCoeff_le (i + 0 + 1)
    have hb := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) i
    have hp : (0 : ℝ) < 4 ^ i := by positivity
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hp]
    push_cast at hc hb
    norm_num at hb
    nlinarith
  intro h0
  have : ‖(1 : ℚ_[2])‖ ≤ 3 / 4 := by
    rw [show (1 : ℚ_[2]) = -(4 * tailCoeff (lambda σ₂ hσ₂ 2 E₂) 4 0) by
      linear_combination h0.symm.trans hv |>.symm, norm_neg, norm_mul, norm_four]
    linarith
  norm_num at this

theorem frob_coordinate :
    openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (coordinate ℚ_[2]) = coordinate ℚ_[2] ^ 2 :=
  Subtype.ext (by
    change expand 2 two_ne_zero (X : ℚ_[2]⟦X⟧) = X ^ 2
    rw [expand_X])

theorem frob_algebraMap (c : ℚ_[2]) :
    openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (algebraMap ℚ_[2] 𝒪 c) = algebraMap ℚ_[2] 𝒪 c :=
  Subtype.ext (by
    change expand 2 two_ne_zero (algebraMap ℚ_[2] ℚ_[2]⟦X⟧ c) = algebraMap ℚ_[2] ℚ_[2]⟦X⟧ c
    rw [algebraMap_eq, expand_C])

/-- `P_1 = E(u²)`, the minimal polynomial of `x_1 = √2` evaluated at `u`. -/
abbrev P₁ : 𝒪 := Polynomial.aeval (coordinate ℚ_[2]) (Polynomial.expand ℚ_[2] (2 ^ 1) E₂)

theorem aeval_P₁ : P₁ = coordinate ℚ_[2] ^ 2 - algebraMap ℚ_[2] 𝒪 2 := by
  simp [P₁, E₂]

theorem eisensteinRatio_eq_sub :
    eisensteinRatio E₂ = 1 - algebraMap ℚ_[2] 𝒪 2⁻¹ * coordinate ℚ_[2] :=
  Subtype.ext (by
    rw [eisensteinRatio_coe]
    change _ = 1 - algebraMap ℚ_[2] ℚ_[2]⟦X⟧ 2⁻¹ * X
    rw [algebraMap_eq])

theorem lambda_eq : lambda σ₂ hσ₂ 2 E₂ =
    eisensteinRatio E₂ * openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (lambda σ₂ hσ₂ 2 E₂) :=
  Subtype.ext (by
    change lambdaSeries σ₂ hσ₂ 2 E₂ = (eisensteinRatio E₂ : ℚ_[2]⟦X⟧) *
      expand 2 two_ne_zero (lambdaSeries σ₂ hσ₂ 2 E₂)
    rw [lambdaSeries_eq, eisensteinRatio_coe]
    exact lamSeries_eq)

theorem lambda_sub_eq :
    lambda σ₂ hσ₂ 2 E₂ = algebraMap ℚ_[2] 𝒪 lamVal +
      (coordinate ℚ_[2] - algebraMap ℚ_[2] 𝒪 4) *
        ⟨_, tailCoeff_mem (lambda σ₂ hσ₂ 2 E₂) 4 (by rw [norm_four]; norm_num)⟩ :=
  Subtype.ext (by
    have h4 : 0 < ‖(4 : ℚ_[2])‖ := by rw [norm_four]; norm_num
    have h4' : ‖(4 : ℚ_[2])‖ < 1 := by rw [norm_four]; norm_num
    rw [eq_C_add _ 4 h4 h4']
    rfl)

local notation "Ô₁" => completedLocalRing ℚ_[2] (Polynomial.expand ℚ_[2] (2 ^ 1) E₂)

theorem isUnit_one_add (y : 𝒪) : IsUnit (algebraMap 𝒪 Ô₁ (1 + P₁ * y)) := by
  have := AdicCompletion.isAdicComplete_self (idealOfPoint ℚ_[2]
    (Polynomial.expand ℚ_[2] (2 ^ 1) E₂)) (Submodule.fg_span_singleton _)
  have hz : algebraMap 𝒪 Ô₁ (P₁ * y) ∈ (idealOfPoint ℚ_[2]
      (Polynomial.expand ℚ_[2] (2 ^ 1) E₂)).map (algebraMap 𝒪 Ô₁) :=
    Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ hz) 1
  rwa [mul_one, add_comm, ← map_one (algebraMap 𝒪 Ô₁), ← map_add] at this

theorem isUnit_algebraMap_const {c : ℚ_[2]} (hc : c ≠ 0) :
    IsUnit (algebraMap 𝒪 Ô₁ (algebraMap ℚ_[2] 𝒪 c)) :=
  ((isUnit_iff_ne_zero.2 hc).map (algebraMap ℚ_[2] 𝒪)).map _

/-- `φ_𝒪²(λ) ≡ λ(4) mod P_1` (as `u⁴ - 4 = P_1 (u² + 2)`), so `φ_𝒪²(λ)` is a unit of `Ô`. -/
theorem isUnit_frob_frob_lambda : IsUnit (algebraMap 𝒪 Ô₁ (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2
    (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (lambda σ₂ hσ₂ 2 E₂)))) := by
  set H : 𝒪 := ⟨_, tailCoeff_mem (lambda σ₂ hσ₂ 2 E₂) 4 (by rw [norm_four]; norm_num)⟩
  set φ := openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2
  have hc : lamVal ≠ 0 := lamVal_ne_zero
  have key : φ (φ (lambda σ₂ hσ₂ 2 E₂)) = algebraMap ℚ_[2] 𝒪 lamVal *
      (1 + P₁ * (algebraMap ℚ_[2] 𝒪 lamVal⁻¹ * ((coordinate ℚ_[2] ^ 2 + 2) * φ (φ H)))) := by
    rw [lambda_sub_eq, map_add, map_add, map_mul, map_mul, map_sub, map_sub, frob_algebraMap,
      frob_algebraMap, frob_algebraMap, frob_algebraMap, frob_coordinate, map_pow,
      frob_coordinate, aeval_P₁]
    have h1 : algebraMap ℚ_[2] 𝒪 lamVal * algebraMap ℚ_[2] 𝒪 lamVal⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have h2 : algebraMap ℚ_[2] 𝒪 4 = 4 := map_ofNat _ 4
    have h3 : algebraMap ℚ_[2] 𝒪 2 = 2 := map_ofNat _ 2
    rw [h2, h3]
    linear_combination (-((coordinate ℚ_[2] ^ 2) ^ 2 - 4) * φ (φ H)) * h1
  rw [key, map_mul]
  exact (isUnit_algebraMap_const hc).mul (isUnit_one_add _)

/-- `E(u)/E(0) = 1 - u/2` is a unit of `Ô` at `x_1`: `(1 - u/2)(u + 2) = 1 - P_1/2`. -/
theorem isUnit_eisensteinRatio : IsUnit (algebraMap 𝒪 Ô₁ (eisensteinRatio E₂)) := by
  have h2 : algebraMap ℚ_[2] 𝒪 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[2] 𝒪) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have key : eisensteinRatio E₂ * (coordinate ℚ_[2] + 2) =
      1 + P₁ * (-algebraMap ℚ_[2] 𝒪 2⁻¹) := by
    rw [eisensteinRatio_eq_sub, aeval_P₁, map_ofNat]
    linear_combination (-(coordinate ℚ_[2] + 1)) * h2
  exact isUnit_of_mul_isUnit_left (by rw [← map_mul, key]; exact isUnit_one_add _)

/-- `φ_𝒪(E(u)/E(0)) = 1 - u²/2 = -P_1/2`. -/
theorem frob_eisensteinRatio : openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (eisensteinRatio E₂) =
    -algebraMap ℚ_[2] 𝒪 2⁻¹ * P₁ := by
  have h2 : algebraMap ℚ_[2] 𝒪 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[2] 𝒪) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [eisensteinRatio_eq_sub, map_sub, map_one, map_mul, frob_algebraMap, frob_coordinate,
    aeval_P₁, map_ofNat]
  linear_combination (-1 : 𝒪) * h2

/-- The localisation `Ô[1/P_1]`. -/
abbrev Loc₁ := Localization.Away (algebraMap 𝒪 Ô₁ P₁)

/-- `𝒪 → Ô → Ô[1/P_1]`. -/
def toLoc₁ : 𝒪 →+* Loc₁ := (algebraMap Ô₁ Loc₁).comp (algebraMap 𝒪 Ô₁)

/-- `λ = (E/E(0)) · φ(E/E(0)) · φ²(λ) = (unit) · P_1 · (unit)` is invertible in `Ô[1/P_1]`. -/
theorem isUnit_lambda : IsUnit (toLoc₁ (lambda σ₂ hσ₂ 2 E₂)) := by
  have hP : IsUnit (algebraMap Ô₁ Loc₁ (algebraMap 𝒪 Ô₁ P₁)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h2 : IsUnit (algebraMap 𝒪 Ô₁ (-algebraMap ℚ_[2] 𝒪 2⁻¹)) := by
    rw [← map_neg]
    exact isUnit_algebraMap_const (neg_ne_zero.2 (inv_ne_zero two_ne_zero))
  rw [lambda_eq, map_mul, lambda_eq, map_mul, frob_eisensteinRatio]
  simp only [toLoc₁, RingHom.comp_apply, map_mul]
  exact (isUnit_eisensteinRatio.map _).mul (((h2.map _).mul hP).mul
    (isUnit_frob_frob_lambda.map _))

/-- `Gal(K/K₀)` for `K = K₀ = ℚ_2`, the trivial group. -/
abbrev G₂ := ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]

theorem hG₂ : ∀ (g : G₂) (a : ℚ_[2]),
    algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a := fun _ _ => rfl

/-- The unit object `D = K₀ = ℚ_2` of `MF^{φ,N,Fil≥0}_K` (`φ = σ`, `N = 0`, `Fil^0 = D_K`). -/
abbrev D₂ : FilteredPhiNModule 2 σ₂ G₂ ℚ_[2] hG₂ ℚ_[2] :=
  FilteredPhiNModule.unit 2 σ₂ G₂ ℚ_[2] hG₂

/-- `𝒪[1/λ] → Ô[1/P_1]`, the localisation map at `x_1`. -/
def locLift : Localization.Away (lambda σ₂ hσ₂ 2 E₂) →+* Loc₁ :=
  IsLocalization.Away.lift (lambda σ₂ hσ₂ 2 E₂) isUnit_lambda

theorem locLift_algebraMap (f : 𝒪) : locLift (algebraMap 𝒪 _ f) = toLoc₁ f :=
  IsLocalization.Away.lift_eq _ _ _

/-- `locLift` as a `ℚ_2`-linear map. -/
def locLiftₗ : Localization.Away (lambda σ₂ hσ₂ 2 E₂) →ₗ[ℚ_[2]] Loc₁ where
  toFun := locLift
  map_add' := map_add _
  map_smul' a x := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 (Localization.Away _), locLift_algebraMap, toLoc₁,
      RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- `ι_1 = loc ⊗ 1` on `𝒪[1/λ] ⊗_{K₀} D`. -/
def iotaOne : Localization.Away (lambda σ₂ hσ₂ 2 E₂) ⊗[ℚ_[2]] ℚ_[2] →+ Loc₁ ⊗[ℚ_[2]] ℚ_[2] :=
  (LinearMap.rTensor ℚ_[2] locLiftₗ).toAddMonoidHom

theorem iotaOne_tmul' (y : Localization.Away (lambda σ₂ hσ₂ 2 E₂)) (d : ℚ_[2]) :
    iotaOne (y ⊗ₜ d) = locLift y ⊗ₜ d :=
  rfl

theorem locLift_smul (f : 𝒪) (y : Localization.Away (lambda σ₂ hσ₂ 2 E₂)) :
    locLift (f • y) = algebraMap 𝒪 Ô₁ f • locLift y := by
  rw [Algebra.smul_def, map_mul, locLift_algebraMap, Algebra.smul_def, toLoc₁,
    RingHom.comp_apply]

set_option maxHeartbeats 1600000 in
theorem iotaOne_smul (f : 𝒪) (x : Localization.Away (lambda σ₂ hσ₂ 2 E₂) ⊗[ℚ_[2]] ℚ_[2]) :
    iotaOne (f • x) = algebraMap 𝒪 Ô₁ f • iotaOne x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul y d =>
    have h1 : f • (y ⊗ₜ[ℚ_[2]] d) = (f • y) ⊗ₜ[ℚ_[2]] d := rfl
    have h2 : algebraMap 𝒪 Ô₁ f • (locLift y ⊗ₜ[ℚ_[2]] d) =
        (algebraMap 𝒪 Ô₁ f • locLift y) ⊗ₜ[ℚ_[2]] d := rfl
    rw [h1]
    rw [iotaOne_tmul']
    rw [iotaOne_tmul']
    rw [h2]
    rw [locLift_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem iotaOne_tmul (d : ℚ_[2]) : iotaOne (1 ⊗ₜ (⇑D₂.phi)^[1] d) = 1 ⊗ₜ d := by
  have h : (⇑D₂.phi)^[1] d = d := one_mul d
  rw [h]
  exact congrArg (· ⊗ₜ[ℚ_[2]] d) (map_one locLift)

theorem coeffField_sub_mem₁ : (Algebra.ofId ℚ_[2] Ô₁) 2 -
    algebraMap 𝒪 Ô₁ (coordinate ℚ_[2] ^ 2 ^ 1) ∈ Ideal.span {algebraMap 𝒪 Ô₁ P₁} := by
  rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 Ô₁, ← map_sub]
  have : algebraMap ℚ_[2] 𝒪 2 - coordinate ℚ_[2] ^ 2 ^ 1 = -P₁ := by
    rw [aeval_P₁]
    ring
  rw [this, map_neg]
  exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span rfl)

/-- Kisin's Laurent expansion `ι_1 : 𝒪[1/λ] ⊗_{K₀} D → Ô_{Δ,x_1}[1/P_1] ⊗_{K₀} D` at the point
`x_1 = √2` (`P_1 = u² - 2`) for `K = K₀ = ℚ_2`, `π = 2`, `E = u - 2` and the unit object `D = K₀`:
`φ_W = id`, so `ι_1 = loc ⊗ 1`, with `λ` invertible in `Ô[1/P_1]` (`λ = (1 - u/2)(-P_1/2)φ²(λ)`,
`φ²(λ) ≡ λ(4) ≠ 0`), and coefficient field `ℚ_2 ⊆ Ô`.
See more: Brinon–Conrad, p. 160, (ι_n). -/
def laurentExpansion₁ : LaurentExpansion σ₂ hσ₂ 2 E₂ D₂ (2 : ℚ_[2]) 1 where
  twist := algebraMap 𝒪 Ô₁
  twist_comp _ := rfl
  coeffField := Algebra.ofId ℚ_[2] Ô₁
  coeffField_sub_mem := coeffField_sub_mem₁
  toFun := iotaOne
  map_smul := iotaOne_smul
  map_tmul := iotaOne_tmul

local notation "φ₂" => openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2
local notation "Lλ" => Localization.Away (lambda σ₂ hσ₂ 2 E₂)

/-- `μ = λ⁻¹` as a power series (`λ` has constant term `1`). -/
def muSeries : ℚ_[2]⟦X⟧ := lamSeries⁻¹

theorem constantCoeff_lamSeries : constantCoeff lamSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, lamSeries, coeff_mk, lamCoeff_zero]

theorem lamSeries_mul_mu : lamSeries * muSeries = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_lamSeries]; exact one_ne_zero)

/-- `φ(μ) = (E(u)/E(0)) μ`. -/
theorem expand_mu : expand 2 two_ne_zero muSeries = (1 - C (2⁻¹ : ℚ_[2]) * X) * muSeries := by
  have h1 : expand 2 two_ne_zero lamSeries * expand 2 two_ne_zero muSeries = 1 := by
    rw [← map_mul, lamSeries_mul_mu, map_one]
  calc expand 2 two_ne_zero muSeries
      = (lamSeries * muSeries) * expand 2 two_ne_zero muSeries := by rw [lamSeries_mul_mu, one_mul]
    _ = ((1 - C (2⁻¹ : ℚ_[2]) * X) * expand 2 two_ne_zero lamSeries) * muSeries *
          expand 2 two_ne_zero muSeries := by rw [← lamSeries_eq]
    _ = (1 - C (2⁻¹ : ℚ_[2]) * X) * muSeries *
          (expand 2 two_ne_zero lamSeries * expand 2 two_ne_zero muSeries) := by ring
    _ = _ := by rw [h1, mul_one]

theorem coeff_mu_succ (j : ℕ) : coeff (j + 1) muSeries =
    2⁻¹ * coeff j muSeries + coeff (j + 1) (expand 2 two_ne_zero muSeries) := by
  rw [expand_mu, coeff_one_sub_mul]
  ring

theorem norm_coeff_mu_le (j : ℕ) : ‖coeff j muSeries‖ ≤ 2 ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · rw [coeff_zero_eq_constantCoeff_apply, muSeries, constantCoeff_inv,
        constantCoeff_lamSeries]
      simp
    · rw [coeff_mu_succ]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_inv, norm_two, inv_inv, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right (ih j j.lt_succ_self) (by norm_num)
      · rw [coeff_expand]
        split_ifs with h
        · refine (ih _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        · simp

/-- `f(u²)` converges on `|u| ≤ r` when `f` converges on `|u| ≤ r²`. -/
theorem isRestricted_expand_two {r : ℝ} (hr : 0 ≤ r) {g : ℚ_[2]⟦X⟧}
    (hg : IsRestricted (r ^ 2) g) : IsRestricted r (expand 2 two_ne_zero g) := by
  rw [isRestricted_iff'] at hg ⊢
  have h := hg.comp (Nat.tendsto_div_const_atTop (n := 2) two_ne_zero)
  refine squeeze_zero (fun _ => by positivity) (fun i => ?_) h
  rw [Function.comp_apply, coeff_expand]
  split_ifs with hi
  · obtain ⟨k, rfl⟩ := hi
    rw [Nat.mul_div_cancel_left _ two_pos, ← pow_mul]
  · rw [norm_zero, zero_mul]
    positivity

theorem isRestricted_mu {s : ℝ} (hs : 0 ≤ s) (hs2 : 2 * s < 1) : IsRestricted s muSeries := by
  rw [isRestricted_iff']
  refine squeeze_zero (fun _ => by positivity) (fun j => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_mu_le j) (by positivity)

theorem isRestricted_iterate_expand_mu (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : 2 * r ^ 2 ^ N < 1) :
    IsRestricted r ((⇑(expand 2 two_ne_zero))^[N] muSeries) := by
  induction N generalizing r with
  | zero => exact isRestricted_mu hr (by simpa using h)
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine isRestricted_expand_two hr (ih (by positivity) ?_)
    rwa [← pow_mul, ← pow_succ']

theorem frob_iterate_coe (N : ℕ) (f : 𝒪) :
    (((openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2)^[N] f : 𝒪) : ℚ_[2]⟦X⟧) =
      (⇑(expand 2 two_ne_zero))^[N] (f : ℚ_[2]⟦X⟧) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', frobenius_coe, ih]

theorem lambda_coe : ((lambda σ₂ hσ₂ 2 E₂ : 𝒪) : ℚ_[2]⟦X⟧) = lamSeries := lambdaSeries_eq

/-- `λ = (∏_{n<N} φⁿ(E(u)/E(0))) · φ^N(λ)`. -/
theorem lambda_eq_partialProd (N : ℕ) : lambda σ₂ hσ₂ 2 E₂ =
    partialProd N * (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2)^[N] (lambda σ₂ hσ₂ 2 E₂) := by
  induction N with
  | zero => simp [partialProd]
  | succ N ih =>
    rw [partialProd_succ, Function.iterate_succ_apply', mul_assoc, ← map_mul, ← ih]
    exact lambda_eq

theorem iterate_expand_mul (N : ℕ) (g h : ℚ_[2]⟦X⟧) : (⇑(expand 2 two_ne_zero))^[N] (g * h) =
    (⇑(expand 2 two_ne_zero))^[N] g * (⇑(expand 2 two_ne_zero))^[N] h := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_mul]

theorem partialProd_mul_mu (N : ℕ) : (partialProd N : ℚ_[2]⟦X⟧) * muSeries =
    (⇑(expand 2 two_ne_zero))^[N] muSeries := by
  have h := congrArg (fun x : 𝒪 => (x : ℚ_[2]⟦X⟧)) (lambda_eq_partialProd N)
  simp only [Subalgebra.coe_mul, frob_iterate_coe, lambda_coe] at h
  have h1 : (⇑(expand 2 two_ne_zero))^[N] lamSeries *
      (⇑(expand 2 two_ne_zero))^[N] muSeries = 1 := by
    rw [← iterate_expand_mul, lamSeries_mul_mu]
    exact Function.iterate_fixed (map_one _) N
  calc (partialProd N : ℚ_[2]⟦X⟧) * muSeries
      = (partialProd N : ℚ_[2]⟦X⟧) * muSeries *
        ((⇑(expand 2 two_ne_zero))^[N] lamSeries * (⇑(expand 2 two_ne_zero))^[N] muSeries) := by
        rw [h1, mul_one]
    _ = ((partialProd N : ℚ_[2]⟦X⟧) * (⇑(expand 2 two_ne_zero))^[N] lamSeries) * muSeries *
        (⇑(expand 2 two_ne_zero))^[N] muSeries := by ring
    _ = _ := by rw [← h, lamSeries_mul_mu, one_mul]

/-- Lazard's step for `λ`: an `f ∈ 𝒪` divisible by every partial product `∏_{n<N} φⁿ(E/E(0))`
is divisible by `λ` in `𝒪`. -/
theorem mul_mu_mem (f : 𝒪) (hf : ∀ N, ∃ h : 𝒪, f = partialProd N * h) :
    (f : ℚ_[2]⟦X⟧) * muSeries ∈ openUnitDiscAlgebra ℚ_[2] := fun r h0 h1 => by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * r ^ 2 ^ N < 1 := by
    have ht : Filter.Tendsto (fun N : ℕ => 2 * r ^ 2 ^ N) Filter.atTop (nhds (2 * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul 2
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨h, rfl⟩ := hf N
  rw [Subalgebra.coe_mul, mul_comm (partialProd N : ℚ_[2]⟦X⟧), mul_assoc, partialProd_mul_mu]
  exact isRestricted.mul r (h.2 r h0 h1) (isRestricted_iterate_expand_mu N h0.le hN)

/-- `P_n = E(u^{2^n}) = u^{2^n} - 2`, the minimal polynomial of `x_n = 2^{1/2^n}`. -/
abbrev Pn (n : ℕ) : 𝒪 := Polynomial.aeval (coordinate ℚ_[2]) (Polynomial.expand ℚ_[2] (2 ^ n) E₂)

theorem Pn_eq (n : ℕ) : Pn n = coordinate ℚ_[2] ^ 2 ^ n - 2 := by
  simp [Pn, E₂]
  exact map_ofNat _ 2

/-- `𝒪^∧_{Δ,x_n}`. -/
abbrev Ohat (n : ℕ) := completedLocalRing ℚ_[2] (Polynomial.expand ℚ_[2] (2 ^ n) E₂)

theorem isUnit_one_add_n (n : ℕ) (y : 𝒪) : IsUnit (algebraMap 𝒪 (Ohat n) (1 + Pn n * y)) := by
  have := AdicCompletion.isAdicComplete_self (idealOfPoint ℚ_[2]
    (Polynomial.expand ℚ_[2] (2 ^ n) E₂)) (Submodule.fg_span_singleton _)
  have hz : algebraMap 𝒪 (Ohat n) (Pn n * y) ∈ (idealOfPoint ℚ_[2]
      (Polynomial.expand ℚ_[2] (2 ^ n) E₂)).map (algebraMap 𝒪 (Ohat n)) :=
    Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ hz) 1
  rwa [mul_one, add_comm, ← map_one (algebraMap 𝒪 (Ohat n)), ← map_add] at this

theorem isUnit_const_add (n : ℕ) {c : ℚ_[2]} (hc : c ≠ 0) (y : 𝒪) :
    IsUnit (algebraMap 𝒪 (Ohat n) (algebraMap ℚ_[2] 𝒪 c + Pn n * y)) := by
  have h : algebraMap ℚ_[2] 𝒪 c + Pn n * y =
      algebraMap ℚ_[2] 𝒪 c * (1 + Pn n * (algebraMap ℚ_[2] 𝒪 c⁻¹ * y)) := by
    have h1 : algebraMap ℚ_[2] 𝒪 c * algebraMap ℚ_[2] 𝒪 c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    linear_combination (-(Pn n * y)) * h1
  rw [h, map_mul]
  exact (((isUnit_iff_ne_zero.2 hc).map (algebraMap ℚ_[2] 𝒪)).map _).mul (isUnit_one_add_n n _)

theorem two_pow_sub_two_ne_zero {K : ℕ} (hK : 2 ≤ K) : (2 : ℚ_[2]) ^ K - 2 ≠ 0 := by
  have h : (4 : ℕ) ≤ 2 ^ K := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right two_pos hK
  rw [sub_ne_zero]
  exact_mod_cast (by omega : 2 ^ K ≠ 2)

theorem algebraMap_two_pow_sub (K : ℕ) :
    algebraMap ℚ_[2] 𝒪 ((2 : ℚ_[2]) ^ K - 2) = (2 : 𝒪) ^ K - 2 := by
  rw [map_sub, map_pow, map_ofNat]

/-- `P_m` is a unit at `x_n` for `m ≠ n`: `P_m ≡ 2^{2^{m-n}} - 2` resp. `P_m · s ≡ 2 - 2^{2^{n-m}}`
mod `P_n`. -/
theorem isUnit_Pn_of_ne {m n : ℕ} (h : m ≠ n) : IsUnit (algebraMap 𝒪 (Ohat n) (Pn m)) := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (coordinate ℚ_[2] ^ 2 ^ m) 2 (2 ^ (n - m))
    have hK : 2 ≤ 2 ^ (n - m) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - m) := Nat.pow_le_pow_right two_pos (by omega)
    have hn : (coordinate ℚ_[2] ^ 2 ^ m) ^ 2 ^ (n - m) = coordinate ℚ_[2] ^ 2 ^ n := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h.le]
    have key : Pn m * s = algebraMap ℚ_[2] 𝒪 (-((2 : ℚ_[2]) ^ 2 ^ (n - m) - 2)) + Pn n * 1 := by
      rw [Pn_eq, ← hs, map_neg, algebraMap_two_pow_sub, hn, Pn_eq]
      ring
    refine isUnit_of_mul_isUnit_left (y := algebraMap 𝒪 (Ohat n) s) ?_
    rw [← map_mul, key]
    exact isUnit_const_add n (neg_ne_zero.2 (two_pow_sub_two_ne_zero hK)) _
  · obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (coordinate ℚ_[2] ^ 2 ^ n) 2 (2 ^ (m - n))
    have hK : 2 ≤ 2 ^ (m - n) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - n) := Nat.pow_le_pow_right two_pos (by omega)
    have hm : (coordinate ℚ_[2] ^ 2 ^ n) ^ 2 ^ (m - n) = coordinate ℚ_[2] ^ 2 ^ m := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h.le]
    have key : Pn m = algebraMap ℚ_[2] 𝒪 ((2 : ℚ_[2]) ^ 2 ^ (m - n) - 2) + Pn n * s := by
      rw [algebraMap_two_pow_sub, Pn_eq, Pn_eq, ← hs, hm]
      ring
    rw [key]
    exact isUnit_const_add n (two_pow_sub_two_ne_zero hK) _

theorem frob_iterate_coordinate (k : ℕ) : φ₂^[k] (coordinate ℚ_[2]) = coordinate ℚ_[2] ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_pow, frob_coordinate, ← pow_mul,
      pow_succ']

theorem frob_iterate_algebraMap (k : ℕ) (c : ℚ_[2]) :
    φ₂^[k] (algebraMap ℚ_[2] 𝒪 c) = algebraMap ℚ_[2] 𝒪 c :=
  Function.iterate_fixed (frob_algebraMap c) k

theorem frob_iterate_two (k : ℕ) : φ₂^[k] (2 : 𝒪) = 2 := by
  have := frob_iterate_algebraMap k 2
  rwa [map_ofNat] at this

/-- `φⁿ(E(u)/E(0)) = 1 - u^{2^n}/2 = -P_n/2`. -/
theorem frob_iterate_eisensteinRatio (k : ℕ) :
    φ₂^[k] (eisensteinRatio E₂) = -algebraMap ℚ_[2] 𝒪 2⁻¹ * Pn k := by
  have h2 : algebraMap ℚ_[2] 𝒪 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[2] 𝒪) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have hm : ∀ a b : 𝒪, φ₂^[k] (a * b) = φ₂^[k] a * φ₂^[k] b := fun a b => by
    rw [← RingHom.coe_pow, map_mul]
  have hs : ∀ a b : 𝒪, φ₂^[k] (a - b) = φ₂^[k] a - φ₂^[k] b := fun a b => by
    rw [← RingHom.coe_pow, map_sub]
  have h1 : φ₂^[k] (1 : 𝒪) = 1 := Function.iterate_fixed (map_one _) k
  rw [eisensteinRatio_eq_sub, hs, hm, h1, frob_iterate_algebraMap, frob_iterate_coordinate, Pn_eq]
  linear_combination (-1 : 𝒪) * h2

/-- `φ^{n+1}(λ) ≡ λ(4) mod P_n` (`u^{2^{n+1}} - 4 = P_n (P_n + 4)`), a unit at `x_n`. -/
theorem isUnit_frob_iterate_lambda (n : ℕ) :
    IsUnit (algebraMap 𝒪 (Ohat n) (φ₂^[n + 1] (lambda σ₂ hσ₂ 2 E₂))) := by
  set H : 𝒪 := ⟨_, tailCoeff_mem (lambda σ₂ hσ₂ 2 E₂) 4 (by rw [norm_four]; norm_num)⟩
  have hm : ∀ a b : 𝒪, φ₂^[n + 1] (a * b) = φ₂^[n + 1] a * φ₂^[n + 1] b := fun a b => by
    rw [← RingHom.coe_pow, map_mul]
  have ha : ∀ a b : 𝒪, φ₂^[n + 1] (a + b) = φ₂^[n + 1] a + φ₂^[n + 1] b := fun a b => by
    rw [← RingHom.coe_pow, map_add]
  have hs : ∀ a b : 𝒪, φ₂^[n + 1] (a - b) = φ₂^[n + 1] a - φ₂^[n + 1] b := fun a b => by
    rw [← RingHom.coe_pow, map_sub]
  have h4 : algebraMap ℚ_[2] 𝒪 4 = 4 := map_ofNat _ 4
  have key : φ₂^[n + 1] (lambda σ₂ hσ₂ 2 E₂) = algebraMap ℚ_[2] 𝒪 lamVal +
      Pn n * ((Pn n + 4) * φ₂^[n + 1] H) := by
    rw [lambda_sub_eq, ha, hm, hs, frob_iterate_algebraMap, frob_iterate_algebraMap,
      frob_iterate_coordinate, h4, Pn_eq, pow_succ, pow_mul]
    ring
  rw [key]
  exact isUnit_const_add n lamVal_ne_zero _

/-- The unit part of `λ` at `x_n`: `λ = U_n P_n`. -/
def lamUnit (n : ℕ) : 𝒪 :=
  partialProd n * -algebraMap ℚ_[2] 𝒪 2⁻¹ * φ₂^[n + 1] (lambda σ₂ hσ₂ 2 E₂)

theorem lambda_eq_lamUnit_mul (n : ℕ) : lambda σ₂ hσ₂ 2 E₂ = lamUnit n * Pn n := by
  have hm : ∀ a b : 𝒪, φ₂^[n] (a * b) = φ₂^[n] a * φ₂^[n] b := fun a b => by
    rw [← RingHom.coe_pow, map_mul]
  calc lambda σ₂ hσ₂ 2 E₂ = partialProd n * φ₂^[n] (lambda σ₂ hσ₂ 2 E₂) := lambda_eq_partialProd n
    _ = partialProd n * φ₂^[n] (eisensteinRatio E₂ * φ₂ (lambda σ₂ hσ₂ 2 E₂)) := by
      rw [← lambda_eq]
    _ = lamUnit n * Pn n := by
      rw [hm, frob_iterate_eisensteinRatio, lamUnit, Function.iterate_succ_apply]
      ring

theorem isUnit_partialProd (n : ℕ) : IsUnit (algebraMap 𝒪 (Ohat n) (partialProd n)) := by
  rw [partialProd, map_prod]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun m hm => ?_
  rw [RingHom.coe_pow, frob_iterate_eisensteinRatio, map_mul, ← map_neg]
  exact ((((isUnit_iff_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero two_ne_zero))).map
    (algebraMap ℚ_[2] 𝒪)).map _)).mul
    (isUnit_Pn_of_ne (Finset.mem_range.1 hm).ne)

theorem isUnit_lamUnit (n : ℕ) : IsUnit (algebraMap 𝒪 (Ohat n) (lamUnit n)) := by
  rw [lamUnit, map_mul, map_mul, ← map_neg]
  exact ((isUnit_partialProd n).mul ((((isUnit_iff_ne_zero.2
    (neg_ne_zero.2 (inv_ne_zero two_ne_zero))).map (algebraMap ℚ_[2] 𝒪)).map _))).mul
    (isUnit_frob_iterate_lambda n)

/-- The localisation `Ô_n[1/P_n]`. -/
abbrev LocN (n : ℕ) := Localization.Away (algebraMap 𝒪 (Ohat n) (Pn n))

/-- `𝒪 → Ô_n → Ô_n[1/P_n]`. -/
def toLocN (n : ℕ) : 𝒪 →+* LocN n := (algebraMap (Ohat n) (LocN n)).comp (algebraMap 𝒪 (Ohat n))

theorem isUnit_lambda_n (n : ℕ) : IsUnit (toLocN n (lambda σ₂ hσ₂ 2 E₂)) := by
  rw [lambda_eq_lamUnit_mul, toLocN, RingHom.comp_apply, map_mul, map_mul]
  exact ((isUnit_lamUnit n).map _).mul (IsLocalization.Away.algebraMap_isUnit _)

/-- `𝒪[1/λ] → Ô_n[1/P_n]`. -/
def locLiftN (n : ℕ) : Lλ →+* LocN n :=
  IsLocalization.Away.lift (lambda σ₂ hσ₂ 2 E₂) (isUnit_lambda_n n)

theorem locLiftN_algebraMap (n : ℕ) (f : 𝒪) : locLiftN n (algebraMap 𝒪 _ f) = toLocN n f :=
  IsLocalization.Away.lift_eq _ _ _

/-- `locLiftN` as a `ℚ_2`-linear map. -/
def locLiftNₗ (n : ℕ) : Lλ →ₗ[ℚ_[2]] LocN n where
  toFun := locLiftN n
  map_add' := map_add _
  map_smul' a x := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 Lλ, locLiftN_algebraMap, toLocN,
      RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- `ι_n = loc ⊗ 1` on `𝒪[1/λ] ⊗_{K₀} D` (`φ_W = id` for `K₀ = ℚ_2`). -/
def iotaN (n : ℕ) : Lλ ⊗[ℚ_[2]] ℚ_[2] →+ LocN n ⊗[ℚ_[2]] ℚ_[2] :=
  (LinearMap.rTensor ℚ_[2] (locLiftNₗ n)).toAddMonoidHom

theorem iotaN_tmul' (n : ℕ) (y : Lλ) (d : ℚ_[2]) : iotaN n (y ⊗ₜ d) = locLiftN n y ⊗ₜ d :=
  rfl

theorem locLiftN_smul (n : ℕ) (f : 𝒪) (y : Lλ) :
    locLiftN n (f • y) = algebraMap 𝒪 (Ohat n) f • locLiftN n y := by
  rw [Algebra.smul_def, map_mul, locLiftN_algebraMap, Algebra.smul_def, toLocN,
    RingHom.comp_apply]

set_option maxHeartbeats 1600000 in
theorem iotaN_smul (n : ℕ) (f : 𝒪) (x : Lλ ⊗[ℚ_[2]] ℚ_[2]) :
    iotaN n (f • x) = algebraMap 𝒪 (Ohat n) f • iotaN n x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul y d =>
    have h1 : f • (y ⊗ₜ[ℚ_[2]] d) = (f • y) ⊗ₜ[ℚ_[2]] d := rfl
    have h2 : algebraMap 𝒪 (Ohat n) f • (locLiftN n y ⊗ₜ[ℚ_[2]] d) =
        (algebraMap 𝒪 (Ohat n) f • locLiftN n y) ⊗ₜ[ℚ_[2]] d := rfl
    rw [h1, iotaN_tmul', iotaN_tmul', h2, locLiftN_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem D₂_phi (d : ℚ_[2]) : D₂.phi d = d := one_mul d

theorem iotaN_tmul (n : ℕ) (d : ℚ_[2]) : iotaN n (1 ⊗ₜ (⇑D₂.phi)^[n] d) = 1 ⊗ₜ d := by
  rw [Function.iterate_fixed (D₂_phi d) n]
  exact congrArg (· ⊗ₜ[ℚ_[2]] d) (map_one (locLiftN n))

theorem coeffFrobenius_σ₂ : coeffFrobenius σ₂ hσ₂ = 1 :=
  RingHom.ext fun f => Subtype.ext (by
    change PowerSeries.map (RingHom.id ℚ_[2]) (f : ℚ_[2]⟦X⟧) = f
    rw [PowerSeries.map_id]
    rfl)

theorem coeffField_sub_memN (n : ℕ) : (Algebra.ofId ℚ_[2] (Ohat n)) 2 -
    algebraMap 𝒪 (Ohat n) (coordinate ℚ_[2] ^ 2 ^ n) ∈
      Ideal.span {algebraMap 𝒪 (Ohat n) (Pn n)} := by
  rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 (Ohat n), ← map_sub, map_ofNat]
  have : (2 : 𝒪) - coordinate ℚ_[2] ^ 2 ^ n = -Pn n := by
    rw [Pn_eq]
    ring
  rw [this, map_neg]
  exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span rfl)

/-- Kisin's Laurent expansion `ι_n` at `x_n = 2^{1/2^n}` (`P_n = u^{2^n} - 2`), for every `n`,
for `K = K₀ = ℚ_2`, `π = 2`, `E = u - 2` and `D = K₀`.
See more: Brinon–Conrad, p. 160, (ι_n). -/
def laurentExpansionN (n : ℕ) : LaurentExpansion σ₂ hσ₂ 2 E₂ D₂ (2 : ℚ_[2]) n where
  twist := algebraMap 𝒪 (Ohat n)
  twist_comp f := by rw [coeffFrobenius_σ₂, one_pow]; rfl
  coeffField := Algebra.ofId ℚ_[2] (Ohat n)
  coeffField_sub_mem := coeffField_sub_memN n
  toFun := iotaN n
  map_smul := iotaN_smul n
  map_tmul := iotaN_tmul n

theorem Pn_ne_zero (n : ℕ) : Pn n ≠ 0 := fun h => by
  have h' := congrArg (fun x : 𝒪 => constantCoeff (x : ℚ_[2]⟦X⟧)) h
  rw [Pn_eq] at h'
  have h2 : ((2 : 𝒪) : ℚ_[2]⟦X⟧) = C 2 := by
    rw [← map_ofNat (algebraMap ℚ_[2] 𝒪) 2]
    rfl
  simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, h2, ZeroMemClass.coe_zero, map_sub,
    map_pow, constantCoeff_C, map_zero] at h'
  change constantCoeff (X : ℚ_[2]⟦X⟧) ^ 2 ^ n - 2 = 0 at h'
  rw [constantCoeff_X, zero_pow (pow_ne_zero _ two_ne_zero), zero_sub, neg_eq_zero] at h'
  exact two_ne_zero h'

theorem dvd_of_eq_mul (n k : ℕ) (f : 𝒪) (y : Ohat n)
    (h : algebraMap 𝒪 (Ohat n) f = algebraMap 𝒪 (Ohat n) (Pn n) ^ k * y) : Pn n ^ k ∣ f := by
  have hI : idealOfPoint ℚ_[2] (Polynomial.expand ℚ_[2] (2 ^ n) E₂) ^ k =
      Ideal.span {Pn n ^ k} := by
    rw [idealOfPoint, Ideal.span_singleton_pow]
  have hP : Ideal.Quotient.mk (idealOfPoint ℚ_[2] (Polynomial.expand ℚ_[2] (2 ^ n) E₂) ^ k)
      (Pn n ^ k) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_span_singleton_self _
  have := congrArg (AdicCompletion.evalₐ (idealOfPoint ℚ_[2]
    (Polynomial.expand ℚ_[2] (2 ^ n) E₂)) k) h
  rw [map_mul, map_pow, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, AdicCompletion.evalₐ_of,
    AdicCompletion.evalₐ_of, ← map_pow, hP, zero_mul, Ideal.Quotient.eq_zero_iff_mem, hI,
    Ideal.mem_span_singleton] at this
  exact this

theorem dvd_of_isUnit_mul (n k : ℕ) {a h : 𝒪} (ha : IsUnit (algebraMap 𝒪 (Ohat n) a))
    (hd : Pn n ^ k ∣ a * h) : Pn n ^ k ∣ h := by
  obtain ⟨b, hb⟩ := hd
  obtain ⟨w, hw⟩ := ha.exists_left_inv
  refine dvd_of_eq_mul n k h (w * algebraMap 𝒪 (Ohat n) b) ?_
  calc algebraMap 𝒪 (Ohat n) h = (w * algebraMap 𝒪 (Ohat n) a) * algebraMap 𝒪 (Ohat n) h := by
        rw [hw, one_mul]
    _ = w * algebraMap 𝒪 (Ohat n) (a * h) := by rw [map_mul]; ring
    _ = _ := by rw [hb, map_mul, map_pow]; ring

theorem prod_Pn_pow_dvd (k : ℕ) (f : 𝒪) (hf : ∀ n, Pn n ^ k ∣ f) (N : ℕ) :
    (∏ m ∈ Finset.range N, Pn m) ^ k ∣ f := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨h, rfl⟩ := ih
    rw [Finset.prod_range_succ, mul_pow]
    refine mul_dvd_mul_left _ (dvd_of_isUnit_mul N k ?_ (hf N))
    rw [map_pow, map_prod]
    exact (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun m hm =>
      isUnit_Pn_of_ne (Finset.mem_range.1 hm).ne).pow k

theorem partialProd_eq (N : ℕ) :
    partialProd N = (-algebraMap ℚ_[2] 𝒪 2⁻¹) ^ N * ∏ m ∈ Finset.range N, Pn m := by
  rw [partialProd]
  simp_rw [RingHom.coe_pow, frob_iterate_eisensteinRatio]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

theorem partialProd_pow_dvd (k : ℕ) (f : 𝒪) (hf : ∀ n, Pn n ^ k ∣ f) (N : ℕ) :
    ∃ h : 𝒪, f = partialProd N ^ k * h := by
  obtain ⟨h, hh⟩ := prod_Pn_pow_dvd k f hf N
  refine ⟨((-2 : 𝒪) ^ N) ^ k * h, ?_⟩
  have h1 : algebraMap ℚ_[2] 𝒪 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[2] 𝒪) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have h2 : (-algebraMap ℚ_[2] 𝒪 2⁻¹) * (-2) = 1 := by linear_combination h1
  rw [partialProd_eq, hh, mul_pow]
  generalize (-algebraMap ℚ_[2] 𝒪 2⁻¹) = c at h2 ⊢
  generalize (-2 : 𝒪) = d at h2 ⊢
  calc (∏ m ∈ Finset.range N, Pn m) ^ k * h
      = (c * d) ^ (N * k) * ((∏ m ∈ Finset.range N, Pn m) ^ k * h) := by
        rw [h2, one_pow, one_mul]
    _ = _ := by ring

theorem isRestricted_pow {r : ℝ} {g : ℚ_[2]⟦X⟧} (hg : IsRestricted r g) (k : ℕ) :
    IsRestricted r (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isRestricted_one r
  | succ k ih => rw [pow_succ]; exact isRestricted.mul r ih hg

/-- Lazard's step for `λ^k`. -/
theorem mul_mu_pow_mem (k : ℕ) (f : 𝒪) (hf : ∀ N, ∃ h : 𝒪, f = partialProd N ^ k * h) :
    (f : ℚ_[2]⟦X⟧) * muSeries ^ k ∈ openUnitDiscAlgebra ℚ_[2] := fun r h0 h1 => by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * r ^ 2 ^ N < 1 := by
    have ht : Filter.Tendsto (fun N : ℕ => 2 * r ^ 2 ^ N) Filter.atTop (nhds (2 * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul 2
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨h, rfl⟩ := hf N
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, mul_comm, ← mul_assoc, ← mul_pow, mul_comm muSeries,
    partialProd_mul_mu]
  exact isRestricted.mul r (isRestricted_pow (isRestricted_iterate_expand_mu N h0.le hN) k)
    (h.2 r h0 h1)

/-- Regularity of `f/λ^k` at `x_n` gives `P_n^k ∣ f`. -/
theorem dvd_of_toLocN_eq (n k : ℕ) (f : 𝒪) (g : Ohat n)
    (h : toLocN n f = algebraMap (Ohat n) (LocN n) g * toLocN n (lambda σ₂ hσ₂ 2 E₂) ^ k) :
    Pn n ^ k ∣ f := by
  rw [toLocN, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul] at h
  obtain ⟨⟨_, N, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (algebraMap 𝒪 (Ohat n) (Pn n))) (LocN n)).1 h
  have hd : Pn n ^ (N + k) ∣ Pn n ^ N * f := by
    refine dvd_of_eq_mul n (N + k) _ (g * algebraMap 𝒪 (Ohat n) (lamUnit n) ^ k) ?_
    rw [map_mul, map_pow, hc, ← map_pow, lambda_eq_lamUnit_mul, map_pow, map_mul]
    ring
  rw [pow_add] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Pn_ne_zero n))).1 hd

theorem D₂_monodromy : D₂.monodromy = 0 := rfl

/-- The `Ô_n`-submodule `Ô_n ⊗ 1` of `Ô_n[1/P_n] ⊗_{K₀} D`. -/
def integralPart (n : ℕ) : Submodule (Ohat n) (LocN n ⊗[ℚ_[2]] ℚ_[2]) where
  carrier := {z | ∃ g : Ohat n, z = algebraMap (Ohat n) (LocN n) g ⊗ₜ 1}
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [map_add, add_tmul]⟩
  zero_mem' := ⟨0, by rw [map_zero, zero_tmul]⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c * a, by rw [smul_tmul', Algebra.smul_def, map_mul]⟩

theorem tmul_mem_integralPart (n : ℕ) (g : Ohat n) (b : ℚ_[2]) :
    algebraMap (Ohat n) (LocN n) g ⊗ₜ b ∈ integralPart n := by
  refine ⟨b • g, ?_⟩
  have e : algebraMap (Ohat n) (LocN n) (b • g) = b • algebraMap (Ohat n) (LocN n) g :=
    map_smul (IsScalarTower.toAlgHom ℚ_[2] (Ohat n) (LocN n)) b g
  rw [e, ← smul_tmul', ← tmul_smul, smul_eq_mul, mul_one]

set_option maxHeartbeats 1600000 in
theorem lattice_le (n : ℕ) : (laurentExpansionN n).lattice ≤ integralPart n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, y, hy, rfl⟩
  have hr : ∀ y : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2], LinearMap.rTensor ℚ_[2]
      ((IsScalarTower.toAlgHom ℚ_[2] (Ohat n) (LocN n)).comp
        (laurentExpansionN n).coeffField).toLinearMap y ∈ integralPart n := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        IsScalarTower.coe_toAlgHom']
      exact tmul_mem_integralPart n _ b
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  by_cases hj : j ≤ 0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -j = k := ⟨(-j).toNat, by omega⟩
    rw [hk, zpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    obtain ⟨g, hg⟩ := hr y
    rw [hg, smul_tmul', smul_eq_mul, ← map_pow, ← map_mul]
    exact ⟨_, rfl⟩
  · have hy0 : y = 0 := by
      change y ∈ (if j ≤ 0 then ⊤ else ⊥ : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2])) at hy
      rwa [if_neg hj, Submodule.mem_bot] at hy
    rw [hy0, map_zero, smul_zero]
    exact zero_mem _

/-- Berger's `M(D)` for `D = K₀`. -/
abbrev MD := bergerModule σ₂ hσ₂ 2 E₂ D₂ (2 : ℚ_[2]) laurentExpansionN D₂_monodromy

theorem lamSeries_pow_mul_mu_pow (k : ℕ) (g : ℚ_[2]⟦X⟧) :
    lamSeries ^ k * (g * muSeries ^ k) = g := by
  rw [mul_left_comm, ← mul_pow, lamSeries_mul_mu, one_pow, mul_one]

set_option maxHeartbeats 1600000 in
theorem algebraMap_tmul_mem (F : 𝒪) : algebraMap 𝒪 Lλ F ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∈ MD := fun n => by
  change locLiftN n (algebraMap 𝒪 Lλ F) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∈ _
  rw [locLiftN_algebraMap, toLocN, RingHom.comp_apply]
  have h : (1 : LocN n) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∈ (laurentExpansionN n).lattice := by
    refine Submodule.subset_span ⟨0, 1 ⊗ₜ 1, ?_, ?_⟩
    · change _ ∈ (if (0 : ℤ) ≤ 0 then ⊤ else ⊥ : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]))
      rw [if_pos le_rfl]
      exact Submodule.mem_top
    · rw [neg_zero, zpow_zero, one_smul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, map_one]
  have := Submodule.smul_mem _ (algebraMap 𝒪 (Ohat n) F) h
  rwa [smul_tmul', Algebra.smul_def, mul_one] at this

set_option maxHeartbeats 1600000 in
theorem exists_eq_of_mem (δ : Lλ ⊗[ℚ_[2]] ℚ_[2]) (hδ : δ ∈ MD) :
    ∃ F : 𝒪, δ = algebraMap 𝒪 Lλ F ⊗ₜ 1 := by
  set z := TensorProduct.rid ℚ_[2] Lλ δ
  have hz : δ = z ⊗ₜ 1 := by rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨k, f, hf⟩ := IsLocalization.Away.surj (lambda σ₂ hσ₂ 2 E₂) z
  have hdvd : ∀ n, Pn n ^ k ∣ f := fun n => by
    obtain ⟨g, hg⟩ := lattice_le n (hδ n)
    have hg' : locLiftN n z = algebraMap (Ohat n) (LocN n) g := by
      have := congrArg (TensorProduct.rid ℚ_[2] (LocN n)) hg
      rw [hz] at this
      change TensorProduct.rid ℚ_[2] (LocN n) (iotaN n (z ⊗ₜ 1)) = _ at this
      rwa [iotaN_tmul', TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, one_smul] at this
    refine dvd_of_toLocN_eq n k f g ?_
    rw [← locLiftN_algebraMap, ← hf, map_mul, map_pow, hg', locLiftN_algebraMap]
  have hmem := mul_mu_pow_mem k f (partialProd_pow_dvd k f hdvd)
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [hz]
  congr 1
  have hu : IsUnit (algebraMap 𝒪 Lλ (lambda σ₂ hσ₂ 2 E₂) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow k
  refine hu.mul_left_injective ?_
  dsimp only
  rw [hf, ← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, lambda_coe, mul_comm, lamSeries_pow_mul_mu_pow]

theorem lambda_ne_zero : lambda σ₂ hσ₂ 2 E₂ ≠ 0 := fun h => by
  have h' := congrArg (fun x : 𝒪 => constantCoeff (x : ℚ_[2]⟦X⟧)) h
  simp only [lambda_coe, constantCoeff_lamSeries, ZeroMemClass.coe_zero, map_zero] at h'
  exact one_ne_zero h'

theorem algebraMap_locLambda_injective : Function.Injective (algebraMap 𝒪 Lλ) :=
  IsLocalization.injective Lλ (powers_le_nonZeroDivisors_of_noZeroDivisors lambda_ne_zero)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- `f ↦ f ⊗ 1`, `𝒪 → M(K₀)`. -/
def toMD : 𝒪 →ₗ[𝒪] MD where
  toFun F := ⟨algebraMap 𝒪 Lλ F ⊗ₜ 1, algebraMap_tmul_mem F⟩
  map_add' a b := Subtype.ext (by
    change algebraMap 𝒪 Lλ (a + b) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) = algebraMap 𝒪 Lλ a ⊗ₜ 1 +
      algebraMap 𝒪 Lλ b ⊗ₜ 1
    rw [map_add, add_tmul])
  map_smul' a b := Subtype.ext (by
    change algebraMap 𝒪 Lλ (a * b) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) = a • (algebraMap 𝒪 Lλ b ⊗ₜ 1)
    rw [smul_tmul', Algebra.smul_def, map_mul])

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem toMD_bijective : Function.Bijective toMD := by
  refine ⟨fun a b h => algebraMap_locLambda_injective ?_, fun δ => ?_⟩
  · have := congrArg (fun x : MD => TensorProduct.rid ℚ_[2] Lλ x) h
    simpa only [toMD, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.rid_tmul, one_smul]
      using this
  · obtain ⟨F, hF⟩ := exists_eq_of_mem δ δ.2
    exact ⟨F, Subtype.ext hF.symm⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- `𝒪 ≃ M(K₀)`: Berger's `M(D)` for `D = K₀` is `𝒪`. -/
def equivMD : 𝒪 ≃ₗ[𝒪] MD := LinearEquiv.ofBijective toMD toMD_bijective

theorem isUnit_frob_lambda_loc : IsUnit (algebraMap 𝒪 Lλ (φ₂ (lambda σ₂ hσ₂ 2 E₂))) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Lλ) (lambda σ₂ hσ₂ 2 E₂)
  have h2 : algebraMap 𝒪 Lλ (lambda σ₂ hσ₂ 2 E₂) = algebraMap 𝒪 Lλ (eisensteinRatio E₂) *
      algebraMap 𝒪 Lλ (φ₂ (lambda σ₂ hσ₂ 2 E₂)) := by
    rw [← map_mul, ← lambda_eq]
  rw [h2] at h
  exact isUnit_of_mul_isUnit_right h

/-- `φ_𝒪` extended to `𝒪[1/λ]` (`φ(λ) = λ / (E(u)/E(0))` is a unit there). -/
def phiLoc : Lλ →+* Lλ :=
  IsLocalization.Away.lift (lambda σ₂ hσ₂ 2 E₂) (g := (algebraMap 𝒪 Lλ).comp φ₂)
    isUnit_frob_lambda_loc

theorem phiLoc_algebraMap (f : 𝒪) : phiLoc (algebraMap 𝒪 Lλ f) = algebraMap 𝒪 Lλ (φ₂ f) :=
  IsLocalization.Away.lift_eq _ _ _

/-- `phiLoc` as a `ℚ_2`-linear map (`σ = id`). -/
def phiLocₗ : Lλ →ₗ[ℚ_[2]] Lλ where
  toFun := phiLoc
  map_add' := map_add _
  map_smul' a x := by
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 Lλ, phiLoc_algebraMap,
      frob_algebraMap, RingHom.id_apply, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

/-- `φ_𝒪 ⊗ φ_D` on `𝒪[1/λ] ⊗_{K₀} D`. -/
def ambientPhi₂ : Lλ ⊗[ℚ_[2]] ℚ_[2] →+ Lλ ⊗[ℚ_[2]] ℚ_[2] :=
  (LinearMap.rTensor ℚ_[2] phiLocₗ).toAddMonoidHom

theorem ambientPhi₂_tmul' (y : Lλ) (d : ℚ_[2]) : ambientPhi₂ (y ⊗ₜ d) = phiLoc y ⊗ₜ d := rfl

set_option maxHeartbeats 1600000 in
theorem ambientPhi₂_smul (f : 𝒪) (x : Lλ ⊗[ℚ_[2]] ℚ_[2]) :
    ambientPhi₂ (f • x) = φ₂ f • ambientPhi₂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul y d =>
    have h1 : f • (y ⊗ₜ[ℚ_[2]] d) = (f • y) ⊗ₜ[ℚ_[2]] d := rfl
    have h2 : φ₂ f • (phiLoc y ⊗ₜ[ℚ_[2]] d) = (φ₂ f • phiLoc y) ⊗ₜ[ℚ_[2]] d := rfl
    rw [h1, ambientPhi₂_tmul', ambientPhi₂_tmul', h2, Algebra.smul_def, Algebra.smul_def,
      map_mul, phiLoc_algebraMap]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem ambientPhi₂_tmul (d : ℚ_[2]) : ambientPhi₂ (1 ⊗ₜ d) = 1 ⊗ₜ D₂.phi d := by
  rw [D₂_phi]
  exact congrArg (· ⊗ₜ[ℚ_[2]] d) (map_one phiLoc)

theorem nablaOp_coe (f : 𝒪) :
    ((nablaOp f : 𝒪) : ℚ_[2]⟦X⟧) = monodromyDerivation σ₂ hσ₂ 2 E₂ (f : ℚ_[2]⟦X⟧) := rfl

theorem nablaOp_mul (f g : 𝒪) : nablaOp (f * g) = nablaOp f * g + f * nablaOp g :=
  unitPhiNablaModule.monodromy_smul f (nablaOp f) rfl g

theorem nablaOp_algebraMap (c : ℚ_[2]) : nablaOp (algebraMap ℚ_[2] 𝒪 c) = 0 :=
  Subtype.ext (by
    rw [nablaOp_coe]
    exact (monodromyDerivation σ₂ hσ₂ 2 E₂).map_algebraMap c)

theorem nablaOp_one : nablaOp (1 : 𝒪) = 0 := by
  simpa using nablaOp_algebraMap 1

/-- `f ↦ f + N_∇(f) ε`, `𝒪 → 𝒪[1/λ][ε]`. -/
def nablaDual : 𝒪 →+* TrivSqZeroExt Lλ Lλ where
  toFun f := (algebraMap 𝒪 Lλ f, algebraMap 𝒪 Lλ (nablaOp f))
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change algebraMap 𝒪 Lλ (nablaOp 1) = 0
    rw [nablaOp_one, map_zero])
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ f g) (by
    change algebraMap 𝒪 Lλ (nablaOp (f * g)) = algebraMap 𝒪 Lλ f * algebraMap 𝒪 Lλ (nablaOp g) +
      MulOpposite.op (algebraMap 𝒪 Lλ g) • algebraMap 𝒪 Lλ (nablaOp f)
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, nablaOp_mul, map_add, map_mul, map_mul]
    ring)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change algebraMap 𝒪 Lλ (nablaOp 0) = 0
    rw [map_zero, map_zero])
  map_add' f g := TrivSqZeroExt.ext (map_add _ f g) (by
    change algebraMap 𝒪 Lλ (nablaOp (f + g)) = _ + _
    rw [map_add, map_add])

/-- `N_∇` on `𝒪[1/λ]` through the dual numbers. -/
def nablaLift : Lλ →+* TrivSqZeroExt Lλ Lλ :=
  IsLocalization.Away.lift (lambda σ₂ hσ₂ 2 E₂) (g := nablaDual)
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (IsLocalization.Away.algebraMap_isUnit _))

theorem nablaLift_algebraMap (f : 𝒪) : nablaLift (algebraMap 𝒪 Lλ f) = nablaDual f :=
  IsLocalization.Away.lift_eq _ _ _

theorem fst_nablaLift (x : Lλ) : (nablaLift x).fst = x := by
  obtain ⟨k, f, hf⟩ := IsLocalization.Away.surj (lambda σ₂ hσ₂ 2 E₂) x
  have hu : IsUnit (algebraMap 𝒪 Lλ (lambda σ₂ hσ₂ 2 E₂) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow k
  refine hu.mul_left_injective ?_
  dsimp only
  have h := congrArg (fun y => (nablaLift y).fst) hf
  simp only [map_mul, map_pow, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
    nablaLift_algebraMap] at h
  rw [hf]
  exact h

/-- `N_∇` on `𝒪[1/λ]`. -/
def nablaLoc (x : Lλ) : Lλ := (nablaLift x).snd

theorem nablaLoc_algebraMap (f : 𝒪) : nablaLoc (algebraMap 𝒪 Lλ f) = algebraMap 𝒪 Lλ (nablaOp f) :=
  by rw [nablaLoc, nablaLift_algebraMap]; rfl

theorem nablaLoc_mul (x y : Lλ) : nablaLoc (x * y) = x * nablaLoc y + y * nablaLoc x := by
  rw [nablaLoc, map_mul, TrivSqZeroExt.snd_mul, fst_nablaLift, fst_nablaLift,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, mul_comm (nablaLift x).snd]
  rfl

/-- `nablaLoc` as a `ℚ_2`-linear map. -/
def nablaLocₗ : Lλ →ₗ[ℚ_[2]] Lλ where
  toFun := nablaLoc
  map_add' x y := by rw [nablaLoc, nablaLoc, nablaLoc, map_add, TrivSqZeroExt.snd_add]
  map_smul' a x := by
    rw [Algebra.smul_def, nablaLoc_mul, IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 Lλ,
      nablaLoc_algebraMap, nablaOp_algebraMap, map_zero, mul_zero, add_zero, RingHom.id_apply,
      ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

/-- `N_∇ ⊗ 1` on `𝒪[1/λ] ⊗_{K₀} D`. -/
def ambientN₂ : Lλ ⊗[ℚ_[2]] ℚ_[2] →+ Lλ ⊗[ℚ_[2]] ℚ_[2] :=
  (LinearMap.rTensor ℚ_[2] nablaLocₗ).toAddMonoidHom

theorem ambientN₂_tmul' (y : Lλ) (d : ℚ_[2]) : ambientN₂ (y ⊗ₜ d) = nablaLoc y ⊗ₜ d := rfl

set_option maxHeartbeats 1600000 in
theorem ambientN₂_smul (f g : 𝒪) (hg : (g : ℚ_[2]⟦X⟧) = monodromyDerivation σ₂ hσ₂ 2 E₂ f)
    (x : Lλ ⊗[ℚ_[2]] ℚ_[2]) : ambientN₂ (f • x) = g • x + f • ambientN₂ x := by
  have hg' : g = nablaOp f := Subtype.ext hg
  subst hg'
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero, smul_zero, add_zero]
  | tmul y d =>
    have h1 : f • (y ⊗ₜ[ℚ_[2]] d) = (f • y) ⊗ₜ[ℚ_[2]] d := rfl
    have h2 : nablaOp f • (y ⊗ₜ[ℚ_[2]] d) = (nablaOp f • y) ⊗ₜ[ℚ_[2]] d := rfl
    have h3 : f • (nablaLoc y ⊗ₜ[ℚ_[2]] d) = (f • nablaLoc y) ⊗ₜ[ℚ_[2]] d := rfl
    rw [h1, ambientN₂_tmul', ambientN₂_tmul', h2, h3, ← add_tmul, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def, nablaLoc_mul, nablaLoc_algebraMap]
    congr 1
    ring
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]
    abel

theorem ambientN₂_tmul (d : ℚ_[2]) : ambientN₂ (1 ⊗ₜ d) = 0 := by
  rw [ambientN₂_tmul', nablaLoc, map_one, TrivSqZeroExt.snd_one, zero_tmul]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- Berger's `M(D)` for the unit object `D = K₀` of `MF^{φ,N,Fil≥0}_K`, `K = K₀ = ℚ_2`, `π = 2`,
`E = u - 2`, as an object of `Mod^{φ,N_∇}_{/𝒪}`: `M(K₀) = 𝒪 ⊗ 1` (Lazard: an `f/λ^k` regular at
every `x_n = 2^{1/2^n}` lies in `𝒪`), with `φ = φ_𝒪`, `N = N_∇`, i.e. the unit object
`(𝒪, φ_𝒪, N_∇)`. See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 161. -/
def mOfK₀ :
    BergerObject σ₂ hσ₂ 2 E₂ D₂ (2 : ℚ_[2]) laurentExpansionN D₂_monodromy where
  obj := unitPhiNablaModule
  equiv := equivMD
  ambientPhi := ambientPhi₂
  ambientPhi_smul := ambientPhi₂_smul
  ambientPhi_tmul := ambientPhi₂_tmul
  ambientN := ambientN₂
  ambientN_smul := ambientN₂_smul
  ambientN_tmul := ambientN₂_tmul
  equiv_phi := fun (m : 𝒪) => by
    change algebraMap 𝒪 Lλ (φ₂ m) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) = phiLoc (algebraMap 𝒪 Lλ m) ⊗ₜ 1
    rw [phiLoc_algebraMap]
  equiv_monodromy := fun (m : 𝒪) => by
    change algebraMap 𝒪 Lλ (nablaOp m) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) = nablaLoc (algebraMap 𝒪 Lλ m) ⊗ₜ 1
    rw [nablaLoc_algebraMap]

/-- `φ_𝒪` for `σ = id` is `ℚ_2`-linear. -/
def frobeniusₗ : 𝒪 →ₗ[ℚ_[2]] 𝒪 where
  toFun := openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2
  map_add' := map_add _
  map_smul' c f := by
    rw [← algebraMap_smul 𝒪 c f, smul_eq_mul, map_mul, RingHom.id_apply,
      ← algebraMap_smul 𝒪 c, smul_eq_mul]
    congr 1
    exact Subtype.ext (by
      change expand 2 two_ne_zero (map σ₂ (algebraMap ℚ_[2] ℚ_[2]⟦X⟧ c)) =
        algebraMap ℚ_[2] ℚ_[2]⟦X⟧ c
      simp only [algebraMap_eq, map_C, expand_C]; rfl)

theorem constTerm_frobenius (f : 𝒪) :
    constTerm (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 f) = constTerm f := by
  change coeff 0 (expand 2 two_ne_zero (map σ₂ (f : ℚ_[2]⟦X⟧))) = coeff 0 (f : ℚ_[2]⟦X⟧)
  have := coeff_expand_mul (p := 2) two_ne_zero (map σ₂ (f : ℚ_[2]⟦X⟧)) 0
  rw [mul_zero] at this
  rw [this, coeff_map]
  rfl

theorem fiberEquiv_mk (m : 𝒪) :
    fiberEquiv (Submodule.Quotient.mk m : fiber σ₂ hσ₂ 2 E₂ unitPhiModule) = constTerm m :=
  rfl

theorem unitComparisonMap_tmul (r : 𝒪) (d : fiber σ₂ hσ₂ 2 E₂ unitPhiModule) :
    unitComparisonMap.toLinearMap (r ⊗ₜ d) =
      (fiberEquiv d • r) ⊗ₜ[𝒪] (1 : 𝒪) :=
  rfl

/-- `φ_R ⊗ φ_{D(M)}` on `𝒪 ⊗_{ℚ_2} D(𝒪)`. -/
def unitPhiFiber : 𝒪 ⊗[ℚ_[2]] fiber σ₂ hσ₂ 2 E₂ unitPhiModule →ₗ[ℚ_[2]]
    𝒪 ⊗[ℚ_[2]] fiber σ₂ hσ₂ 2 E₂ unitPhiModule :=
  TensorProduct.map frobeniusₗ (fiberPhi σ₂ hσ₂ 2 E₂ unitPhiModule)

/-- The identification `𝒪 ⊗_𝒪 𝒪 = 𝒪`. -/
abbrev ridO : 𝒪 ⊗[𝒪] unitPhiModule.carrier ≃ₗ[𝒪] 𝒪 := AlgebraTensorModule.rid 𝒪 𝒪 𝒪

/-- `φ_R ⊗ φ_M` on `𝒪 ⊗_𝒪 𝒪`, i.e. `φ_𝒪` transported along `𝒪 ⊗_𝒪 𝒪 = 𝒪`. -/
def unitPhiTensor : 𝒪 ⊗[𝒪] unitPhiModule.carrier →+ 𝒪 ⊗[𝒪] unitPhiModule.carrier :=
  ridO.symm.toLinearMap.toAddMonoidHom.comp
    ((openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2).toAddMonoidHom.comp ridO.toLinearMap.toAddMonoidHom)

theorem unitPhiTensor_tmul (r m : 𝒪) :
    unitPhiTensor (r ⊗ₜ[𝒪] m) = openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 r ⊗ₜ[𝒪]
      unitPhiModule.phi m := by
  change (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (m • r)) ⊗ₜ[𝒪] (1 : 𝒪) =
    openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 r ⊗ₜ[𝒪] openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 m
  rw [smul_eq_mul, map_mul, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- Lemma 10.2.5's pinned `ξ` for the unit object `M = (𝒪, φ_𝒪)` over `K = K₀ = ℚ_2`,
`E = u - 2`, with `R = 𝒪` and `φ_R = φ_𝒪`: `ξ` is the identification `𝒪 ⊗ D(𝒪) = 𝒪 ⊗_𝒪 𝒪`
of `unitComparisonMap`, `ξ(r ⊗ (m mod u)) = m(0) r ⊗ 1`. It commutes with the Frobenius maps
since `φ_𝒪` fixes constant terms, and `ξ ≡ id mod u` since `m - m(0) ∈ u𝒪`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Lemma 10.2.5 and §10.2,
(10.2.2)–(10.2.3), p. 162. -/
def unitPinnedComparisonMap : ComparisonMap.Pinned σ₂ hσ₂ 2 E₂ unitPhiModule 𝒪 where
  toComparisonMap := unitComparisonMap
  phiR := openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2
  phiR_algebraMap _ := rfl
  phiFiber := unitPhiFiber.toAddMonoidHom
  phiFiber_tmul _ _ := rfl
  phiTensor := unitPhiTensor
  phiTensor_tmul := unitPhiTensor_tmul
  map_phi x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r d =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ d
      revert m
      intro (m : 𝒪)
      change (constTerm (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 m) • frobeniusₗ r) ⊗ₜ[𝒪] (1 : 𝒪) =
        (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 ((1 : 𝒪) • (constTerm m • r))) ⊗ₜ[𝒪] (1 : 𝒪)
      rw [constTerm_frobenius, one_smul]
      congr 1
      exact (frobeniusₗ.map_smul _ r).symm
  tmul_mk_sub_mem := fun (m : 𝒪) => by
    have h0 : coeff 0 (((algebraMap ℚ_[2] 𝒪 (constTerm m) - m : 𝒪)) : ℚ_[2]⟦X⟧) = 0 := by
      change constTerm (algebraMap ℚ_[2] 𝒪 (constTerm m) - m) = 0
      rw [map_sub, constTerm_algebraMap, sub_self]
    have h1 : (constTerm m • (1 : 𝒪)) ⊗ₜ[𝒪] (1 : 𝒪) - (1 : 𝒪) ⊗ₜ[𝒪] m =
        (coordinate ℚ_[2] * divX (algebraMap ℚ_[2] 𝒪 (constTerm m) - m)) •
          ((1 : 𝒪) ⊗ₜ[𝒪] (1 : 𝒪)) := by
      have hm : (1 : 𝒪) ⊗ₜ[𝒪] m = m ⊗ₜ[𝒪] (1 : 𝒪) := by
        simpa using (TensorProduct.smul_tmul m (1 : 𝒪) (1 : 𝒪)).symm
      rw [coordinate_mul_divX _ h0, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        TensorProduct.sub_tmul, Algebra.algebraMap_eq_smul_one, hm]
    change (constTerm m • (1 : 𝒪)) ⊗ₜ[𝒪] (1 : 𝒪) - (1 : 𝒪) ⊗ₜ[𝒪] m ∈
      (Ideal.span {coordinate ℚ_[2]} • ⊤ : Submodule 𝒪 (𝒪 ⊗[𝒪] 𝒪))
    rw [h1]
    refine Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ?_) Submodule.mem_top
    exact Ideal.mem_span_singleton_self _

end NT.Witnesses.NumberTheory.PAdicHodge.Kisin.PhiNabla
