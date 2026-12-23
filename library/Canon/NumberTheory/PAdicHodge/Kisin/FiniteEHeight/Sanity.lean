import Canon.NumberTheory.PAdicHodge.Kisin.FiniteEHeight
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers

noncomputable section

open TensorProduct CategoryTheory

universe u

namespace UnramifiedCohenLifts.WittEmbedding

variable {p : ℕ} [Fact p.Prime] {O E Es L F : Type*} [CommRing O] [Field E] [Field Es] [Field L]
  [Algebra O E] [Algebra E Es] [Algebra O L] {U : UnramifiedCohenLifts p O E Es L} [CommRing F]
  [Algebra (WittVector p F) L] {j : O →+* WittVector p F} {ιs : Es →+* F}
  (ĵ : U.WittEmbedding j ιs) (R : Type*) [CommRing R] [Algebra R F]

/-- Every element of `S^un` comes from `W(R)`: `S^un ⊆ W(R)`.
Catalogue: nt-def-the-rings-s-un-and-un. -/
theorem unramifiedBreuilKisinRing_le_range :
    ĵ.unramifiedBreuilKisinRing R ≤ (WittVector.map (algebraMap R F)).range :=
  fun _ hx => (Subring.mem_inf.1 hx).2

/-- `S^un ⊆ Ŝ^un`.
Catalogue: nt-def-the-rings-s-un-and-un. -/
theorem unramifiedBreuilKisinRing_le_completed :
    ĵ.unramifiedBreuilKisinRing R ≤ ĵ.completedUnramifiedBreuilKisinRing R := fun x hx =>
  Subring.mem_inf.2 ⟨fun _ => ⟨x, (Subring.mem_inf.1 hx).1, by rw [sub_self]; exact zero_mem _⟩,
    (Subring.mem_inf.1 hx).2⟩

/-- `Ŝ^un` is `p`-adically closed in `W(R)`: an element of `W(R)` that is a `p`-adic limit of
elements of `Ŝ^un` lies in `Ŝ^un`.
Catalogue: nt-def-the-rings-s-un-and-un. -/
theorem mem_completed_of_forall {x : WittVector p F}
    (hx : x ∈ (WittVector.map (algebraMap R F)).range) (h : ∀ n : ℕ, ∃ y ∈
      ĵ.completedUnramifiedBreuilKisinRing R, x - y ∈ Ideal.span {(p : WittVector p F)} ^ n) :
    x ∈ ĵ.completedUnramifiedBreuilKisinRing R := by
  refine Subring.mem_inf.2 ⟨fun n => ?_, hx⟩
  obtain ⟨y, hy, hxy⟩ := h n
  obtain ⟨z, hz, hyz⟩ := (Subring.mem_inf.1 hy).1 n
  exact ⟨z, hz, by rw [← sub_add_sub_cancel x y z]; exact add_mem hxy hyz⟩

end UnramifiedCohenLifts.WittEmbedding

namespace BreuilKisinModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] (E : Polynomial (WittVector p k))

/-- The unit object `(𝔖, φ_𝔖)` of `Mod^φ_{/𝔖}`, of `E`-height `0`. -/
abbrev finiteEHeightUnit : BreuilKisinModule p k E where
  carrier := BreuilKisinRing p k
  phi := (BreuilKisinRing.frobenius p k).toSemilinearMap
  exists_pow_smul_mem := ⟨0, fun m => by
    rw [pow_zero, one_smul, ← mul_one m, ← smul_eq_mul]
    exact Submodule.smul_mem _ m
      (Submodule.subset_span ⟨1, map_one (BreuilKisinRing.frobenius p k)⟩)⟩

variable {E} {Λ : Type*} [CommRing Λ] [Algebra Λ (BreuilKisinRing p k)]
  (hΛ : ∀ c : Λ, BreuilKisinRing.frobenius p k (algebraMap Λ _ c) = algebraMap Λ _ c)
  {B : Type*} [AddCommGroup B] [Module (BreuilKisinRing p k) B] [Module Λ B]
  [IsScalarTower Λ (BreuilKisinRing p k) B] (σB : B →ₛₗ[BreuilKisinRing.frobenius p k] B)
  {G : Type*} [Monoid G] [DistribMulAction G B] [SMulCommClass G (BreuilKisinRing p k) B]
  (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b)

/-- On the unit object, `b ⊗ 1 ∈ V_{𝔖*}(𝔖)` iff `σ_B(b) = b`: `V_{𝔖*}(𝔖) = B^{σ_B = 1}`.
Catalogue: nt-con-the-covariant-functor-v-s. -/
theorem exists_tmul_one_mem_unit_iff (b : B) :
    (∃ x : ((fixedPointsFunctor hΛ σB hG).obj (finiteEHeightUnit E)).V,
      Subtype.val x = b ⊗ₜ[BreuilKisinRing p k] (1 : BreuilKisinRing p k)) ↔ σB b = b := by
  constructor
  · rintro ⟨x, hx⟩
    have h : TensorProduct.map σB (finiteEHeightUnit E).phi (Subtype.val x) = Subtype.val x :=
      Subtype.property x
    have h1 : (finiteEHeightUnit E).phi 1 = 1 := map_one (BreuilKisinRing.frobenius p k)
    rw [hx, TensorProduct.map_tmul, h1] at h
    simpa only [TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid (BreuilKisinRing p k) B) h
  · intro h
    refine ⟨⟨b ⊗ₜ 1, ?_⟩, rfl⟩
    change TensorProduct.map σB (finiteEHeightUnit E).phi (b ⊗ₜ 1) = b ⊗ₜ 1
    rw [TensorProduct.map_tmul, h]
    exact congrArg _ (map_one (BreuilKisinRing.frobenius p k))

/-- For `σ_B = 0`, `V_{𝔖*}(M) = 0` for every `M` (`V_{𝔖*}` is the `φ`-fixed part, not a kernel).
Catalogue: nt-con-the-covariant-functor-v-s. -/
theorem fixedPointsFunctor_zero (M : BreuilKisinModule p k E)
    (x : ((fixedPointsFunctor hΛ (0 : B →ₛₗ[BreuilKisinRing.frobenius p k] B)
      (G := G) (fun _ _ => by rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero])).obj
        M).V) :
    Subtype.val x = 0 := by
  have key : ∀ y, TensorProduct.map (0 : B →ₛₗ[BreuilKisinRing.frobenius p k] B) M.phi y = 0 :=
    fun y => by
      induction y using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul b m => rw [TensorProduct.map_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul]
      | add y z hy hz => rw [map_add, hy, hz, add_zero]
  have h : TensorProduct.map (0 : B →ₛₗ[BreuilKisinRing.frobenius p k] B) M.phi (Subtype.val x) =
    Subtype.val x := Subtype.property x
  rw [← h, key]

end BreuilKisinModule

namespace LAdicRep

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {E : Polynomial (WittVector p k)}
  [Algebra ℤ_[p] (BreuilKisinRing p k)]
  {hΛ : ∀ c : ℤ_[p], BreuilKisinRing.frobenius p k (algebraMap ℤ_[p] _ c) = algebraMap ℤ_[p] _ c}
  {B : Type*} [AddCommGroup B] [Module (BreuilKisinRing p k) B] [Module ℤ_[p] B]
  [IsScalarTower ℤ_[p] (BreuilKisinRing p k) B] {σB : B →ₛₗ[BreuilKisinRing.frobenius p k] B}
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G B]
  [SMulCommClass G (BreuilKisinRing p k) B] [SMulCommClass G ℤ_[p] B]
  {hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b}

/-- If `G` acts trivially on `B`, every representation of finite `E`-height has trivial action.
Catalogue: nt-def-p-adic-gk-representation-with-finite-e-height. -/
theorem rho_apply_of_finiteEHeight (htriv : ∀ (g : G) (b : B), g • b = b) {V : LAdicRep p G}
    (hV : finiteEHeight p k E hΛ σB hG V) (g : G) (v : V.obj) : V.obj.ρ g v = v := by
  obtain ⟨M, e, he⟩ := hV
  have h1 : M.homPhiRep hΛ σB hG g = LinearMap.id :=
    LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun m => htriv g (f.1 m))
  rw [← e.apply_symm_apply v, ← he, h1, LinearMap.baseChange_id, LinearMap.id_apply]

/-- Non-instance: for `B = 0` only the zero representation has finite `E`-height.
Catalogue: nt-def-p-adic-gk-representation-with-finite-e-height. -/
theorem subsingleton_of_finiteEHeight [Subsingleton B] {V : LAdicRep p G}
    (hV : finiteEHeight p k E hΛ σB hG V) : Subsingleton V.obj := by
  obtain ⟨M, e, -⟩ := hV
  have : Subsingleton (M.homPhi hΛ σB) :=
    ⟨fun f f' => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  exact e.symm.injective.subsingleton

end LAdicRep

namespace PowerSeries.openUnitDiscAlgebra

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] {σ : K₀ →+* K₀}
  {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime] {E : Polynomial K₀}
  [Fact (lambdaSeries σ hσ p E ∈ openUnitDiscAlgebra K₀)] {M : FiberPhiNModule σ hσ p E}
  (c : FiberPhiNModule.Connection σ hσ p E M)

/-- `∇_M(u ξ(d)) = ξ(d) - ξ(N d)` (`du`-coefficients): Leibniz with `du/du = 1` and
`∇_M(ξ d) = -ξ(N d) du/u`.
Catalogue: nt-con-the-connection-m-on-m-1-u. -/
theorem connection_coordinate_smul_xi (d : fiber σ hσ p E M.toPhiModule) :
    c.toLinearMap (coordinate K₀ • LocalizedModule.mk (c.xi d) 1) =
      LocalizedModule.mk (c.xi d - c.xi (M.monodromy d)) 1 := by
  rw [c.leibniz (coordinate K₀) 1 (by
      change (1 : K₀⟦X⟧) = derivative K₀ X
      rw [derivative_X]), c.apply_xi, one_smul, LocalizedModule.smul'_mk,
    smul_neg, smul_smul, mul_comm (coordinate K₀) (lambda σ hσ p E), ← smul_neg]
  change LocalizedModule.mk ((⟨_, Submonoid.mem_powers _⟩ :
      Submonoid.powers (lambda σ hσ p E * coordinate K₀)) • -(c.xi (M.monodromy d)))
      ⟨_, Submonoid.mem_powers _⟩ + _ = _
  rw [LocalizedModule.mk_cancel, LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one,
    neg_add_eq_sub]

/-- Horizontal sections: `N d = 0` gives `∇_M(ξ d) = 0`.
Catalogue: nt-con-the-connection-m-on-m-1-u. -/
theorem connection_xi_of_monodromy_eq_zero (d : fiber σ hσ p E M.toPhiModule)
    (hd : M.monodromy d = 0) : c.toLinearMap (LocalizedModule.mk (c.xi d) 1) = 0 := by
  rw [c.apply_xi, hd, map_zero, smul_zero, neg_zero, LocalizedModule.zero_mk]

/-- `N_{∇_M}(ξ d) = λ ξ(N d)`: on `D(M)` the operator `N_{∇_M}` is `λ N`, so `N mod u` (`λ(0) = 1`).
Catalogue: nt-con-the-operator-n-m-attached-to-the-connection-m. -/
theorem monodromyOperator_xi (d : fiber σ hσ p E M.toPhiModule) :
    c.monodromyOperator (LocalizedModule.mk (c.xi d) 1) =
      LocalizedModule.mk (lambda σ hσ p E • c.xi (M.monodromy d)) 1 := by
  change -(lambda σ hσ p E * coordinate K₀) • c.toLinearMap (LocalizedModule.mk (c.xi d) 1) = _
  rw [c.apply_xi, LocalizedModule.smul'_mk, smul_neg, neg_smul, neg_neg]
  exact LocalizedModule.mk_cancel (⟨_, Submonoid.mem_powers _⟩ :
    Submonoid.powers (lambda σ hσ p E * coordinate K₀)) (lambda σ hσ p E • c.xi (M.monodromy d))

/-- `N_{∇_M}` satisfies Leibniz for `N_∇ = -λu d/du`: `N_{∇_M}(f x) = f N_{∇_M}(x) + N_∇(f) x`.
Catalogue: nt-con-the-operator-n-m-attached-to-the-connection-m. -/
theorem monodromyOperator_smul (f g h : openUnitDiscAlgebra K₀)
    (hh : (h : K₀⟦X⟧) = derivative K₀ f) (hg : (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f)
    (x : LocalizedModule (Submonoid.powers (lambda σ hσ p E * coordinate K₀))
      M.toPhiModule.carrier) :
    c.monodromyOperator (f • x) = f • c.monodromyOperator x + g • x := by
  have hg' : g = -(lambda σ hσ p E * coordinate K₀) * h := Subtype.ext (by
    rw [hg, monodromyDerivation, Derivation.smul_apply, ← hh, smul_eq_mul]; rfl)
  change -(lambda σ hσ p E * coordinate K₀) • c.toLinearMap (f • x) =
    f • (-(lambda σ hσ p E * coordinate K₀) • c.toLinearMap x) + g • x
  rw [c.leibniz f h hh, hg', smul_add, smul_comm _ f, mul_smul]

end PowerSeries.openUnitDiscAlgebra

namespace PowerSeries.openUnitDiscAlgebra.UnitConnectionPrep

open PowerSeries PowerSeries.openUnitDiscAlgebra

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

/-- The unit object `(𝒪, φ_𝒪)` of `Mod^φ_{/𝒪}` for `K = ℚ_2`, `E = u - 2`; `E`-height `0`. -/
def unitPhiModule : PhiModule σ₂ hσ₂ 2 E₂ where
  carrier := 𝒪
  phi := (frobenius σ₂ hσ₂ 2).toSemilinearMap
  phi_injective := frobenius_injective
  exists_pow_smul_mem := ⟨0, fun m => by
    have h1 : (1 : 𝒪) ∈ Submodule.span 𝒪 (Set.range (frobenius σ₂ hσ₂ 2).toSemilinearMap) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ m h1⟩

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
    (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 f : ℚ_[2]⟦X⟧) =
      expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧) :=
  rfl

theorem coeff_one_sub_mul (a : ℚ_[2]) (g : ℚ_[2]⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - C a * X) * g) = coeff (n + 1) g - a * coeff n g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem coeff_zero_one_sub_mul (a : ℚ_[2]) (g : ℚ_[2]⟦X⟧) :
    coeff 0 ((1 - C a * X) * g) = coeff 0 g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

/-- The functional equation `λ = (E(u)/E(0)) φ_𝒪(λ)`. -/
theorem lamSeries_eq :
    lamSeries = (1 - C (2⁻¹ : ℚ_[2]) * X) * expand 2 two_ne_zero lamSeries := by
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

theorem frob_algebraMap (c : ℚ_[2]) :
    openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (algebraMap ℚ_[2] 𝒪 c) = algebraMap ℚ_[2] 𝒪 c :=
  Subtype.ext (by
    change expand 2 two_ne_zero (algebraMap ℚ_[2] ℚ_[2]⟦X⟧ c) = algebraMap ℚ_[2] ℚ_[2]⟦X⟧ c
    rw [algebraMap_eq, expand_C])

theorem constTerm_frobenius (f : 𝒪) :
    constTerm (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 f) = constTerm f := by
  change coeff 0 (expand 2 two_ne_zero (map σ₂ (f : ℚ_[2]⟦X⟧))) = coeff 0 (f : ℚ_[2]⟦X⟧)
  have := coeff_expand_mul (p := 2) two_ne_zero (map σ₂ (f : ℚ_[2]⟦X⟧)) 0
  rw [mul_zero] at this
  rw [this, coeff_map]
  rfl

/-- The unit object `(𝒪, φ_𝒪, N = 0)` of `Mod^{φ,N}_{/𝒪}` for `K = ℚ_2`, `E = u - 2`: on
`D(𝒪) = ℚ_2` the relation `N φ = 2 φ N` forces `N = 0` (`φ = id`). -/
def unitFiberPhiNModule : FiberPhiNModule σ₂ hσ₂ 2 E₂ where
  toPhiModule := unitPhiModule
  monodromy := 0
  monodromy_fiberPhi x := by simp only [LinearMap.zero_apply, map_zero, smul_zero]

/-- The section `ξ : D(𝒪) = ℚ_2 → 𝒪` of Lemma 10.2.5 for the unit object: constant functions. -/
def unitXi : fiber σ₂ hσ₂ 2 E₂ unitPhiModule →ₗ[ℚ_[2]] 𝒪 :=
  Algebra.linearMap ℚ_[2] 𝒪 ∘ₗ fiberEquiv.toLinearMap

/-- `d/du` on `𝒪`. -/
def derivOp : 𝒪 →ₗ[ℚ_[2]] 𝒪 where
  toFun f := ⟨_, derivative_mem f⟩
  map_add' f g := Subtype.ext (by simp)
  map_smul' a f := Subtype.ext (by simp)

theorem derivOp_coe (f : 𝒪) :
    ((derivOp f : 𝒪) : ℚ_[2]⟦X⟧) = d⁄dX ℚ_[2] (f : ℚ_[2]⟦X⟧) := rfl

theorem derivOp_mul (f g : 𝒪) : derivOp (f * g) = derivOp f * g + f * derivOp g :=
  Subtype.ext (by
    rw [derivOp_coe, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, derivOp_coe, derivOp_coe]
    ring)

theorem derivOp_algebraMap (c : ℚ_[2]) : derivOp (algebraMap ℚ_[2] 𝒪 c) = 0 :=
  Subtype.ext ((d⁄dX ℚ_[2]).map_algebraMap c)

theorem derivOp_one : derivOp (1 : 𝒪) = 0 := by
  simpa using derivOp_algebraMap 1

/-- The element `λu` inverted in `M[1/(λu)]`. -/
abbrev lamU : 𝒪 := lambda σ₂ hσ₂ 2 E₂ * coordinate ℚ_[2]

local notation "Lu" => Localization.Away lamU

/-- `f ↦ f + (df/du) ε`, `𝒪 → 𝒪[1/(λu)][ε]`. -/
def derivDual : 𝒪 →+* TrivSqZeroExt Lu Lu where
  toFun f := (algebraMap 𝒪 Lu f, algebraMap 𝒪 Lu (derivOp f))
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change algebraMap 𝒪 Lu (derivOp 1) = 0
    rw [derivOp_one, map_zero])
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ f g) (by
    change algebraMap 𝒪 Lu (derivOp (f * g)) =
      algebraMap 𝒪 Lu f * algebraMap 𝒪 Lu (derivOp g) +
        MulOpposite.op (algebraMap 𝒪 Lu g) • algebraMap 𝒪 Lu (derivOp f)
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, derivOp_mul, map_add, map_mul,
      map_mul]
    ring)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change algebraMap 𝒪 Lu (derivOp 0) = 0
    rw [map_zero, map_zero])
  map_add' f g := TrivSqZeroExt.ext (map_add _ f g) (by
    change algebraMap 𝒪 Lu (derivOp (f + g)) = _ + _
    rw [map_add, map_add])

/-- `d/du` on `𝒪[1/(λu)]` through the dual numbers. -/
def derivLift : Lu →+* TrivSqZeroExt Lu Lu :=
  IsLocalization.Away.lift lamU (g := derivDual)
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (IsLocalization.Away.algebraMap_isUnit _))

theorem derivLift_algebraMap (f : 𝒪) : derivLift (algebraMap 𝒪 Lu f) = derivDual f :=
  IsLocalization.Away.lift_eq _ _ _

theorem fst_derivLift (x : Lu) : (derivLift x).fst = x := by
  obtain ⟨k, f, hf⟩ := IsLocalization.Away.surj lamU x
  have hu : IsUnit (algebraMap 𝒪 Lu lamU ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow k
  refine hu.mul_left_injective ?_
  dsimp only
  have h := congrArg (fun y => (derivLift y).fst) hf
  rw [map_mul, map_pow, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, derivLift_algebraMap,
    derivLift_algebraMap] at h
  rw [hf]
  exact h

/-- `d/du` on `𝒪[1/(λu)]`. -/
def derivLoc (x : Lu) : Lu := (derivLift x).snd

theorem derivLoc_algebraMap (f : 𝒪) :
    derivLoc (algebraMap 𝒪 Lu f) = algebraMap 𝒪 Lu (derivOp f) := by
  rw [derivLoc, derivLift_algebraMap]; rfl

theorem derivLoc_mul (x y : Lu) : derivLoc (x * y) = x * derivLoc y + y * derivLoc x := by
  rw [derivLoc, map_mul, TrivSqZeroExt.snd_mul, fst_derivLift, fst_derivLift,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, mul_comm (derivLift x).snd]
  rfl

/-- `derivLoc` as a `ℚ_2`-linear map. -/
def derivLocₗ : Lu →ₗ[ℚ_[2]] Lu where
  toFun := derivLoc
  map_add' x y := by rw [derivLoc, derivLoc, derivLoc, map_add, TrivSqZeroExt.snd_add]
  map_smul' a x := by
    rw [Algebra.smul_def, derivLoc_mul, IsScalarTower.algebraMap_apply ℚ_[2] 𝒪 Lu,
      derivLoc_algebraMap, derivOp_algebraMap, map_zero, mul_zero, add_zero, RingHom.id_apply,
      ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

/-- `M[1/(λu)] = 𝒪[1/(λu)]` for `M = 𝒪`, as `𝒪`-modules. -/
def locEquiv : LocalizedModule (Submonoid.powers lamU) 𝒪 ≃ₗ[𝒪] Lu :=
  IsLocalizedModule.iso (Submonoid.powers lamU) (Algebra.linearMap 𝒪 Lu)

theorem locEquiv_mk_one (m : 𝒪) : locEquiv (LocalizedModule.mk m 1) = algebraMap 𝒪 Lu m := by
  rw [locEquiv, IsLocalizedModule.iso_mk_one]
  rfl

/-- The connection `∇ = d/du` (as a `du`-coefficient) on `M[1/(λu)]` for the unit object. -/
def unitNabla : LocalizedModule (Submonoid.powers lamU) 𝒪 →ₗ[ℚ_[2]]
    LocalizedModule (Submonoid.powers lamU) 𝒪 :=
  (locEquiv.symm.toLinearMap.restrictScalars ℚ_[2]) ∘ₗ derivLocₗ ∘ₗ
    (locEquiv.toLinearMap.restrictScalars ℚ_[2])

end PowerSeries.openUnitDiscAlgebra.UnitConnectionPrep

namespace PowerSeries.openUnitDiscAlgebra

open UnitConnectionPrep

local notation "𝒪" => openUnitDiscAlgebra ℚ_[2]
local notation "Lu" => Localization.Away lamU

/-- The connection `∇_M` of (10.4.6) on `M[1/(λu)]` for the unit object `M = (𝒪, φ_𝒪, N = 0)`
of `Mod^{φ,N}_{/𝒪}` over `K = K₀ = ℚ_2`, `π = 2`, `E = u - 2`: `∇_M = d/du` (extended to
`𝒪[1/(λu)]` by the quotient rule), a non-zero differential operator on the non-zero module
`𝒪[1/(λu)]`; `ξ` the constant functions `D(𝒪) = ℚ_2 ⊆ 𝒪`, which are `φ_𝒪`-fixed and horizontal,
as `∇_M(ξ d) = -ξ(N d) du/u = 0`.
Catalogue: nt-con-the-connection-m-on-m-1-u. -/
def unitConnection_prepWitness :
    FiberPhiNModule.Connection σ₂ hσ₂ 2 E₂ unitFiberPhiNModule where
  xi := unitXi
  mk_xi d := fiberEquiv.injective (by
    change constTerm (algebraMap ℚ_[2] 𝒪 (fiberEquiv d)) = fiberEquiv d
    rw [constTerm_algebraMap])
  phi_xi d := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    revert m
    intro (m : 𝒪)
    change openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 (algebraMap ℚ_[2] 𝒪 (constTerm m)) =
      algebraMap ℚ_[2] 𝒪 (constTerm (openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2 m))
    rw [frob_algebraMap, constTerm_frobenius]
  toLinearMap := unitNabla
  leibniz f g hg := fun (x : LocalizedModule (Submonoid.powers lamU) 𝒪) => by
    have hg' : g = derivOp f := Subtype.ext hg
    subst hg'
    change locEquiv.symm (derivLoc (locEquiv (f • x))) =
      f • locEquiv.symm (derivLoc (locEquiv x)) + derivOp f • x
    rw [map_smul, Algebra.smul_def, derivLoc_mul, derivLoc_algebraMap, map_add,
      ← Algebra.smul_def, map_smul, mul_comm, ← Algebra.smul_def, map_smul,
      LinearEquiv.symm_apply_apply]
  apply_xi d := by
    change locEquiv.symm (derivLoc (locEquiv (LocalizedModule.mk (unitXi d) 1))) =
      LocalizedModule.mk (-(lambda σ₂ hσ₂ 2 E₂ • unitXi 0)) _
    rw [locEquiv_mk_one, derivLoc_algebraMap, map_zero, smul_zero, neg_zero,
      LocalizedModule.zero_mk]
    change locEquiv.symm (algebraMap 𝒪 Lu (derivOp (algebraMap ℚ_[2] 𝒪 (fiberEquiv d)))) = 0
    rw [derivOp_algebraMap, map_zero, map_zero]

end PowerSeries.openUnitDiscAlgebra
