import Canon.NumberTheory.PAdicHodge.Kisin.PhiNabla

noncomputable section

open TensorProduct CategoryTheory

universe u

namespace PowerSeries.openUnitDiscAlgebra

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] (σ : K₀ →+* K₀)
  (hσ : ∀ a, ‖σ a‖ = ‖a‖) (p : ℕ) [Fact p.Prime] (E : Polynomial K₀)

local notation "𝒪" => openUnitDiscAlgebra K₀

private theorem eisensteinRatio_C' {c : K₀} (hc : c ≠ 0) :
    eisensteinRatio (Polynomial.C c) = 1 := by
  rw [eisensteinRatio, Polynomial.coeff_C_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one,
    map_one]

private theorem eisensteinRatio_eq' (hE : E.coeff 0 ≠ 0) :
    ∃ q : 𝒪, eisensteinRatio E = 1 + coordinate K₀ * q := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.2
    (show (Polynomial.C (E.coeff 0)⁻¹ * E - 1).coeff 0 = 0 by simp [hE])
  refine ⟨Polynomial.aeval (coordinate K₀) Q, ?_⟩
  rw [eisensteinRatio, ← sub_add_cancel (Polynomial.C (E.coeff 0)⁻¹ * E) 1, hQ, map_add, map_mul,
    Polynomial.aeval_X, map_one, add_comm]

/-- For a constant `E = c ≠ 0`, `E(u)/E(0) = 1`, so `λ = 1`.
Catalogue: nt-con-the-element-a-replacement-for-the-p-adic-logarithm. -/
theorem lambdaSeries_C {c : K₀} (hc : c ≠ 0) : lambdaSeries σ hσ p (Polynomial.C c) = 1 := by
  ext m
  simp [lambdaSeries, eisensteinRatio_C' hc]

/-- `E(u)/E(0)` takes the value `1` at the origin.
Catalogue: nt-con-the-element-a-replacement-for-the-p-adic-logarithm. -/
theorem constantCoeff_eisensteinRatio (hE : E.coeff 0 ≠ 0) :
    constantCoeff (eisensteinRatio E : K₀⟦X⟧) = 1 := by
  obtain ⟨q, hq⟩ := eisensteinRatio_eq' E hE
  rw [hq]
  simp [coordinate]

/-- The partial products `∏_{n < k} φ_𝒪ⁿ(E(u)/E(0))`. -/
private def partialProd (k : ℕ) : 𝒪 :=
  ∏ n ∈ Finset.range k, (frobenius σ hσ p ^ n) (eisensteinRatio E)

private theorem partialProd_succ (k : ℕ) : partialProd σ hσ p E (k + 1) =
    eisensteinRatio E * frobenius σ hσ p (partialProd σ hσ p E k) := by
  rw [partialProd, Finset.prod_range_succ', partialProd, map_prod, pow_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [pow_succ']
  rfl

private theorem frobenius_pow_coordinate (k : ℕ) :
    (frobenius σ hσ p ^ k) (coordinate K₀) = coordinate K₀ ^ p ^ k := by
  have hu : frobenius σ hσ p (coordinate K₀) = coordinate K₀ ^ p :=
    Subtype.ext (by
      change expand p (Fact.out : p.Prime).ne_zero (map σ (X : K₀⟦X⟧)) = X ^ p
      simp only [map_X, expand_X])
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ k ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih, map_pow, hu, ← pow_mul, ← pow_succ']

private theorem coordinate_pow_dvd_partialProd_sub (hE : E.coeff 0 ≠ 0) {j k : ℕ} (hjk : j ≤ k) :
    coordinate K₀ ^ j ∣ partialProd σ hσ p E k - partialProd σ hσ p E j := by
  obtain ⟨q, hq⟩ := eisensteinRatio_eq' E hE
  induction k, hjk using Nat.le_induction with
  | base => rw [sub_self]; exact dvd_zero _
  | succ k hjk ih =>
    have h : partialProd σ hσ p E (k + 1) - partialProd σ hσ p E k =
        partialProd σ hσ p E k * (coordinate K₀ ^ p ^ k * (frobenius σ hσ p ^ k) q) := by
      rw [partialProd, Finset.prod_range_succ, ← partialProd, hq, map_add, map_one, map_mul,
        frobenius_pow_coordinate]
      ring
    rw [← sub_add_sub_cancel _ (partialProd σ hσ p E k), h]
    refine dvd_add (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _) _) ih
    exact hjk.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

private theorem X_pow_dvd_lambdaSeries_sub (hE : E.coeff 0 ≠ 0) (k : ℕ) :
    (X : K₀⟦X⟧) ^ k ∣ lambdaSeries σ hσ p E - (partialProd σ hσ p E k : K₀⟦X⟧) := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  obtain ⟨d, hd⟩ := coordinate_pow_dvd_partialProd_sub σ hσ p E hE (Nat.succ_le_of_lt hm)
  have h := congrArg (fun f : 𝒪 => coeff m (f : K₀⟦X⟧)) hd
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, map_sub] at h
  rw [map_sub, lambdaSeries, coeff_mk]
  change coeff m (partialProd σ hσ p E (m + 1) : K₀⟦X⟧) - _ = 0
  rw [← neg_sub, h, show ((coordinate K₀ : 𝒪) : K₀⟦X⟧) = X from rfl,
    coeff_X_pow_mul', if_neg (by omega), neg_zero]

/-- Kisin's functional equation (10.1.2) at the formal level: `λ = (E(u)/E(0)) · φ_𝒪(λ)` in
`K₀[[u]]` when `E(0) ≠ 0`, i.e. `φ_𝒪(λ) · E(u)/E(0) = λ`.
Catalogue: nt-con-the-element-a-replacement-for-the-p-adic-logarithm. -/
theorem lambdaSeries_eq_eisensteinRatio_mul (hE : E.coeff 0 ≠ 0) :
    lambdaSeries σ hσ p E = (eisensteinRatio E : K₀⟦X⟧) *
      expand p (Fact.out : p.Prime).ne_zero (map σ (lambdaSeries σ hσ p E)) := by
  refine sub_eq_zero.1 (ext fun m => ?_)
  rw [map_zero]
  refine X_pow_dvd_iff.1 ?_ m m.lt_succ_self
  obtain ⟨d, hd⟩ := X_pow_dvd_lambdaSeries_sub σ hσ p E hE (m + 1)
  have hf : (frobenius σ hσ p (partialProd σ hσ p E (m + 1)) : K₀⟦X⟧) =
      expand p (Fact.out : p.Prime).ne_zero (map σ (partialProd σ hσ p E (m + 1) : K₀⟦X⟧)) := rfl
  have h2 := X_pow_dvd_lambdaSeries_sub σ hσ p E hE (m + 1 + 1)
  rw [partialProd_succ, Subalgebra.coe_mul, hf] at h2
  have h3 : (X : K₀⟦X⟧) ^ (m + 1) ∣ (eisensteinRatio E : K₀⟦X⟧) *
      expand p (Fact.out : p.Prime).ne_zero (map σ (X ^ (m + 1) * d)) := by
    rw [map_mul, map_mul, map_pow, map_X, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow _
      (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos)) _) _
  have h4 := dvd_sub ((pow_dvd_pow X (m + 1).le_succ).trans h2) h3
  rw [← hd, map_sub, map_sub, mul_sub] at h4
  convert h4 using 1
  ring

/-- `N_∇(u) = -λu`.
Catalogue: nt-def-the-differential-operator-n-on-o. -/
theorem monodromyDerivation_X :
    monodromyDerivation σ hσ p E X = -(lambdaSeries σ hσ p E * X) := by
  rw [monodromyDerivation, Derivation.smul_apply, derivative_X, smul_eq_mul, mul_one]

/-- `N_∇` takes values in `u K₀[[u]]`.
Catalogue: nt-def-the-differential-operator-n-on-o. -/
theorem X_dvd_monodromyDerivation (f : K₀⟦X⟧) : X ∣ monodromyDerivation σ hσ p E f := by
  rw [monodromyDerivation, Derivation.smul_apply, smul_eq_mul]
  exact ⟨-(lambdaSeries σ hσ p E * derivative K₀ f), by ring⟩

/-- Degenerate case: for a constant `E = c ≠ 0`, `λ = 1`, so `N_∇ = -u d/du`.
Catalogue: nt-def-the-differential-operator-n-on-o. -/
theorem monodromyDerivation_C {c : K₀} (hc : c ≠ 0) :
    monodromyDerivation σ hσ p (Polynomial.C c) = -(X : K₀⟦X⟧) • derivative K₀ := by
  rw [monodromyDerivation, lambdaSeries_C σ hσ p hc, one_mul (X : K₀⟦X⟧)]

private theorem tensor_eq_zero_of_subsingleton {R A W : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid W] [Module R W] [Subsingleton W]
    (x : A ⊗[R] W) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul a w => rw [Subsingleton.elim w 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

private theorem frobenius_injective' : Function.Injective (frobenius σ hσ p) := by
  intro f g h
  apply Subtype.ext
  ext n
  have := congrArg (fun x : 𝒪 => coeff (p * n) (x : K₀⟦X⟧)) h
  change coeff (p * n) (expand p (Fact.out : p.Prime).ne_zero (map σ (f : K₀⟦X⟧))) =
    coeff (p * n) (expand p (Fact.out : p.Prime).ne_zero (map σ (g : K₀⟦X⟧))) at this
  rw [coeff_expand_mul, coeff_expand_mul, coeff_map, coeff_map] at this
  exact σ.injective this

/-- The unit object `(𝒪, φ_𝒪)` of `Mod^φ_{/𝒪}`. -/
abbrev phiModuleUnit : PhiModule σ hσ p E where
  carrier := 𝒪
  phi := (frobenius σ hσ p).toSemilinearMap
  phi_injective := frobenius_injective' σ hσ p
  exists_pow_smul_mem := ⟨0, fun m => by
    have h1 : (1 : 𝒪) ∈ Submodule.span 𝒪 (Set.range (frobenius σ hσ p).toSemilinearMap) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ m h1⟩

/-- The zero object of `Mod^φ_{/𝒪}`. -/
abbrev phiModuleZero : PhiModule σ hσ p E where
  carrier := PUnit
  phi := 0
  phi_injective := fun _ _ _ => Subsingleton.elim _ _
  exists_pow_smul_mem := ⟨0, fun _ => zero_mem _⟩

/-- The unit object `(𝒪, φ_𝒪)` lies in `Mod^φ_{/𝒪}`, with `E`-height `0`.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
theorem nonempty_phiModule_unit : Nonempty {M : PhiModule σ hσ p E // M.carrier = 𝒪} :=
  ⟨⟨phiModuleUnit σ hσ p E, rfl⟩⟩

open scoped Classical in
/-- `E^{h} M ⊆ 𝒪 · φ_M(M)` for `h` the `E`-height.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
theorem PhiModule.pow_eHeight_smul_mem (M : PhiModule σ hσ p E) (m : M.carrier) :
    Polynomial.aeval (coordinate K₀) E ^ M.eHeight • m ∈ Submodule.span 𝒪 (Set.range M.phi) :=
  Nat.find_spec M.exists_pow_smul_mem m

open scoped Classical in
/-- The `E`-height is the least such `h`.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
theorem PhiModule.eHeight_le (M : PhiModule σ hσ p E) {h : ℕ}
    (hh : ∀ m, Polynomial.aeval (coordinate K₀) E ^ h • m ∈ Submodule.span 𝒪 (Set.range M.phi)) :
    M.eHeight ≤ h :=
  Nat.find_min' M.exists_pow_smul_mem hh

/-- The unit object `(𝒪, φ_𝒪)` has `E`-height `0`.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
theorem eHeight_phiModuleUnit : (phiModuleUnit σ hσ p E).eHeight = 0 :=
  Nat.le_zero.1 (PhiModule.eHeight_le σ hσ p E _ fun m => by
    have h1 : (1 : 𝒪) ∈ Submodule.span 𝒪 (Set.range (frobenius σ hσ p).toSemilinearMap) :=
      Submodule.subset_span ⟨1, by simp⟩
    show Polynomial.aeval (coordinate K₀) E ^ 0 • (m : 𝒪) ∈
      Submodule.span 𝒪 (Set.range (frobenius σ hσ p).toSemilinearMap)
    simpa using Submodule.smul_mem _ m h1)

/-- Degenerate case: a zero object has `E`-height `0`.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
theorem PhiModule.eHeight_eq_zero_of_subsingleton (M : PhiModule σ hσ p E)
    [Subsingleton M.carrier] : M.eHeight = 0 :=
  Nat.le_zero.1 (PhiModule.eHeight_le σ hσ p E M fun m => by
    rw [Subsingleton.elim m 0, smul_zero]
    exact zero_mem _)

/-- Degenerate case: the zero module is an object of `Mod^φ_{/𝒪}`.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
theorem nonempty_phiModule_zero : Nonempty {M : PhiModule σ hσ p E // Subsingleton M.carrier} :=
  ⟨⟨phiModuleZero σ hσ p E, ⟨fun _ _ => rfl⟩⟩⟩

/-- Degenerate case: the zero module with `N = 0` is an object of `Mod^{φ,N_∇}_{/𝒪}`.
Catalogue: nt-def-the-category-mod-n-o-of-n-modules-over-o. -/
theorem nonempty_phiNablaModule_zero :
    Nonempty {M : PhiNablaModule σ hσ p E // Subsingleton M.toPhiModule.carrier} :=
  ⟨⟨{ toPhiModule :=
        { carrier := PUnit
          phi := 0
          phi_injective := fun _ _ _ => Subsingleton.elim _ _
          exists_pow_smul_mem := ⟨0, fun _ => zero_mem _⟩ }
      monodromy := 0
      monodromy_smul := fun _ _ _ _ => Subsingleton.elim _ _
      monodromy_phi := fun _ => Subsingleton.elim _ _ }, ⟨fun _ _ => rfl⟩⟩⟩

omit [IsUltrametricDist K₀] in
private theorem derivative_map (f : K₀⟦X⟧) :
    derivative K₀ (map σ f) = map σ (derivative K₀ f) := by
  ext n
  simp only [coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]

omit [IsUltrametricDist K₀] in
/-- `u · d/du (f(u^p)) = p u^p f'(u^p)`. -/
private theorem X_mul_derivative_expand (f : K₀⟦X⟧) :
    X * derivative K₀ (expand p (Fact.out : p.Prime).ne_zero f) =
      (p : K₀⟦X⟧) * X ^ p * expand p (Fact.out : p.Prime).ne_zero (derivative K₀ f) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext n
  rw [mul_assoc, ← map_natCast (C (R := K₀)), coeff_C_mul, coeff_X_pow_mul']
  rcases n with _ | n
  · rw [coeff_zero_X_mul, if_neg (by omega), mul_zero]
  rw [coeff_succ_X_mul, coeff_derivative, coeff_expand, coeff_expand]
  by_cases h : p ∣ n + 1
  · obtain ⟨j, hj⟩ := h
    rcases j with _ | j
    · omega
    rw [if_pos ⟨j + 1, hj⟩, if_pos (by rw [hj]; exact Nat.le_mul_of_pos_right _ j.succ_pos),
      if_pos ⟨j, by rw [hj]; rw [Nat.mul_succ, Nat.add_sub_cancel]⟩,
      hj, Nat.mul_div_cancel_left _ hp, show p * (j + 1) - p = p * j by rw [Nat.mul_succ,
        Nat.add_sub_cancel], Nat.mul_div_cancel_left _ hp, coeff_derivative]
    have hc : ((n + 1 : ℕ) : K₀) = ((p * (j + 1) : ℕ) : K₀) := by rw [hj]
    push_cast at hc ⊢
    linear_combination coeff (j + 1) f * hc
  · rw [if_neg h, zero_mul]
    split_ifs with h1 h2
    · refine absurd ?_ h
      have h3 := Nat.dvd_add h2 (dvd_refl p)
      rwa [Nat.sub_add_cancel h1] at h3
    · rw [mul_zero]
    · rw [mul_zero]

/-- The monodromy `N_∇` on `𝒪`, given `N_∇(𝒪) ⊆ 𝒪`. -/
private def monodromyUnit
    (hN : ∀ f : 𝒪, ∃ g : 𝒪, (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f) : 𝒪 →ₗ[K₀] 𝒪 where
  toFun f := (hN f).choose
  map_add' f g := Subtype.ext ((hN _).choose_spec.trans (by
    rw [Subalgebra.coe_add, Subalgebra.coe_add, (hN f).choose_spec, (hN g).choose_spec, map_add]))
  map_smul' a f := Subtype.ext ((hN _).choose_spec.trans (by
    rw [RingHom.id_apply, Subalgebra.coe_smul, Subalgebra.coe_smul, (hN f).choose_spec,
      Derivation.map_smul]))

/-- The unit object `(𝒪, φ_𝒪, N_∇)` of `Mod^{φ,N_∇}_{/𝒪}`, given `E(0) ≠ 0` and `N_∇(𝒪) ⊆ 𝒪`. Its
relation (2b) is `N_∇ ∘ φ_𝒪 = p (E(u)/E(0)) φ_𝒪 ∘ N_∇`, from (10.1.2) and
`d/du (f(u^p)) = p u^{p-1} f'(u^p)`. -/
abbrev phiNablaModuleUnit (hE : E.coeff 0 ≠ 0)
    (hN : ∀ f : 𝒪, ∃ g : 𝒪, (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f) :
    PhiNablaModule σ hσ p E where
  toPhiModule := phiModuleUnit σ hσ p E
  monodromy := monodromyUnit σ hσ p E hN
  monodromy_smul := fun (f g : 𝒪) hg (m : 𝒪) => Subtype.ext (by
    change ((hN (f * m)).choose : K₀⟦X⟧) = (g : K₀⟦X⟧) * m + f * ((hN m).choose : K₀⟦X⟧)
    rw [(hN _).choose_spec, (hN _).choose_spec, Subalgebra.coe_mul, Derivation.leibniz, hg,
      smul_eq_mul, smul_eq_mul]
    ring)
  monodromy_phi := fun (m : 𝒪) => Subtype.ext (by
    change ((hN (frobenius σ hσ p m)).choose : K₀⟦X⟧) = ((p : 𝒪) * eisensteinRatio E : 𝒪) *
      expand p (Fact.out : p.Prime).ne_zero (map σ ((hN m).choose : K₀⟦X⟧))
    rw [(hN _).choose_spec, (hN _).choose_spec]
    change monodromyDerivation σ hσ p E (expand p (Fact.out : p.Prime).ne_zero (map σ m)) = _
    have hp : ((p : 𝒪) : K₀⟦X⟧) = p := map_natCast (openUnitDiscAlgebra K₀).val p
    simp only [monodromyDerivation, Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, hp,
      map_mul, map_neg, map_X, expand_X]
    rw [neg_mul, mul_assoc, X_mul_derivative_expand, derivative_map]
    conv_lhs => rw [lambdaSeries_eq_eisensteinRatio_mul σ hσ p E hE]
    ring)

/-- For `E(0) ≠ 0` and given `N_∇(𝒪) ⊆ 𝒪`, `(𝒪, φ_𝒪, N_∇)` is an object of
`Mod^{φ,N_∇}_{/𝒪}`: some object is isomorphic to `𝒪` with `φ ↔ φ_𝒪` and `N ↔ N_∇`. Its relation
(2b) is (10.1.2) with `d/du (f(u^p)) = p u^{p-1} f'(u^p)`, so the undeformed `Nφ = pφN` fails.
Catalogue: nt-def-the-category-mod-n-o-of-n-modules-over-o. -/
theorem exists_phiNablaModule_unit (hE : E.coeff 0 ≠ 0)
    (hN : ∀ f : 𝒪, ∃ g : 𝒪, (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f) :
    ∃ (M : PhiNablaModule σ hσ p E) (e : M.toPhiModule.carrier ≃ₗ[𝒪] 𝒪),
      (∀ m, e (M.toPhiModule.phi m) = frobenius σ hσ p (e m)) ∧
      ∀ m, (e (M.monodromy m) : K₀⟦X⟧) = monodromyDerivation σ hσ p E (e m) :=
  ⟨phiNablaModuleUnit σ hσ p E hE hN, LinearEquiv.refl _ _, fun _ => rfl,
    fun m => (hN m).choose_spec⟩

/-- `u` acts by zero on the fibre `D(M) = M/uM`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiber_mk_coordinate_smul (M : PhiModule σ hσ p E) (m : M.carrier) :
    (Submodule.Quotient.mk (coordinate K₀ • m) : fiber σ hσ p E M) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- Degenerate case: the fibre `D(M)` of a zero object is zero.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem subsingleton_fiber (M : PhiModule σ hσ p E) [Subsingleton M.carrier] :
    Subsingleton (fiber σ hσ p E M) :=
  ⟨fun x y => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Subsingleton.elim a b]⟩

/-- Division by `u` in `𝒪`: `Σ a_{n+1} uⁿ` for `f = Σ aₙ uⁿ`. -/
private def divX (f : 𝒪) : 𝒪 :=
  ⟨mk fun n => coeff (n + 1) (f : K₀⟦X⟧), fun r h0 h1 => by
    refine (isRestricted_iff' r _).2 ?_
    have h := ((isRestricted_iff' r _).1 (f.2 r h0 h1)).comp (Filter.tendsto_add_atTop_nat 1)
    have h' := h.div_const r
    rw [zero_div] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, coeff_mk, pow_succ]
    field_simp⟩

private theorem coordinate_mul_divX (f : 𝒪) (hf : coeff 0 (f : K₀⟦X⟧) = 0) :
    coordinate K₀ * divX f = f := by
  apply Subtype.ext
  ext n
  change coeff n (X * mk fun n => coeff (n + 1) (f : K₀⟦X⟧)) = _
  cases n with
  | zero => rw [coeff_zero_X_mul, hf]
  | succ n => rw [coeff_succ_X_mul, coeff_mk]

/-- The constant term `𝒪 → K₀`, evaluation at the origin. -/
private def constTerm : 𝒪 →ₗ[K₀] K₀ :=
  coeff 0 ∘ₗ (openUnitDiscAlgebra K₀).val.toLinearMap

private theorem ker_constTerm : LinearMap.ker (constTerm (K₀ := K₀)) =
    (Ideal.span {coordinate K₀} • ⊤ : Submodule 𝒪 𝒪).restrictScalars K₀ := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton']
  constructor
  · intro hf
    exact ⟨divX f, by rw [mul_comm]; exact coordinate_mul_divX f hf⟩
  · rintro ⟨a, rfl⟩
    change coeff 0 ((a : K₀⟦X⟧) * X) = 0
    rw [coeff_zero_mul_X]

/-- The isomorphism `D(𝒪) = 𝒪/u𝒪 ≅ K₀` given by the constant term. -/
private def fiberUnitEquiv : fiber σ hσ p E (phiModuleUnit σ hσ p E) ≃ₗ[K₀] K₀ :=
  (Submodule.quotEquivOfEq _ _ ker_constTerm.symm).trans
    (constTerm.quotKerEquivOfSurjective fun a => ⟨algebraMap K₀ 𝒪 a, by
      change coeff 0 (algebraMap K₀ K₀⟦X⟧ a) = a
      rw [algebraMap_eq, coeff_zero_C]⟩)

/-- The fibre of the unit object is `D(𝒪) = 𝒪/u𝒪 ≅ K₀` (the constant term), so
`dim D(𝒪) = 1 = rank 𝒪`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem nonempty_fiber_unitPhiModule_equiv :
    Nonempty (fiber σ hσ p E (phiModuleUnit σ hσ p E) ≃ₗ[K₀] K₀) :=
  ⟨fiberUnitEquiv σ hσ p E⟩

/-- On the fibre `D(𝒪) ≅ K₀` of the unit object, `φ mod u` is `σ`, since the constant term
of `φ_𝒪(f)` is `σ(f(0))`. In particular `φ mod u` is bijective when `σ` is.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem exists_fiber_unitPhiModule_equiv_fiberPhi :
    ∃ e : fiber σ hσ p E (phiModuleUnit σ hσ p E) ≃ₗ[K₀] K₀,
      ∀ x, e (fiberPhi σ hσ p E _ x) = σ (e x) := by
  refine ⟨fiberUnitEquiv σ hσ p E, fun x => ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change coeff 0 (expand p (Fact.out : p.Prime).ne_zero (map σ (m : K₀⟦X⟧))) =
    σ (coeff 0 (m : K₀⟦X⟧))
  rw [coeff_expand, if_pos (dvd_zero p), Nat.zero_div, coeff_map]

/-- Functoriality of `D`: `D(id) = id`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberMap_id (M : PhiModule σ hσ p E) : fiberMap σ hσ p E (𝟙 M) = LinearMap.id :=
  LinearMap.ext fun x => by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- Functoriality of `D`: `D(g ∘ f) = D(g) ∘ D(f)`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberMap_comp {M N L : PhiModule σ hσ p E} (f : M ⟶ N) (g : N ⟶ L) :
    fiberMap σ hσ p E (f ≫ g) = fiberMap σ hσ p E g ∘ₗ fiberMap σ hσ p E f :=
  LinearMap.ext fun x => by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- `D(f)` commutes with `φ mod u`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberMap_fiberPhi {M N : PhiModule σ hσ p E} (f : M ⟶ N) (x : fiber σ hσ p E M) :
    fiberMap σ hσ p E f (fiberPhi σ hσ p E M x) = fiberPhi σ hσ p E N (fiberMap σ hσ p E f x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk (f.toLinearMap (M.phi m)) : fiber σ hσ p E N) =
    Submodule.Quotient.mk (N.phi (f.toLinearMap m))
  rw [f.map_phi]

/-- Functoriality of `D` on `Mod^{φ,N_∇}_{/𝒪}`: `D(g ∘ f) = D(g) ∘ D(f)`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberNablaMap_comp {M N L : PhiNablaModule σ hσ p E} (f : M ⟶ N) (g : N ⟶ L) :
    fiberNablaMap σ hσ p E (f ≫ g) = fiberNablaMap σ hσ p E g ∘ₗ fiberNablaMap σ hσ p E f :=
  fiberMap_comp σ hσ p E f.hom g.hom

section Lambda

variable [Fact (lambdaSeries σ hσ p E ∈ openUnitDiscAlgebra K₀)]

/-- The Leibniz rule (a) with `N_∇(u) = -λu` gives `N(um) = u(N(m) - λm)`.
Catalogue: nt-def-the-category-mod-n-o-of-n-modules-over-o. -/
theorem monodromy_coordinate_smul (M : PhiNablaModule σ hσ p E) (m : M.toPhiModule.carrier) :
    M.monodromy (coordinate K₀ • m) =
      coordinate K₀ • (M.monodromy m - lambda σ hσ p E • m) := by
  rw [M.monodromy_smul (coordinate K₀) (-(lambda σ hσ p E * coordinate K₀)) (by
    change -(lambdaSeries σ hσ p E * X) = monodromyDerivation σ hσ p E X
    rw [monodromyDerivation_X]), smul_sub, neg_smul, mul_comm, mul_smul]
  abel

private theorem connection_apply (M : PhiNablaModule σ hσ p E) (m : M.toPhiModule.carrier) :
    connection σ hσ p E M m = LocalizedModule.mk (-M.monodromy m) ⟨_, Submonoid.mem_powers _⟩ :=
  rfl

/-- `λu · ∇(m) = -N(m)`: the `du`-coefficient of `∇` is `-N/(λu)`.
Catalogue: nt-con-meromorphic-connection-associated-to-a-monodromy-operator-n. -/
theorem lambda_mul_coordinate_smul_connection (M : PhiNablaModule σ hσ p E)
    (m : M.toPhiModule.carrier) :
    (lambda σ hσ p E * coordinate K₀) • connection σ hσ p E M m =
      LocalizedModule.mk (-M.monodromy m) 1 := by
  rw [connection_apply, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  exact ⟨1, by simp [Submonoid.smul_def]⟩

/-- If `N_{∇M} = 0` then `∇ = 0`.
Catalogue: nt-con-meromorphic-connection-associated-to-a-monodromy-operator-n. -/
theorem connection_eq_zero (M : PhiNablaModule σ hσ p E) (h : M.monodromy = 0)
    (m : M.toPhiModule.carrier) : connection σ hσ p E M m = 0 := by
  rw [connection_apply, h, LinearMap.zero_apply, neg_zero, LocalizedModule.zero_mk]

/-- The Leibniz rule: `∇(fm) = f ∇(m) - (N_∇(f)/(λu)) m`, i.e. `∇(fm) = f ∇(m) + (df/du) m`.
Catalogue: nt-con-meromorphic-connection-associated-to-a-monodromy-operator-n. -/
theorem connection_smul (M : PhiNablaModule σ hσ p E) (f g : 𝒪)
    (hg : (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f) (m : M.toPhiModule.carrier) :
    connection σ hσ p E M (f • m) = f • connection σ hσ p E M m +
      LocalizedModule.mk (-(g • m))
        ⟨_, Submonoid.mem_powers (lambda σ hσ p E * coordinate K₀)⟩ := by
  rw [connection_apply, connection_apply, M.monodromy_smul f g hg, LocalizedModule.smul'_mk,
    LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, mul_smul, smul_add, smul_neg, neg_add]
  abel

/-- The monodromy of `D(M)` is `N_{∇M} mod u`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberMonodromy_mk (M : PhiNablaModule σ hσ p E) (m : M.toPhiModule.carrier) :
    fiberMonodromy σ hσ p E M (Submodule.Quotient.mk m) = Submodule.Quotient.mk (M.monodromy m) :=
  rfl

/-- `D(f)` commutes with `N mod u` for a morphism `f` of `Mod^{φ,N_∇}_{/𝒪}`.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberNablaMap_fiberMonodromy {M N : PhiNablaModule σ hσ p E} (f : M ⟶ N)
    (x : fiber σ hσ p E M.toPhiModule) :
    fiberNablaMap σ hσ p E f (fiberMonodromy σ hσ p E M x) =
      fiberMonodromy σ hσ p E N (fiberNablaMap σ hσ p E f x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk (f.hom.toLinearMap (M.monodromy m)) :
    fiber σ hσ p E N.toPhiModule) = Submodule.Quotient.mk (N.monodromy (f.hom.toLinearMap m))
  rw [f.map_monodromy]

/-- On `D(M)`, `N φ = p φ N`, because `E(u)/E(0) ≡ 1 mod u` (Definition 10.1.4(2b) at `u = 0`).
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
theorem fiberMonodromy_fiberPhi (hE : E.coeff 0 ≠ 0) (M : PhiNablaModule σ hσ p E)
    (x : fiber σ hσ p E M.toPhiModule) :
    fiberMonodromy σ hσ p E M (fiberPhi σ hσ p E M.toPhiModule x) =
      (p : K₀) • fiberPhi σ hσ p E M.toPhiModule (fiberMonodromy σ hσ p E M x) := by
  obtain ⟨q, hq⟩ := eisensteinRatio_eq' E hE
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (M.monodromy (M.toPhiModule.phi m)) =
    (p : K₀) • Submodule.Quotient.mk (M.toPhiModule.phi (M.monodromy m))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.restrictScalars_mem,
    M.monodromy_phi, ← algebraMap_smul 𝒪 (p : K₀), map_natCast, hq, mul_add, mul_one, add_smul,
    add_sub_cancel_left, mul_left_comm, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

variable {G : Type*} [Group G] [MulSemiringAction G K₀] {K : Type*} [Field K]
  [Algebra K₀ K] [MulSemiringAction G K]
  {hG : ∀ (g : G) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {V : Type*} [AddCommGroup V] [Module K₀ V] {D : FilteredPhiNModule p σ G K hG V} {π : K}

local notation "Ô[" n "]" => completedLocalRing K₀ (Polynomial.expand K₀ (p ^ n) E)
local notation "P[" n "]" => algebraMap 𝒪 Ô[n]
  (Polynomial.aeval (coordinate K₀) (Polynomial.expand K₀ (p ^ n) E))

/-- `ι_n ∘ (φ_W^n ⊗ φ_D^n) = loc ⊗ 1` on `𝒪 ⊗ D`: Laurent expansion up to the Frobenius twist.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
theorem LaurentExpansion.toFun_smul_tmul {n : ℕ} (ι : LaurentExpansion σ hσ p E D π n) (f : 𝒪)
    (d : V) : ι.toFun ((coeffFrobenius σ hσ ^ n) f • (1 ⊗ₜ (⇑D.phi)^[n] d)) =
      algebraMap 𝒪 Ô[n] f • (1 ⊗ₜ d) := by
  rw [ι.map_smul, ι.twist_comp, ι.map_tmul]

/-- The twisted localisation sends the coordinate `u` to `u` in `Ô_{Δ,x_n}`.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
theorem LaurentExpansion.twist_coordinate {n : ℕ} (ι : LaurentExpansion σ hσ p E D π n) :
    ι.twist (coordinate K₀) = algebraMap 𝒪 Ô[n] (coordinate K₀) := by
  have h : coeffFrobenius σ hσ (coordinate K₀) = coordinate K₀ :=
    Subtype.ext (by change map σ (X : K₀⟦X⟧) = X; simp)
  have h' : (coeffFrobenius σ hσ ^ n) (coordinate K₀) = coordinate K₀ := by
    rw [RingHom.coe_pow, Function.iterate_fixed h]
  rw [← ι.twist_comp, h']

/-- The polar condition allows a pole of order `j` along `Fil^j`: `P_n^{-j} ⊗ y` lies in the
lattice for `y ∈ Fil^j(D_K)`.
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
theorem LaurentExpansion.zpow_smul_mem_lattice {n : ℕ} (ι : LaurentExpansion σ hσ p E D π n)
    (j : ℤ) (y : K ⊗[K₀] V) (hy : y ∈ D.fil j) :
    (((IsLocalization.map_units (Localization.Away P[n])
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers P[n])).unit ^ (-j) : _ˣ) : _) •
      LinearMap.rTensor V ((IsScalarTower.toAlgHom K₀ Ô[n] _).comp ι.coeffField).toLinearMap y ∈
      ι.lattice :=
  Submodule.subset_span ⟨j, y, hy, rfl⟩

/-- `Fil^0` imposes no pole condition: `(κ ⊗ 1)(y)` lies in the lattice for `y ∈ Fil^0(D_K)`.
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
theorem LaurentExpansion.rTensor_mem_lattice {n : ℕ} (ι : LaurentExpansion σ hσ p E D π n)
    (y : K ⊗[K₀] V) (hy : y ∈ D.fil 0) :
    LinearMap.rTensor V ((IsScalarTower.toAlgHom K₀ Ô[n] _).comp ι.coeffField).toLinearMap y ∈
      ι.lattice :=
  Submodule.subset_span ⟨0, y, hy, by simp⟩

private theorem val_unit_zpow_eq_algebraMap_pow {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {a : A} (h : IsUnit (algebraMap A B a)) {j : ℤ} {k : ℕ} (hk : -j = k) :
    ((h.unit ^ (-j) : Bˣ) : B) = algebraMap A B (a ^ k) := by
  rw [hk, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]

private theorem rTensor_mem_span_one_tmul {R A B C W : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra B C]
    [IsScalarTower R B C] [AddCommGroup W] [Module R W] (f : A →ₐ[R] B) (y : A ⊗[R] W) :
    LinearMap.rTensor W ((IsScalarTower.toAlgHom R B C).comp f).toLinearMap y ∈
      Submodule.span B (Set.range fun w : W => (1 : C) ⊗ₜ[R] w) := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a w =>
    have h : f a • ((1 : C) ⊗ₜ[R] w) = algebraMap B C (f a) ⊗ₜ[R] w := by
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom', ← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- For `j ≤ 0` the unit `a^{-j}` of `L = A[1/a]` is `algebraMap (a^{-j})`, so its action on an
`A`-module `M` over `L` preserves every `A`-submodule. -/
private theorem val_unit_zpow_smul_mem {A L M : Type*} [CommRing A] [CommRing L] [Algebra A L]
    [AddCommGroup M] [Module A M] [Module L M] [IsScalarTower A L M] (S : Submodule A M) {a : A}
    (h : IsUnit (algebraMap A L a)) {j : ℤ} (hj : j ≤ 0) {w : M} (hw : w ∈ S) :
    ((h.unit ^ (-j) : Lˣ) : L) • w ∈ S := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -j = k := ⟨(-j).toNat, by omega⟩
  rw [val_unit_zpow_eq_algebraMap_pow h hk, algebraMap_smul]
  exact S.smul_mem _ hw

/-- Any scalar multiple of the image of `0` lies in every submodule. -/
private theorem smul_map_mem_of_eq_zero {R A L M N : Type*} [CommSemiring R] [Semiring A]
    [Semiring L] [AddCommGroup M] [Module A M] [Module L M] [Module R M] [AddCommGroup N]
    [Module R N] (S : Submodule A M) (c : L) (f : N →ₗ[R] M) {y : N} (hy : y = 0) :
    c • f y ∈ S := by
  rw [hy, map_zero, smul_zero]
  exact zero_mem S

/-- The generator `P_n^{-j} ⊗ (κ ⊗ 1)(y)` of the lattice, for `j ≤ 0`, lies in `Ô_n · (1 ⊗ D)`. -/
private theorem LaurentExpansion.gen_mem_span_of_nonpos {n : ℕ}
    (ι : LaurentExpansion σ hσ p E D π n) {j : ℤ} (hj : j ≤ 0) (y : K ⊗[K₀] V) :
    (((IsLocalization.map_units (Localization.Away P[n])
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers P[n])).unit ^ (-j) : _ˣ) : _) •
      LinearMap.rTensor V ((IsScalarTower.toAlgHom K₀ Ô[n] _).comp ι.coeffField).toLinearMap y ∈
      Submodule.span Ô[n] (Set.range fun v : V => (1 : Localization.Away P[n]) ⊗ₜ[K₀] v) :=
  val_unit_zpow_smul_mem (A := Ô[n]) (L := Localization.Away P[n])
    (M := Localization.Away P[n] ⊗[K₀] V) _ _ hj (rTensor_mem_span_one_tmul ι.coeffField y)

/-- The generator `P_n^{-j} ⊗ (κ ⊗ 1)(y)` of the lattice, for `j ≥ 1` and `Fil^1 = 0`, is `0`. -/
private theorem LaurentExpansion.gen_mem_span_of_pos {n : ℕ}
    (ι : LaurentExpansion σ hσ p E D π n) (h1 : D.fil 1 = ⊥) {j : ℤ} (hj : ¬j ≤ 0)
    {y : K ⊗[K₀] V} (hy : y ∈ D.fil j) :
    (((IsLocalization.map_units (Localization.Away P[n])
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers P[n])).unit ^ (-j) : _ˣ) : _) •
      LinearMap.rTensor V ((IsScalarTower.toAlgHom K₀ Ô[n] _).comp ι.coeffField).toLinearMap y ∈
      Submodule.span Ô[n] (Set.range fun v : V => (1 : Localization.Away P[n]) ⊗ₜ[K₀] v) := by
  have hle := D.fil_antitone (by omega : (1 : ℤ) ≤ j)
  rw [h1, le_bot_iff] at hle
  rw [hle, Submodule.mem_bot] at hy
  exact smul_map_mem_of_eq_zero (A := Ô[n]) (L := Localization.Away P[n])
    (M := Localization.Away P[n] ⊗[K₀] V) _ _ _ hy

/-- The pole order is `j` along `Fil^j`, with the right sign: if `Fil^1 = 0` (e.g. `D` effective
with all Hodge–Tate weights `0`), the lattice has no poles at `x_n`. It lies in the image
`Ô_n · (1 ⊗ D)` of `Ô_n ⊗_{K₀} D`, since `Fil^j = 0` for `j ≥ 1` and `P_n^{-j} ∈ Ô_n` for `j ≤ 0`.
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
theorem LaurentExpansion.lattice_le_span_one_tmul {n : ℕ} (ι : LaurentExpansion σ hσ p E D π n)
    (h1 : D.fil 1 = ⊥) : ι.lattice ≤
      Submodule.span Ô[n] (Set.range fun v : V => (1 : Localization.Away P[n]) ⊗ₜ[K₀] v) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, y, hy, rfl⟩
  by_cases hj : j ≤ 0
  · exact LaurentExpansion.gen_mem_span_of_nonpos σ hσ p E ι hj y
  · exact LaurentExpansion.gen_mem_span_of_pos σ hσ p E ι h1 hj hy

private theorem coeffFrobenius_surjective (hσb : Function.Bijective σ) :
    Function.Surjective (coeffFrobenius σ hσ) := by
  let τ := (RingEquiv.ofBijective σ hσb).symm.toRingHom
  have hστ (a : K₀) : σ (τ a) = a := (RingEquiv.ofBijective σ hσb).apply_symm_apply a
  have hτ (a : K₀) : ‖τ a‖ = ‖a‖ := by rw [← hσ (τ a), hστ]
  refine fun g => ⟨coeffFrobenius τ hτ g, Subtype.ext ?_⟩
  change map σ (map τ (g : K₀⟦X⟧)) = g
  ext n
  rw [coeff_map, coeff_map, hστ]

/-- Uniqueness: for `σ` bijective, the law `ψ ∘ φ_W^n = loc` determines the twist `ψ` of `ι_n`.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
theorem LaurentExpansion.twist_eq (hσb : Function.Bijective σ) {n : ℕ}
    (ι ι' : LaurentExpansion σ hσ p E D π n) : ι.twist = ι'.twist :=
  RingHom.ext fun g => by
    obtain ⟨f, rfl⟩ : ∃ f, (coeffFrobenius σ hσ ^ n) f = g := by
      rw [RingHom.coe_pow]
      exact (coeffFrobenius_surjective σ hσ hσb).iterate n g
    rw [ι.twist_comp, ι'.twist_comp]

/-- Uniqueness: for `σ` and `φ_D` bijective, the laws determine `ι_n` on `𝒪 ⊗ D`.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
theorem LaurentExpansion.toFun_smul_tmul_eq (hσb : Function.Bijective σ)
    (hφ : Function.Bijective D.phi) {n : ℕ} (ι ι' : LaurentExpansion σ hσ p E D π n) (f : 𝒪)
    (d : V) : ι.toFun (f • (1 ⊗ₜ d)) = ι'.toFun (f • (1 ⊗ₜ d)) := by
  obtain ⟨d', rfl⟩ := (hφ.2.iterate n) d
  rw [ι.map_smul, ι'.map_smul, ι.map_tmul, ι'.map_tmul,
    LaurentExpansion.twist_eq σ hσ p E hσb ι ι']

/-- Degenerate case: for `D = 0` any two Laurent expansions `ι_n` agree.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
theorem LaurentExpansion.toFun_eq_of_subsingleton [Subsingleton V] {n : ℕ}
    (ι ι' : LaurentExpansion σ hσ p E D π n) : ι.toFun = ι'.toFun :=
  AddMonoidHom.ext fun _ =>
    (tensor_eq_zero_of_subsingleton _).trans (tensor_eq_zero_of_subsingleton _).symm

/-- For effective `D` (`Fil^0 = D_K`) with `φ_D` bijective, `𝒪 ⊗ D ⊆ M(D)`.
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
theorem algebraMap_tmul_mem_bergerModule (hφ : Function.Bijective D.phi) (hfil : D.fil 0 = ⊤)
    (ι : ∀ n, LaurentExpansion σ hσ p E D π n) (hN : D.monodromy = 0) (f : 𝒪) (d : V) :
    algebraMap 𝒪 (Localization.Away (lambda σ hσ p E)) f ⊗ₜ[K₀] d ∈
      bergerModule σ hσ p E D π ι hN := by
  have h : algebraMap 𝒪 (Localization.Away (lambda σ hσ p E)) f ⊗ₜ[K₀] d =
      f • ((1 : Localization.Away (lambda σ hσ p E)) ⊗ₜ[K₀] d) := by
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  rw [h]
  refine Submodule.smul_mem _ f fun n => ?_
  obtain ⟨d', rfl⟩ := (hφ.2.iterate n) d
  rw [(ι n).map_tmul]
  have := LaurentExpansion.rTensor_mem_lattice σ hσ p E (ι n) ((1 : K) ⊗ₜ d')
    (by rw [hfil]; trivial)
  rwa [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at this

/-- Degenerate case: for `D = 0`, `M(D)` is everything (`= 0`).
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
theorem bergerModule_eq_top [Subsingleton V] (ι : ∀ n, LaurentExpansion σ hσ p E D π n)
    (hN : D.monodromy = 0) : bergerModule σ hσ p E D π ι hN = ⊤ :=
  eq_top_iff.2 fun δ _ n => by
    rw [tensor_eq_zero_of_subsingleton δ, map_zero]
    exact zero_mem _

/-- `φ_{M(D)} = φ_𝒪 ⊗ φ_D` on pure tensors `f ⊗ d`.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
theorem BergerObject.ambientPhi_smul_tmul {ι : ∀ n, LaurentExpansion σ hσ p E D π n}
    {hN : D.monodromy = 0} (B : BergerObject σ hσ p E D π ι hN) (f : 𝒪) (d : V) :
    B.ambientPhi (f • (1 ⊗ₜ d)) = frobenius σ hσ p f • (1 ⊗ₜ D.phi d) := by
  rw [B.ambientPhi_smul, B.ambientPhi_tmul]

/-- `N_∇^{M(D)} = N_∇ ⊗ 1` on pure tensors `f ⊗ d`.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
theorem BergerObject.ambientN_smul_tmul {ι : ∀ n, LaurentExpansion σ hσ p E D π n}
    {hN : D.monodromy = 0} (B : BergerObject σ hσ p E D π ι hN) (f g : 𝒪)
    (hg : (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f) (d : V) :
    B.ambientN (f • (1 ⊗ₜ d)) = g • (1 ⊗ₜ d) := by
  rw [B.ambientN_smul f g hg, B.ambientN_tmul, smul_zero, add_zero]

private theorem smul_mk'_tmul (f : 𝒪) (s : Submonoid.powers (lambda σ hσ p E)) (d : V) :
    (s : 𝒪) • (IsLocalization.mk' (Localization.Away (lambda σ hσ p E)) f s ⊗ₜ[K₀] d) =
      f • ((1 : Localization.Away (lambda σ hσ p E)) ⊗ₜ[K₀] d) := by
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
    IsLocalization.mk'_spec', mul_one]

/-- Uniqueness: given `φ_𝒪(λ)` invertible in `𝒪[1/λ]` ((10.1.2)), the laws of `φ_𝒪 ⊗ φ_D`
determine it.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
theorem BergerObject.ambientPhi_eq {ι : ∀ n, LaurentExpansion σ hσ p E D π n}
    {hN : D.monodromy = 0} (hlam : IsUnit (algebraMap 𝒪 (Localization.Away (lambda σ hσ p E))
      (frobenius σ hσ p (lambda σ hσ p E)))) (B B' : BergerObject σ hσ p E D π ι hN) :
    B.ambientPhi = B'.ambientPhi := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul y d =>
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (lambda σ hσ p E)) y
    obtain ⟨k, hk⟩ := s.2
    have h1 := B.ambientPhi_smul (s : 𝒪) (IsLocalization.mk' _ f s ⊗ₜ d)
    have h2 := B'.ambientPhi_smul (s : 𝒪) (IsLocalization.mk' _ f s ⊗ₜ d)
    rw [smul_mk'_tmul, B.ambientPhi_smul, B.ambientPhi_tmul] at h1
    rw [smul_mk'_tmul, B'.ambientPhi_smul, B'.ambientPhi_tmul] at h2
    have h := h1.symm.trans h2
    rw [← algebraMap_smul (Localization.Away (lambda σ hσ p E)) (frobenius σ hσ p (s : 𝒪))
        (B.ambientPhi _),
      ← algebraMap_smul (Localization.Away (lambda σ hσ p E)) (frobenius σ hσ p (s : 𝒪))
        (B'.ambientPhi _)] at h
    have hs : IsUnit (algebraMap 𝒪 (Localization.Away (lambda σ hσ p E))
        (frobenius σ hσ p (s : 𝒪))) := by
      rw [← hk, map_pow, map_pow]
      exact hlam.pow k
    exact hs.smul_left_cancel.1 h

/-- Uniqueness: given `N_∇(𝒪) ⊆ 𝒪`, the laws of `N_∇ ⊗ 1` determine it.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
theorem BergerObject.ambientN_eq {ι : ∀ n, LaurentExpansion σ hσ p E D π n}
    {hN : D.monodromy = 0}
    (hN' : ∀ f : 𝒪, ∃ g : 𝒪, (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f)
    (B B' : BergerObject σ hσ p E D π ι hN) : B.ambientN = B'.ambientN := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul y d =>
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (lambda σ hσ p E)) y
    obtain ⟨gs, hgs⟩ := hN' s
    obtain ⟨gf, hgf⟩ := hN' f
    have h1 := B.ambientN_smul _ _ hgs (IsLocalization.mk' _ f s ⊗ₜ d)
    have h2 := B'.ambientN_smul _ _ hgs (IsLocalization.mk' _ f s ⊗ₜ d)
    rw [smul_mk'_tmul, B.ambientN_smul _ _ hgf, B.ambientN_tmul, smul_zero, add_zero] at h1
    rw [smul_mk'_tmul, B'.ambientN_smul _ _ hgf, B'.ambientN_tmul, smul_zero, add_zero] at h2
    have h := add_left_cancel (h1.symm.trans h2)
    rw [← algebraMap_smul (Localization.Away (lambda σ hσ p E)) (s : 𝒪) (B.ambientN _),
      ← algebraMap_smul (Localization.Away (lambda σ hσ p E)) (s : 𝒪) (B'.ambientN _)] at h
    exact (IsLocalization.map_units (Localization.Away (lambda σ hσ p E)) s).smul_left_cancel.1 h

/-- Degenerate case: for `D = 0` the object `M(D)` is zero.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
theorem BergerObject.subsingleton_carrier [Subsingleton V]
    {ι : ∀ n, LaurentExpansion σ hσ p E D π n} {hN : D.monodromy = 0}
    (B : BergerObject σ hσ p E D π ι hN) : Subsingleton B.obj.toPhiModule.carrier :=
  ⟨fun _ _ => B.equiv.injective (Subtype.ext ((tensor_eq_zero_of_subsingleton _).trans
    (tensor_eq_zero_of_subsingleton _).symm))⟩

end Lambda

variable {M : PhiModule σ hσ p E} {R : Type u} [CommRing R] [Algebra K₀ R]
  [Algebra (openUnitDiscAlgebra K₀) R] [IsScalarTower K₀ (openUnitDiscAlgebra K₀) R]

/-- The filtration is effective: `Fil^0 = D(M)_K`.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
theorem ComparisonMap.Pinned.fil_zero (ξ : ComparisonMap.Pinned σ hσ p E M R) :
    ξ.fil 0 = ⊤ := by
  rw [ComparisonMap.Pinned.fil, Int.toNat_zero, pow_zero, Ideal.one_eq_top, Submodule.top_smul,
    Submodule.comap_top, Submodule.restrictScalars_top, Submodule.map_top,
    LinearMap.range_eq_top.2 (LinearMap.rTensor_surjective _
      (Ideal.Quotient.mkₐ_surjective K₀ _)), Submodule.top_coe, Submodule.span_univ]

/-- The filtration is decreasing.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
theorem ComparisonMap.Pinned.fil_antitone (ξ : ComparisonMap.Pinned σ hσ p E M R) :
    Antitone fun i : ℤ => ξ.fil i :=
  fun _ _ hij => Submodule.span_mono (SetLike.coe_mono (Submodule.map_mono (Submodule.comap_mono
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Int.toNat_le_toNat hij))))))

/-- The `E`-height bounds the filtration: `Fil^{h+1} = 0` for `h` the `E`-height of `M`. Since
`E^h M ⊆ 𝒪 · φ_M(M)`, `E^{h+1} (R ⊗ M) ⊆ E · im ξ`, so by injectivity
`ξ⁻¹(E^{h+1} (R ⊗ M)) ⊆ E (R ⊗ D(M))`, which vanishes mod `E`. For a zero object (`h = 0`) this is
the degenerate case `Fil^1 = 0`.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
theorem ComparisonMap.Pinned.fil_eHeight_add_one (ξ : ComparisonMap.Pinned σ hσ p E M R) :
    ξ.fil ((M.eHeight : ℤ) + 1) = ⊥ := by
  set e := algebraMap 𝒪 R (Polynomial.aeval (coordinate K₀) E) with he
  have hspan : ∀ m' ∈ Submodule.span 𝒪 (Set.range M.phi), (1 : R) ⊗ₜ[𝒪] m' ∈
      Submodule.span R (Set.range fun m => (1 : R) ⊗ₜ[𝒪] M.phi m) := fun m' hm' => by
    induction hm' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact Submodule.subset_span ⟨m, rfl⟩
    | zero => rw [tmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← mul_one (algebraMap 𝒪 R a),
        ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ hx
  have hrange : ∀ y : R ⊗[𝒪] M.carrier, e ^ M.eHeight • y ∈ LinearMap.range ξ.toLinearMap :=
    fun y => by
    rw [ξ.range_eq]
    induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero]; exact zero_mem _
    | tmul r m =>
      rw [TensorProduct.smul_tmul', he, ← map_pow, smul_eq_mul, ← Algebra.smul_def,
        TensorProduct.smul_tmul,
        ← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (hspan _ (PhiModule.pow_eHeight_smul_mem σ hσ p E M m))
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
  have key : ∀ y ∈ (Ideal.span {e ^ (M.eHeight + 1)} • ⊤ : Submodule R (R ⊗[𝒪] M.carrier)),
      ∃ z, y = ξ.toLinearMap (e • z) := fun y hy => by
    refine Submodule.smul_induction_on hy (fun r hr y _ => ?_)
      fun a b ⟨za, ha⟩ ⟨zb, hb⟩ => ⟨za + zb, by rw [smul_add, map_add, ha, hb]⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    obtain ⟨w, hw⟩ := hrange y
    refine ⟨c • w, ?_⟩
    rw [map_smul, map_smul, hw, smul_smul, smul_smul, pow_succ]
    congr 1
    ring
  rw [ComparisonMap.Pinned.fil, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Submodule.mem_comap,
    show ((M.eHeight : ℤ) + 1).toNat = M.eHeight + 1 by omega, Ideal.span_singleton_pow] at hx
  obtain ⟨z, hz⟩ := key _ hx
  rw [ξ.injective hz]
  clear hz hx
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero]
  | tmul r d =>
    rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), zero_tmul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]

/-- Degenerate case: the pinned `ξ` of the zero object over `R = 𝒪`, with `φ_R = φ_𝒪`.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
def pinnedComparisonMapZero : ComparisonMap.Pinned σ hσ p E (phiModuleZero σ hσ p E) 𝒪 :=
  haveI : Subsingleton (fiber σ hσ p E (phiModuleZero σ hσ p E)) :=
    subsingleton_fiber σ hσ p E (phiModuleZero σ hσ p E)
  haveI : Subsingleton (phiModuleZero σ hσ p E).carrier := inferInstanceAs (Subsingleton PUnit)
  { toLinearMap := 0
    injective := fun x y _ => (tensor_eq_zero_of_subsingleton x).trans
      (tensor_eq_zero_of_subsingleton y).symm
    range_eq := by
      rw [LinearMap.range_zero, eq_comm, Submodule.span_eq_bot]
      rintro _ ⟨m, rfl⟩
      exact tensor_eq_zero_of_subsingleton _
    phiR := frobenius σ hσ p
    phiR_algebraMap := fun _ => rfl
    phiFiber := 0
    phiFiber_tmul := fun _ _ => (tensor_eq_zero_of_subsingleton _).symm
    phiTensor := 0
    phiTensor_tmul := fun _ _ => (tensor_eq_zero_of_subsingleton _).symm
    map_phi := fun _ => (tensor_eq_zero_of_subsingleton _).trans
      (tensor_eq_zero_of_subsingleton _).symm
    tmul_mk_sub_mem := fun _ => by
      rw [tensor_eq_zero_of_subsingleton (_ - _)]
      exact zero_mem _ }

/-- `σ = id` is isometric on `ℚ_2`. -/
theorem hσ_id_padic : ∀ a : ℚ_[2], ‖RingHom.id ℚ_[2] a‖ = ‖a‖ := fun _ => rfl

/-- For `E = 1`, `λ = 1 ∈ 𝒪`. -/
instance fact_lambdaSeries_one_mem :
    Fact (lambdaSeries (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1) ∈
      openUnitDiscAlgebra ℚ_[2]) :=
  ⟨by rw [lambdaSeries_C _ _ _ one_ne_zero]; exact one_mem _⟩

/-- `Gal(K/K₀)` is trivial for `K = K₀`. -/
theorem hG_padic : ∀ (g : ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) (a : ℚ_[2]),
    algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a := fun _ _ => rfl

/-- Degenerate case: the zero filtered `(φ, N)`-module over `K = K₀ = ℚ_2`. -/
def zeroFilteredPhiNModule :
    FilteredPhiNModule 2 (RingHom.id ℚ_[2]) (ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) ℚ_[2] hG_padic PUnit.{1} :=
  FilteredPhiNModule.mkTrivial 0 (fun _ _ _ => Subsingleton.elim _ _) 0
    (fun _ => Subsingleton.elim _ _) (fun _ => ⊥) (fun _ _ _ => le_rfl)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Degenerate case: `ι_n` for `E = 1` and `D = 0`.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
def laurentExpansion_degenerate (n : ℕ) :
    LaurentExpansion (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1) zeroFilteredPhiNModule
      (2 : ℚ_[2]) n where
  twist := algebraMap _ _
  twist_comp f := by
    rw [RingHom.coe_pow, Function.iterate_fixed (f := coeffFrobenius (RingHom.id ℚ_[2]) _)
      (x := f) rfl n]
  coeffField := Algebra.ofId _ _
  coeffField_sub_mem := by simp
  toFun := 0
  map_smul _ _ := Subsingleton.elim _ _
  map_tmul _ := Subsingleton.elim _ _

/-- Degenerate case: `ι_n` exists at every `x_n` for `E = 1` and `D = 0`.
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
theorem nonempty_laurentExpansion_degenerate (n : ℕ) :
    Nonempty (LaurentExpansion (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1)
      zeroFilteredPhiNModule (2 : ℚ_[2]) n) :=
  ⟨laurentExpansion_degenerate n⟩

/-- Degenerate case: the zero object of `Mod^{φ,N_∇}_{/𝒪}` over `ℚ_2` for `E = 1`. -/
abbrev phiNablaModuleZeroPadic :
    PhiNablaModule (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1) where
  toPhiModule := phiModuleZero _ _ _ _
  monodromy := 0
  monodromy_smul := fun _ _ _ _ => Subsingleton.elim _ _
  monodromy_phi := fun _ => Subsingleton.elim _ _

/-- Degenerate case: Berger's `M(D)` as an object of `Mod^{φ,N_∇}_{/𝒪}` for `E = 1` and `D = 0`:
the zero module.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
def bergerObject_degenerate :
    BergerObject (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1) zeroFilteredPhiNModule
      (2 : ℚ_[2]) laurentExpansion_degenerate (LinearMap.ext fun _ => Subsingleton.elim _ _) :=
  haveI hT : Subsingleton (Localization.Away (lambda (RingHom.id ℚ_[2]) hσ_id_padic 2
      (Polynomial.C 1)) ⊗[ℚ_[2]] PUnit.{1}) :=
    ⟨fun a b => (tensor_eq_zero_of_subsingleton a).trans (tensor_eq_zero_of_subsingleton b).symm⟩
  haveI : Subsingleton (bergerModule (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1)
      zeroFilteredPhiNModule (2 : ℚ_[2]) laurentExpansion_degenerate
      (LinearMap.ext fun _ => Subsingleton.elim _ _)) :=
    ⟨fun _ _ => Subtype.ext (hT.elim _ _)⟩
  letI : AddCommMonoid (bergerModule (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1)
      zeroFilteredPhiNModule (2 : ℚ_[2]) laurentExpansion_degenerate
      (LinearMap.ext fun _ => Subsingleton.elim _ _)) := Submodule.addCommMonoid _
  letI : Module (openUnitDiscAlgebra ℚ_[2]) (bergerModule (RingHom.id ℚ_[2]) hσ_id_padic 2
      (Polynomial.C 1) zeroFilteredPhiNModule (2 : ℚ_[2]) laurentExpansion_degenerate
      (LinearMap.ext fun _ => Subsingleton.elim _ _)) := Submodule.module _
  { obj := phiNablaModuleZeroPadic
    equiv := LinearEquiv.ofSubsingleton _ _
    ambientPhi := 0
    ambientPhi_smul _ _ := hT.elim _ _
    ambientPhi_tmul _ := hT.elim _ _
    ambientN := 0
    ambientN_smul _ _ _ _ := hT.elim _ _
    ambientN_tmul _ := hT.elim _ _
    equiv_phi _ := hT.elim _ _
    equiv_monodromy _ := hT.elim _ _ }

/-- Degenerate case: `M(D)` exists as an object of `Mod^{φ,N_∇}_{/𝒪}` for `E = 1` and `D = 0`.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
theorem nonempty_bergerObject_degenerate :
    Nonempty (BergerObject (RingHom.id ℚ_[2]) hσ_id_padic 2 (Polynomial.C 1)
      zeroFilteredPhiNModule (2 : ℚ_[2]) laurentExpansion_degenerate
      (LinearMap.ext fun _ => Subsingleton.elim _ _)) :=
  ⟨bergerObject_degenerate⟩

end PowerSeries.openUnitDiscAlgebra
