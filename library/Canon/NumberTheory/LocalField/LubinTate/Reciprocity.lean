import Canon.NumberTheory.LocalField.LubinTate

noncomputable section

open scoped NNReal

namespace FormalAModule

variable {A : Type*} [CommRing A]

/-- The twist `γ*F` of a formal `A`-module `F` over `A` by a ring automorphism `σ = γ|_A` of
`A`: `σ` applied to every coefficient of `F(X, Y)`, and `[a]_{γ*F}(X) = σ_*[σ⁻¹ a]_F(X)`, so
that `[σ a]_{γ*F} = σ_*[a]_F`. For a Lubin–Tate module `F_e` this is `F_{γ*e}`.
See more: Hazewinkel, Formal Groups and Applications, (32.4.4).
Catalogue: ht-con-twisted-formal-a-modules-fe-x-y-and-the-induced-homomorphism. -/
def twist (M : FormalAModule A A) (σ : A ≃+* A) : FormalAModule A A where
  law := (FormalGroup.FGL.baseChange (σ : A →+* A)).obj M.law
  smul a := PowerSeries.map (σ : A →+* A) (M.smul (σ.symm a))
  constantCoeff_smul a := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, M.constantCoeff_smul, map_zero]
  smul_map_add a := by
    change (PowerSeries.map _ _).subst (MvPowerSeries.map _ _) = (MvPowerSeries.map _ _).subst _
    rw [← PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero
      M.law.toFormalGroup.zero_constantCoeff), M.smul_map_add, MvPowerSeries.map_subst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ PowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.constantCoeff_X i) _ (M.constantCoeff_smul _))]
    congr 1
    funext i
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X]
  smul_add a b := by
    change MvPowerSeries.map _ _ = (MvPowerSeries.map _ _).subst _
    rw [map_add σ.symm a b, M.smul_add, MvPowerSeries.map_subst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i; exacts [M.constantCoeff_smul _, M.constantCoeff_smul _])]
    congr 1
    funext i
    fin_cases i <;> rfl
  smul_mul a b := by
    rw [map_mul σ.symm a b, M.smul_mul]
    exact PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
      (M.constantCoeff_smul _)) _
  smul_one := by rw [map_one σ.symm, M.smul_one, PowerSeries.map_X]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_map, M.coeff_one_smul, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_self_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

/-- The homomorphism `α_γ(X) : γ*F_e → F_e` of formal `A(L)`-modules over `R = A(L_∞)`
(coefficients of both laws mapped to `R`) attached to `γ ∈ Γ`, given by `σ = γ|_{A(L)}`, by
its action `g` on `𝒪[Ω]` (`g|_{A(L)} = σ`), and by `ξ = ε⁻¹(1)` for the fixed isomorphism
`ε : T_e ≅ A(L)`; `ξ` is a point of `T_e` with `ξ_1 ≠ 0`. `A(L) → R → 𝒪[Ω]` is a scalar tower
(`R ⊆ 𝒪[Ω]`), so `α_γ`, `ξ` and `g|_{A(L)}` see one `A(L)`-structure on `𝒪[Ω]`. On Tate
modules `α_γ` induces `t_γ ∘ γ⁻¹`, where `t_γ = ε⁻¹ ∘ γ ∘ ε` fixes `ξ`: that is,
`α_γ(g ξ_m) = ξ_m` for every `m`. By (32.4.3) such an `α_γ` exists and is unique (a statement).
See more: Hazewinkel, Formal Groups and Applications, (32.4.4).
Catalogue: ht-con-twisted-formal-a-modules-fe-x-y-and-the-induced-homomorphism. -/
structure TwistComparison (M : FormalAModule A A) (ϖ : A) (σ : A ≃+* A) (R : Type*) [CommRing R]
    [Algebra A R] (Ω : Type*) [Field Ω] [Valued Ω ℝ≥0] [Algebra A (Valued.integer Ω)]
    [Algebra R (Valued.integer Ω)] [IsScalarTower A R (Valued.integer Ω)]
    (g : Valued.integer Ω ≃+* Valued.integer Ω) (ξ : ℕ → M.law.toFormalGroup.Points Ω) extends
    FormalGroup.Hom ((M.twist σ).law.toFormalGroup.map (algebraMap A R))
      (M.law.toFormalGroup.map (algebraMap A R)) where
  /-- `α_γ([a]_{γ*F}(X)) = [a]_e(α_γ(X))`. -/
  map_smul (a : A) : toPowerSeries.subst (PowerSeries.map (algebraMap A R) ((M.twist σ).smul a)) =
    (PowerSeries.map (algebraMap A R) (M.smul a)).subst toPowerSeries
  /-- `g` extends `σ`: `g(a) = σ(a)` for `a ∈ A(L)`. -/
  map_algebraMap (a : A) : g (algebraMap A _ a) = algebraMap A _ (σ a)
  /-- `ξ` is a point of `T_e`. -/
  mem_tateModule : ξ ∈ M.piTateModule Ω ϖ
  /-- `ξ` is primitive: `ξ_1 ≠ 0`, so `ξ` generates `T_e` and `ε` is an isomorphism. -/
  primitive : (ξ 1).val ≠ 0
  /-- `α_γ(g ξ_m) = ξ_m`: `α_γ` induces `t_γ ∘ γ⁻¹` on Tate modules. -/
  apply_map_xi (m : ℕ) : PowerSeries.eval₂ (RingHom.id _) (g (ξ m).val)
    (PowerSeries.map (algebraMap R (Valued.integer Ω)) toPowerSeries) = (ξ m).val

variable {M : FormalAModule A A} {ϖ : A} {σ : A ≃+* A} {R : Type*} [CommRing R] [Algebra A R]
  {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [Algebra A (Valued.integer Ω)]
  [Algebra R (Valued.integer Ω)] [IsScalarTower A R (Valued.integer Ω)]
  {g : Valued.integer Ω ≃+* Valued.integer Ω} {ξ : ℕ → M.law.toFormalGroup.Points Ω}

/-- The Šafarevič map at `γ`, `s(γ) = ω_γ(X^{q^{v(γ)}})`: `ω_γ` is `α_γ` reduced along
`red : R → k` (`k` the residue field of `A(L_∞)`), composed on the right with the Frobenius
power `X^{q^v}` (`q = #k(K)`, `v = v(γ) ≥ 0` the exponent with `g(x) ≡ x^{q^v}` mod `m`). It is
an endomorphism of `F̄_e` over `k`, an element of the maximal order of `D_n(K)` by (23.1.6).
See more: Hazewinkel, Formal Groups and Applications, (32.4.7).
Catalogue: ht-con-safarevic-mapping. -/
def TwistComparison.safarevic (α : M.TwistComparison ϖ σ R Ω g ξ) {k : Type*} [CommRing k]
    (red : R →+* k) (q v : ℕ) : PowerSeries k :=
  (PowerSeries.map red α.toPowerSeries).subst (PowerSeries.X ^ q ^ v : PowerSeries k)

/-- The embedding `i : A(L) → End(F̄_e) ⊆ D_n(K)`, `i(a) = [a]_e(X)` reduced along
`red : A(L) → k` into the residue field `k` of `A(L_∞)`: an endomorphism of the reduced law
`F̄_e`. Its injectivity (21.8.19), its additivity and multiplicativity and its extension to
`L → D_n(K)` are statements.
See more: Hazewinkel, Formal Groups and Applications, (32.4.9).
Catalogue: ht-con-embedding-of-l-into-the-division-algebra-dn-k. -/
def reducedSMul (M : FormalAModule A A) {k : Type*} [CommRing k] (red : A →+* k) (a : A) :
    (M.law.toFormalGroup.map red).Hom (M.law.toFormalGroup.map red) where
  toPowerSeries := PowerSeries.map red (M.smul a)
  constantCoeff_eq_zero := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, M.constantCoeff_smul, map_zero]
  map_add := by
    change (PowerSeries.map red (M.smul a)).subst (MvPowerSeries.map red _) = _
    rw [← PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero
      M.law.toFormalGroup.zero_constantCoeff), M.smul_map_add, MvPowerSeries.map_subst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ PowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.constantCoeff_X i) _ (M.constantCoeff_smul _))]
    congr 1
    funext i
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X]

end FormalAModule
