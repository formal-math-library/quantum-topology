import Canon.NumberTheory.LocalField.Unramified
import Canon.NumberTheory.LocalField.BrauerGroup
import Canon.NumberTheory.ClassFieldTheory.HilbertSymbol
import Canon.Algebra.Central.CrossedProduct

noncomputable section

open CategoryTheory WithZero

/-- The continuous inhomogeneous cochain complex `C^•_cont(Gal(L/K), L^×)` of a Galois extension
`L/K` (Krull topology, `L^×` discrete); its `H²` is `H²(L/K) = galoisH2 K L`.
Original citation: Milne (2020), Class Field Theory, p. 99.
See more: Sharifi, Algebraic Number Theory, Definitions 8.2.7, 8.4.1; Notation 11.1.1, Definition
11.1.2; Stacks Project, chapter etale-cohomology; Weibel, The K-book, Chapter III, 6.10.
Catalogue: nt-con-invariant-map. -/
def galoisUnitsCochains (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    CochainComplex (ModuleCat ℤ) ℕ :=
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  haveI : DiscreteTopology (Rep.ofAlgebraAutOnUnits K L) := ⟨rfl⟩
  haveI : ∀ [SMul ℤ (Rep.ofAlgebraAutOnUnits K L)],
      ContinuousConstSMul ℤ (Rep.ofAlgebraAutOnUnits K L) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  ContinuousCohomology.inhomogeneousCochains (Rep.ofAlgebraAutOnUnits K L) (by
    refine continuous_prod_of_discrete_right.2 fun a => continuous_discrete_rng.2 fun b =>
      isOpen_iff_forall_mem_open.2 fun σ₀ hσ₀ => ⟨(σ₀⁻¹ * ·) ⁻¹' MulAction.stabilizer Gal(L/K)
        (((Additive.toMul : Additive Lˣ ≃ Lˣ) a : Lˣ) : L), fun σ hσ => ?_,
        (stabilizer_isOpen_of_isIntegral _).preimage (continuous_const.mul continuous_id),
        by simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe, one_mem]⟩
    set u := (Additive.toMul : Additive Lˣ ≃ Lˣ) a
    have h' : (σ₀⁻¹ * σ) (u : L) = u := hσ
    have h : σ (u : L) = σ₀ u := calc
      σ (u : L) = σ₀ ((σ₀⁻¹ * σ) u) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      _ = σ₀ u := by rw [h']
    have hσ₀' : (Rep.ofAlgebraAutOnUnits K L).ρ σ₀ a = b := hσ₀
    change (Rep.ofAlgebraAutOnUnits K L).ρ σ a = b
    rw [← hσ₀']
    change Additive.ofMul (σ • u) = Additive.ofMul (σ₀ • u)
    refine congrArg _ (Units.ext ?_)
    simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe]
    exact h)

namespace IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type) [Field L] [Algebra K L] [IsGalois K L]

open scoped Classical in
/-- The *invariant map* `inv_{L/K} : H²(L/K) → ℚ/ℤ` of an unramified (possibly infinite)
extension `L/K`, `ord_L = -log ∘ w`: the composite
`H²(G, L^×) ≅ H²(G, ℤ) ≅ H¹(G, ℚ/ℤ) = Hom_cts(G, ℚ/ℤ) → ℚ/ℤ` of `H²(ord_L)`, `δ⁻¹` and evaluation
at `Frob_{L/K}`. On a cocycle `φ` of the class: `ord_L ∘ φ = d c` with `c : G → ℚ` locally
constant, and `inv_{L/K}[φ] = c(Frob_{L/K}) mod ℤ`.
Original citation: Milne (2020), Class Field Theory, p. 99.
See more: Sharifi, Algebraic Number Theory, Definitions 8.2.7, 8.4.1; Notation 11.1.1, Definition
11.1.2; Stacks Project, chapter etale-cohomology; Weibel, The K-book, Chapter III, 6.10.
Catalogue: nt-con-invariant-map. -/
def unramifiedInvariant (w : Valuation L ℤᵐ⁰) (x : (galoisUnitsCochains K L).homology 2) :
    ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  if h : ∃ (z : (galoisUnitsCochains K L).cycles 2) (c : (L ≃ₐ[K] L) → ℚ), IsLocallyConstant c ∧
      (galoisUnitsCochains K L).homologyπ 2 z = x ∧ ∀ σ τ : L ≃ₐ[K] L,
        -((log (w ((Additive.toMul : Additive Lˣ ≃ Lˣ) ((show C(Fin 2 → L ≃ₐ[K] L,
          Rep.ofAlgebraAutOnUnits K L) from ((galoisUnitsCochains K L).iCycles 2).hom z)
            ![σ, τ]) : L)) : ℤ) : ℚ) = c τ - c (σ * τ) + c σ then
    (h.choose_spec.choose (frobenius K L) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
  else 0

variable {K} in
open scoped Classical in
/-- The *fundamental class* `u_{L/K} ∈ H²(L/K)` of a finite Galois extension `L/K` of local
fields (`inv_K` for the normalised valuation `v`): the element with
`inv_{L/K}(u_{L/K}) = inv_K(u_{L/K}) = 1/[L:K] mod ℤ`, i.e. `ζ(A)` for an algebra `A ∈ A(L/k)`
(central simple, `L ⊆ A`, `[A:K] = [L:K]²`) with `inv_K[A] = 1/[L:K]`.
Original citation: Milne (2020), Class Field Theory, p. 105.
See more: Sharifi, Algebraic Number Theory, Definition 10.1.6; Theorem 11.1.15.
Catalogue: nt-def-fundamental-class. -/
def fundamentalClass (v : Valuation K ℤᵐ⁰) : groupCohomology.H2 (Rep.ofAlgebraAutOnUnits K L) :=
  if h : ∃ A : CSA.WithMaximalSubfield.{0, 0, 0} K L, BrauerGroup.localInvariant v
      (Quotient.mk _ A.toCSA) = (((Module.finrank K L : ℚ)⁻¹ : ℚ) : ℚ ⧸ _) then
    h.choose.factorSetClass
  else 0

variable {K} [FiniteDimensional K L]

open scoped Classical in
/-- The isomorphism `Gal(L/K)^ab ≅ K^×/Nm_{L/K}(L^×)` of the case `r = -2` of Tate's theorem
(cup product with `u_{L/K}`), on `σ ∈ Gal(L/K)`: the class of `∏_{τ ∈ G} u(τ, σ) ∈ K^×` for a
2-cocycle `u` representing `u_{L/K}`.
Original citation: Milne (2020), Class Field Theory, p. 107.
See more: Sharifi, Algebraic Number Theory, Proposition 10.1.7; Definition 10.1.8 (with Theorem
11.1.15); Wedhorn, The local Langlands correspondence for GL(n) over p-adic fields,
arXiv:math/0011210, 1.1.2.
Catalogue: nt-def-local-artin-map-3. -/
def cupFundamentalClass (v : Valuation K ℤᵐ⁰) (σ : L ≃ₐ[K] L) :
    Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range :=
  if h : ∃ (z : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L)) (a : Kˣ),
      groupCohomology.H2π _ z = fundamentalClass L v ∧
      Units.map (algebraMap K L).toMonoidHom a =
        ∏ τ, (Additive.toMul : Additive Lˣ ≃ Lˣ) (z (τ, σ)) then
    (h.choose_spec.choose : Kˣ ⧸ _)
  else 1

open scoped Classical in
/-- The *local Artin map* (local reciprocity map) `φ_{L/K} = rec_{L/K} : K^×/Nm(L^×) → Gal(L/K)^ab`
of a finite Galois extension `L/K`: the inverse of the isomorphism `Gal(L/K)^ab ≅ K^×/Nm(L^×)`
(`cupFundamentalClass`); `1` off its image.
Original citation: Milne (2020), Class Field Theory, p. 107.
See more: Sharifi, Algebraic Number Theory, Proposition 10.1.7; Definition 10.1.8 (with Theorem
11.1.15); Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-local-artin-map-3. -/
def localArtinMap (v : Valuation K ℤᵐ⁰) (x : Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) :
    Abelianization (L ≃ₐ[K] L) :=
  if h : ∃ σ, cupFundamentalClass L v σ = x then Abelianization.of h.choose else 1

variable (K) in
open scoped Classical in
/-- The *local Artin map* `φ_K : K^× → Gal(K^ab/K)`, `K^ab ⊆ K^s` the maximal abelian extension:
the element whose restriction to every finite Galois (hence abelian) `E ⊆ K^ab` is
`φ_{E/K}(a)`; `1` if there is none.
Original citation: Milne (2020), Class Field Theory, p. 108.
See more: Sharifi, Algebraic Number Theory, Definitions 10.1.12, 11.2.1; Sutherland, 18.786 Number
theory II, Lecture 29, Theorem 29.1.
Catalogue: nt-con-local-artin-map. -/
def localArtinMapAbelian (Ks : Type) [Field Ks] [Algebra K Ks] (v : Valuation K ℤᵐ⁰) (a : Kˣ) :
    maximalAbelianSubextension K Ks ≃ₐ[K] maximalAbelianSubextension K Ks :=
  if h : ∃ σ : maximalAbelianSubextension K Ks ≃ₐ[K] maximalAbelianSubextension K Ks,
      ∀ (E : IntermediateField K (maximalAbelianSubextension K Ks)) [FiniteDimensional K E]
        [IsGalois K E], Abelianization.of (σ.restrictNormal E) = localArtinMap E v a then
    h.choose
  else 1

end IsNonarchimedeanLocalField

open scoped Classical in
/-- The *Kummer pairing* `(χ, b) = χ ∪ δ(b) ∈ H²(G, (K^s)^×)`, `G = Gal(K^s/K)`, of a character
`χ : G → ℤ/n` and `b ∈ K^×` (`n` prime to the characteristic): `δ(b)(τ) = τβ/β ∈ μ_n` for
`β^n = b` (Kummer sequence), and the class of the 2-cocycle `(σ, τ) ↦ (σ(τβ/β))^{χ(σ)}` with
values in `μ_n ⊆ (K^s)^×`.
Original citation: Milne (2020), Class Field Theory, §4.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group, §1.3.4, equation (1.5);
Sharifi, Algebraic Number Theory, Proposition 9.3.11.
Catalogue: nt-con-kummer-theory. -/
def kummerPairing (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    (n : ℕ) (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) (b : Kˣ) :
    (galoisUnitsCochains K Ks).homology 2 :=
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K Ks) := ⊥
  if h : ∃ (β : Ksˣ) (z : (galoisUnitsCochains K Ks).cycles 2),
      β ^ n = Units.map (algebraMap K Ks).toMonoidHom b ∧ ∀ σ τ : Ks ≃ₐ[K] Ks,
        (Additive.toMul : Additive Ksˣ ≃ Ksˣ) ((show C(Fin 2 → Ks ≃ₐ[K] Ks,
          Rep.ofAlgebraAutOnUnits K Ks) from ((galoisUnitsCochains K Ks).iCycles 2).hom z)
            ![σ, τ]) =
          (σ • (τ • β / β)) ^ (Multiplicative.toAdd (χ σ)).val then
    (galoisUnitsCochains K Ks).homologyπ 2 h.choose_spec.choose
  else 0

open scoped Classical in
/-- The *local `χ–b` pairing* `(χ, b) = inv_K(χ ∪ δ(b)) ∈ (1/n)ℤ/ℤ` of a local field `K`, `inv_K`
the local invariant of the normalised valuation `v`, through `H²(K^s/K) = lim H²(E/K) ≅ Br(K)`:
`inv_K[A]` for a finite Galois `E ⊆ K^s`, an algebra `A ∈ A(E/K)`, a 2-cocycle `z` of `ζ(A)` and
a cycle `z'` of `galoisUnitsCochains K Ks` with `z'(σ, τ) = z(σ|_E, τ|_E)` and
`[z'] = χ ∪ δ(b)` (`kummerPairing`); `0` if there is none.
Original citation: Milne (2020), Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory, Proposition 8.1.10 and §9.3.
Catalogue: nt-con-the-local-chi-b-pairing-via-the-invariant-map. -/
def IsNonarchimedeanLocalField.localKummerPairing {K Ks : Type} [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] (v : Valuation K ℤᵐ⁰) (n : ℕ)
    (χ : (Ks ≃ₐ[K] Ks) →* Multiplicative (ZMod n)) (b : Kˣ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K Ks) := ⊥
  if h : ∃ (E : IntermediateField K Ks) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (A : CSA.WithMaximalSubfield.{0, 0, 0} K E)
      (z : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E))
      (z' : (galoisUnitsCochains K Ks).cycles 2),
      groupCohomology.H2π _ z = A.factorSetClass ∧
      (∀ σ τ : Ks ≃ₐ[K] Ks, (((Additive.toMul : Additive Ksˣ ≃ Ksˣ)
          ((show C(Fin 2 → Ks ≃ₐ[K] Ks, Rep.ofAlgebraAutOnUnits K Ks) from
            ((galoisUnitsCochains K Ks).iCycles 2).hom z') ![σ, τ]) : Ksˣ) : Ks) =
        ((((Additive.toMul : Additive Eˣ ≃ Eˣ) (z (σ.restrictNormal E, τ.restrictNormal E)) :
          Eˣ) : E) : Ks)) ∧
      (galoisUnitsCochains K Ks).homologyπ 2 z' = kummerPairing K Ks n χ b then
    BrauerGroup.localInvariant v
      (Quotient.mk _ h.choose_spec.choose_spec.choose_spec.choose.toCSA)
  else 0
