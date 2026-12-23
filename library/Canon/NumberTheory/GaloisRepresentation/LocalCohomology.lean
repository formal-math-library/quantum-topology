import Canon.NumberTheory.GaloisCohomology.Selmer
import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Canon.NumberTheory.LocalField.RamificationFiltration.Upper
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Topology.Algebra.Ring.Ideal
import Mathlib.Topology.Instances.Matrix

noncomputable section

open ContinuousCohomology Matrix
open scoped Valued

set_option quotPrecheck false in
local notation "χ[" ℓ "]" => MonoidHom.comp (cyclotomicCharacter (PadicAlgCl ℓ) ℓ)
  ({ toFun σ := AlgEquiv.toRingEquiv σ, map_one' := RingEquiv.ext fun _ => rfl, map_mul' _ _ :=
    RingEquiv.ext fun _ => rfl } : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* (PadicAlgCl ℓ ≃+* PadicAlgCl ℓ))

set_option quotPrecheck false in
local notation "ξ[" h ";" z "](" σ ")" => (show C(Fin 1 → _, _) from
  ((inhomogeneousCochains _ h).iCycles 1).hom z) (fun _ => σ)
set_option quotPrecheck false in
local notation "π[" h "](" z ")" => ((inhomogeneousCochains _ h).homologyπ 1).hom z

namespace PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R]

/-- The Tate twist `R(1)` as an `R[I_ℓ]`-module: `R`, with `σ ∈ I_ℓ` acting by `χ(σ) ∈ ℤ_ℓ^×`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 64-65.
Catalogue: nt-def-extension-class-c-of-an-ordinary-representation. -/
abbrev inertiaTwist : Rep R (inertia ℓ) :=
  Rep.of ((Algebra.lmul R R).toRingHom.toMonoidHom.comp ((Units.coeHom R).comp
    ((Units.map (algebraMap ℤ_[ℓ] R).toMonoidHom).comp (MonoidHom.comp (χ[ℓ])
      (inertia ℓ).subtype))))

variable {ℓ R} [TopologicalSpace R] [IsTopologicalRing R]
  (hA : Continuous fun p : inertia ℓ × inertiaTwist ℓ R => (inertiaTwist ℓ R).ρ p.1 p.2)

open Classical in
/-- The extension class `c_ρ ∈ H¹(I_ℓ, R(1))` of an ordinary `ρ`, in a basis `g` with
`g⁻¹ρ(σ)g = (χ(σ), c(σ); 0, 1)` on `I_ℓ`: the class of `c` (`0` if `c` is no continuous cocycle).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 64-65.
Catalogue: nt-def-extension-class-c-of-an-ordinary-representation. -/
def extensionClass (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R) (g : GL (Fin 2) R)
    (_hg : ∀ σ ∈ inertia ℓ, (g⁻¹ * ρ σ * g).val 1 0 = 0 ∧
      (g⁻¹ * ρ σ * g).val 0 0 = algebraMap ℤ_[ℓ] R (χ[ℓ] σ) ∧ (g⁻¹ * ρ σ * g).val 1 1 = 1) :
    inhomogeneousCohomology (inertiaTwist ℓ R) hA 1 :=
  if h : ∃ z, ∀ σ : inertia ℓ, ξ[hA;z](σ) = (g⁻¹ * ρ σ * g).val 0 1 then π[hA](h.choose) else 0

/-- The valuation map `v : H¹(I_ℓ, R(1)) → H ⊗ R → R` (`H` the completion of `(ℚ̄_ℓ^{I_ℓ})^×`):
`R`-linear, the Kummer class `a`, `σ(x^{1/ℓⁿ}) = ζₙ^{a(σ)} x^{1/ℓⁿ}`, of `x` goes to `v_ℓ(x)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 65.
Catalogue: nt-def-valuation-map-v-on-h-1-i-r-1. -/
structure ValuationMap (ζ : ℕ → PadicAlgCl ℓ) (_hζ : ∀ n, IsPrimitiveRoot (ζ n) (ℓ ^ n))
    (_hζ' : ∀ n, ζ (n + 1) ^ ℓ = ζ n) where
  /-- The `R`-linear map `v`. -/
  toLinearMap : inhomogeneousCohomology (inertiaTwist ℓ R) hA 1 →ₗ[R] R
  /-- `v` sends the Kummer class of `x ∈ F^×` to its normalised valuation `v_ℓ(x) = m`. -/
  map_kummer (x : PadicAlgCl ℓ) (m : ℤ) (y : ℕ → PadicAlgCl ℓ) (a : inertia ℓ → ℤ_[ℓ])
    (z : (inhomogeneousCochains _ hA).cycles 1) : (∀ σ ∈ inertia ℓ, σ x = x) →
    addValuation ℓ x = ((m : ℝ) : WithTop ℝ) → y 0 = x → (∀ n, y (n + 1) ^ ℓ = y n) →
    (∀ (σ : inertia ℓ) (n : ℕ), (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (y n) =
      ζ n ^ (PadicInt.toZModPow n (a σ)).val * y n) →
    (∀ σ, ξ[hA;z](σ) = algebraMap ℤ_[ℓ] R (a σ)) →
    toLinearMap (π[hA](z)) = m

end PadicAlgCl

namespace Representation

variable {ℓ : ℕ} [Fact ℓ.Prime] {R M : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [AddCommGroup M]
  [Module R M] (ρ : Representation R Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M)

/-- `M^{(-1)} = {x | σ x = χ(σ) x, σ ∈ I_ℓ}`, the largest submodule with `I_ℓ` acting by `χ`;
`M^{(0)} = M ⧸ M^{(-1)}`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 67.
Catalogue: nt-def-the-submodules-m-1-m-0-and-ad-1-for-an-ordinary-mod-n-repres. -/
def ordinarySubmodule : Submodule R M where
  carrier := {x | ∀ σ ∈ PadicAlgCl.inertia ℓ, ρ σ x = algebraMap ℤ_[ℓ] R (χ[ℓ] σ) • x}
  add_mem' hx hy σ hσ := by rw [map_add, hx σ hσ, hy σ hσ, smul_add]
  zero_mem' σ _ := by rw [map_zero, smul_zero]
  smul_mem' c x hx σ hσ := by rw [map_smul, hx σ hσ]; exact smul_comm _ _ _

/-- `ad^{-1}ρ = Hom(M^{(0)}, M^{(-1)}) ⊂ End(M)`: the `f` with image in `M^{(-1)}`, killing it.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 67.
Catalogue: nt-def-the-submodules-m-1-m-0-and-ad-1-for-an-ordinary-mod-n-repres. -/
def ordinaryAdjoint : Submodule R (Module.End R M) where
  carrier := {f | (∀ x, f x ∈ ρ.ordinarySubmodule) ∧ ∀ x ∈ ρ.ordinarySubmodule, f x = 0}
  add_mem' ha hb := ⟨fun x => add_mem (ha.1 x) (hb.1 x), fun x hx => by
    simp only [LinearMap.add_apply, ha.2 x hx, hb.2 x hx, add_zero]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => rfl⟩
  smul_mem' c f hf := ⟨fun x => Submodule.smul_mem _ c (hf.1 x), fun x hx => by
    simp only [LinearMap.smul_apply, hf.2 x hx, smul_zero]⟩

end Representation

namespace Matrix.GeneralLinearGroup

variable {R : Type} [CommRing R]

/-- `ad ρ`: `M_2(R)` with `σ` acting by `X ↦ ρ(σ) X ρ(σ)⁻¹`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 66-67.
Catalogue: nt-def-the-semi-stable-deformation-cohomology-group-hss-1-g-ad. -/
abbrev adjointRep {G : Type} [Monoid G] (ρ : G →* GL (Fin 2) R) : Rep R G :=
  Rep.of ((Representation.ofDistribMulAction R (ConjAct (GL (Fin 2) R)) (Matrix (Fin 2) (Fin 2) R)
    ).comp
    ((ConjAct.toConjAct : GL (Fin 2) R ≃* ConjAct (GL (Fin 2) R)).toMonoidHom.comp ρ))

variable {ℓ : ℕ} [Fact ℓ.Prime] [TopologicalSpace R] [IsTopologicalRing R] [Algebra ℤ_[ℓ] R]
  (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R)
  (hA : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) × adjointRep ρ => (adjointRep ρ).ρ p.1 p.2)

/-- The classes `[ξ] ∈ H¹(G_ℓ, ad ρ)` with a representative `ξ` whose extension
`E_ξ = M_ρ ⊕ εM_ρ`, `σ(m, m') = (ρ(σ)m, ρ(σ)m' + ξ(σ)ρ(σ)m)`, satisfies `P`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 66-67.
Catalogue: nt-def-the-semi-stable-deformation-cohomology-group-hss-1-g-ad. -/
def extensionClasses
    (P : Representation R Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ((Fin 2 → R) × (Fin 2 → R)) → Prop) :
    Set (inhomogeneousCohomology (adjointRep ρ) hA 1) :=
  {c | ∃ z, π[hA](z) = c ∧
    ∃ E : Representation R Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ((Fin 2 → R) × (Fin 2 → R)),
    (∀ σ m m', E σ (m, m') = ((ρ σ).val *ᵥ m, (ρ σ).val *ᵥ m' +
      (ξ[hA;z](σ) : Matrix (Fin 2) (Fin 2) R) *ᵥ ((ρ σ).val *ᵥ m))) ∧ P E}

/-- `H¹_ss(G_ℓ, ad ρ)`: the image of `Ext¹(M_ρ, M_ρ)` in semi-stable modules, i.e. the classes
with `E_ξ` semi-stable. `H¹_ss(G_ℓ, ad⁰ρ)` is `semistableClasses ρ hA ∩ traceZeroClasses ρ hA`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 66-67.
Catalogue: nt-def-the-semi-stable-deformation-cohomology-group-hss-1-g-ad. -/
def semistableClasses : Set (inhomogeneousCohomology (adjointRep ρ) hA 1) :=
  extensionClasses ρ hA Representation.IsSemistable

open Classical in
/-- `H¹_f(G_ℓ, ad ρ)`: if `M_ρ` is good, the classes with `E_ξ` good; else `H¹_ss(G_ℓ, ad ρ)`.
`H¹_f(G_ℓ, ad⁰ρ)` is `finiteFlatClasses ρ hA ∩ traceZeroClasses ρ hA`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 66-67.
Catalogue: nt-def-finite-flat-selmer-local-condition. -/
def finiteFlatClasses : Set (inhomogeneousCohomology (adjointRep ρ) hA 1) :=
  if (toRepresentation R ρ).IsGood then extensionClasses ρ hA Representation.IsGood
  else semistableClasses ρ hA

/-- The image of `H¹(G_ℓ, ad⁰ρ) → H¹(G_ℓ, ad ρ)`: classes with a trace-zero representative.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, pp. 66-67.
Catalogue: nt-def-the-semi-stable-deformation-cohomology-group-hss-1-g-ad. -/
def traceZeroClasses : Set (inhomogeneousCohomology (adjointRep ρ) hA 1) :=
  {c | ∃ z, π[hA](z) = c ∧ ∀ σ, trace (ξ[hA;z](σ) : Matrix (Fin 2) (Fin 2) R) = 0}

variable {O : Type} (K : Type) [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  [Algebra ℤ_[ℓ] O] [Field K] [Algebra O K] (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) O) (ϖ : O)

/-- `ad ρ ⊗_O K/O`: `M_2(O) ⊗_O K/O`, `σ` acting on the first factor by conjugation.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 67.
Catalogue: nt-def-hf-1-and-hss-1-with-k-o-coefficients. -/
abbrev adjointTorsionRep : Rep O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) :=
  Rep.of ((adjointRep ρ).ρ.tprod (Representation.trivial O _ (K ⧸ (1 : Submodule O K))))

variable [TopologicalSpace (adjointTorsionRep K ρ)] [DiscreteTopology (adjointTorsionRep K ρ)]
  [ContinuousConstSMul O (adjointTorsionRep K ρ)]

/-- `lim_n L_n ⊂ H¹(G_ℓ, ad ρ ⊗ K/O)` for conditions `L_n ⊂ H¹(G_ℓ, ad ρ_n)`, `ρ_n = ρ mod ϖⁿ`,
along `ad ρ_n ≅ ad ρ ⊗ ϖ⁻ⁿO/O`, `X ↦ X ⊗ ϖ⁻ⁿ`: `H¹_f(ad ρ ⊗ K/O)` for `L_n = H¹_f(ad ρ_n)`,
`H¹_ss` likewise; `H¹_f(ad⁰ρ ⊗ K/O)` is `limitClasses … ∩ traceZeroTorsionClasses K ρ hB`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 67.
Catalogue: nt-def-hf-1-and-hss-1-with-k-o-coefficients. -/
def limitClasses (hA : ∀ n : ℕ, Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) × adjointRep
      ((map (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}))).comp ρ) => (adjointRep _).ρ p.1 p.2)
    (L : ∀ n, Set (inhomogeneousCohomology _ (hA n) 1))
    (hB : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) × adjointTorsionRep K ρ =>
      (adjointTorsionRep K ρ).ρ p.1 p.2) :
    Set (inhomogeneousCohomology (adjointTorsionRep K ρ) hB 1) :=
  {c | ∃ n zn, π[hA n](zn) ∈ L n ∧ ∃ z, π[hB](z) = c ∧ ∀ σ (X : Matrix (Fin 2) (Fin 2) O),
    X.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})) = ξ[hA n;zn](σ) →
      ξ[hB;z](σ) = X ⊗ₜ[O] Submodule.Quotient.mk ((algebraMap O K ϖ)⁻¹ ^ n)}

/-- The image of `H¹(G_ℓ, ad⁰ρ ⊗ K/O) → H¹(G_ℓ, ad ρ ⊗ K/O)`: the classes with a representative
killed by `trace ⊗ id : M_2(O) ⊗ K/O → K/O`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 67.
Catalogue: nt-def-hf-1-and-hss-1-with-k-o-coefficients. -/
def traceZeroTorsionClasses (hB : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ×
      adjointTorsionRep K ρ => (adjointTorsionRep K ρ).ρ p.1 p.2) :
    Set (inhomogeneousCohomology (adjointTorsionRep K ρ) hB 1) :=
  {c | ∃ z, π[hB](z) = c ∧ ∀ σ, (traceLinearMap (Fin 2) O O).rTensor (K ⧸ (1 : Submodule O K))
    (ξ[hB;z](σ) : TensorProduct O (Matrix (Fin 2) (Fin 2) O) (K ⧸ (1 : Submodule O K))) = 0}

end Matrix.GeneralLinearGroup

namespace PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime] {k Ω : Type} [Field k] [Algebra ℤ_[ℓ] k] [Field Ω] [Algebra k Ω]

/-- `r|_{I_ℓ} ⊗ Ω` is an extension with diagonal `(ψ₁, ψ₂)`: `P⁻¹ r(σ) P = (ψ₁(σ), *; 0, ψ₂(σ))`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 90, prose.
Catalogue: nt-def-the-invariant-measuring-failure-of-goodness-at. -/
def IsInertiaTriangular (r : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) k) (ψ₁ ψ₂ : inertia ℓ → Ω) :
    Prop :=
  ∃ P : GL (Fin 2) Ω, ∀ σ : inertia ℓ,
    let A := (P⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap k Ω) (r σ) * P).val
    A 1 0 = 0 ∧ A 0 0 = ψ₁ σ ∧ A 1 1 = ψ₂ σ

variable [Algebra k 𝓀[PadicAlgCl ℓ]]

open Classical in
/-- `δ(ρ̄)` of `r = ρ̄|_{G_ℓ}`, `ψ` Serre's niveau-`2` character (`σϖ/ϖ mod ϖ`, `ϖ^{ℓ²-1} = -ℓ`),
`k̄ = 𝓀[ℚ̄_ℓ]`: `0` if `r` is good; `1` if not and `r|_{I_ℓ} ⊗ k̄` is `(χ^a, *; 0, 1)` or
`(ψ^a, 0; 0, ψ^{ℓa})` for some `0 < a < ℓ`; `2` otherwise.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, pp. 90-91, prose.
Catalogue: nt-def-the-invariant-measuring-failure-of-goodness-at. -/
def deltaInvariant (r : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) k) : ℕ :=
  let χ : inertia ℓ → 𝓀[PadicAlgCl ℓ] := fun σ =>
    algebraMap k 𝓀[PadicAlgCl ℓ] (algebraMap ℤ_[ℓ] k (χ[ℓ] σ))
  let ψ : inertia ℓ → 𝓀[PadicAlgCl ℓ] := fun σ => (fundamentalCharacter ℓ σ : 𝓀[PadicAlgCl ℓ])
  if IsGoodRep (χ[ℓ]) r then 0
  else if ∃ a : ℕ, 0 < a ∧ a < ℓ ∧ (IsInertiaTriangular r (χ ^ a) 1 ∨
      ∃ P : GL (Fin 2) 𝓀[PadicAlgCl ℓ], ∀ σ : inertia ℓ,
        (P⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap k 𝓀[PadicAlgCl ℓ]) (r σ) * P).val =
          diagonal ![ψ σ ^ a, ψ σ ^ (ℓ * a)]) then 1
  else 2

end PadicAlgCl
