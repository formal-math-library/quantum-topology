import Canon.NumberTheory.Automorphic.FunctionField.HeckeFinite
import Canon.AlgebraicGeometry.Shtuka.Lafforgue.CreationAnnihilation
import Canon.NumberTheory.Automorphic.FunctionField.Cuspidal
import Mathlib.RingTheory.Nilpotent.Lemmas

noncomputable section
universe u
open CategoryTheory

namespace LanglandsDual

section Functions
variable {E : Type u} [CommRing E] {LG Ĝ : CommAlgCat.{u} E ⥤ GrpCat.{u}} (ι : Ĝ ⟶ LG)

/-- Functions on `(^LG)^I`, natural in the `E`-algebra `R` (by Yoneda, `O((^LG)^I)` for `^LG`
affine), invariant under the substitutions `T R` of `(^LG)^I(R)`.
See more: lafforgue-v-chtoucas, §12.3.5, unnumbered.
Catalogue: nt-def-algebra-of-diagonally-invariant-functions-on-l-g-e-n. -/
def invariantRegularFunctions (I : Type*)
    (T : ∀ R : CommAlgCat.{u} E, Set ((I → LG.obj R) → I → LG.obj R)) :
    Subalgebra E (∀ R : CommAlgCat.{u} E, (I → LG.obj R) → R) where
  carrier := {f | (∀ (R S : CommAlgCat.{u} E) (φ : R ⟶ S) g,
      f S (fun i => (LG.map φ).hom (g i)) = φ.hom (f R g)) ∧ ∀ R, ∀ t ∈ T R, ∀ g, f R (t g) = f R g}
  mul_mem' hf hf' := ⟨fun R S φ g => by simp only [Pi.mul_apply, hf.1, hf'.1, map_mul],
    fun R t ht g => by simp only [Pi.mul_apply, hf.2 R t ht, hf'.2 R t ht]⟩
  add_mem' hf hf' := ⟨fun R S φ g => by simp only [Pi.add_apply, hf.1, hf'.1, map_add],
    fun R t ht g => by simp only [Pi.add_apply, hf.2 R t ht, hf'.2 R t ht]⟩
  algebraMap_mem' r := ⟨fun R S φ g => (φ.hom.commutes r).symm, fun _ _ _ _ => rfl⟩

/-- `O((^LG_E)^I // Ĝ_E)`: regular functions on `(^LG)^I` invariant under diagonal conjugation,
`f(h g_1 h⁻¹, …, h g_n h⁻¹) = f(g_1, …, g_n)` for `h ∈ Ĝ`.
See more: lafforgue-v-chtoucas, §12.3.5, unnumbered.
Catalogue: nt-def-algebra-of-diagonally-invariant-functions-on-l-g-e-n. -/
def diagonalConjInvariantFunctions (I : Type*) :
    Subalgebra E (∀ R : CommAlgCat.{u} E, (I → LG.obj R) → R) :=
  invariantRegularFunctions I fun R => Set.range fun h : Ĝ.obj R =>
    fun g i => (ι.app R).hom h * g i * ((ι.app R).hom h)⁻¹

/-- `O(Ĝ_E\(^LG_E)^I/Ĝ_E)`, indexing `S_{I,f,(γ_i)}`: regular functions on `(^LG)^I` with
`f((a g_i b)_i) = f((g_i)_i)` for `a, b ∈ Ĝ`.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered.
Catalogue: nt-not-notation-s-i-f-gamma-i-for-excursion-operators-indexed-by-an. -/
def diagonalBiInvariantFunctions (I : Type*) :
    Subalgebra E (∀ R : CommAlgCat.{u} E, (I → LG.obj R) → R) :=
  invariantRegularFunctions I fun R => Set.range fun ab : Ĝ.obj R × Ĝ.obj R =>
    fun g i => (ι.app R).hom ab.1 * g i * (ι.app R).hom ab.2

/-- `f̃(g_0, …, g_n) = f(g_0⁻¹ g_1, …, g_0⁻¹ g_n)`, from `O((^LG)^n // Ĝ)` to
`O(Ĝ\(^LG)^{0,…,n}/Ĝ)` (for `G` split, `f ∘ β⁻¹`).
See more: lafforgue-v-chtoucas, Définition-Proposition 11.3.
See more: lafforgue-v-chtoucas, §12.3.5, unnumbered (analogous to Définition-Proposition 11.3).
Catalogue: nt-def-the-excursion-morphism-family-n,
nt-con-the-algebra-morphisms-theta-n-for-a-general-reductive-group. -/
def biInvariantOfConjInvariant {n : ℕ} (f : diagonalConjInvariantFunctions ι (Fin n)) :
    diagonalBiInvariantFunctions ι (Fin (n + 1)) :=
  ⟨fun R g => f.1 R fun i => (g 0)⁻¹ * g i.succ, fun R S φ g => by
    simpa only [map_mul, map_inv] using f.2.1 R S φ fun i => (g 0)⁻¹ * g i.succ, by
    rintro R t ⟨⟨x, y⟩, rfl⟩ g
    dsimp only
    rw [← f.2.2 R _ ⟨y⁻¹, rfl⟩ fun i => (g 0)⁻¹ * g i.succ]
    refine congrArg (f.1 R) (funext fun i => ?_)
    simp only [map_inv, inv_inv]; group⟩

end Functions

section LocalSystem
variable {E : Type*} [CommRing E] {LG P U J : Type*} [Group LG] [Group P] [AddCommGroup U]
  [Module E U] (ρ : Representation E (J → LG) U) (Ĝ : Subgroup LG) [Ĝ.Normal] (q : P →* LG ⧸ Ĝ)

/-- `(U^{ζ_J})^Ĝ_{X∖N̂}`: the local system of the diagonal `Ĝ`-invariants of `U^{ζ_J}`, as its
monodromy representation of `π₁(X∖N̂, η)` (`q : π₁(X∖N̂, η) → Gal(F̃/F) = ^LG/Ĝ`).
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered.
Catalogue: nt-con-lisse-sheaf-of-diagonal-g-hat-invariants-attached-to-a-repre. -/
def diagonalInvariantsLocalSystem : Representation E P
    (Representation.invariants ((ρ.comp (Pi.constMonoidHom J LG)).comp Ĝ.subtype)) :=
  (Representation.quotientToInvariants (ρ.comp (Pi.constMonoidHom J LG)) Ĝ).comp q

/-- `(U^{ζ_J})_{Ĝ,X∖N̂}`: the local system of the diagonal `Ĝ`-coinvariants of `U^{ζ_J}` (the
target of `ν`), as a representation of `π₁(X∖N̂, η)`.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered.
Catalogue: nt-con-lisse-sheaf-of-diagonal-g-hat-invariants-attached-to-a-repre. -/
def diagonalCoinvariantsLocalSystem : Representation E P
    (Representation.Coinvariants ((ρ.comp (Pi.constMonoidHom J LG)).comp Ĝ.subtype)) :=
  (Representation.quotientToCoinvariants (ρ.comp (Pi.constMonoidHom J LG)) Ĝ).comp q

end LocalSystem

end LanglandsDual

namespace FunctionField

open LanglandsDual
variable {E : Type u} [CommRing E] {V Γ : Type*} [AddCommGroup V] [Module E V] [Group Γ]

/-- The excursion operator `S_{I,W,x,ξ,(γ_i)} = C♭_ξ ∘ (sp*)⁻¹ ∘ (γ_i)_{i∈I} ∘ sp* ∘ C♯_x` on
`V = C_c^cusp(Bun_{G,N}(F_q)/Ξ, E)`, with `C♯_x : V → H`, `sp : H ≃ H'`, `ρ` the action of `Γ^I`
on `H'`, `C♭_ξ : H → V` (`G` split, or general as in §12.3.4).
See more: lafforgue-v-chtoucas, Définition-Proposition 9.1.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered (via equation (12.17)).
Catalogue: nt-def-excursion-operator-3, nt-con-excursion-operator-4. -/
def excursionOperator {I H H' : Type*} [AddCommGroup H] [Module E H] [AddCommGroup H']
    [Module E H'] (creation : V →ₗ[E] H) (sp : H ≃ₗ[E] H') (ρ : Representation E (I → Γ) H')
    (annihilation : H →ₗ[E] V) (γ : I → Γ) : Module.End E V :=
  annihilation ∘ₗ sp.symm.toLinearMap ∘ₗ ρ γ ∘ₗ sp.toLinearMap ∘ₗ creation

/-- The excursion algebra `B ⊆ End(C_c^cusp(Bun_{G,N}(F_q)/Ξ, E))`: the subalgebra generated by
the excursion operators of the data `j` (in the source, all `(I, W, x, ξ)`) at all `(γ_i)`.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered.
Catalogue: nt-con-excursion-algebra-2. -/
def excursionAlgebra {J : Type*} {I H H' : J → Type*} [∀ j, AddCommGroup (H j)]
    [∀ j, Module E (H j)] [∀ j, AddCommGroup (H' j)] [∀ j, Module E (H' j)]
    (c : ∀ j, V →ₗ[E] H j) (sp : ∀ j, H j ≃ₗ[E] H' j) (ρ : ∀ j, Representation E (I j → Γ) (H' j))
    (a : ∀ j, H j →ₗ[E] V) : Subalgebra E (Module.End E V) :=
  Algebra.adjoin E {T | ∃ j γ, T = excursionOperator (c j) (sp j) (ρ j) (a j) γ}

/-- The mod-`ℓ` excursion algebra `B_{F_ℓ}`: the subalgebra of `End(L/𝔪L)` generated by the
reductions modulo `𝔪` of the excursion operators `S j` over `O_E` on the `O_E`-lattice `L`.
See more: lafforgue-v-chtoucas, §13, unnumbered.
Catalogue: nt-con-the-mod-ell-excursion-algebra-b-f-ell. -/
def modEllExcursionAlgebra {O L J : Type*} [CommRing O] [AddCommGroup L] [Module O L]
    (𝔪 : Ideal O) (S : J → Module.End O L) :
    Subalgebra O (Module.End O (L ⧸ 𝔪 • (⊤ : Submodule O L))) :=
  Algebra.adjoin O (Set.range fun j => (𝔪 • ⊤ : Submodule O L).mapQ (𝔪 • ⊤) (S j)
    (Submodule.smul_top_le_comap_smul_top 𝔪 (S j)))

/-- `β*_Υ`, fibrewise, for `Υ : G' → G`: maps of the cuspidal spaces and of the Hecke-finite parts
at `Δ(η)` and at `η^I`, intertwining creation, annihilation, specialization and Galois actions.
See more: lafforgue-v-chtoucas, proof of Proposition 12.5, unnumbered.
Catalogue: nt-con-restriction-morphism-beta-upsilon-intertwining-excursion-ope. -/
structure ExcursionRestriction {I V₁ H₁ H₁' H₂ H₂' : Type*} [AddCommGroup V₁] [Module E V₁]
    [AddCommGroup H₁] [Module E H₁] [AddCommGroup H₁'] [Module E H₁'] [AddCommGroup H₂]
    [Module E H₂] [AddCommGroup H₂'] [Module E H₂'] (c₁ : V₁ →ₗ[E] H₁) (sp₁ : H₁ ≃ₗ[E] H₁')
    (ρ₁ : Representation E (I → Γ) H₁') (a₁ : H₁ →ₗ[E] V₁) (c₂ : V →ₗ[E] H₂)
    (sp₂ : H₂ ≃ₗ[E] H₂') (ρ₂ : Representation E (I → Γ) H₂') (a₂ : H₂ →ₗ[E] V) where
  /-- `β*_Υ` on cuspidal functions. -/
  cusp : V₁ →ₗ[E] V
  /-- `β*_Υ` on the fibres at `Δ(η)`. -/
  diag : H₁ →ₗ[E] H₂
  /-- `β*_Υ` on the fibres at `η^I`. -/
  gen : H₁' →ₗ[E] H₂'
  creation_comm : diag ∘ₗ c₁ = c₂ ∘ₗ cusp
  annihilation_comm : cusp ∘ₗ a₁ = a₂ ∘ₗ diag
  sp_comm : gen ∘ₗ sp₁.toLinearMap = sp₂.toLinearMap ∘ₗ diag
  galois_comm : ∀ γ, gen ∘ₗ ρ₁ γ = ρ₂ γ ∘ₗ gen

/-- `Θ^ν_n = ν ∘ Θ_n` for a character `ν : B → E` of the commutative algebra `B`.
See more: lafforgue-v-chtoucas, p. 142, prose, after the proof of Définition-Proposition 11.3.
Catalogue: nt-def-excursion-character-family-n-and-its-reduced-form-red-n. -/
def excursionCharacterTheta {A B Γn : Type*} [CommRing B] [Algebra E B] (ν : B →ₐ[E] E)
    (Θ : A → Γn → B) : A → Γn → E := fun f γ => ν (Θ f γ)

/-- `Θ^red_n`: `Θ_n` followed by `B → B_red = B / nilradical B`.
See more: lafforgue-v-chtoucas, p. 142, prose, after the proof of Définition-Proposition 11.3.
Catalogue: nt-def-excursion-character-family-n-and-its-reduced-form-red-n. -/
def reducedExcursionTheta {A B Γn : Type*} [CommRing B] (Θ : A → Γn → B) :
    A → Γn → B ⧸ nilradical B :=
  fun f γ => Ideal.Quotient.mk (nilradical B) (Θ f γ)

variable {LG Ĝ : CommAlgCat.{u} E ⥤ GrpCat.{u}} (ι : Ĝ ⟶ LG) {I J : Type*} {H H' : J → Type*}
  [∀ j, AddCommGroup (H j)] [∀ j, Module E (H j)] [∀ j, AddCommGroup (H' j)]
  [∀ j, Module E (H' j)]

/-- `f ↦ S_{I,f,(γ_i)}` for `f ∈ O(Ĝ\(^LG)^I/Ĝ)`: equal to `S_{I,W_j,x_j,ξ_j,(γ_i)}` whenever
`f = coeff j` is the matrix coefficient `(g_i) ↦ ⟨ξ_j, (g_i) · x_j⟩` of the datum `j`. Every `f` is
presented (`coeff_surjective`: exhaustion by matrix coefficients, an obligation on the data), so
`toFun` is determined by the data; independence of the presentation is then `toFun_coeff`.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered.
Catalogue: nt-not-notation-s-i-f-gamma-i-for-excursion-operators-indexed-by-an. -/
structure ExcursionFunctionOperators (coeff : J → diagonalBiInvariantFunctions ι I)
    (c : ∀ j, V →ₗ[E] H j) (sp : ∀ j, H j ≃ₗ[E] H' j) (ρ : ∀ j, Representation E (I → Γ) (H' j))
    (a : ∀ j, H j →ₗ[E] V) where
  /-- `(f, (γ_i)) ↦ S_{I,f,(γ_i)}`. -/
  toFun : diagonalBiInvariantFunctions ι I → (I → Γ) → Module.End E V
  coeff_surjective : Function.Surjective coeff
  toFun_coeff : ∀ j γ, toFun (coeff j) γ = excursionOperator (c j) (sp j) (ρ j) (a j) γ

/-- `Θ_n(f)(γ_1, …, γ_n) = S_{{0,…,n}, f̃, (1, γ_1, …, γ_n)}`, `f̃(g_0, …) = f(g_0⁻¹ g_1, …)`;
the excursion operator of any presentation `j` of `f̃` (`coeff j = f̃`).
See more: lafforgue-v-chtoucas, Définition-Proposition 11.3.
See more: lafforgue-v-chtoucas, §12.3.5, unnumbered (analogous to Définition-Proposition 11.3).
Catalogue: nt-def-the-excursion-morphism-family-n,
nt-con-the-algebra-morphisms-theta-n-for-a-general-reductive-group. -/
def excursionTheta {n : ℕ} {coeff : J → diagonalBiInvariantFunctions ι (Fin (n + 1))}
    {c : ∀ j, V →ₗ[E] H j} {sp : ∀ j, H j ≃ₗ[E] H' j} {a : ∀ j, H j →ₗ[E] V}
    {ρ : ∀ j, Representation E (Fin (n + 1) → Γ) (H' j)}
    (S : ExcursionFunctionOperators ι coeff c sp ρ a)
    (f : diagonalConjInvariantFunctions ι (Fin n)) (γ : Fin n → Γ) : Module.End E V :=
  S.toFun (biInvariantOfConjInvariant ι f) (Fin.cons 1 γ)

end FunctionField
