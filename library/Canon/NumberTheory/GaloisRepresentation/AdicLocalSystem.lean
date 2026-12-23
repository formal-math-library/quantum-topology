import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.NumberTheory.GaloisRepresentation.FundamentalGroup
import Canon.NumberTheory.GaloisRepresentation.LocalSystem

universe u

open CategoryTheory Limits

noncomputable section

/-- The ring of integers `𝒪_E = E ∩ 𝒪_{Q̄_ℓ}` of a subfield `E` of `Q̄_ℓ`.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.2, unnumbered, prose.
Catalogue: rt-def-adic-local-system. -/
abbrev IntermediateField.adicIntegers {ℓ : ℕ} [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Subring E :=
  (Valued.integer (PadicAlgCl ℓ)).comap E.val.toRingHom

namespace AlgebraicGeometry.Scheme

/-- An *ℓ-adic local system* (locally constant ℓ-adic sheaf) on `X`: an object of the colimit over
the finite extensions `E` of `Q_ℓ` of the categories of lisse `𝒪_E`-adic sheaves on `X`, i.e.
such an `E` with a lisse `𝒪_E`-adic sheaf `(Fₙ)` on `X_et` (`Fₙ` a sheaf of
`𝒪_E/ℓ^{n+1}`-modules).
See more: Frenkel, Langlands correspondence for loop groups, §1.3.2, unnumbered, prose.
Catalogue: rt-def-adic-local-system. -/
structure LAdicLocalSystem (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) where
  /-- The coefficient field `E ⊆ Q̄_ℓ`. -/
  E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)
  /-- `E` is a finite extension of `Q_ℓ`. -/
  finiteDimensional : FiniteDimensional ℚ_[ℓ] E
  /-- The `𝒪_E`-adic sheaf `(Fₙ)`. -/
  sheaf : AdicSheaf X.smallEtaleTopology E.adicIntegers (ℓ : E.adicIntegers)
  /-- Every level `Fₙ` is locally constant of finite type. -/
  isLisse : sheaf.IsLisse

variable {X : Scheme.{u}}

/-- The *Frobenius element* `f_y ∈ π₁(X, ȳ)` at a point `y` of `X` valued in a finite field `k` of
order `q`: the image of the geometric Frobenius `F = (x ↦ x^q)⁻¹ ∈ Gal(k̄/k)` under
`Gal(k̄/k) = π₁(Spec k, ȳ) → π₁(X, ȳ)`, at `ȳ : Spec k̄ → Spec k → X`, `k̄ = AlgebraicClosure k`.
See more: Deligne, La conjecture de Weil II, (1.1.8), p. 151.
Catalogue: rt-def-frobenius-element. -/
def frobeniusElement {k : Type u} [Field k] [Fintype k] (y : Spec (.of k) ⟶ X) :
    EtaleFundamentalGroup X
      ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ y⟩ :=
  EtaleFundamentalGroup.ofGalois y _ rfl
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))⁻¹

/-- The `L`-rational point of the scalar extension `X_L = X₀ ×_{Spec K} Spec L` (for `K = F_q`,
`L = F_{q^n}`: the covering `X_{q^n}` of `X₀`) defined by a point `x : Spec L → X₀` over `K`; its
Frobenius element `F_x` is the degree-`n` Frobenius at `x`.
See more: Deligne, La conjecture de Weil II, (3.5.2).
Catalogue: rt-con-construction-x-q-n-degree-n-frobenius-elements-their-conjuga. -/
def scalarExtensionPoint {K L : Type u} [Field K] [Field L] [Algebra K L] (p : X ⟶ Spec (.of K))
    (x : Spec (.of L) ⟶ X) (hx : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    Spec (.of L) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  pullback.lift x (𝟙 _) (by rw [hx, Category.id_comp])

end AlgebraicGeometry.Scheme

namespace Representation

open AlgebraicGeometry Scheme EtaleFundamentalGroup

/-- An ℓ-adic representation `ρ` of the geometric part `ker(π₁(X) → π₁(Spec K))` of `π₁(X)` is
*defined over `K`* (a smooth ℓ-adic sheaf on `X ⊗ K̄` defined over `K`): it is fixed, up to
isomorphism, by the action of `Gal(K̄/K) = π₁(Spec K, t̄)` through the section `s` (a `K`-point).
See more: Simpson, Higgs bundles and local systems, §4, unnumbered, prose (p. 54).
Catalogue: rt-def-adic-sheaf-defined-base-field-k. -/
def IsDefinedOverBase {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {K : Type u} [Field K]
    {p : X ⟶ Spec (.of K)} {s : Spec (.of K) ⟶ X} (hs : s ≫ p = 𝟙 _)
    (t : (Spec (.of K)).GeometricPoint) {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (ρ : Representation (PadicAlgCl ℓ) (map p (t.map s)).ker V) : Prop :=
  ρ.IsLAdic ∧ ∀ σ, ∃ A : V ≃ₗ[PadicAlgCl ℓ] V, ∀ g,
    ρ (galoisAction p s hs t σ g) = A.toLinearMap ∘ₗ ρ g ∘ₗ A.symm.toLinearMap

/-- A `G`-module `V` (`G = Gal(Fs/F)`) is *unramified* (geometrically constant) at the place
`B` of `Fs`: the inertia group `I` of `B` acts trivially on `V`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, (2.1.5).
Catalogue: rt-def-unramified-galois-representation. -/
def IsUnramified {F Fs k V : Type*} [Field F] [Field Fs] [Algebra F Fs] [CommSemiring k]
    [AddCommMonoid V] [Module k V] (ρ : Representation k (Fs ≃ₐ[F] Fs) V)
    (B : ValuationSubring Fs) : Prop :=
  ∀ g ∈ B.inertiaSubgroup F, ∀ v, ρ g v = v

end Representation

namespace MonoidHom

variable {Γ G K : Type*} [Group Γ] [Group G] [Field K] [TopologicalSpace K] {n : ℕ}

/-- A representation `ρ : G → GL_n(K)` (`G = π₁(X ⊗ K̄)`, `K = Q̄_ℓ`) is *rigid* along
`ι : Γ → G` (`G` the profinite completion of `Γ`) if `ρ|_Γ` is rigid in the usual sense: every
representation of `Γ` close to `ρ|_Γ` pointwise is conjugate to it (its `GL_n(K)`-orbit in the
representation space is open).
See more: Simpson, Higgs bundles and local systems, §4, unnumbered, prose, immediately before
Theorem 4 (p. 55); ⸢rigid representations⸣, §4, p. 51.
Catalogue: rt-def-rigid-continuous-adic-representation-arithmetic-fundamental-. -/
def IsRigid (ρ : G →* GL (Fin n) K) (ι : Γ →* G) : Prop :=
  ∃ U ∈ nhds (⇑(ρ.comp ι)), ∀ r : Γ →* GL (Fin n) K, ⇑r ∈ U →
    ∃ A : GL (Fin n) K, ∀ g, r g = A * ρ (ι g) * A⁻¹

variable {F Fs H : Type*} [Field F] [Field Fs] [Algebra F Fs] [Monoid H]

/-- A homomorphism `σ : Gal(Fs/F) → H` is *unramified* at the place `B` of `Fs` (over the place
`x` of `F`): the inertia group `I_B` lies in its kernel.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, p. 27, prose.
Catalogue: rt-def-frobenius-conjugacy-class. -/
def IsUnramifiedAt (σ : (Fs ≃ₐ[F] Fs) →* H) (B : ValuationSubring Fs) : Prop :=
  ∀ g ∈ B.inertiaSubgroup F, σ g = 1

/-- `g` is a *geometric Frobenius* at the place `B` of `Fs`: `g` stabilises `B`, and `g⁻¹`
acts on the residue field of `B` as `t ↦ t^{q_x}`, `q_x` the order of the residue field of `x`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, p. 27, prose.
Catalogue: rt-def-frobenius-conjugacy-class. -/
def _root_.ValuationSubring.IsGeomFrobenius (B : ValuationSubring Fs) (g : Fs ≃ₐ[F] Fs) : Prop :=
  ∃ hg : g ∈ B.decompositionSubgroup F, ∀ b : B,
    IsLocalRing.residue B ((⟨g, hg⟩⁻¹ : B.decompositionSubgroup F) • b) =
      IsLocalRing.residue B b ^ Nat.card (IsLocalRing.ResidueField (B.comap (algebraMap F Fs)))

/-- The *Frobenius conjugacy class* `σ(Fr_x)` in `H`: the class of `σ(g)` for a chosen geometric
Frobenius `g` at `B` (well defined when `σ` is unramified at `B`; `1` if there is none).
See more: Frenkel, Lectures on the Langlands program and conformal field theory, p. 27, prose.
Catalogue: rt-def-frobenius-conjugacy-class. -/
def frobeniusClass (σ : (Fs ≃ₐ[F] Fs) →* H) (B : ValuationSubring Fs) : ConjClasses H := by
  classical
  exact if h : ∃ g, B.IsGeomFrobenius g then ConjClasses.mk (σ h.choose) else ConjClasses.mk 1

end MonoidHom

/-- The *Frobenius angle* `θ ∈ [0, π]` of an elliptic curve `E` over a finite field `F_Q`: the
Frobenius eigenvalues are `√Q e^{± iθ}`, so `θ = arccos (a / 2√Q)` with `a = Q + 1 - #E(F_Q)`.
See more: Deligne, La conjecture de Weil II, (3.5.6).
Catalogue: rt-def-frobenius-angle. -/
def WeierstrassCurve.frobeniusAngle {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] : ℝ :=
  Real.arccos (((Nat.card F : ℝ) + 1 - Nat.card W.toAffine.Point) / (2 * Real.sqrt (Nat.card F)))

end
