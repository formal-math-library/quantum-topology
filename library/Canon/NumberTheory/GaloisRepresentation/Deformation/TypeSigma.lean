import Canon.NumberTheory.GaloisRepresentation.Deformation.Basic
import Canon.NumberTheory.GaloisRepresentation.LocalCohomology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

open ContinuousCohomology Matrix Matrix.GeneralLinearGroup IsLocalRing

set_option quotPrecheck false in
local notation "ξ[" h ";" z "](" σ ")" => (show C(Fin 1 → _, _) from
  ((inhomogeneousCochains _ h).iCycles 1).hom z) (fun _ => σ)
set_option quotPrecheck false in
local notation "π[" h "](" z ")" => ((inhomogeneousCochains _ h).homologyπ 1).hom z
set_option quotPrecheck false in
local notation "ε[" G "," K "," ℓ "," O "]" => (Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom).comp
  ((cyclotomicCharacter K ℓ).comp (MulSemiringAction.toRingAut G K))

namespace Rat

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The restriction `G_{ℚ_ℓ} → G_ℚ` along `ι : ℚ̄ → ℚ̄_ℓ`, `σ ↦ τ` with `ι ∘ τ = σ ∘ ι` (image
`G_ℓ`); `ρ|_{G_ℓ}` is `ρ ∘ localRestriction ℓ ι`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.7, unnumbered, p. 76.
Catalogue: nt-def-semi-stable-galois-representation. -/
def localRestriction (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl ℓ) :
    Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* Gal(AlgebraicClosure ℚ/ℚ) :=
  letI : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ) := ι.toAlgebra
  haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) (PadicAlgCl ℓ) :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  haveI : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ _
  (AlgEquiv.restrictNormalHom (AlgebraicClosure ℚ)).comp (AlgEquiv.restrictScalarsHom ℚ)

/-- `Δ_q`, the maximal quotient of `(ℤ/qℤ)^×` of `ℓ`-power order.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.8, unnumbered, p. 80.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
abbrev taylorWilesGroup (q : ℕ) : Type :=
  (ZMod q)ˣ ⧸ (powMonoidHom (ℓ ^ (q - 1)) : (ZMod q)ˣ →* (ZMod q)ˣ).range

/-- The augmentation ideal `a_Q ⊂ O[Δ_Q]`, `Δ_Q = ∏_{q ∈ Q} Δ_q`: the kernel of `Δ_Q ↦ 1`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.8, unnumbered, p. 80.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
def taylorWilesAugmentationIdeal (O : Type) [CommRing O] (Q : Finset ℕ) :
    Ideal (MonoidAlgebra O (∀ q : Q, taylorWilesGroup ℓ q)) :=
  RingHom.ker (MonoidAlgebra.lift O O (∀ q : Q, taylorWilesGroup ℓ q) 1)

/-- `χ_q : G_ℚ → Gal(ℚ(ζ_q)/ℚ) ≅ (ℤ/qℤ)^× ↠ Δ_q`: `σ ζ = ζ^a` for `ζ^q = 1` gives `a mod q`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.8, unnumbered, p. 80.
Catalogue: nt-con-taylor-wiles-character-q. -/
def taylorWilesCharacter (q : ℕ) [NeZero q] : Gal(AlgebraicClosure ℚ/ℚ) →* taylorWilesGroup ℓ q :=
  (QuotientGroup.mk' _).comp ((modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ q)).comp (MulSemiringAction.toRingAut _ _))

/-- `χ_Q = ∏_{q ∈ Q} χ_q : G_ℚ → Δ_Q` for a finite set `Q` of primes.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.8, unnumbered, p. 80.
Catalogue: nt-con-taylor-wiles-character-q. -/
def taylorWilesCharacterProd (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    Gal(AlgebraicClosure ℚ/ℚ) →* ∀ q : Q, taylorWilesGroup ℓ q :=
  MonoidHom.pi fun q ↦ haveI : NeZero (q : ℕ) := ⟨(hQ q q.2).ne_zero⟩; taylorWilesCharacter ℓ q

variable {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[ℓ] O]
  (ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)
  (ρbar : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField O))

/-- `ρ̄ : G_ℚ → GL_2(k)` is semi-stable: `ρ̄|_{G_ℓ}` is semi-stable and `#ρ̄(I_p) ∣ ℓ` for `p ≠ ℓ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.7, unnumbered, p. 76.
Catalogue: nt-def-semi-stable-galois-representation. -/
structure IsSemistableResidual : Prop where
  semistable : PadicAlgCl.IsSemistableRep ε[_, PadicAlgCl ℓ, ℓ, O]
    (ρbar.comp (localRestriction ℓ (ι ℓ)))
  card_inertia_dvd (p : ℕ) [Fact p.Prime] : p ≠ ℓ → Nat.card ((inertiaGroup p (ι p)).map ρbar) ∣ ℓ

/-- A lifting `ρ : G_ℚ → GL_2(R)` of `ρ̄` of type `Σ`: `R ∈ C_O`, `ρ` continuous, `ρ mod 𝔪_R = ρ̄`,
`det ρ = ε`, `ρ|_{G_ℓ}` semi-stable, good if `ℓ ∉ Σ` and `ρ̄|_{G_ℓ}` is, and for `p ∉ Σ ∪ {ℓ}`:
unramified if `ρ̄` is, and `ρ|_{I_p} ∼ (1, *; 0, 1)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.7, unnumbered, p. 76.
Catalogue: nt-def-deformation-of-type-wiles. -/
structure IsLiftingOfTypeSigma (S : Finset ℕ) {R : Type} [CommRing R] [IsLocalRing R] [Algebra O R]
    (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R) : Prop where
  isCompleteLocalNoetherian : Algebra.IsCompleteLocalNoetherian O R
  continuous : letI : TopologicalSpace R := (maximalIdeal R).adicTopology
    Continuous fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) R)
  reduction (g) (i j : Fin 2) (a : O) : residue O a = (ρbar g).val i j →
    (ρ g).val i j - algebraMap O R a ∈ maximalIdeal R
  det_eq (g) : GeneralLinearGroup.det (ρ g) =
    Units.map (algebraMap O R) (ε[_, AlgebraicClosure ℚ, ℓ, O] g)
  semistable : PadicAlgCl.IsSemistableRep ε[_, PadicAlgCl ℓ, ℓ, O]
    (ρ.comp (localRestriction ℓ (ι ℓ)))
  good : ℓ ∉ S →
    PadicAlgCl.IsGoodRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρbar.comp (localRestriction ℓ (ι ℓ))) →
    PadicAlgCl.IsGoodRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρ.comp (localRestriction ℓ (ι ℓ)))
  unramified (p : ℕ) [Fact p.Prime] : p ∉ S → p ≠ ℓ → (∀ σ ∈ inertiaGroup p (ι p), ρbar σ = 1) →
    ∀ σ ∈ inertiaGroup p (ι p), ρ σ = 1
  unipotent (p : ℕ) [Fact p.Prime] : p ∉ S → p ≠ ℓ → ∃ g : GL (Fin 2) R,
    ∀ σ ∈ inertiaGroup p (ι p), (g⁻¹ * ρ σ * g).val 1 0 = 0 ∧ (g⁻¹ * ρ σ * g).val 0 0 = 1 ∧
      (g⁻¹ * ρ σ * g).val 1 1 = 1

/-- The deformation condition `D` realising type `Σ`: profinite `O[G_ℚ]`-modules `M`, semi-stable
at `ℓ`, good at `ℓ` if `ℓ ∉ Σ` and `ρ̄|_{G_ℓ}` is good, for `p ∉ Σ ∪ {ℓ}` with `ρ̄` ramified at `p`
a closed `M^{(-1)} ⊂ M` with `I_p` trivial on `M^{(-1)}` and on `M/M^{(-1)}`, and for `p ∉ Σ ∪ {ℓ}`
with `ρ̄` unramified at `p` `I_p` trivial on `M` (automatic for the source's `Gal(L_∞/ℚ)`-modules).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 78, unnumbered.
Catalogue: nt-def-the-deformation-condition-d-realising-type. -/
def typeSigmaCondition [TopologicalSpace O] (S : Finset ℕ) :
    CategoryTheory.ObjectProperty (ProfiniteOGRep.{0, 0, 0} O Gal(AlgebraicClosure ℚ/ℚ)) := fun X ↦
  Representation.IsSemistable (X.obj.ρ.toRepresentation.comp (localRestriction ℓ (ι ℓ))) ∧
  (ℓ ∉ S → PadicAlgCl.IsGoodRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρbar.comp (localRestriction ℓ (ι ℓ))) →
    Representation.IsGood (X.obj.ρ.toRepresentation.comp (localRestriction ℓ (ι ℓ)))) ∧
  (∀ (p : ℕ) [Fact p.Prime], p ∉ S → p ≠ ℓ → (∃ σ ∈ inertiaGroup p (ι p), ρbar σ ≠ 1) →
    ∃ N : Submodule O X.obj.V, IsClosed (N : Set X.obj.V) ∧
      (∀ σ ∈ inertiaGroup p (ι p), ∀ x ∈ N, X.obj.ρ σ x = x) ∧
      ∀ σ ∈ inertiaGroup p (ι p), ∀ x, X.obj.ρ σ x - x ∈ N) ∧
  ∀ (p : ℕ) [Fact p.Prime], p ∉ S → p ≠ ℓ → (∀ σ ∈ inertiaGroup p (ι p), ρbar σ = 1) →
    ∀ σ ∈ inertiaGroup p (ι p), ∀ x, X.obj.ρ σ x = x

/-- `Σ_ρ̄`: the primes `p = ℓ` with `ρ̄|_{G_ℓ}` good and ordinary, and `p ≠ ℓ` with `ρ̄` unramified.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, Definition 3.25, p. 94.
Catalogue: nt-def-the-set-of-primes. -/
def sigmaResidual : Set ℕ :=
  {p | ∃ _ : Fact p.Prime,
    (p = ℓ ∧ PadicAlgCl.IsGoodRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρbar.comp (localRestriction ℓ (ι ℓ))) ∧
      PadicAlgCl.IsOrdinaryRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρbar.comp (localRestriction ℓ (ι ℓ)))) ∨
    (p ≠ ℓ ∧ ∀ σ ∈ inertiaGroup p (ι p), ρbar σ = 1)}

/-- A Taylor–Wiles prime `q`: `q ≡ 1 mod ℓ`, `ρ̄` unramified at `q`, and `ρ̄(Frob_q)` has distinct
eigenvalues `α ≠ β` in `k` (`tr = α + β`, `det = αβ`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.8, unnumbered, p. 80.
Catalogue: nt-def-taylor-wiles-prime. -/
def IsTaylorWilesPrime (q : ℕ) : Prop :=
  ∃ _ : Fact q.Prime, q ≡ 1 [MOD ℓ] ∧ (∀ σ ∈ inertiaGroup q (ι q), ρbar σ = 1) ∧
    ∃ σ ∈ frobeniusSet q (ι q), ∃ α β : ResidueField O, α ≠ β ∧
      trace (ρbar σ).val = α + β ∧ (ρbar σ).val.det = α * β

/-- `ξ_{q,Q}`, `ξ_Q` for `ρ : G_ℚ → GL_2(R)` (the source: `ρ_Q^univ`) and eigenvalues `α_q`:
continuous characters (`𝔪_R`-adic topology) with `ρ|_{G_q} ∼ diag(ξ_{q,Q}, *)`,
`ξ̄_{q,Q}(Frob_q) = α_q`; `ξ_Q` is unramified outside `Q` and `ξ_Q = ξ_{q,Q}` on `I_q`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 80, unnumbered.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
structure TaylorWilesDeformationCharacter (Q : Finset ℕ) {R : Type} [CommRing R] [IsLocalRing R]
    (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R) (α : ℕ → ResidueField R) where
  /-- `ξ_{q,Q} : G_{ℚ_q} → R^×`. -/
  localChar (q : ℕ) [Fact q.Prime] : q ∈ Q → Gal(PadicAlgCl q/ℚ_[q]) →* Rˣ
  /-- `ξ_Q : G_ℚ → R^×`. -/
  toMonoidHom : Gal(AlgebraicClosure ℚ/ℚ) →* Rˣ
  isDiagonal (q : ℕ) [Fact q.Prime] (hq : q ∈ Q) : ∃ (g : GL (Fin 2) R)
    (η : Gal(PadicAlgCl q/ℚ_[q]) → R), ∀ σ,
    (g⁻¹ * ρ (localRestriction q (ι q) σ) * g).val = diagonal ![(localChar q hq σ : R), η σ]
  residue_frob (q : ℕ) [Fact q.Prime] (hq : q ∈ Q) :
    ∀ σ ∈ PadicAlgCl.frobeniusSet q, residue R (localChar q hq σ) = α q
  unramified (p : ℕ) [Fact p.Prime] : p ∉ Q → ∀ σ ∈ inertiaGroup p (ι p), toMonoidHom σ = 1
  eq_on_inertia (q : ℕ) [Fact q.Prime] (hq : q ∈ Q) :
    ∀ σ ∈ PadicAlgCl.inertia q, toMonoidHom (localRestriction q (ι q) σ) = localChar q hq σ
  continuous_localChar (q : ℕ) [Fact q.Prime] (hq : q ∈ Q) :
    letI : TopologicalSpace R := (maximalIdeal R).adicTopology
    Continuous fun σ ↦ (localChar q hq σ : R)
  continuous_toMonoidHom : letI : TopologicalSpace R := (maximalIdeal R).adicTopology
    Continuous fun σ ↦ (toMonoidHom σ : R)

/-- `ad ρ(ψ)`: `M_2(R)`, `σ` acting by `X ↦ ψ(σ) ρ(σ) X ρ(σ)⁻¹`; `ad ρ(1)` for `ψ = ε`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.7, unnumbered, p. 77.
Catalogue: nt-def-dual-selmer-group. -/
abbrev _root_.Matrix.GeneralLinearGroup.adjointTwist {R G : Type} [CommRing R] [Monoid G]
    (ρ : G →* GL (Fin 2) R) (ψ : G →* Rˣ) : Rep R G :=
  Rep.of { toFun g := ((ψ g : Rˣ) : R) • (adjointRep ρ).ρ g
           map_one' := by simp only [map_one, Units.val_one, one_smul]
           map_mul' g h := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra ℤ_[ℓ] R]
  (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R)
  (hA : Continuous fun p : Gal(AlgebraicClosure ℚ/ℚ) × adjointRep ρ ↦ (adjointRep ρ).ρ p.1 p.2)
  (hAℓ : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ×
    adjointRep (ρ.comp (localRestriction ℓ (ι ℓ))) ↦ (adjointRep _).ρ p.1 p.2)

/-- `H¹_Σ(ℚ, ad⁰ρ) ⊂ H¹(G_ℚ, ad ρ)`: trace-`0` classes, unramified at `p ∉ Σ ∪ {ℓ}`, free at
`p ∈ Σ ∖ {ℓ}`, and at `ℓ` in `H¹_f(G_ℓ, ad⁰ρ)` if `ℓ ∉ Σ`, in `H¹_ss(G_ℓ, ad⁰ρ)` if `ℓ ∈ Σ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.7, unnumbered, pp. 76-77.
Catalogue: nt-def-selmer-group-wiles-adjoint-selmer-group-with-local-condition. -/
def selmerGroupTypeSigma (S : Finset ℕ) : Set (inhomogeneousCohomology (adjointRep ρ) hA 1) :=
  {c | (∃ z, π[hA](z) = c ∧ ∀ σ, trace (ξ[hA;z](σ) : Matrix (Fin 2) (Fin 2) R) = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∉ S → p ≠ ℓ → c ∈ (unramifiedCondition (adjointRep ρ) hA p
      (ι p)).comap (restriction (adjointRep ρ) hA (decompositionGroup p (ι p)) 1).hom) ∧
    ∃ z z', π[hA](z) = c ∧ (∀ σ, ξ[hAℓ;z'](σ) = ξ[hA;z](localRestriction ℓ (ι ℓ) σ)) ∧
      π[hAℓ](z') ∈ if ℓ ∈ S then semistableClasses _ hAℓ else finiteFlatClasses _ hAℓ}

variable (hB : Continuous fun p : Gal(AlgebraicClosure ℚ/ℚ) ×
    adjointTwist ρ ε[_, AlgebraicClosure ℚ, ℓ, R] ↦ (adjointTwist ρ ε[_, _, ℓ, R]).ρ p.1 p.2)
  (hBℓ : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ×
    adjointTwist (ρ.comp (localRestriction ℓ (ι ℓ)))
      ((ε[_, AlgebraicClosure ℚ, ℓ, R]).comp (localRestriction ℓ (ι ℓ))) ↦
    (adjointTwist _ _).ρ p.1 p.2)

/-- `H¹_Σ(ℚ, ad⁰ρ(1)) ⊂ H¹(G_ℚ, ad ρ(1))`: trace-`0` classes, unramified at `p ∉ Σ ∪ {ℓ}`, `0` at
`p ∈ Σ ∖ {ℓ}`, and at `ℓ` in `L_{Σ,ℓ}^⊥` for the local Tate pairing `P` (an argument).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.7, unnumbered, p. 77.
Catalogue: nt-def-dual-selmer-group. -/
def dualSelmerGroupTypeSigma (S : Finset ℕ) {A : Type} [AddCommGroup A]
    (P : inhomogeneousCohomology (adjointRep (ρ.comp (localRestriction ℓ (ι ℓ)))) hAℓ 1 →+
      inhomogeneousCohomology (adjointTwist (ρ.comp (localRestriction ℓ (ι ℓ)))
        ((ε[_, AlgebraicClosure ℚ, ℓ, R]).comp (localRestriction ℓ (ι ℓ)))) hBℓ 1 →+ A) :
    Set (inhomogeneousCohomology (adjointTwist ρ ε[_, AlgebraicClosure ℚ, ℓ, R]) hB 1) :=
  {c | (∃ z, π[hB](z) = c ∧ ∀ σ, trace (ξ[hB;z](σ) : Matrix (Fin 2) (Fin 2) R) = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → if p ∈ S then
      c ∈ LinearMap.ker (restriction _ hB (decompositionGroup p (ι p)) 1).hom else
      c ∈ (unramifiedCondition _ hB p (ι p)).comap
        (restriction _ hB (decompositionGroup p (ι p)) 1).hom) ∧
    ∃ z z', π[hB](z) = c ∧ (∀ σ, ξ[hBℓ;z'](σ) = ξ[hB;z](localRestriction ℓ (ι ℓ) σ)) ∧
      ∀ x ∈ (if ℓ ∈ S then semistableClasses _ hAℓ else finiteFlatClasses _ hAℓ) ∩
        traceZeroClasses _ hAℓ, P x π[hBℓ](z') = 0}

end Rat
