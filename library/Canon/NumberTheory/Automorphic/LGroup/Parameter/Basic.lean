import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Canon.NumberTheory.GaloisRepresentation.AdicLocalSystem
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Valuation.RamificationGroup

noncomputable section

universe u

open HopfAlgebra

namespace ValuationSubring

variable {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs]

/-- `g` in the decomposition group of the place `B` of `Fs` is a geometric Frobenius at `B`: the
library's `B.IsGeomFrobenius (g : Fs ≃ₐ[F] Fs)` (rt-def-frobenius-conjugacy-class), i.e. `g⁻¹` acts
on the residue field `k(B)` as the arithmetic Frobenius `x ↦ x^q`, `q = #k(v)`, `v = B ∩ F`.
`Fr_B = Fr(B)⁻¹`.
See more: frenkel-lectures-langlands-cft, p. 15, prose.
Catalogue: rt-def-geometric-frobenius-2. -/
def IsGeomFrobAt (B : ValuationSubring Fs) (g : B.decompositionSubgroup F) : Prop :=
  B.IsGeomFrobenius (g : Fs ≃ₐ[F] Fs)

end ValuationSubring

namespace LanglandsDual

section Galois

variable {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs] {M : Type*} [Monoid M]

/-- `σ` on `Gal(Fs/F)` is unramified at the place `v` of `F`: it kills the inertia group of every
place of `Fs` over `v` (the library's `MonoidHom.IsUnramifiedAt` at every place over `v`).
See more: frenkel-lectures-langlands-cft, §5.3, p. 59-60, prose.
Catalogue: rt-def-l-parameter. -/
def IsUnramifiedAt (σ : (Fs ≃ₐ[F] Fs) →* M) (v : ValuationSubring F) : Prop :=
  ∀ B : ValuationSubring Fs, B.comap (algebraMap F Fs) = v → σ.IsUnramifiedAt B

/-- The Frobenius elements `σ(Fr_x)` of `σ` at the place `x = v`: the images of the geometric
Frobenius elements at the places of `Fs` over `v` (one conjugacy class if `σ` is unramified at `v`).
See more: frenkel-lectures-langlands-cft, §5.3, p. 59-60, prose.
Catalogue: rt-def-l-parameter. -/
def frobeniusSet (σ : (Fs ≃ₐ[F] Fs) →* M) (v : ValuationSubring F) : Set M :=
  {m | ∃ (B : ValuationSubring Fs) (g : B.decompositionSubgroup F),
    B.comap (algebraMap F Fs) = v ∧ B.IsGeomFrobAt g ∧ σ (g : Fs ≃ₐ[F] Fs) = m}

end Galois

variable (E : Type u) [Field E] (Hv : Type u) [CommRing Hv] [HopfAlgebra E Hv]

/-- The topology on `Ǧ(E)` induced by that of `E`: the coarsest making every coordinate
`g ↦ g(h)`, `h ∈ E[Ǧ]`, continuous (the `ℓ`-adic topology on `Ǧ(Q̄ℓ)`).
See more: frenkel-lectures-langlands-cft, §5.3, p. 59-60, prose.
Catalogue: rt-def-l-parameter. -/
@[instance_reducible]
def pointsTopology [TopologicalSpace E] : TopologicalSpace (Points E Hv E) :=
  TopologicalSpace.induced (fun g h => (g : WithConv (Hv →ₐ[E] E)).ofConv h) inferInstance

/-- An L-parameter (Galois parameter) of split `G`: a continuous homomorphism
`σ : Gal(Fs/F) → ᴸG(E) = Ǧ(E)`, `Ǧ = Spec Hv`, unramified at all but finitely many places of `F`.
See more: frenkel-lectures-langlands-cft, §5.3, p. 59-60, prose.
Catalogue: rt-def-l-parameter. -/
structure LParameter (F Fs : Type*) [Field F] [Field Fs] [Algebra F Fs] [TopologicalSpace E] where
  /-- The homomorphism `σ`. -/
  toHom : (Fs ≃ₐ[F] Fs) →* Points E Hv E
  /-- `σ` is continuous (Krull topology; the topology of `E` on `Ǧ(E)`). -/
  continuous : @Continuous _ _ _ (pointsTopology E Hv) toHom
  /-- `σ` is unramified at almost all places. -/
  finite_ramified : {v : ValuationSubring F | ¬ IsUnramifiedAt toHom v}.Finite

variable {E Hv} in
/-- The right translation `ρ_g = (1 ⊗ g) ∘ Δ` of `E[Ǧ]` by `g ∈ Ǧ(E)`: `(ρ_g f)(x) = f(xg)`.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
def rightTranslation (g : Points E Hv E) : Module.End E Hv :=
  (TensorProduct.rid E Hv).toLinearMap ∘ₗ
    ((g : WithConv (Hv →ₐ[E] E)).ofConv.toLinearMap.lTensor Hv ∘ₗ Coalgebra.comul)

variable {E Hv} in
/-- `g ∈ Ǧ(E)` is semisimple: its right translation on `E[Ǧ]` is a semisimple endomorphism.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
def IsSemisimplePoint (g : Points E Hv E) : Prop := (rightTranslation g).IsSemisimple

variable {E Hv} in
/-- `g ∈ Ǧ(E)` is unipotent: `ρ_g - 1` is locally nilpotent on `E[Ǧ]`.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
def IsUnipotentPoint (g : Points E Hv E) : Prop := (rightTranslation g).maxGenEigenspace 1 = ⊤

/-- An admissible tamely ramified homomorphism `W'_F → ᴸG`, `q` the residue cardinality of `F`:
the images `γ` of Frobenius and `N` of monodromy, generators of the tame quotient
`⟨F, M | F M F⁻¹ = M^q⟩`, with `γ N γ⁻¹ = N^q`, `γ` semisimple and `N` unipotent.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
structure AdmissibleTameParameter (q : ℕ) where
  /-- `γ`, the image of Frobenius, and `N`, the image of monodromy. -/
  (frob monodromy : Points E Hv E)
  conj_eq : frob * monodromy * frob⁻¹ = monodromy ^ q
  isSemisimple : IsSemisimplePoint frob
  isUnipotent : IsUnipotentPoint monodromy

/-- The Zariski topology on `Ǧ(E)`, induced by `g ↦ ker g ∈ Spec E[Ǧ]`.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-component-group-centralizer. -/
@[instance_reducible]
def pointsZariski : TopologicalSpace (Points E Hv E) :=
  TopologicalSpace.induced (fun g => (⟨RingHom.ker (g : WithConv (Hv →ₐ[E] E)).ofConv,
    RingHom.ker_isPrime _⟩ : PrimeSpectrum Hv)) inferInstance

/-- Lusztig's component group `C(γ, N) = π₀ Z_{ᴸG}(γ, N)`, `E` algebraically closed (the source's
`ℂ`): the simultaneous centraliser `Z` of `γ` and `N` in `Ǧ(E)` modulo the normal subgroup
generated by the Zariski component of `1` in `Z`. Without `IsAlgClosed E` this is not `π₀`.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-component-group-centralizer. -/
abbrev ComponentGroup [IsAlgClosed E] (γ N : Points E Hv E) : Type u :=
  Subgroup.centralizer {γ, N} ⧸ Subgroup.normalClosure
    ((↑) ⁻¹' @connectedComponentIn _ (pointsZariski E Hv) (Subgroup.centralizer {γ, N} : Set _) 1 :
      Set (Subgroup.centralizer ({γ, N} : Set (Points E Hv E))))

/-- The map `Z(ᴸG) → C(γ, N)` from the centre of `Ǧ(E)`, `E` algebraically closed.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-component-group-centralizer. -/
def centerToComponentGroup [IsAlgClosed E] (γ N : Points E Hv E) :
    Subgroup.center (Points E Hv E) →* ComponentGroup E Hv γ N :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion (Subgroup.center_le_centralizer _))

variable {E Hv} in
/-- Lusztig's extra parameter, `E` algebraically closed: an irreducible representation `ρ` of
`C(γ, N)` on which the centre of `ᴸG` acts trivially.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-component-group-centralizer. -/
def IsComponentGroupParameter [IsAlgClosed E] {γ N : Points E Hv E} {V : Type*} [AddCommGroup V]
    [Module E V] (ρ : Representation E (ComponentGroup E Hv γ N) V) : Prop :=
  ρ.IsIrreducible ∧ ∀ z, ρ (centerToComponentGroup E Hv γ N z) = 1

variable {E Hv} in
/-- The L-packet of an admissible parameter `φ` for an assignment `rec` of parameters to the
(classes of) irreducible smooth representations `Irr` of `G(F)`: the `π` whose parameter is
`Ǧ(E)`-conjugate to `φ`.
See more: frenkel-langlands-loop-groups, §10.4.1, prose.
Catalogue: rt-def-l-packet. -/
def LPacket {q : ℕ} {Irr : Type*} (rec : Irr → AdmissibleTameParameter E Hv q)
    (φ : AdmissibleTameParameter E Hv q) : Set Irr :=
  {π | ∃ g : Points E Hv E, g * (rec π).frob * g⁻¹ = φ.frob ∧
    g * (rec π).monodromy * g⁻¹ = φ.monodromy}

/-- A Langlands correspondence for split `G` (first approximation): a relation between automorphic
representations `π ∈ A` (the cuspidal, almost everywhere unramified ones), with Hecke classes
`γ_v(π) = hecke π v`, and L-parameters `σ`, attaching a parameter to every `π`, such that if
`π ↔ σ` then `σ(Fr_v) ∈ γ_v(π)` at almost all places `v`.
See more: frenkel-lectures-langlands-cft, §5.3, p. 60, prose.
See more: gaitsgory-recent-progress-bourbaki, §2.1.4.
Catalogue: rt-def-langlands-correspondence. -/
structure LanglandsCorrespondence (F Fs : Type*) [Field F] [Field Fs] [Algebra F Fs] {A : Type*}
    [TopologicalSpace E] (hecke : A → ValuationSubring F → ConjClasses (Points E Hv E)) where
  /-- `π ↔ σ`. -/
  Corresponds : A → LParameter E Hv F Fs → Prop
  compatible : ∀ π σ, Corresponds π σ → ∀ᶠ v in Filter.cofinite,
    ∀ x ∈ frobeniusSet σ.toHom v, ConjClasses.mk x = hecke π v
  /-- Every `π` has a parameter. -/
  exists_corresponds : ∀ π, ∃ σ, Corresponds π σ

variable {E Hv} in
/-- Langlands functoriality for split `G` and `H` not necessarily split, along
`φ : Gal(Fs/F) ⋉ ᴸH = Ȟ(E) ⋊ Gal(Fs/F) → ᴸG(E)` (`Gal` acting on `Ȟ = Spec Hh` through `act`;
split `H` is the trivial action): `πG` is a functorial transfer of `πH` if at almost all places
`v`, `φ(x) ∈ γ_v(πG)` for every `x` in the Hecke class `γ_v(πH)` of `ᴸH` lying over a geometric
Frobenius at a place over `v`. For `H = 1` it is the compatibility of the Langlands correspondence
with `σ = φ(1 ⋊ ·)`.
See more: frenkel-lectures-langlands-cft, footnote 44, p. 60.
Catalogue: rt-def-langlands-functoriality-principle. -/
def IsFunctorialTransfer {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs] {Hh : Type u}
    [CommRing Hh] [HopfAlgebra E Hh]
    {act : (Fs ≃ₐ[F] Fs) →* CategoryTheory.Aut (convPointsFunctor E Hh)} {AH AG : Type*}
    (φ : SemidirectLGroup act (.of E E) →* Points E Hv E)
    (heckeH : AH → ValuationSubring F → ConjClasses (SemidirectLGroup act (.of E E)))
    (heckeG : AG → ValuationSubring F → ConjClasses (Points E Hv E)) (πH : AH) (πG : AG) : Prop :=
  ∀ᶠ v in Filter.cofinite, ∀ x : SemidirectLGroup act (.of E E), ConjClasses.mk x = heckeH πH v →
    x.right ∈ frobeniusSet (MonoidHom.id _) v → ConjClasses.mk (φ x) = heckeG πG v

end LanglandsDual
