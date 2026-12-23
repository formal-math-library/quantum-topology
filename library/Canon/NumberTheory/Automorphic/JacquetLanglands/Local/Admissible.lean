import Canon.NumberTheory.PAdicHodge.Representation
import Canon.RepresentationTheory.Smooth.Admissible
import Canon.RepresentationTheory.Smooth.Measure
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open MeasureTheory ValuativeRel

/-- `S(X, E)`: locally constant compactly supported `f : X → E`, `E` complex; `S(F^×, E)` for
`X = Fˣ`. Canon's `smoothCompactSupportVec ℂ X E`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 17).
Catalogue: nt-def-the-space-s-f-x-of-locally-constant-compactly-supported-x-va. -/
abbrev compactlySupportedLocallyConstant (X E : Type*) [TopologicalSpace X] [AddCommGroup E]
    [Module ℂ E] : Submodule ℂ (X → E) :=
  smoothCompactSupportVec ℂ X E

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The smooth vectors of `ρ`: the `v ∈ V` fixed by some open subgroup (open stabiliser).
See more: jacquet-langlands-gl2, condition (2.1) (p. 12).
Catalogue: nt-def-smooth-representation-2. -/
def smoothVectors : Submodule k V where
  carrier := {v | ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g ∈ K, ρ g v = v}
  zero_mem' := ⟨⊤, by simp only [Subgroup.coe_top, isOpen_univ], fun _ _ => map_zero _⟩
  add_mem' := fun ⟨K, hK, hv⟩ ⟨L, hL, hw⟩ => ⟨K ⊓ L, by rw [Subgroup.coe_inf]; exact hK.inter hL,
    fun g hg => by rw [map_add, hv g (Subgroup.mem_inf.mp hg).1, hw g (Subgroup.mem_inf.mp hg).2]⟩
  smul_mem' c _ := fun ⟨K, hK, hv⟩ => ⟨K, hK, fun g hg => by rw [map_smul, hv g hg]⟩

/-- Membership in `smoothVectors`, by definition: `v` is fixed by some open subgroup.
See more: jacquet-langlands-gl2, condition (2.1) (p. 12).
Catalogue: nt-def-smooth-representation-2. -/
@[simp] lemma mem_smoothVectors {v : V} :
    v ∈ ρ.smoothVectors ↔ ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g ∈ K, ρ g v = v := Iff.rfl

/-- Condition (2.2) relative to `K` (`GL(2, 𝒪_F)` in the source): `V^{K'}` is finite-dimensional
for every open subgroup `K' ≤ K`.
See more: jacquet-langlands-gl2, condition (2.2) (p. 12).
Catalogue: nt-def-condition-2-2-finiteness-under-open-compact-subgroups. -/
def FiniteDimensionalInvariantsBelow (K : Subgroup G) : Prop :=
  ∀ K' : Subgroup G, K' ≤ K → IsOpen (K' : Set G) →
    FiniteDimensional k (Representation.invariants (ρ.comp K'.subtype))

/-- The contragredient `π̃`: `λ ↦ λ ∘ π(g⁻¹)` on the smooth linear forms `Ṽ ⊆ V*`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 14).
Catalogue: nt-def-contragredient-representation-3. -/
def contragredient [ContinuousMul G] : Representation k G ρ.dual.smoothVectors :=
  ρ.dual.subrepresentation _ fun h f ⟨K, hK, hf⟩ =>
    ⟨K.comap (MulAut.conj h⁻¹).toMonoidHom,
      show IsOpen ((fun g => h⁻¹ * g * h⁻¹⁻¹) ⁻¹' (K : Set G)) from hK.preimage (by fun_prop),
      fun g hg => by
        have hg' : h⁻¹ * g * h⁻¹⁻¹ ∈ K := hg
        have e : g * h = h * (h⁻¹ * g * h⁻¹⁻¹) := by group
        rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hf _ hg']⟩

end Representation

namespace IsNonarchimedeanLocalField.GLTwo

open Matrix

section Twist

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The twist `(χ ⊗ π)(g) = χ(det g) π(g)` on `V`, `χ` a (quasi-)character of `F^×`; Canon's
`Representation.twist` by the character `χ ∘ det` of `GL(2, F)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 14).
Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
abbrev twist (χ : Fˣ →* ℂˣ) (ρ : Representation ℂ (GL (Fin 2) F) V) :
    Representation ℂ (GL (Fin 2) F) V :=
  ρ.twist (χ.comp GeneralLinearGroup.det)

/-- The value of the twist at `g`, by definition: `χ(det g) • π(g)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 14).
Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
@[simp] lemma twist_apply (χ : Fˣ →* ℂˣ) (ρ : Representation ℂ (GL (Fin 2) F) V)
    (g : GL (Fin 2) F) : twist χ ρ g = ((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • ρ g := rfl

/-- The one-dimensional representation `g ↦ χ(det g)` of `GL(2, F)`, also written `χ`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 14).
Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
def detCharacter (χ : Fˣ →* ℂˣ) : Representation ℂ (GL (Fin 2) F) ℂ :=
  twist χ (Representation.trivial ℂ (GL (Fin 2) F) ℂ)

end Twist

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `GL(2, 𝒪_F)`, the image of `GL (Fin 2) 𝒪[F]` in `GL(2, F)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-hecke-algebra-10. -/
def integers : Subgroup (GL (Fin 2) F) :=
  (GeneralLinearGroup.map (𝒪[F]).subtype).range

/-- `H_F`: locally constant compactly supported `f : GL(2, F) → ℂ`, with `convolution`; Canon's
`smoothCompactSupport` at `GL(2, F)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-hecke-algebra-10. -/
abbrev heckeAlgebra : Submodule ℂ (GL (Fin 2) F → ℂ) :=
  smoothCompactSupport (GL (Fin 2) F)

open Classical in
/-- `ξ_σ(g) = dim(σ) · tr σ(g⁻¹)` for `g ∈ GL(2, 𝒪_F)`, extended by `0` to `GL(2, F)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-elementary-idempotents-of-h-f. -/
def characterIdempotent {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (integers F) W) (g : GL (Fin 2) F) : ℂ :=
  if hg : g ∈ integers F then
    Module.finrank ℂ W * LinearMap.trace ℂ W (σ (⟨g, hg⟩ : integers F)⁻¹) else 0

/-- `ξ = Σ_i ξ_{σ_i}`, `σ_i` pairwise inequivalent finite-dimensional smooth irreducible
representations of `GL(2, 𝒪_F)`: an elementary idempotent of `H_F`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-elementary-idempotents-of-h-f. -/
def IsElementaryIdempotent (ξ : GL (Fin 2) F → ℂ) : Prop :=
  ∃ (r : ℕ) (W : Fin r → Type) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℂ (W i))
    (σ : ∀ i, Representation ℂ (integers F) (W i)),
    (∀ i, FiniteDimensional ℂ (W i) ∧ (σ i).IsSmooth ∧ (σ i).IsIrreducible) ∧
    Pairwise (fun i j => IsEmpty ((σ i).Equiv (σ j))) ∧ ξ = ∑ i, characterIdempotent F (σ i)

/-- An admissible representation of `GL(2, F)`: (2.1) and (2.2) for `K = GL(2, 𝒪_F)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-admissible-representation-6. -/
def IsAdmissible (ρ : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  ρ.IsSmooth ∧ ρ.FiniteDimensionalInvariantsBelow (integers F)

/-- Standing convention: an irreducible representation of `GL(2, F)` is admissible.
See more: jacquet-langlands-gl2, §2, unnumbered, prose (p. 13).
Catalogue: nt-not-standing-convention-irreducible-means-admissible-and-irreduc. -/
def IsIrreducibleAdmissible (ρ : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  IsAdmissible F ρ ∧ ρ.IsIrreducible

/-- Unitary: admissible with an invariant positive definite hermitian form (conjugate-linear
in the first variable; hermitian is Mathlib's `LinearMap.IsSymm`).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 15).
Catalogue: nt-def-unitary-representation-2. -/
def IsUnitary (ρ : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  IsAdmissible F ρ ∧ ∃ B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, B.IsSymm ∧
    (∀ v, v ≠ 0 → 0 < (B v v).re) ∧ ∀ g v w, B (ρ g v) (ρ g w) = B v w

section Hecke

variable [MeasurableSpace (GL (Fin 2) F)]

open Classical in
/-- A Haar measure `dg` on `GL(2, F)` (Borel σ-algebra) with `vol(GL(2, 𝒪_F)) = 1` (chosen; `0`
if none).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-hecke-algebra-10. -/
def haar [BorelSpace (GL (Fin 2) F)] : Measure (GL (Fin 2) F) :=
  if h : ∃ μ : Measure (GL (Fin 2) F), μ.IsHaarMeasure ∧ μ (integers F : Set (GL (Fin 2) F)) = 1
  then h.choose else 0

/-- The product of `H_F`: `(f₁ * f₂)(h) = ∫ f₁(g) f₂(g⁻¹ h) dg`; Canon's `heckeConvolution`
against `haar F`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 12).
Catalogue: nt-def-hecke-algebra-10. -/
abbrev convolution [BorelSpace (GL (Fin 2) F)] (f₁ f₂ : GL (Fin 2) F → ℂ) : GL (Fin 2) F → ℂ :=
  heckeConvolution (haar F) f₁ f₂

/-- A representation of `H_F`: linear `π : H_F → End V` with `π(f₁ * f₂) = π(f₁) π(f₂)` wherever
`f₁ * f₂ ∈ H_F` (always); `HeckeRepresentation` against `haar F`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 13).
Catalogue: nt-def-admissible-representation-8. -/
abbrev HeckeRep [BorelSpace (GL (Fin 2) F)] (V : Type*) [AddCommGroup V] [Module ℂ V] : Type _ :=
  HeckeRepresentation (haar F) V

namespace HeckeRep

variable {F} [BorelSpace (GL (Fin 2) F)] (π : HeckeRep F V)

/-- Admissible in the sense of Jacquet–Langlands: (2.3) each `v` is `π(f)v` for some `f`; (2.4)
each elementary idempotent has finite-dimensional range. (Not Getz–Hahn's
`HeckeRepresentation.IsAdmissible`.)
See more: jacquet-langlands-gl2, §2, unnumbered (p. 13).
Catalogue: nt-def-admissible-representation-8. -/
def IsJLAdmissible : Prop :=
  (∀ v, ∃ f, π.act f v = v) ∧ ∀ ξ : heckeAlgebra F, IsElementaryIdempotent F ξ →
    FiniteDimensional ℂ (LinearMap.range (π.act ξ))

/-- `π` is irreducible: `V ≠ 0` and the only `H_F`-stable subspaces are `0` and `V`.
See more: jacquet-langlands-gl2, §2, unnumbered, prose (p. 13).
Catalogue: nt-not-standing-convention-irreducible-means-admissible-and-irreduc. -/
def IsIrreducible : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ f, W ≤ W.comap (π.act f)) → W = ⊥ ∨ W = ⊤

/-- Standing convention: an irreducible representation of `H_F` is admissible (in the sense of
`IsJLAdmissible`).
See more: jacquet-langlands-gl2, §2, unnumbered, prose (p. 13).
Catalogue: nt-not-standing-convention-irreducible-means-admissible-and-irreduc. -/
def IsIrreducibleJLAdmissible : Prop := π.IsJLAdmissible ∧ π.IsIrreducible

end HeckeRep

end Hecke

end IsNonarchimedeanLocalField.GLTwo
