import Mathlib.Topology.Algebra.Module.Basic
import Canon.LinearAlgebra.RootSystem.Parabolic

noncomputable section

open Set

namespace RootPairing

section Arrangement
variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The arrangement of the hyperplanes `𝔞_Θ ∩ 𝔞_α`, `α ∈ Σ ∖ Σ_Θ`, in `𝔞_Θ`: the kernels of the
restrictions `α|_{𝔞_Θ}`, each nonzero (automatic for `α ∉ Σ_Θ`; the clause makes it a hyperplane).
See more: casselman-admissible-representations, §1.2, unnumbered (p. 8).
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
def rootArrangement (Θ : Set ι) : HyperplaneArrangement (P.rootVanishingSubspace Θ) where
  hyperplanes := {H | ∃ i, i ∉ P.rootSubsystem Θ ∧
    (P.toLinearMap (P.root i)).domRestrict (P.rootVanishingSubspace Θ) ≠ 0 ∧
    H = LinearMap.ker ((P.toLinearMap (P.root i)).domRestrict (P.rootVanishingSubspace Θ))}
  finite := (finite_range fun i =>
      LinearMap.ker ((P.toLinearMap (P.root i)).domRestrict (P.rootVanishingSubspace Θ))).subset
    (by rintro _ ⟨i, -, -, rfl⟩; exact ⟨i, rfl⟩)
  isHyperplane := by rintro _ ⟨i, -, hi, rfl⟩; exact ⟨_, hi, rfl⟩

/-- The regular points `𝔞_Θ^reg`: the points of `𝔞_Θ` on no hyperplane `𝔞_Θ ∩ 𝔞_α`, `α ∉ Σ_Θ`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 8).
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
def regularPoints (Θ : Set ι) : Set (P.rootVanishingSubspace Θ) :=
  (⋃ H ∈ (P.rootArrangement Θ).hyperplanes, (H : Set (P.rootVanishingSubspace Θ)))ᶜ

end Arrangement

namespace Base

section Conjugation
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- The conjugate `Θ̄ = w_{ℓ,Ω} w_{ℓ,Θ}(Θ) = -w_{ℓ,Ω}(Θ)` of `Θ` in `Ω`: the `j` with
`-α_j = w_{ℓ,Ω}(α_i)` for some `i ∈ Θ`, `w_{ℓ,Ω}` the longest element of `W_Ω`. For `Ω = Δ` this
is the conjugate of `Θ` in `Δ`.
See more: casselman-admissible-representations, §1.1, unnumbered (p. 8).
Catalogue: nt-def-conjugate-of-a-subset-of-simple-roots. -/
def conjugateIn (Ω Θ : Set ι) : Set ι :=
  {j | ∃ w, b.IsParabolicLongestElement (P.rootSubsystem Ω) w ∧
    ∃ i ∈ Θ, P.weylGroupToPerm w i = P.reflectionPerm j j}

/-- `x` is the elementary conjugation `w_{ℓ,Ω} w_{ℓ,Θ}` of `Θ` maximal proper in `Ω ⊆ Δ`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 9).
Catalogue: nt-def-elementary-conjugation. -/
def IsElementaryConjugation (Θ Ω : Set ι) (x : P.weylGroup) : Prop :=
  Ω ⊆ b.support ∧ (∃ a ∈ Ω, Θ = Ω \ {a}) ∧
    ∃ u v, b.IsParabolicLongestElement (P.rootSubsystem Ω) u ∧
      b.IsParabolicLongestElement (P.rootSubsystem Θ) v ∧ x = u * v

end Conjugation

section Chamber
variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)

/-- The cone `C_Θ = {x ∈ 𝔞_Θ | α(x) > 0 for all α ∈ Δ ∖ Θ}`, a chamber of `𝔞_Θ`; `C_∅ = C`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 8).
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
def fundamentalChamber (Θ : Set ι) : Set N :=
  {x | x ∈ P.rootVanishingSubspace Θ ∧ ∀ i ∈ b.support, i ∉ Θ → 0 < P.toLinearMap (P.root i) x}

/-- The height of a chamber `D` of `𝔞_Θ`: its gallery distance from `C_Θ`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 8).
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
def chamberHeight (Θ : Set ι) (D : Set (P.rootVanishingSubspace Θ)) : ℕ∞ :=
  (P.rootArrangement Θ).chamberDist (Subtype.val ⁻¹' b.fundamentalChamber Θ) D

/-- The set `w C_Ω ∩ 𝔞_Θ` as a subset of `𝔞_Θ` (for `w ∈ W(Θ, Ω)` it is `w C_Ω`): the `x` with
`w⁻¹ x ∈ C_Ω`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 10).
Catalogue: nt-def-height-of-an-element-w-w. -/
def translateChamber (Θ Ω : Set ι) (w : P.weylGroup) : Set (P.rootVanishingSubspace Θ) :=
  {x | Equiv.coweightEquiv P P w.1 x ∈ b.fundamentalChamber Ω}

/-- The height `ht(w)` of `w ∈ W(Θ, Ω)`: the height of the chamber `w C_Ω` of `𝔞_Θ`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 10).
Catalogue: nt-def-height-of-an-element-w-w. -/
def weylHeight (Θ Ω : Set ι) (w : P.weylGroup) : ℕ∞ :=
  b.chamberHeight Θ (b.translateChamber Θ Ω w)

/-- A gallery `C_Θ = C₀, C₁, …, Cₙ` of `𝔞_Θ` with its labels: `Cᵢ = wᵢ C_{Ωᵢ}` with `Ωᵢ ⊆ Δ` and
`wᵢ ∈ W(Θ, Ωᵢ)` (i.e. `wᵢ Ωᵢ = Θ`), starting from `(Ω₀, w₀) = (Θ, 1)`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 9).
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
structure LabelledGallery (Θ : Set ι) where
  /-- The gallery `C₀, …, Cₙ`. -/
  gallery : (P.rootArrangement Θ).Gallery
  /-- The associate `Ωᵢ` of `Θ` labelling `Cᵢ`. -/
  label : Fin (gallery.length + 1) → Set ι
  /-- The element `wᵢ` with `Cᵢ = wᵢ C_{Ωᵢ}`. -/
  elt : Fin (gallery.length + 1) → P.weylGroup
  /-- `Ωᵢ ⊆ Δ`. -/
  label_subset : ∀ k, label k ⊆ b.support
  /-- `wᵢ ∈ W(Θ, Ωᵢ)`: `wᵢ Ωᵢ = Θ`. -/
  image_label : ∀ k, P.weylGroupToPerm (elt k) '' label k = Θ
  /-- `Cᵢ = wᵢ C_{Ωᵢ}`. -/
  chamber_eq : ∀ k, gallery.chamber k = b.translateChamber Θ (label k) (elt k)
  /-- `Ω₀ = Θ`. -/
  label_zero : label 0 = Θ
  /-- `w₀ = 1`, so that `C₀ = C_Θ`. -/
  elt_zero : elt 0 = 1

namespace LabelledGallery
variable {b} {Θ : Set ι} (g : b.LabelledGallery Θ)

/-- The word `x₁, …, xₙ`, `xᵢ = w_{i-1}⁻¹ wᵢ`, of elementary conjugations read off a gallery from
`C_Θ` (each `xᵢ` is one by Lemma 1.2.4, and `wₙ = x₁ ⋯ xₙ`).
See more: casselman-admissible-representations, §1.2, unnumbered (p. 9).
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
def word : List P.weylGroup :=
  List.ofFn fun k : Fin g.gallery.length => (g.elt k.castSucc)⁻¹ * g.elt k.succ

/-- The representation `wₙ = x₁ ⋯ xₙ` read off the gallery is primitive: `Ωᵢ ≠ Ω_{i-1}` for all
`i`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 9).
Catalogue: nt-def-primitive-representation-as-a-product-of-elementary-conjugat. -/
def IsPrimitive : Prop :=
  ∀ k : Fin g.gallery.length, g.label k.castSucc ≠ g.label k.succ

end LabelledGallery

end Chamber

end Base

end RootPairing
