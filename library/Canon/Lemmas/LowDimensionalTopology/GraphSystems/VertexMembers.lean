/-
Marked vertices and finite lists of members describing their isomorphisms.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Systems
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Members of the isomorphisms of two marked vertices

A marked vertex is a group with a parity, marked ends numbered over the whole graph, numbered
mirrors, and a fibre.  A member is a family of actions on the ends with a list of the images of
the mirrors; members are told apart by their places in a list, and a predicate says which
isomorphisms lie at a place.  A list of members for two marked vertices has every isomorphism
that keeps the parity at some place and realises all values of each member.  Two isomorphisms at
one place carry each mirror to conjugates of one mirror and agree at annular ends and in the
determinants at toral ends, and unless they differ by an inner automorphism the even elements
commuting with a mirror never form the group of a closed surface of genus two or more.  So a
place decides colours and signs.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedVertex`, `LowDimensionalTopology.GraphSystems.Member`.
* `LowDimensionalTopology.GraphSystems.InMember`, `LowDimensionalTopology.GraphSystems.IsMemberList`.

## Main results

* `LowDimensionalTopology.GraphSystems.isMemberList_nil`: the empty list, when no isomorphism keeps the
  parities.
-/

open Computability LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.GraphSystems

universe u

variable {G G' : Type u} [Group G] [Group G']

/-- A group with a parity, marked ends, mirrors and a fibre. -/
structure MarkedVertex (G : Type u) [Group G] where
  /-- The parity. -/
  parity : G →* Multiplicative (ZMod 2)
  /-- The marking of an end. -/
  mark : ℕ → MarkedEnd G
  /-- The numbers of the ends at the vertex. -/
  ends : List ℕ
  /-- The reflection of a mirror. -/
  mirror : ℕ → G
  /-- The numbers of the mirrors at the vertex. -/
  mirrors : List ℕ
  /-- The fibre, the identity if there is none. -/
  fibre : G

/-- A family of actions on the ends and the images of the mirrors. -/
abbrev Member : Type := Family × List (ℕ × ℕ)

variable (X : MarkedVertex G) (X' : MarkedVertex G')

/-- An isomorphism that keeps the parity. -/
def KeepsParity (ψ : G ≃* G') : Prop := ∀ g, X'.parity (ψ g) = X.parity g

/-- The isomorphism acts by the data on the ends. -/
def ActsOnEnds (ψ : G ≃* G') (σ : ℕ → ℕ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ e ∈ X.ends, σ e ∈ X'.ends ∧ (X.mark e).ActsBy ψ.toMonoidHom (X'.mark (σ e)) (M e)

/-- The isomorphism and its data on the ends lie in the member. -/
structure InMember (k : Member) (ψ : G ≃* G') (σ : ℕ → ℕ)
    (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ) : Prop where
  /-- The data are values of the family. -/
  agrees : ∃ x, Agrees k.1 x σ M
  /-- They are those of the isomorphism. -/
  actsOnEnds : ActsOnEnds X X' ψ σ M
  /-- The mirrors go where the member says. -/
  mirrors : ∀ j ∈ X.mirrors, ∃ j' ∈ X'.mirrors, (j, j') ∈ k.2 ∧
    IsConj (ψ (X.mirror j)) (X'.mirror j')

/-- **A complete list of members of the isomorphisms of two marked vertices**, with the
predicate that says which isomorphisms lie at a place of the list. -/
structure IsMemberList (L : List Member) (lies : ℕ → G ≃* G' → Prop) : Prop where
  /-- The forms fit. -/
  bounded : ∀ k ∈ L, IsBounded k.1
  /-- A family lists every end once. -/
  nodup : ∀ k ∈ L, (k.1.2.map fun a => a.1.1).Nodup
  /-- A family lists the ends of the vertex. -/
  mem_ends : ∀ k ∈ L, ∀ e, (∃ a ∈ k.1.2, a.1.1 = e) ↔ e ∈ X.ends
  /-- Every isomorphism that keeps the parity and the ends lies at some place. -/
  exists_member : ∀ ψ σ M, KeepsParity X X' ψ → ActsOnEnds X X' ψ σ M →
    ∃ i k, L[i]? = some k ∧ lies i ψ ∧ InMember X X' k ψ σ M
  /-- All values of a member are realised at its place. -/
  realised : ∀ i k, L[i]? = some k → ∀ x σ M, Agrees k.1 x σ M →
    ∃ ψ, KeepsParity X X' ψ ∧ lies i ψ ∧ InMember X X' k ψ σ M
  /-- A member fixes the images of the ends, the determinants, and the annular matrices. -/
  agree_end : ∀ k ∈ L, ∀ x x' σ σ' M M', Agrees k.1 x σ M → Agrees k.1 x' σ' M' →
    ∀ e ∈ X.ends, σ e = σ' e ∧ (M e).det = (M' e).det ∧
      ((X.mark e).isRight → M e = M' e)
  /-- A member gives each mirror one image. -/
  mirror_fun : ∀ k ∈ L, ∀ j j₁ j₂, (j, j₁) ∈ k.2 → (j, j₂) ∈ k.2 → j₁ = j₂
  /-- Two isomorphisms at one place differ by an inner automorphism, or no mirror has the group
  of a closed surface of genus two or more as its even centraliser. -/
  inner_or_small : ∀ i k, L[i]? = some k →
    (∀ ψ ψ' σ σ' M M', lies i ψ → lies i ψ' → InMember X X' k ψ σ M →
      InMember X X' k ψ' σ' M' → KeepsParity X X' ψ → KeepsParity X X' ψ' →
        ∃ x, ∀ g, ψ' g = x * ψ g * x⁻¹) ∨
    ∀ j ∈ X.mirrors, ∀ g : ℕ, 2 ≤ g →
      IsEmpty (↥(Subgroup.centralizer {X.mirror j} ⊓ X.parity.ker) ≃*
        PresentedGroup {Port.SurfaceWord.orientableWord g})

variable {X X'} {L : List Member} {lies : ℕ → G ≃* G' → Prop}

/-- Vertices without isomorphisms that keep parity and ends have the empty list. -/
theorem isMemberList_nil (h : ∀ ψ σ M, KeepsParity X X' ψ → ¬ ActsOnEnds X X' ψ σ M) :
    IsMemberList X X' [] lies :=
  ⟨by simp, by simp, by simp, fun ψ σ M hψ hact => absurd hact (h ψ σ M hψ), by simp, by simp,
    by simp, by simp⟩

end LowDimensionalTopology.GraphSystems
