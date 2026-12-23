/-
The peripheral structure of the complement of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceLifts

/-!
# The peripheral structure

The lifts of the neighbourhoods of the components of the link to the universal cover of the
complement are indexed by a type on which the deck transformations act.  Each has a meridian, the
only one up to inversion, and a shift that commutes with it; a deck transformation that keeps two
of them in their place and fixes one is trivial on the other.  These facts concern the covering
alone, so any one geometric structure on the complement serves to prove them for all.

## Main definition

* `FundamentalShadowLink.Periphery`.
-/

noncomputable section

open Set Topology Function

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {E : Type*} [TopologicalSpace E]
  [SimplyConnectedSpace E] {p : E → D.Complement}

/-- The indices of the lifted neighbourhoods of the components of the link, with their meridians,
shifts and tubes. -/
structure Periphery (hp : IsCoveringMap p) (ι : Type*) where
  /-- The component of the link. -/
  comp : ι → ConnectedComponents D.link
  /-- The meridian. -/
  mer : ι → deckTransformations p
  /-- A transformation along the component. -/
  shift : ι → deckTransformations p
  commute_shift : ∀ i, Commute (mer i) (shift i)
  exists_conj : ∀ φ i, ∃ j, comp j = comp i ∧
    (φ * mer i * φ⁻¹ = mer j ∨ φ * mer i * φ⁻¹ = (mer j)⁻¹)
  eq_of_conj : ∀ i j,
    mer i * mer j * (mer i)⁻¹ = mer j ∨ mer i * mer j * (mer i)⁻¹ = (mer j)⁻¹ → i = j
  eq_of_zpow : ∀ i j (m n r : ℤ),
    mer i ^ m * shift i ^ n = mer j ^ r → n = 0 ∧ (r ≠ 0 → j = i)
  zpow_mer_eq_one : ∀ i (n : ℤ), mer i ^ n = 1 → n = 0
  mem_zpowers_of_zpow : ∀ i φ (n : ℤ), φ ^ n = mer i → φ ∈ Subgroup.zpowers (mer i)
  exists_index : ∀ (L : D.PieceLift p) (e : Equiv.Perm (Fin 4)), ∃ i,
    comp i = D.strand L.vertex (strandBetween (e 2) (e 3)) ∧
      (PieceLift.meridian hp L (e 0) (e 1) = mer i ∨
        PieceLift.meridian hp L (e 0) (e 1) = (mer i)⁻¹)
  exists_piece : ∀ i, ∃ (L : D.PieceLift p) (e : Equiv.Perm (Fin 4)),
    comp i = D.strand L.vertex (strandBetween (e 2) (e 3)) ∧
      (PieceLift.meridian hp L (e 0) (e 1) = mer i ∨
        PieceLift.meridian hp L (e 0) (e 1) = (mer i)⁻¹)
  meridian_ne : ∀ (L : D.PieceLift p) (i : ι) (k l m : Fin 4), k ≠ l → k ≠ m → l ≠ m →
    (PieceLift.meridian hp L k l = mer i ∨ PieceLift.meridian hp L k l = (mer i)⁻¹) →
      ¬(PieceLift.meridian hp L k m = mer i ∨ PieceLift.meridian hp L k m = (mer i)⁻¹)
  meridian_cross_ne : ∀ (L : D.PieceLift p) (i m : Fin 4) (j : ι), i ≠ m →
    (PieceLift.meridian hp L i m = mer j ∨ PieceLift.meridian hp L i m = (mer j)⁻¹) →
      ¬(PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
            (D.gluing (L.vertex, i) m) = mer j ∨
        PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
            (D.gluing (L.vertex, i) m) = (mer j)⁻¹)
  /-- The neighbourhood of a component. -/
  nbhd : ConnectedComponents D.link → Set D.Space
  /-- A smaller neighbourhood. -/
  inner : ConnectedComponents D.link → Set D.Space
  isOpen_nbhd : ∀ c, IsOpen (nbhd c)
  isOpen_inner : ∀ c, IsOpen (inner c)
  mem_inner : ∀ y : D.link, (y : D.Space) ∈ inner (ConnectedComponents.mk y)
  closure_inner : ∀ c, closure (inner c) ⊆ nbhd c
  disjoint_nbhd : Pairwise (Disjoint on fun c => closure (nbhd c))
  /-- The tube of a point over a neighbourhood. -/
  tube : E → ι
  comp_tube : ∀ c x, (p x : D.Space) ∈ nbhd c → comp (tube x) = c
  eventually_tube : ∀ c x, (p x : D.Space) ∈ nbhd c → ∀ᶠ y in 𝓝 x, tube y = tube x
  tube_deck : ∀ c (φ : deckTransformations p) x, (p x : D.Space) ∈ nbhd c →
    φ * mer (tube x) * φ⁻¹ = mer (tube (φ.1 x)) ∨
      φ * mer (tube x) * φ⁻¹ = (mer (tube (φ.1 x)))⁻¹

namespace Periphery

variable {hp : IsCoveringMap p} {ι : Type*} (P : D.Periphery hp ι)

/-- Indices with the same meridian up to inversion are equal. -/
theorem mer_injective {i j : ι} (h : P.mer i = P.mer j ∨ P.mer i = (P.mer j)⁻¹) : i = j :=
  P.eq_of_conj i j <| Or.inl <| by rcases h with h | h <;> simp [h]

end Periphery

end FundamentalShadowLink
