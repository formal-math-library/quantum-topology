/-
A pointed space with a contractible cofibred subspace and a contractible quotient is
contractible.
-/
import Canon.Lemmas.Topology.Collapse
import Canon.Lemmas.Topology.PairHomotopy

/-!
# Extensions of contractible pointed spaces

A pointed space is *contractible* here when a homotopy that fixes the base point deforms the
identity map to the constant map at the base point.

Let `i : P → Q` be a map of pointed spaces that is an embedding with a cofibred image, and let
`c : Q → R` be a collapse of the image of `i`, so that `R` is the quotient `Q / P`. If `P` and
`R` are contractible, so is `Q`: the collapse is a homotopy equivalence of pointed spaces,
since `P` is contractible, and a pointed space that is homotopy equivalent to a contractible
one is contractible.

## Main results

* `ContinuousMap.exists_contraction_of_basedHomotopyEquiv`: contractibility passes along
  homotopy equivalences of pointed spaces.
* `Topology.exists_contraction_of_collapse`: if the subspace and the quotient are contractible,
  so is the space.
-/

universe u v w

open unitInterval Set Topology

namespace ContinuousMap

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- **Contractibility passes along homotopy equivalences of pointed spaces.** Let `(X, x₀)` be
homotopy equivalent, as a pointed space, to a pointed space `(Y, y₀)` that a homotopy fixing
`y₀` contracts to `y₀`. Then a homotopy fixing `x₀` contracts `X` to `x₀`. -/
theorem exists_contraction_of_basedHomotopyEquiv {x₀ : X} {y₀ : Y}
    (h : Nonempty (BasedHomotopyEquiv x₀ y₀)) (L : C(I × Y, Y)) (hL0 : ∀ y, L (0, y) = y)
    (hL1 : ∀ y, L (1, y) = y₀) (hLb : ∀ t, L (t, y₀) = y₀) :
    ∃ K : C(I × X, X), (∀ x, K (0, x) = x) ∧ (∀ x, K (1, x) = x₀) ∧ ∀ t, K (t, x₀) = x₀ := by
  obtain ⟨e⟩ := h
  have hL : BasedHomotopic (ContinuousMap.id Y) (ContinuousMap.const Y y₀) y₀ y₀ :=
    homotopicOfPairs_of_map L hL0 hL1 fun t y hy => by
      rw [mem_singleton_iff] at hy ⊢
      rw [hy]
      exact hLb t
  have hf : MapsTo e.toFun.1 {x₀} {y₀} := fun x hx => by
    rw [mem_singleton_iff] at hx ⊢
    rw [hx]
    exact e.toFun.2
  have hg : MapsTo e.invFun.1 {y₀} {x₀} := fun y hy => by
    rw [mem_singleton_iff] at hy ⊢
    rw [hy]
    exact e.invFun.2
  have h₁ : BasedHomotopic (e.invFun.1.comp e.toFun.1)
      (e.invFun.1.comp ((ContinuousMap.const Y y₀).comp e.toFun.1)) x₀ x₀ :=
    homotopicOfPairs_comp_left e.invFun.1 hg (homotopicOfPairs_comp_right e.toFun.1 hf hL)
  obtain ⟨K, hK0, hK1, hKb⟩ := exists_map_of_homotopicOfPairs (e.left_inv.symm.trans h₁)
  exact ⟨K, hK0, fun x => (hK1 x).trans e.invFun.2, fun t => hKb t x₀ rfl⟩

end ContinuousMap

namespace Topology

variable {P : Type w} [TopologicalSpace P] {Q : Type u} [TopologicalSpace Q] {R : Type v}
  [TopologicalSpace R]

/-- **An extension of a contractible space by a contractible space is contractible.** Let
`i : P → Q` be an embedding of pointed spaces with a cofibred image, and let `c : Q → R` be a
collapse of the image. If homotopies fixing the base points contract `P` and `R` to their base
points, then a homotopy fixing the base point contracts `Q` to its base point. -/
theorem exists_contraction_of_collapse {p₀ : P} {q₀ : Q} {r₀ : R} (i : C(P, Q))
    (hi : IsEmbedding i) (hpt : i p₀ = q₀) (hA : Cofibred (range i)) (c : Q → R)
    (hc : IsCollapse (range i) c) (hcpt : c q₀ = r₀) (K : C(I × P, P))
    (hK0 : ∀ x, K (0, x) = x) (hK1 : ∀ x, K (1, x) = p₀) (hKb : ∀ t, K (t, p₀) = p₀)
    (L : C(I × R, R)) (hL0 : ∀ y, L (0, y) = y) (hL1 : ∀ y, L (1, y) = r₀)
    (hLb : ∀ t, L (t, r₀) = r₀) :
    ∃ M : C(I × Q, Q), (∀ x, M (0, x) = x) ∧ (∀ x, M (1, x) = q₀) ∧ ∀ t, M (t, q₀) = q₀ := by
  let e : P ≃ₜ range i := hi.toHomeomorph
  have hept : e p₀ = ⟨q₀, p₀, hpt⟩ := Subtype.ext hpt
  have h := hA.nonempty_basedHomotopyEquiv_collapse hc (x₀ := q₀) ⟨p₀, hpt⟩
    (⟨fun z : I × range i => e (K (z.1, e.symm z.2)), by fun_prop⟩ : C(I × range i, range i))
    (fun a => by
      change e (K (0, e.symm a)) = a
      rw [hK0, e.apply_symm_apply])
    (fun a => by
      change e (K (1, e.symm a)) = _
      rw [hK1, hept])
    (fun t => by
      change e (K (t, e.symm ⟨q₀, p₀, hpt⟩)) = _
      rw [← hept, e.symm_apply_apply, hKb])
  rw [hcpt] at h
  exact ContinuousMap.exists_contraction_of_basedHomotopyEquiv h L hL0 hL1 hLb

end Topology
