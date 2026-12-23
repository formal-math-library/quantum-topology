/-
The kinds of pieces are told apart by their groups.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Subgroups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceMaps
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.NormalCyclic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Sol

/-!
# Kinds against each other

A standard graph with a dart has no even element but the identity whose cyclic subgroup the even
part keeps, and its group is no Sol group.  Without darts it is one vertex.  A group of a closed
Seifert code keeps its fibre, a Sol group keeps no element, and a piece without sides has no odd
element.

## Main results

* `LowDimensionalTopology.Refuter.IsStandardGraph.isEmpty_darts_of_normalized`,
  `LowDimensionalTopology.Refuter.IsStandardGraph.isEmpty_darts_of_sol`.
* `LowDimensionalTopology.Refuter.exists_normalized_of_isNormalCode`,
  `LowDimensionalTopology.Refuter.isEmpty_seifert_sol`, `LowDimensionalTopology.Refuter.parity_eq_one_of_no_sides`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting
open NormalSurfaces.SeifertClass (toOrbifold orbifoldSign SeifertGroup)

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {K V D : Type} [Group K] {Γ : GraphGroup K V D}
  {χ : Γ.Group →* Multiplicative (ZMod 2)} {X : ∀ v, MarkedVertex ↥(Γ.grp v)}
  {small : Set V} {endOf : D → ℕ}

/-- A Sol extension carried by an isomorphism. -/
theorem isSolExtension_map {G H Q : Type} [Group G] [Group H] [Group Q]
    {ι : Multiplicative Sol.Vec →* G} {π : G →* Q}
    {act : Q →* Matrix (Fin 2) (Fin 2) ℤ} (h : Sol.IsSolExtension ι π act) (e : G ≃* H) :
    Sol.IsSolExtension (e.toMonoidHom.comp ι) (π.comp e.symm.toMonoidHom) act where
  injective := e.injective.comp h.injective
  surjective := h.surjective.comp e.symm.surjective
  exact g := (h.exact (e.symm g)).trans (exists_congr fun v => by
    simp [MulEquiv.eq_symm_apply])
  conj g v := by
    simpa using congrArg e (h.conj (e.symm g) v)
  sol := h.sol

/-- The start of a dart is adjacent to its end. -/
theorem exists_adj_of_dart (d : D) : ∃ a b : Γ.Vertex, Γ.tree.Adj a b :=
  ⟨⟨Γ.src d, ((1 : Γ.Group) : Γ.Group)⟩, ⟨Γ.tgt d, ((1 * Γ.dart d : Γ.Group) : Γ.Group)⟩,
    Γ.tree_adj_iff.2 ⟨d, 1, rfl, rfl⟩⟩

/-- **An even element that the even part keeps up to inversion leaves no dart.** -/
theorem IsStandardGraph.isEmpty_darts_of_normalized (h : IsStandardGraph Γ χ X small endOf)
    {t : Γ.Group} (ht : χ t = 1) (hne : t ≠ 1)
    (hn : ∀ g, χ g = 1 → g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹) : IsEmpty D :=
  ⟨fun d => by
    obtain ⟨a, b, hab⟩ := exists_adj_of_dart (Γ := Γ) d
    exact hne ((h.isRigidGraph.isRigidSplitting).eq_one_of_normalized hab
      (MonoidHom.mem_ker.2 ht) fun g hg => hn g (MonoidHom.mem_ker.1 hg))⟩

/-- **A standard graph of a Sol group has no dart.** -/
theorem IsStandardGraph.isEmpty_darts_of_sol (h : IsStandardGraph Γ χ X small endOf)
    {H : Type} [Group H] (e : H ≃* Γ.Group) {c : Sol.SolCode} (hc : Sol.isSolCode c = true)
    (f : listedGroup (Sol.solPresentation c) ≃* H) : IsEmpty D :=
  ⟨fun d => by
    obtain ⟨a, b, hab⟩ := exists_adj_of_dart (Γ := Γ) d
    obtain ⟨Q, _, ι, π, act, he, hQ, -⟩ := Sol.exists_solData hc
    exact Sol.not_adj_of_isRigidSplitting (isSolExtension_map he (f.trans e)) hQ
      h.isRigidGraph.isRigidSplitting a b hab⟩

/-- **Without darts the graph is one vertex.** -/
theorem exists_vert_bijective [IsEmpty D] :
    ∃ v, Function.Bijective (Γ.vert v) ∧ ∀ w, w = v := by
  have hsub : ∀ a b : Γ.Vertex, a = b := fun a b => by
    obtain ⟨W⟩ := Γ.isTree_tree.connected.preconnected a b
    cases W with
    | nil => rfl
    | cons hadj =>
      obtain ⟨d, -⟩ := Γ.tree_adj_iff.1 hadj
      exact isEmptyElim d
  obtain ⟨⟨v, -⟩⟩ := Γ.isTree_tree.connected.nonempty
  refine ⟨v, ⟨Γ.vert_injective v, fun x => ?_⟩, fun w => congrArg Sigma.fst
    (hsub ⟨w, ((1 : Γ.Group) : Γ.Group)⟩ ⟨v, ((1 : Γ.Group) : Γ.Group)⟩)⟩
  have e := hsub ⟨v, ((1 : Γ.Group) : Γ.Group)⟩ ⟨v, (x : Γ.Group)⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj e).2)
  exact ⟨a, by simpa using ha⟩

/-- **The group of a closed Seifert code keeps an element of infinite order.** -/
theorem exists_normalized_of_isNormalCode {c : ClosedFibred.SeifertCode}
    (hc : ClosedFibred.isNormalCode c = true) :
    ∃ t : listedGroup (ClosedFibred.presentation c), ¬ IsOfFinOrder t ∧
      ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹ := by
  obtain ⟨e⟩ := ClosedFibred.nonempty_presentation_iso c
  refine ⟨e (PresentedGroup.of none), fun hfin => ?_, fun g => ?_⟩
  · exact ((ClosedFibred.isNormalCode_iff c).1 hc).not_isOfFinOrder
      (by simpa using e.symm.toMonoidHom.isOfFinOrder hfin)
  · obtain ⟨g, rfl⟩ := e.surjective g
    rw [← map_inv, ← map_mul, ← map_mul, NormalSurfaces.SeifertClass.conj_fibre g, map_zpow]
    rcases Int.units_eq_one_or (orbifoldSign _ _ _ (toOrbifold _ _ _ _ _ g)) with h | h <;>
      simp [h]

/-- **A Sol group has no element but the identity that all keep up to inversion.** -/
theorem eq_one_of_normalized_sol {c : Sol.SolCode} (hc : Sol.isSolCode c = true)
    {t : listedGroup (Sol.solPresentation c)}
    (hn : ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹) : t = 1 := by
  obtain ⟨Q, _, ι, π, act, he, -, q, hq⟩ := Sol.exists_solData hc
  refine he.eq_one_of_normal_cyclic hq fun g => ?_
  rcases hn g with h | h
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

/-- **No closed Seifert code has the group of a Sol code.** -/
theorem isEmpty_seifert_sol {c : ClosedFibred.SeifertCode}
    (hc : ClosedFibred.isNormalCode c = true) {d : Sol.SolCode} (hd : Sol.isSolCode d = true) :
    IsEmpty (listedGroup (ClosedFibred.presentation c) ≃* listedGroup (Sol.solPresentation d)) :=
  ⟨fun e => by
    obtain ⟨t, ht, hn⟩ := exists_normalized_of_isNormalCode hc
    have h1 : e t = 1 := eq_one_of_normalized_sol hd fun g => by
      obtain ⟨g, rfl⟩ := e.surjective g
      simp only [← map_inv, ← map_mul, e.injective.eq_iff]
      exact hn g
    exact ht (by rw [(map_eq_one_iff e e.injective).1 h1]; exact IsOfFinOrder.one)⟩

/-- **A piece without sides has trivial parity.** -/
theorem parity_eq_one_of_no_sides {x : PieceInput} {P : List (List ℕ)}
    (hx : ListedGroup.sideList x.1 = []) {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    (hπ : IsMirrorParity x P π) : π = 1 :=
  Sol.hom_ext_gen fun k hk => by
    rw [MonoidHom.one_apply, Sol.gen, hπ k hk, hx, getD_mirrorBits (by simpa [piecePresentation,
      ListedGroup.mirrorPresentation] using hk)]
    have : ¬ ListedGroup.SameMember (x.1.1, ([] : List (List ℕ)))
        (k - ListedGroup.pairBound x.1) (k - ListedGroup.pairBound x.1) := fun h => by
      obtain ⟨-, -, m, hm, -⟩ := h
      exact absurd hm List.not_mem_nil
    simp [this, parityVal]

end LowDimensionalTopology.Refuter
