import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowTaming
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteFor

/-!
# A grown tree is for the bent lines

Where a link is, in the coordinates of the leaf, the bent lines of a route, the tree grown at the
leaf is a clasper for it as soon as the old tree is one for the lines at its other leaves; apart
from the leaf round the bundle it is crossed as the old tree and once at the new leaf.

## Main results

* `Canon.Clasper.RouteData.isFor_grow`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (shadow)
open ClasperModels (starChart starEdge coord_of_mem_edge nodeTurn_zero nodeTurn_one nodeTurn_two)

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

/-- The node and the edges of the star are short of the new leaves. -/
theorem boxSqueeze_node_notMem {p : V}
    (hp : p ∈ Constituent.node.region ∨ ∃ j : Fin 2, p ∈ starEdge j.succ '' edgeRegion) :
    boxSqueeze M.δ p ∉ D.bentLines := by
  refine D.boxSqueeze_notMem_bentLines ?_
  rcases hp with hp | ⟨j, hp⟩
  · obtain ⟨i, q, ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩, rfl⟩ := mem_iUnion.1 hp
    fin_cases i
    · left
      simp [nodeTurn_zero, abs_le]
      exact ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩
    · refine .inr (.inl ?_)
      simp [nodeTurn_one, abs_le]
      exact ⟨⟨h2, h2'⟩, by linarith, h1, h1'⟩
    · refine .inr (.inr ?_)
      simp [nodeTurn_two, abs_le]
      exact ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, by linarith⟩
  · obtain ⟨-, hhi, hc⟩ := coord_of_mem_edge hp
    fin_cases j
    · exact .inr (.inl ⟨hc 0 (by decide), hhi, hc 2 (by decide)⟩)
    · exact .inr (.inr ⟨hc 0 (by decide), hc 1 (by decide), hhi⟩)

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents} {P : V → V}
  {γ γ₀ : Set V}

/-- The grown tree is for the bent lines; it is crossed once at each new and old leaf but the one
round the bundle, which the bundle crosses straight. -/
theorem isFor_grow (h : T.GrowRoom v M.δ) (hchart : T.growChart v M.δ = P ∘ boxSqueeze M.δ)
    (hregion : ∀ x ∈ T.region, ∃ q ∈ M.region, P q = x)
    (hγ : ∀ q, q ∈ M.region ∨ q ∈ range (boxSqueeze M.δ) → (P q ∈ γ ↔ q ∈ D.bentLines))
    (hγ₀ : ∀ q ∈ M.region, P q ∈ γ₀ ↔ shadow q ∈ M.S) (hfor : T.IsFor γ₀)
    (hone : ∀ w ≠ v, T.kind w = .diskLeaf → ∃ Q, T.DiskLeafMeets γ₀ w Q ∧ Q.card = 1) :
    (GraphClasper.grow h).IsFor γ ∧
      ∀ w ≠ Fin.natAdd T.numConstituents (1 : Fin 2),
        (GraphClasper.grow h).kind w = .diskLeaf →
          ∃ Q, (GraphClasper.grow h).DiskLeafMeets γ w Q ∧ Q.card = 1 := by
  classical
  have hval : ∀ p, T.growChart v M.δ p = P (boxSqueeze M.δ p) := congrFun hchart
  have heq : ∀ x ∈ T.region, x ∉ T.constituentChart v '' slab → (x ∈ γ ↔ x ∈ γ₀) :=
      fun x hx hxs => by
    obtain ⟨q, hq, rfl⟩ := hregion x hx
    have hqs : q ∉ slab := fun hs => hxs ⟨q, hs, by
      rw [← h.growChart_eq hs, hval, ((boxSqueeze_props h.pos).2.1 q).1 hs]⟩
    rw [hγ q (.inl hq), hγ₀ q hq, D.bentLines_inter_region hq hqs]
  have hmiss : ∀ p, p ∈ Constituent.node.region ∨
      (∃ j : Fin 2, p ∈ starEdge j.succ '' edgeRegion) → T.growChart v M.δ p ∉ γ := fun p hp => by
    rw [hval, hγ _ (.inr (mem_range_self p))]
    exact D.boxSqueeze_node_notMem hp
  have hleaf : ∀ (j : Fin 2) (p : V), (GraphClasper.grow h).constituentChart (Fin.natAdd _ j) p =
      P (boxSqueeze M.δ (starChart j.succ.succ p)) := fun j p => by
    show T.growConstituentChart v M.δ _ p = _
    simp [GraphClasper.growConstituentChart, hval]
  -- the two new leaves
  have h₀ : (GraphClasper.grow h).DiskLeafMeets γ (Fin.natAdd _ (0 : Fin 2)) {(2, 0)} := by
    refine ⟨fun a ha => ?_, fun p hp => ?_⟩
    · rw [Finset.mem_singleton.1 ha]
      norm_num
    · rw [hleaf, hγ _ (.inr (mem_range_self _)), Finset.mem_singleton, Prod.mk.injEq]
      exact D.bentLines_meet_first hp
  have h₁ : ∃ Q, (GraphClasper.grow h).DiskLeafMeets γ (Fin.natAdd _ (1 : Fin 2)) Q := by
    refine ⟨D.finite_I.toFinset.image fun a => (20 - D.dist a, 0), fun a ha => ?_, fun p hp => ?_⟩
    · simp only [Finset.mem_image, Finite.mem_toFinset] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := D.dist_mem b hb
      refine ⟨⟨?_, ?_⟩, by norm_num⟩ <;> dsimp <;> linarith
    · rw [hleaf, hγ _ (.inr (mem_range_self _))]
      refine (D.bentLines_meet_second hp).trans ?_
      simp only [Finset.mem_image, Finite.mem_toFinset, Prod.mk.injEq]
      exact ⟨fun ⟨h1, a, ha, e⟩ => ⟨a, ha, e.symm, h1.symm⟩,
        fun ⟨a, ha, e, h1⟩ => ⟨h1.symm, a, ha, e.symm⟩⟩
  refine ⟨GraphClasper.IsFor.grow h hfor heq
      (disjoint_left.2 fun x ⟨p, hp, e⟩ hx => hmiss p (.inl hp) (e ▸ hx))
      (fun j => disjoint_left.2 fun x ⟨p, hp, e⟩ hx => hmiss p (.inr ⟨j, hp⟩) (e ▸ hx))
      (Fin.forall_fin_two.2 ⟨⟨_, h₀⟩, h₁⟩), fun w hw hk => ?_⟩
  rcases GraphClasper.exists_diskLeafMeets_grow h heq hone hk with ⟨j, rfl⟩ | hQ
  · fin_cases j
    · exact ⟨_, h₀, Finset.card_singleton _⟩
    · exact absurd rfl hw
  · exact hQ

end RouteData

end Canon.Clasper
