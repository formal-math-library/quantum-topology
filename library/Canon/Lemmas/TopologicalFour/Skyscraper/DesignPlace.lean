/-
Small placements of the patterns of a tree in the model.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignPlacement
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Tree

/-!
# Placing the patterns of a tree

Composing patterns down the tree puts the torus of every node in the model.  When placements
which are the identity at early stages can make late tori small, the composites can be moved so
that each still agrees with the pattern of the node above on the boundary, has the same image as
that pattern, and late images are small.

* `TopologicalFour.Skyscraper.DesignTree.composite`: the composites of patterns.
* `TopologicalFour.Skyscraper.DesignTree.exists_place`: the small placement of the composites.
-/

open Set Filter Metric Topology

namespace TopologicalFour.Skyscraper.DesignTree

universe u v

variable {V : Type v} [MetricSpace V] (T : DesignTree.{u} V)

/-- The composite of the patterns from the root to a node. -/
def composite : ∀ n, T.Node n → V → V
  | 0, _ => id
  | n + 1, (k, _) => composite n (T.par n k) ∘ T.pat n k

/-- The torus of `k` in the model of the root. -/
def rootTorus (n : ℕ) (k : T.S n) : Set V :=
  range (T.composite n (T.par n k) ∘ T.pat n k)

theorem continuous_composite : ∀ n v, Continuous (T.composite n v)
  | 0, _ => continuous_id
  | n + 1, (k, _) => (continuous_composite n _).comp (T.continuous_pat n k)

theorem injective_composite : ∀ n v, Function.Injective (T.composite n v)
  | 0, _ => Function.injective_id
  | n + 1, (k, _) => (injective_composite n _).comp (T.injective_pat n k)

theorem range_composite : ∀ n v, range (T.composite n v) = nodeTorus T.rootTorus n v
  | 0, _ => range_id
  | _ + 1, (_, _) => rfl

theorem isTorusTree_rootTorus : IsTorusTree T.par T.rootTorus T.rootTorus := by
  have h : ∀ n k, T.rootTorus n k ⊆ nodeTorus T.rootTorus n (T.par n k) := fun n k => by
    rw [← T.range_composite]
    exact range_comp_subset_range _ _
  refine ⟨h, h, fun n k k' hne hp => ?_⟩
  simp only [rootTorus, range_comp, ← hp]
  exact disjoint_image_of_injective (T.injective_composite n _) (T.disjoint_pat n k k' hne hp)

variable [CompactSpace V]

/-- **Small placed composites.**  If placements which are the identity at early stages can make
some late stage small, the patterns can be placed with small late images. -/
theorem exists_place
    (hfront : ∀ n k, ∀ q ∈ T.boundary, T.pat n k q ∈ closure (range (T.pat n k))ᶜ)
    (hshrink : ∀ M, ∀ ε > 0, ∃ N, M ≤ N ∧ ∃ E, IsPlacement T.par T.rootTorus E ∧
      (∀ m < M, ∀ v, E m v = Homeomorph.refl V) ∧
      ∀ k, diam (placedTorus T.par E T.rootTorus N k) < ε) :
    ∃ place : ∀ n, T.Node n → V → V, (∀ v q, place 0 v q = q) ∧
      (∀ n v, Continuous (place n v)) ∧ (∀ n v, Function.Injective (place n v)) ∧
      (∀ n k s, ∀ q ∈ T.boundary,
        place (n + 1) (T.child k s) q = place n (T.par n k) (T.pat n k q)) ∧
      (∀ n k s, range (place (n + 1) (T.child k s)) =
        place n (T.par n k) '' range (T.pat n k)) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ v, diam (range (place n v)) < δ := by
  obtain ⟨E, hE, hE0, hsmall⟩ := exists_isPlacement_small T.isTorusTree_rootTorus hshrink
  refine ⟨fun n v => E n v ∘ T.composite n v, fun v q => congrArg (fun e : V ≃ₜ V => e q) (hE0 v),
    fun n v => (E n v).continuous.comp (T.continuous_composite n v),
    fun n v => (E n v).injective.comp (T.injective_composite n v), fun n k s q hq => ?_,
    fun n k s => ?_, fun δ hδ => ?_⟩
  · show E (n + 1) (k, s) (T.composite n (T.par n k) (T.pat n k q)) =
      E n (T.par n k) (T.composite n (T.par n k) (T.pat n k q))
    refine (hE n k s).closure (E _ _).continuous (E _ _).continuous ?_
    refine map_mem_closure (T.continuous_composite n (T.par n k)) (hfront n k q hq) ?_
    rintro y hy ⟨q', hq'⟩
    exact hy ⟨q', T.injective_composite n _ hq'⟩
  · show range (E (n + 1) (k, s) ∘ T.composite (n + 1) (k, s)) =
      (E n (T.par n k) ∘ T.composite n (T.par n k)) '' range (T.pat n k)
    refine (range_comp _ _).trans ((hE.image_eq n k s).trans ?_)
    rw [placedTorus, rootTorus, range_comp, image_comp]
  · filter_upwards [hsmall δ hδ] with n hn v
    rw [range_comp, T.range_composite, ← hE.nodeTorus_placedTorus]
    exact hn v

end TopologicalFour.Skyscraper.DesignTree
