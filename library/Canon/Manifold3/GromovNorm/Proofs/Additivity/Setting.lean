/-
The covering with which the norm is computed along tori.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.SingularHomology.Bounded.Fillings
import Canon.Lemmas.SingularHomology.Bounded.GroupMean
import Canon.Topology.Covering.Classification
import Canon.Topology.Covering.Deck
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# The covering of the additivity of the norm

What the cochain arguments use of a covering `p : E → M`: the deck group acts freely and
transitively on the fibres, simplices lift, `E` has fillings and invisible three-cycles, and deck
transformations that fix a component over one of two given sets commute.

## Main definitions

* `Manifold3.Additivity.IsNormCover`: these properties.

## Main results

* `Manifold3.Additivity.IsNormCover.exists_unique_lift`: two lifts differ by a translation.
* `Manifold3.Additivity.hasInvariantMean_of_forall_commute`: means of commutative subgroups.
* `Manifold3.Additivity.IsNormCover.hasInvariantMean_stabilizer`: means of stabilisers of labels.
-/

open Set Topology SingularSubdivision
open scoped Pointwise

noncomputable section

universe u

namespace Manifold3.Additivity

variable {E M : Type u} [TopologicalSpace E] [TopologicalSpace M]

/-- A covering with which the norm can be computed along the sets `S` and `A`. -/
structure IsNormCover (p : C(E, M)) (S A : Set M) : Prop where
  isCoveringMap : IsCoveringMap p
  exists_deck : ∀ e e' : E, p e = p e' → ∃ g : deckTransformations p, g • e = e'
  deck_eq_one : ∀ (g : deckTransformations p) (e : E), g • e = e → g = 1
  exists_lift : ∀ {n : ℕ} (ρ : C(Splx n, M)), ∃ τ : C(Splx n, E), p.comp τ = ρ
  fillings : HasFillings E
  cocyclesVanish : CocyclesVanish E
  commute : ∀ T : Set M, T = S ∨ T = A → ∀ e : E, p e ∈ T → ∀ g h : deckTransformations p,
    g • connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e →
    h • connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e → Commute g h

/-- A deck transformation preserves the projection. -/
theorem deck_apply (p : C(E, M)) (g : deckTransformations p) (e : E) : p (g • e) = p e :=
  congrFun g.2 e

/-- A deck transformation acts on sets by images. -/
theorem smul_eq_image (p : C(E, M)) (g : deckTransformations p) (W : Set E) :
    g • W = (g : E ≃ₜ E) '' W := rfl

/-- A subgroup of commuting elements has an invariant mean. -/
theorem hasInvariantMean_of_forall_commute {G : Type*} [Group G] (H : Subgroup G)
    (h : ∀ a ∈ H, ∀ b ∈ H, Commute a b) : HasInvariantMean ↥H :=
  let _ : CommGroup ↥H :=
    { (inferInstance : Group ↥H) with mul_comm := fun a b => Subtype.ext (h a a.2 b b.2) }
  hasInvariantMean_of_commGroup

variable {p : C(E, M)} {S A : Set M}

/-- **Two lifts of a simplex differ by one translation.** -/
theorem IsNormCover.exists_unique_lift (hp : IsNormCover p S A) {n : ℕ} (τ τ' : C(Splx n, E))
    (h : p.comp τ = p.comp τ') :
    ∃ g : deckTransformations p, τ' = (⟨fun e => g • e, (g : E ≃ₜ E).continuous⟩ : C(E, E)).comp τ := by
  obtain ⟨g, hg⟩ := hp.exists_deck (τ (stdSimplex.vertex 0)) (τ' (stdSimplex.vertex 0))
    (DFunLike.congr_fun h _)
  refine ⟨g, ?_⟩
  have : PreconnectedSpace (Splx n) := by
    exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  refine (ContinuousMap.ext fun t => congrFun (hp.isCoveringMap.eq_of_comp_eq τ'.continuous
    ((g : E ≃ₜ E).continuous.comp τ.continuous) (funext fun t => ?_) (stdSimplex.vertex 0)
    hg.symm) t)
  exact (DFunLike.congr_fun h t).symm.trans (deck_apply p g (τ t)).symm

/-- **Means of stabilisers.**  A label that is a point, or whose stabiliser fixes a component
over `S` or `A`, has a stabiliser with an invariant mean, also within a subgroup. -/
theorem IsNormCover.hasInvariantMean_stabilizer (hp : IsNormCover p S A)
    (H : Subgroup (deckTransformations p))
    (hH : (∃ x : E, ∀ g ∈ H, g • x = x) ∨ ∃ T : Set M, (T = S ∨ T = A) ∧ ∃ e, p e ∈ T ∧
      ∀ g ∈ H, g • connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e) :
    HasInvariantMean ↥H := by
  refine hasInvariantMean_of_forall_commute H fun a ha b hb => ?_
  rcases hH with ⟨x, hx⟩ | ⟨T, hT, e, he, h⟩
  · rw [hp.deck_eq_one a x (hx a ha), hp.deck_eq_one b x (hx b hb)]
    exact Commute.one_left _
  · exact hp.commute T hT e he a b (h a ha) (h b hb)

end Manifold3.Additivity
