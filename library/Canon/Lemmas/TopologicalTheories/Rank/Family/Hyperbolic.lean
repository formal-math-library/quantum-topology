/-
Twisted cocycles of a four-manifold with an invertible intersection matrix.
-/
import Canon.Lemmas.TopologicalTheories.Rho.ClassCocycles
import Canon.Lemmas.TopologicalTheories.Rho.Closed.Symmetry
import Canon.Lemmas.Knot.Solvable.PieceClass
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Mathlib.Data.Matrix.Block

/-!
# The twisted cocycles of dual classes

Let a four-manifold have dual classes, and let a system of coefficients be trivial on the loops of
the lower one of the two coverings.  The classes and their duals give twisted cocycles
relative to the boundary whose intersection matrix is invertible, as it is hyperbolic up to the
numbers of the duals.

## Main results

* `FarTopology.Rank.exists_hyperbolic_family`: the cocycles of classes of a covering.
* `FarTopology.Rank.exists_invertible_family`: the cocycles of dual classes.
-/

open Supplements CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopManifold.IsRhoInvariant MixedLemmas SingularHomology TopologicalFour.LTwo
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.Rank

/-- The inverse of a hyperbolic matrix. -/
theorem exists_inverse_fromBlocks {R κ : Type*} [Ring R] [Algebra ℚ R] [Fintype κ] [DecidableEq κ]
    {r : ℚ} (hr : r ≠ 0) (D : Matrix κ κ R) :
    ∃ B : Matrix (κ ⊕ κ) (κ ⊕ κ) R, Matrix.fromBlocks 0 (r • 1) (r • 1) D * B = 1 ∧
      B * Matrix.fromBlocks 0 (r • 1) (r • 1) D = 1 := by
  refine ⟨Matrix.fromBlocks (-(r⁻¹ ^ 2) • D) (r⁻¹ • 1) (r⁻¹ • 1) 0, ?_, ?_⟩ <;>
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] <;>
    congr 1 <;> simp [smul_smul, hr, pow_two]

open scoped Classical in
/-- **The twisted cocycles of a hyperbolic system.** -/
theorem exists_hyperbolic_family {V E : Type} [TopologicalSpace V] [TopologicalSpace E]
    [CompactSpace V] [PathConnectedSpace V] [PathConnectedSpace E]
    (hV : IsTopologicalManifold (2 + 2) V) {z : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) {p : C(E, V)} (hp : IsNormalCovering p)
    (hs : Function.Surjective p) {o : Orientation (2 + 2) E} {o' : Orientation (2 + 2) V}
    (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {Γ : Type} [Group Γ]
    {a : singularCochain V Γ 1} (ha : IsGroupCocycle a)
    (hloop : ∀ (e : E) (γ : Path e e), a (ofPath (γ.map p.continuous)) = 1)
    {κ : Type} [Fintype κ] [DecidableEq κ] {l d : κ → integralH2 E}
    (hll : ∀ i j (g : deckTransformations p),
      IsIntersectionNumber o (l i) (integralH2Map (g.1 : C(E, E)) (l j)) 0)
    (hld : ∀ i j (g : deckTransformations p), IsIntersectionNumber o (l i)
      (integralH2Map (g.1 : C(E, E)) (d j)) (if i = j ∧ g = 1 then 1 else 0)) :
    ∃ (x : κ ⊕ κ → singularCochain V (MonoidAlgebra ℂ Γ) 2)
      (B : Matrix (κ ⊕ κ) (κ ⊕ κ) (MonoidAlgebra ℂ Γ)),
      (∀ j, x j ∈ equivariantCocycles a (boundary 4 V)) ∧
      Matrix.of (fun i j => equivariantPairing a z (x i) (x j)) * B = 1 ∧
      B * Matrix.of (fun i j => equivariantPairing a z (x i) (x j)) = 1 := by
  have hE : IsTopologicalManifold (2 + 2) E :=
    HalfSolvable.isTopologicalManifold_of_isCoveringMap hV hp.isCoveringMap
  obtain ⟨x, -, w, r, hr, hw, hx, -, -⟩ := Rho.exists_twistedCocycles hV hz hp hs ho ha hloop
    (l := Sum.elim l d) fun i => ⟨0, exists_isIntersectionNumber hE two_pos o _ _⟩
  have h0 : ∀ i j, equivariantPairing a z (x (.inl i)).1 (x (.inl j)).1 = 0 := fun i j => by
    rw [equivariantPairing_eq_cupValue, (hx (.inl i) (.inl j) 0 fun g => hll i j g).2]
    simp
  have h1 : ∀ i j, equivariantPairing a z (x (.inl i)).1 (x (.inr j)).1 =
      (r • (1 : Matrix κ κ (MonoidAlgebra ℂ Γ))) i j := fun i j => by
    rw [equivariantPairing_eq_cupValue, (hx (.inl i) (.inr j) _ fun g => hld i j g).2,
      finsum_eq_single _ 1 fun g hg => by simp [hg], Matrix.smul_apply, Matrix.one_apply, hw]
    rcases eq_or_ne i j with h | h <;> simp [h, MonoidAlgebra.one_def]
  have h2 : ∀ i j, equivariantPairing a z (x (.inr i)).1 (x (.inl j)).1 =
      (r • (1 : Matrix κ κ (MonoidAlgebra ℂ Γ))) i j := fun i j => by
    rw [Rho.equivariantPairing_symm ha hz.1 (x _).2 (x _).2, h1, Matrix.smul_apply,
      Matrix.smul_apply, ← adjointAddHom_apply, map_rat_smul, Matrix.one_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  obtain ⟨B, hB⟩ := exists_inverse_fromBlocks hr (Matrix.of fun i j =>
    equivariantPairing a z (x (.inr i)).1 (x (.inr j)).1)
  have hG : Matrix.of (fun i j => equivariantPairing a z (x i).1 (x j).1) =
      Matrix.fromBlocks 0 (r • 1) (r • 1) (Matrix.of fun i j =>
        equivariantPairing a z (x (.inr i)).1 (x (.inr j)).1) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    exacts [h0 i j, h1 i j, h2 i j, rfl]
  exact ⟨fun j => (x j).1, B, fun j => (x j).2, hG ▸ hB⟩

/-- **The twisted cocycles of dual classes**, over a system that is trivial on the loops of the
`b`-th derived subgroup. -/
theorem exists_invertible_family {V : Type} [TopologicalSpace V] [CompactSpace V]
    [PathConnectedSpace V] (hV : IsTopologicalManifold (2 + 2) V) {z : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) {b b' : ℕ} (hL : HasDualClasses b' b V) {Γ : Type}
    [Group Γ] {a : singularCochain V Γ 1} (ha : IsGroupCocycle a)
    (hdie : ∀ (v : V) (γ : Path v v), FundamentalGroup.fromPath (.mk γ) ∈
      derivedSeries (FundamentalGroup V v) b → a (ofPath γ) = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (x : ι → singularCochain V (MonoidAlgebra ℂ Γ) 2) (B : Matrix ι ι (MonoidAlgebra ℂ Γ)),
      Module.finrank ℤ (integralH2 V) = Fintype.card ι ∧
      (∀ j, x j ∈ equivariantCocycles a (boundary 4 V)) ∧
      Matrix.of (fun i j => equivariantPairing a z (x i) (x j)) * B = 1 ∧
      B * Matrix.of (fun i j => equivariantPairing a z (x i) (x j)) = 1 := by
  obtain ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, hld, hrank⟩ := hL
  have hcard : Module.finrank ℤ (integralH2 V) = Fintype.card (Fin k ⊕ Fin k) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul]
    exact Module.finrank_eq_of_rank_eq (hrank.trans (by push_cast; rfl))
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact ⟨_, inferInstance, inferInstance, isEmptyElim, 0, hcard, isEmptyElim,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨hqr, -, _, -⟩ := hll ⟨0, hk⟩ ⟨0, hk⟩
  obtain ⟨hq, hs, _, ⟨oV, ho⟩, hN, -⟩ := hld ⟨0, hk⟩ ⟨0, hk⟩
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have hc := isCocycle_of_isGroupCocycle ha
  obtain ⟨u, hu⟩ := HalfSolvable.exists_isIntersectionNumber_lift hV hV hqr hq.isCoveringMap
    (f := ContinuousMap.id V) hV.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (J := r) rfl o' o
  have h := exists_hyperbolic_family hV hz hq hs ho ha (fun c γ => ?_)
    (l := fun i => integralH2Map r (l i)) (d := d) (fun i j g => ?_) fun i j g => ?_
  · obtain ⟨x, B, hx⟩ := h
    exact ⟨_, inferInstance, inferInstance, x, B, hcard, hx⟩
  · obtain ⟨δ⟩ := PathConnectedSpace.joined (r e) c
    have h := hdie _ (((δ.trans γ).trans δ.symm).map q.continuous)
      ((range_map_eq_derivedSeries hN).le ⟨FundamentalGroup.fromPath (.mk _), rfl⟩)
    rw [Path.map_trans, Path.map_trans, hc.ofPath_trans, hc.ofPath_trans, ← Path.map_symm,
      hc.ofPath_symm, mul_inv_eq_one] at h
    exact mul_eq_left.1 h
  · have h := hu ((g.1 : C(E, E)).comp r) (ContinuousMap.ext fun c => congrFun g.2 (r c)) (l i)
      (l j) (fun _ => 0) fun τ => by
        have h := FurtherNotions.Wall.IsIntersectionNumber.deck (P := False)
          (by rw [if_neg not_false]; exact hll i j) τ
        rwa [if_neg fun h => h.1] at h
    rw [integralH2Map_comp] at h
    simpa using h
  · exact FurtherNotions.Wall.IsIntersectionNumber.deck (hld i j) g

end FarTopology.Rank

end
