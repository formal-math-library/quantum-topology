/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.FlipInvariance
import Canon.Lemmas.StateSum.FlipTwoThree
import Canon.Lemmas.StateSum.FlipOneFour
import Canon.Lemmas.StateSum.LocalOrder
import Canon.Lemmas.SimplicialComplex.StellarMove
import Canon.SimplicialComplex.Stellar

/-!
# The normalised state sum of a label model is a piecewise-linear invariant

The category-free end of the proof of Barrett and Westbury's theorem.  For a label model with a
swap symmetry whose scalar weights satisfy the 2-3 and the 1-4 identity, and with
`∑ j, d j ^ 2 ≠ 0`, the state sum divided by `(∑ j, d j ^ 2) ^ (number of vertices)` takes the
same value on two oriented singular manifolds related by an orientation-preserving
piecewise-linear homeomorphism
(`StateSum.LabelModel.normalized_combSum_eq_of_orientedPLHomeomorphic`).

The steps: the two flip rules in standard position (`combSum_flip_two_three`,
`combSum_flip_one_four`) and the invariance under renamings of the vertices
(`LabelModel.combSum_map`) give the invariance of the normalised state sum under every oriented
elementary flip (`normalized_combSum_eq_of_isOrientedFlip`); a stellar move between oriented
singular manifolds is a chain of such flips (`eqvGen_isStellarMove_eq`).
-/

open PreAbstractSimplicialComplex

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*} [Fintype J]

/-- The 2-3 identity of the scalar weights gives the rule for the 2-3 flip in standard position
on complexes with vertices in `ℕ`. -/
theorem twoThreeInvariant_of_isTwoThree [Fintype I₀] {d : J → k} {gp : TetWeights k J I₀}
    (h : IsTwoThree d gp) (gn : TetWeights k J I₀) : TwoThreeInvariant d gp gn :=
  fun _ _ _ hfin _ hu hfl hout h0234 h0124 h0123 h0134 h1234 =>
    combSum_flip_two_three h hfin hu hfl hout h0234 h0124 h0123 h0134 h1234

/-- The 1-4 identity of the scalar weights gives the rule for the 1-4 flip in standard position
on complexes with vertices in `ℕ`. -/
theorem oneFourInvariant_of_isOneFour [Fintype I₀] {d : J → k} {gp gn : TetWeights k J I₀}
    (h : IsOneFour d gp gn) : OneFourInvariant d gp gn :=
  fun _ _ _ hfin _ hu hfl hout h0234 h0123 h0134 h1234 h0124 =>
    combSum_flip_one_four h hfin hu hfl hout h0234 h0123 h0134 h1234 h0124

/-- The normalised state sum is constant along chains of stellar moves and their inverses that
start at an oriented singular manifold, when the state sum is unchanged by renamings of the
vertices and obeys the two flip rules in standard position. -/
theorem normalized_combSum_eq_of_eqvGen_isStellarMove {d : J → k} {gp gn : TetWeights k J I₀}
    (hd : ∑ j, d j ^ 2 ≠ 0)
    (hmap : ∀ (K : PreAbstractSimplicialComplex ℕ) (P : Set (Fin 4 → ℕ)),
      K.IsSingularManifold → K.IsOrientation P → ∀ f : ℕ → ℕ, Set.InjOn f K.vertices →
        combSum d gp gn (K.map f) ((fun v => f ∘ v) '' P) = combSum d gp gn K P)
    (h23 : TwoThreeInvariant d gp gn) (h14 : OneFourInvariant d gp gn)
    {X Y : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ)}
    (h : Relation.EqvGen IsStellarMoveB X Y) (hX : X.1.IsSingularManifold)
    (hXo : X.1.IsOrientation X.2) :
    (∑ j, d j ^ 2)⁻¹ ^ X.1.vertices.ncard * combSum d gp gn X.1 X.2 =
      (∑ j, d j ^ 2)⁻¹ ^ Y.1.vertices.ncard * combSum d gp gn Y.1 Y.2 :=
  (eqvGen_isStellarMove_eq
    (C := fun X => (∑ j, d j ^ 2)⁻¹ ^ X.1.vertices.ncard * combSum d gp gn X.1 X.2)
    (fun _ _ hXY => normalized_combSum_eq_of_isOrientedFlip hd
      (fun K P hK hP f hf => hmap K P hK hP f hf.injOn) h23 h14 hXY)
    (fun X f hX hXo hf => by
      simp only
      rw [ncard_vertices_map hf, hmap _ _ hX hXo f hf]) h hX hXo).1

/-- **The normalised state sum of a label model is a piecewise-linear invariant.**  For a label
model with a swap symmetry whose scalar weights satisfy the 2-3 and the 1-4 identity, with
`∑ j, d j ^ 2 ≠ 0`, the state sum divided by `(∑ j, d j ^ 2) ^ (number of vertices)` takes the
same value on two oriented singular manifolds, on any types of vertices and with any orders of
their simplices, that are related by an orientation-preserving piecewise-linear homeomorphism. -/
theorem LabelModel.normalized_combSum_eq_of_orientedPLHomeomorphic [Fintype I₀]
    (𝓜 : LabelModel k J I₀) (D : 𝓜.SwapData) (hd : ∑ j, 𝓜.d j ^ 2 ≠ 0)
    (h23 : IsTwoThree 𝓜.d 𝓜.gp) (h14 : IsOneFour 𝓜.d 𝓜.gp 𝓜.gn)
    {V W : Type*} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
    {M : PreAbstractSimplicialComplex V} [M.IsOrdered] {P : Set (Fin 4 → V)}
    {N : PreAbstractSimplicialComplex W} [N.IsOrdered] {Q : Set (Fin 4 → W)}
    (hM : M.IsSingularManifold) (hP : M.IsOrientation P)
    (hN : N.IsSingularManifold) (hQ : N.IsOrientation Q)
    (h : IsPLInvariant.OrientedPLHomeomorphic M P N Q) :
    (∑ j, 𝓜.d j ^ 2)⁻¹ ^ M.vertices.ncard * 𝓜.combSum M P =
      (∑ j, 𝓜.d j ^ 2)⁻¹ ^ N.vertices.ncard * 𝓜.combSum N Q := by
  obtain ⟨-, -, f, g, hf, hg, hfg⟩ := h
  have key := normalized_combSum_eq_of_eqvGen_isStellarMove hd
    (fun _ _ hK hP f hf => 𝓜.combSum_map D hK hP f hf)
    (twoThreeInvariant_of_isTwoThree h23 𝓜.gn) (oneFourInvariant_of_isOneFour h14) hfg
    (hM.map_of_injOn hf) (hP.map_of_injOn hf)
  simp only at key
  rw [ncard_vertices_map hf, ncard_vertices_map hg] at key
  rw [← 𝓜.combSum_map D hM hP f hf, ← 𝓜.combSum_map D hN hQ g hg]
  exact key

end StateSum
