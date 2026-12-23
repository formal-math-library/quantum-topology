/-
Archings at any material positions are equivalent.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.DualPath
import Canon.Lemmas.Topology.TetrahedralGluing.Independence

/-!
# All arches at material vertices are equivalent

In a gluing in one piece, arches that start at any two material vertices and end elsewhere give
gluings that moves join: 2–3 moves shorten a path between tetrahedra at the two vertices until one
tetrahedron has corners at both, and then independence at either vertex applies.
-/

open Equiv

namespace TetrahedralGluing

variable {σ : Type}

/-- A position and its reverse have equivalent archings. -/
theorem archEquivalent_swap (K : TetrahedralGluing σ) (t : σ) (i j : Fin 4) :
    K.ArchEquivalent (t, i, j) (t, j, i) :=
  fun _ _ _ _ h h' => h.swap.moveEquivalent h'

/-- Material vertices with corners in one tetrahedron have equivalent archings. -/
theorem archEquivalent_of_sharesTetrahedron [Finite σ] [Nontrivial σ] {K : TetrahedralGluing σ}
    (hj : K.IsJoined) {w w' : K.EndPair} (hw : K.IsMaterial w) (hw' : K.IsMaterial w')
    {x y : σ × Fin 4 × Fin 4} (hx : K.StartsAt w x) (hy : K.StartsAt w' y) {t : σ} {i i' : Fin 4}
    (hi : K.cornerClass (t, i) = w) (hi' : K.cornerClass (t, i') = w') :
    K.ArchEquivalent x y := by
  rcases eq_or_ne w w' with rfl | hne
  · exact archEquivalent_of_startsAt hj hw hx hy
  have hz : K.StartsAt w (t, i, i') := ⟨hi, fun h => hne (h.symm.trans hi')⟩
  have hz' : K.StartsAt w' (t, i', i) := ⟨hi', fun h => hne (hi.symm.trans h)⟩
  exact (archEquivalent_of_startsAt hj hw hx hz).trans hz.not_isVertexPair
    ((archEquivalent_swap K t i i').trans hz'.not_isVertexPair
      (archEquivalent_of_startsAt hj hw' hz' hy))

open Patch in
/-- A 2–3 move at the first face of a path shortens it, so that equivalence of archings follows
from that for shorter paths. -/
theorem archEquivalent_twoBipyramid {τ : Type} [Finite τ] {C : Context τ (Fin 2 × Fin 3)} {n : ℕ}
    (ih : ∀ m ≤ n, ∀ {K : TetrahedralGluing (τ ⊕ Fin 3)}, K.IsJoined →
      ∀ {w w' : K.EndPair}, K.IsMaterial w → K.IsMaterial w' →
      ∀ {t t' : τ ⊕ Fin 3} {i i' : Fin 4}, K.cornerClass (t, i) = w → K.cornerClass (t', i') = w' →
        K.DualPath m t t' → ∀ {x y : (τ ⊕ Fin 3) × Fin 4 × Fin 4}, K.StartsAt w x →
          K.StartsAt w' y → K.ArchEquivalent x y)
    (hj : (twoBipyramid.assemble C).IsJoined) {w w' : (twoBipyramid.assemble C).EndPair}
    (hw : (twoBipyramid.assemble C).IsMaterial w) (hw' : (twoBipyramid.assemble C).IsMaterial w')
    (hi : (twoBipyramid.assemble C).cornerClass (.inr 0, 3) = w) {t' : τ ⊕ Fin 2}
    (hi' : ∃ i, (twoBipyramid.assemble C).cornerClass (t', i) = w')
    (hp : (twoBipyramid.assemble C).DualPath n (.inr 1) t') {x y : (τ ⊕ Fin 2) × Fin 4 × Fin 4}
    (hx : (twoBipyramid.assemble C).StartsAt w x) (hy : (twoBipyramid.assemble C).StartsAt w' y) :
    (twoBipyramid.assemble C).ArchEquivalent x y := by
  obtain ⟨m, v, hm, ⟨j, hj'⟩, hpath⟩ := exists_dualPath_move C hp hi'
  obtain ⟨k, hk⟩ : ∃ k, (threeBipyramid.assemble C).DualPath m (.inr k) v :=
    hpath.resolve_right (by simp)
  obtain ⟨c, hc⟩ := exists_corner_move C 0 k
  rw [hi] at hc
  have hx' := (startsAt_carry (Rep := bipyramidReplacement) C rfl w x).2 hx
  have hy' := (startsAt_carry (Rep := bipyramidReplacement) C rfl w' y).2 hy
  exact (ArchEquivalent.iff_of_carry
    (fun _ _ _ _ => moveEquivalent_arching_carry C hx.not_isVertexPair)
    (fun _ _ _ _ => moveEquivalent_arching_carry C hy.not_isVertexPair) hx.not_isVertexPair
    hy.not_isVertexPair hx'.not_isVertexPair hy'.not_isVertexPair).2
    (ih m hm (isJoined_bipyramid.2.assemble hj)
      (hw.replace C rfl bipyramidTally bipyramidTally_surplus)
      (hw'.replace C rfl bipyramidTally bipyramidTally_surplus) hc hj' hk hx' hy')

/-- Material vertices with a path between their tetrahedra have equivalent archings. -/
theorem archEquivalent_of_dualPath (n : ℕ) :
    ∀ {σ : Type} [Finite σ] [Nontrivial σ] {K : TetrahedralGluing σ}, K.IsJoined →
      ∀ {w w' : K.EndPair}, K.IsMaterial w → K.IsMaterial w' →
      ∀ {t t' : σ} {i i' : Fin 4}, K.cornerClass (t, i) = w → K.cornerClass (t', i') = w' →
        K.DualPath n t t' → ∀ {x y : σ × Fin 4 × Fin 4}, K.StartsAt w x → K.StartsAt w' y →
          K.ArchEquivalent x y := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro σ _ _ K hj w w' hw hw' t t' i i' hi hi' hp x y hx hy
  rcases n with _ | n
  · obtain rfl : t = t' := hp
    exact archEquivalent_of_sharesTetrahedron hj hw hw' hx hy hi hi'
  obtain ⟨a, hp⟩ := hp
  by_cases hnext : ∃ c, K.cornerClass ((K.partner (t, a)).1, c) = w
  · obtain ⟨c, hc⟩ := hnext
    exact ih n n.lt_succ_self hj hw hw' hc hi' hp hx hy
  -- the path leaves the vertex through the face opposite its corner
  obtain rfl : a = i := by
    by_contra h
    exact hnext ⟨K.vertexMap (t, a) i, (K.endPair_map h h).trans hi⟩
  have ht : (K.partner (t, a)).1 ≠ t := fun h => hnext ⟨a, by rw [h]; exact hi⟩
  obtain ⟨τ, e, π, C, hC, e0, p0, e1, -⟩ :=
    K.exists_relabel_eq_twoBipyramid a ht (swap a 3) (swap_apply_left a 3)
  have : Finite (τ ⊕ Fin 2) := Finite.of_equiv _ e
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
  refine ArchEquivalent.of_relabel (e := e) (π := π) ?_
  have hi₁ : (K.relabel e π).cornerClass (.inr 0, 3) = K.relabelEndPair e π w := by
    rw [← hi, ← cornerClass_relabel, e0, p0, swap_apply_left]
  have hi₁' : ∃ j, (K.relabel e π).cornerClass (e t', j) = K.relabelEndPair e π w' :=
    ⟨π t' i', by rw [← hi', ← cornerClass_relabel]⟩
  have hp' := hp.relabel e π
  rw [e1] at hp'
  have hj' := hj.relabel e π
  have hw₁ := hw.relabel e π
  have hw₁' := hw'.relabel e π
  have hx' := (K.startsAt_pairMap e π w x).2 hx
  have hy' := (K.startsAt_pairMap e π w' y).2 hy
  revert hj' hw₁ hw₁' hx' hy' hi₁ hi₁' hp'
  generalize K.relabelEndPair e π w = v, K.relabelEndPair e π w' = v'
  revert v v'
  rw [hC]
  intro v v' hi₁ hi₁' hp' hj' hw₁ hw₁' hx' hy'
  have : Nontrivial (τ ⊕ Fin 3) := (Sum.inr_injective (α := τ)).nontrivial
  exact archEquivalent_twoBipyramid (fun m hm => ih m (Nat.lt_succ_of_le hm)) hj' hw₁ hw₁' hi₁
    hi₁' hp' hx' hy'

/-- Archings at any two positions that start at material vertices are equivalent. -/
theorem archEquivalent_of_isMaterial [Finite σ] [Nontrivial σ] {K : TetrahedralGluing σ}
    (hj : K.IsJoined) {w w' : K.EndPair} (hw : K.IsMaterial w) (hw' : K.IsMaterial w')
    {x y : σ × Fin 4 × Fin 4} (hx : K.StartsAt w x) (hy : K.StartsAt w' y) :
    K.ArchEquivalent x y := by
  obtain ⟨n, hn⟩ := hj.exists_dualPath x.1 y.1
  exact archEquivalent_of_dualPath n hj hw hw' hx.1 hy.1 hn hx hy

end TetrahedralGluing
