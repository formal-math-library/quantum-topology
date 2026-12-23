/-
Planes of the halves of faces placed along a tree of pieces.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.GenInjective
import Canon.Lemmas.Hyperbolic.Reflection.Determination
import Canon.Lemmas.Kleinian.Gluing.Combination
import Canon.Lemmas.Manifold3.Pattern.TreeDecomposition

/-!
# The plane of a face from the planes of its halves

A representation of the reflection group of a piece, with discs along the tree of the cut and a
plane for every half of a face, fixed by the reflection of the face and with its cap on the side
of the vertex of the half.  The two halves on an edge have one plane, as some third face crossing
the edge and not adjacent to the first would otherwise lie on both sides; so every face has one
plane, orthogonal for adjacent faces and of product at most `-1` for the others, which lie apart
along the tree or in one child.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.IsHalfPlaces`: the planes of the halves.
* `Manifold3.Pattern.TreeOfPieces.facePlane`: the plane of a face.

## Main results

* `Manifold3.Pattern.TreeOfPieces.IsHalfPlaces.wall_eq`: independence of the half.
* `Manifold3.Pattern.TreeOfPieces.IsHalfPlaces.inner_eq_zero`,
  `Manifold3.Pattern.TreeOfPieces.IsHalfPlaces.disjoint_cap_facePlane`: the relations.
-/

open Set Hyperbolic CoxeterExtension

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- Planes for the halves of faces in a representation with discs along the tree. -/
structure IsHalfPlaces (φ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (Δ : V → V → Set (OnePoint ℂ)) (w : K → Wall) : Prop where
  /-- The reflection of a half is that of its face. -/
  refl_eq : ∀ k, (w k).refl = φ (gen hD (𝒯.old k))
  /-- The planes move with the group. -/
  value_smul : ∀ (g : G) k p, (w (g • k)).value (φ (incl hD g) p) = (w k).value p
  /-- Halves of non-adjacent faces at one vertex have disjoint caps. -/
  disjoint_cap : ∀ k k', 𝒯.kv k = 𝒯.kv k' → k ≠ k' → ¬ 𝒯.D'.Adj (.inl k) (.inl k') →
    Disjoint (w k).cap (w k').cap
  /-- The cap of a half is beyond each edge that its face does not cross. -/
  cap_subset : ∀ k y, 𝒯.T.Adj (𝒯.kv k) y → 𝒯.old k ∉ 𝒯.parentFaces y →
    (w k).cap ⊆ Δ y (𝒯.kv k)
  /-- A face crossing an edge has another crossing face not adjacent to it. -/
  exists_partner : ∀ k k', 𝒯.old k = 𝒯.old k' → 𝒯.T.Adj (𝒯.kv k) (𝒯.kv k') →
    ∃ v, v ∈ 𝒯.parentFaces (𝒯.kv k) ∧ v ∈ 𝒯.parentFaces (𝒯.kv k') ∧ v ≠ 𝒯.old k ∧
      ¬ D.Adj (𝒯.old k) v

/-- The plane of a face: that of one of its halves. -/
def facePlane (w : K → Wall) (u : F) : Wall := w (Function.surjInv 𝒯.old_surjective u)

namespace IsHalfPlaces

variable {𝒯 hD} {φ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {Δ : V → V → Set (OnePoint ℂ)} {w : K → Wall} (h : 𝒯.IsHalfPlaces hD φ Δ w)
include h

/-- Halves with one reflection belong to one face. -/
theorem old_eq_of_refl_eq (hφ : Function.Injective φ) {k k' : K}
    (he : (w k).refl = (w k').refl) : 𝒯.old k = 𝒯.old k' :=
  gen_injective hD (hφ (by rw [← h.refl_eq, ← h.refl_eq, he]))

/-- The halves on the two sides of an edge have one plane. -/
theorem wall_eq_of_adj (hφ : Function.Injective φ) {k k' : K} (ho : 𝒯.old k = 𝒯.old k')
    (hadj : 𝒯.T.Adj (𝒯.kv k) (𝒯.kv k')) : w k = w k' := by
  have hr : (w k).refl = (w k').refl := by rw [h.refl_eq, h.refl_eq, ho]
  rcases Wall.eq_or_eq_neg_of_refl_eq hr with hk | hk
  · exact hk.symm
  exfalso
  obtain ⟨v, ⟨l, hl, hlv⟩, ⟨l', hl', hlv'⟩, hne, hnadj⟩ := h.exists_partner k k' ho hadj
  have hd : Disjoint (w k).cap (w l).cap := by
    refine h.disjoint_cap k l hl.symm (fun e => hne (by rw [← hlv, e])) fun e => hnadj ?_
    rw [← hlv]
    exact (𝒯.adj_old hl.symm).1 e
  have hd' : Disjoint (w k).neg.cap (w l').cap := by
    rw [← hk]
    refine h.disjoint_cap k' l' hl'.symm (fun e => hne (by rw [← hlv', ← e, ho])) fun e => hnadj ?_
    rw [← hlv', ho]
    exact (𝒯.adj_old hl'.symm).1 e
  have hrl : (w l).refl = (w l').refl := by rw [h.refl_eq, h.refl_eq, hlv, hlv']
  have hne' : (w l).refl ≠ (w k).refl := fun e =>
    hne (by rw [← hlv]; exact h.old_eq_of_refl_eq hφ e)
  rcases Wall.eq_or_eq_neg_of_refl_eq hrl with hll | hll <;> rw [hll] at hd'
  · obtain ⟨q, hq, -⟩ := (w l).exists_value_eq_zero (UpperHalfSpace.mk 0 1 one_pos)
    have h₁ := Wall.value_add_pos_of_disjoint_cap hd
      (fun e => hne' (by rw [e, Wall.refl_neg])) q
    have h₂ := Wall.value_add_pos_of_disjoint_cap hd'
      (fun e => hne' (by rw [e, Wall.refl_neg, Wall.refl_neg])) q
    rw [Wall.value_neg] at h₂
    linarith
  · have h₁ := Wall.value_add_pos_of_disjoint_cap hd
      (fun e => hne' (by rw [e, Wall.refl_neg])) (UpperHalfSpace.mk 0 1 one_pos)
    have h₂ := Wall.value_add_pos_of_disjoint_cap hd'
      (fun e => hne' (by rw [← Wall.refl_neg (w l), e, Wall.refl_neg, Wall.refl_neg]))
      (UpperHalfSpace.mk 0 1 one_pos)
    rw [Wall.value_neg, Wall.value_neg] at h₂
    linarith

/-- All halves of a face have one plane. -/
theorem wall_eq (hφ : Function.Injective φ) {k k' : K} (ho : 𝒯.old k = 𝒯.old k') :
    w k = w k' := by
  obtain ⟨p⟩ := 𝒯.connected_old (𝒯.old k) ⟨_, k, rfl, rfl⟩ ⟨_, k', rfl, ho.symm⟩
  suffices H : ∀ {a b} (_ : (𝒯.T.induce {x | ∃ l, 𝒯.kv l = x ∧ 𝒯.old l = 𝒯.old k}).Walk a b)
      (i j : K), 𝒯.kv i = a.1 → 𝒯.kv j = b.1 → 𝒯.old i = 𝒯.old k → 𝒯.old j = 𝒯.old k →
      w i = w j from H p k k' rfl rfl rfl ho.symm
  intro a b q
  induction q with
  | nil =>
    intro i j hi hj hik hjk
    rw [𝒯.old_injective (hi.trans hj.symm) (hik.trans hjk.symm)]
  | @cons a c b hac q ih =>
    intro i j hi hj hik hjk
    obtain ⟨m, hm, hmk⟩ := c.2
    have hT : 𝒯.T.Adj (𝒯.kv i) (𝒯.kv m) := by rw [hi, hm]; exact hac
    exact (h.wall_eq_of_adj hφ (hik.trans hmk.symm) hT).trans (ih m j hm hj hmk hjk)

/-- The plane of a face is that of each of its halves. -/
theorem facePlane_old (hφ : Function.Injective φ) (k : K) : 𝒯.facePlane w (𝒯.old k) = w k :=
  h.wall_eq hφ (Function.surjInv_eq 𝒯.old_surjective _)

/-- The reflection in the plane of a face. -/
theorem refl_facePlane (u : F) : (𝒯.facePlane w u).refl = φ (gen hD u) := by
  rw [facePlane, h.refl_eq, Function.surjInv_eq 𝒯.old_surjective]

/-- The planes of the faces move with the group. -/
theorem value_facePlane_smul (hφ : Function.Injective φ) (g : G) (u : F) (p : UpperHalfSpace) :
    (𝒯.facePlane w (g • u)).value (φ (incl hD g) p) = (𝒯.facePlane w u).value p := by
  have hu := Function.surjInv_eq 𝒯.old_surjective u
  rw [← hu, h.facePlane_old hφ, ← 𝒯.old_smul, h.facePlane_old hφ, h.value_smul]

/-- Adjacent faces have orthogonal planes. -/
theorem inner_eq_zero (hφ : Function.Injective φ) {u v : F} (huv : D.Adj u v) :
    (𝒯.facePlane w u).inner (𝒯.facePlane w v) = 0 := by
  refine Wall.inner_eq_zero_of_commute ?_ fun e => ?_
  · rw [h.refl_facePlane, h.refl_facePlane]
    exact (commute_gen hD huv).map φ
  · rw [h.refl_facePlane, h.refl_facePlane] at e
    exact huv.ne (gen_injective hD (hφ e))

/-- Other faces have disjoint caps. -/
theorem disjoint_cap_facePlane (hφ : Function.Injective φ)
    (hP : letI := sphereAction
      KleinMaskitCombination.IsTreePairing 𝒯.T (φ.comp (incl hD)) Δ)
    {u v : F} (hne : u ≠ v) (huv : ¬ D.Adj u v) :
    Disjoint (𝒯.facePlane w u).cap (𝒯.facePlane w v).cap := by
  classical
  let := sphereAction
  obtain ⟨k₀, rfl⟩ := 𝒯.old_surjective u
  obtain ⟨l₀, rfl⟩ := 𝒯.old_surjective v
  by_cases hx : ∃ k l, 𝒯.kv k = 𝒯.kv l ∧ 𝒯.old k = 𝒯.old k₀ ∧ 𝒯.old l = 𝒯.old l₀
  · obtain ⟨k, l, hkl, hk, hl⟩ := hx
    rw [← hk, ← hl, h.facePlane_old hφ, h.facePlane_old hφ]
    refine h.disjoint_cap k l hkl (fun e => hne (by rw [← hk, ← hl, e])) fun e => huv ?_
    rw [← hk, ← hl]
    exact (𝒯.adj_old hkl).1 e
  have hex : ∃ n k l, ∃ p : 𝒯.T.Walk (𝒯.kv k) (𝒯.kv l),
      p.IsPath ∧ p.length = n ∧ 𝒯.old k = 𝒯.old k₀ ∧ 𝒯.old l = 𝒯.old l₀ := by
    obtain ⟨p, hp⟩ := (𝒯.isTree.connected.preconnected (𝒯.kv k₀) (𝒯.kv l₀)).exists_isPath
    exact ⟨_, k₀, l₀, p, hp, rfl, rfl, rfl⟩
  obtain ⟨k, l, p, hp, hlen, hk, hl⟩ := Nat.find_spec hex
  have hne' : 𝒯.kv k ≠ 𝒯.kv l := fun e => hx ⟨k, l, e, hk, hl⟩
  have hn : ¬ p.Nil := fun hn => hne' hn.eq
  have hsnd : 𝒯.old k ∉ 𝒯.parentFaces p.snd := by
    rintro ⟨k', hk', hkk⟩
    refine Nat.find_min hex (m := p.tail.length) ?_
      ⟨k', l, p.tail.copy hk'.symm rfl, by simpa using hp.tail, by simp, hkk.trans hk, hl⟩
    rw [← hlen, ← p.length_tail_add_one hn]
    omega
  have hpen : 𝒯.old l ∉ 𝒯.parentFaces p.penultimate := by
    rintro ⟨l', hl', hll⟩
    refine Nat.find_min hex (m := p.dropLast.length) ?_
      ⟨k, l', p.dropLast.copy rfl hl'.symm, by simpa using hp.dropLast, by simp, hk, hll.trans hl⟩
    rw [← hlen, ← p.length_dropLast_add_one hn]
    omega
  rw [← hk, ← hl, h.facePlane_old hφ, h.facePlane_old hφ]
  have h₁ := SimpleGraph.Walk.adj_snd hn
  have h₂ := (SimpleGraph.Walk.adj_penultimate hn).symm
  refine ((hP.disjoint h₁).symm.mono (h.cap_subset k _ h₁ hsnd) ?_)
  refine (h.cap_subset l _ h₂ hpen).trans ?_
  by_cases hlong : 2 ≤ p.length
  · exact (hP.subset_of_isPath p hp hlong).1
  · have h1 : p.length = 1 := by
      have := p.length_tail_add_one hn
      omega
    have hs : p.snd = 𝒯.kv l := p.getVert_of_length_le (by omega)
    have hp' : p.penultimate = 𝒯.kv k := by rw [SimpleGraph.Walk.penultimate, h1, Nat.sub_self, p.getVert_zero]
    rw [hs, hp']

end IsHalfPlaces

end Manifold3.Pattern.TreeOfPieces

end
