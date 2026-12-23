/-
Material vertices along 2–3 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.PositionRelation

/-!
# Positions at a material vertex along moves

A material vertex is a spherical one in a gluing without reversed edges.  The property that all
positions starting at it are related descends along relabellings and along 2–3 moves, and along
3–2 moves whose axis starts and ends at the vertex.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- The vertex at a corner. -/
def cornerClass (K : TetrahedralGluing σ) (c : σ × Fin 4) : K.EndPair :=
  K.endPair (c.1, c.2, c.2)

/-- The vertices of a gluing. -/
abbrev Vertices (K : TetrahedralGluing σ) : Type :=
  {v : K.EndPair // K.tail v = v}

/-- A spherical vertex of a gluing without reversed edges. -/
structure IsMaterial (K : TetrahedralGluing σ) (w : K.EndPair) : Prop where
  /-- No edge is reversed. -/
  noReversedEdge : K.HasNoReversedEdge
  /-- It is a vertex. -/
  isVertex : K.tail w = w
  /-- Its link has Euler characteristic two. -/
  spherical : K.IsSphericalVertex w

/-- The position starts at the vertex and does not end there. -/
def StartsAt (K : TetrahedralGluing σ) (w : K.EndPair) (x : σ × Fin 4 × Fin 4) : Prop :=
  K.cornerClass (x.1, x.2.1) = w ∧ K.cornerClass (x.1, x.2.2) ≠ w

/-- A position at a vertex has two ends. -/
theorem StartsAt.not_isVertexPair {K : TetrahedralGluing σ} {w : K.EndPair}
    {x : σ × Fin 4 × Fin 4} (h : K.StartsAt w x) : ¬IsVertexPair x :=
  fun he => h.2 (by rw [← show x.2.1 = x.2.2 from he]; exact h.1)

/-- Whether a position starts at a vertex depends only on its class. -/
theorem startsAt_iff {K : TetrahedralGluing σ} {w : K.EndPair} (x : σ × Fin 4 × Fin 4) :
    K.StartsAt w x ↔ K.tail (K.endPair x) = w ∧ K.tail (K.reverse (K.endPair x)) ≠ w :=
  Iff.rfl

/-- Positions of one class start at the same vertices. -/
theorem StartsAt.of_endPair_eq {K : TetrahedralGluing σ} {w : K.EndPair}
    {x y : σ × Fin 4 × Fin 4} (hx : K.StartsAt w x) (h : K.endPair x = K.endPair y) :
    K.StartsAt w y := by
  rw [startsAt_iff] at hx ⊢
  rwa [← h]

/-- All positions at the vertex are related. -/
def AllPositionsRelated
    (R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop)
    (K : TetrahedralGluing σ) (w : K.EndPair) : Prop :=
  ∀ x y, K.StartsAt w x → K.StartsAt w y → R K x y

section Relabel

variable (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4))

/-- Vertices at relabelled corners. -/
theorem cornerClass_relabel (c : σ × Fin 4) :
    (K.relabel e π).cornerClass (e c.1, π c.1 c.2) = K.relabelEndPair e π (K.cornerClass c) :=
  rfl

/-- Positions are relabelled with their vertices. -/
theorem startsAt_pairMap (w : K.EndPair) (x : σ × Fin 4 × Fin 4) :
    (K.relabel e π).StartsAt (K.relabelEndPair e π w) (pairMap e π x) ↔ K.StartsAt w x :=
  and_congr
    ((K.relabelEndPair e π).apply_eq_iff_eq (x := K.cornerClass (x.1, x.2.1)) (y := w))
    ((K.relabelEndPair e π).apply_eq_iff_eq (x := K.cornerClass (x.1, x.2.2)) (y := w)).not

variable {K} in
/-- A material vertex stays one under relabelling. -/
theorem IsMaterial.relabel [Finite σ] {w : K.EndPair} (h : K.IsMaterial w) :
    (K.relabel e π).IsMaterial (K.relabelEndPair e π w) := by
  let := Fintype.ofFinite σ
  let := Fintype.ofEquiv σ e
  refine ⟨(K.isIso_relabel e π).hasNoReversedEdge h.noReversedEdge, ?_, ?_⟩
  · rw [tail_relabelEndPair, h.isVertex]
  · rw [isSphericalVertex_iff_deficit, deficit_relabel, ← isSphericalVertex_iff_deficit]
    exact h.spherical

end Relabel

variable {R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop}
  (hR : IsPositionRelation R)

include hR in
/-- Relatedness of all positions descends along a relabelling. -/
theorem IsPositionRelation.allPositionsRelated_relabel [Finite σ] {K : TetrahedralGluing σ}
    {e : σ ≃ σ'} {π : σ → Perm (Fin 4)} {w : K.EndPair}
    (h : AllPositionsRelated R (K.relabel e π) (K.relabelEndPair e π w)) :
    AllPositionsRelated R K w := fun x y hx hy =>
  hR.relabel K e π x y hx.not_isVertexPair hy.not_isVertexPair
    (h _ _ ((K.startsAt_pairMap e π w x).2 hx) ((K.startsAt_pairMap e π w y).2 hy))

section Replace

variable {α α' B ι : Type} [DecidableEq α] [Fintype α] [Fintype α'] [Fintype ι]
  {P : Patch α B} {Q : Patch α' B} {Rep : Patch.Replacement P Q ι} (C : Context τ B)
  (hm : Rep.merged = [])

omit [Fintype α] [Fintype α'] [Fintype ι] in
/-- Vertices at carried corners. -/
theorem cornerClass_carry (x : (τ ⊕ α) × Fin 4 × Fin 4) :
    (Q.assemble C).cornerClass ((Rep.carry x).1, (Rep.carry x).2.1) =
        Rep.oldClass C ((P.assemble C).cornerClass (x.1, x.2.1)) ∧
      (Q.assemble C).cornerClass ((Rep.carry x).1, (Rep.carry x).2.2) =
        Rep.oldClass C ((P.assemble C).cornerClass (x.1, x.2.2)) := by
  have h1 : ∀ y, (Q.assemble C).tail (Rep.oldClass C y) =
      Rep.oldClass C ((P.assemble C).tail y) := Rep.tail_transfer_inl C
  have h2 : ∀ y, (Q.assemble C).reverse (Rep.oldClass C y) =
      Rep.oldClass C ((P.assemble C).reverse y) := Rep.reverse_transfer_inl C
  refine ⟨?_, ?_⟩
  · exact (congrArg _ (Rep.oldClass_endPair C x)).symm.trans (h1 _)
  · have h := congrArg (fun y => (Q.assemble C).tail ((Q.assemble C).reverse y))
      (Rep.oldClass_endPair C x)
    simp only [h2, h1] at h
    exact h.symm

include hm in
omit [Fintype α] [Fintype α'] [Fintype ι] in
/-- Positions are carried with their vertices. -/
theorem startsAt_carry (w : (P.assemble C).EndPair) (x : (τ ⊕ α) × Fin 4 × Fin 4) :
    (Q.assemble C).StartsAt (Rep.oldClass C w) (Rep.carry x) ↔
      (P.assemble C).StartsAt w x := by
  have hinj := Rep.oldClass_injective C hm
  rw [StartsAt, StartsAt, (cornerClass_carry C x).1, (cornerClass_carry C x).2, hinj.eq_iff,
    ne_eq, ne_eq, hinj.eq_iff]

include hm in
/-- A material vertex stays one under a balanced replacement. -/
theorem IsMaterial.replace [Finite τ] (T : Patch.Replacement.Tally Rep)
    (hT : ∀ r, T.surplus r = 0) {w : (P.assemble C).EndPair}
    (h : (P.assemble C).IsMaterial w) :
    (Q.assemble C).IsMaterial (Rep.oldClass C w) := by
  let := Fintype.ofFinite τ
  refine ⟨(Rep.hasNoReversedEdge_iff C).2 h.noReversedEdge,
    (Rep.transfer_inl_isVertex C w).2 h.isVertex, ?_⟩
  rw [isSphericalVertex_iff_deficit, T.deficit_oldClass C hm hT w h.isVertex,
    ← isSphericalVertex_iff_deficit]
  exact h.spherical

include hm in
/-- A material vertex after a balanced replacement comes from one before. -/
theorem IsMaterial.exists_replace [Finite τ] (T : Patch.Replacement.Tally Rep)
    (hT : ∀ r, T.surplus r = 0) (hnew : ∀ k, ¬IsVertexPair (Rep.extra k)) {w : (Q.assemble C).EndPair}
    (h : (Q.assemble C).IsMaterial w) :
    ∃ v, (P.assemble C).IsMaterial v ∧ Rep.oldClass C v = w := by
  let := Fintype.ofFinite τ
  obtain ⟨v, hv, rfl⟩ := Rep.exists_oldClass_eq C hnew w h.isVertex
  refine ⟨v, ⟨(Rep.hasNoReversedEdge_iff C).1 h.noReversedEdge, hv, ?_⟩, rfl⟩
  rw [isSphericalVertex_iff_deficit, ← T.deficit_oldClass C hm hT v hv,
    ← isSphericalVertex_iff_deficit]
  exact h.spherical

omit [Fintype α] [Fintype α'] [Fintype ι] in
/-- A position off the new edges is that of a carried one. -/
theorem exists_carry_endPair_eq {y : (τ ⊕ α') × Fin 4 × Fin 4}
    (h : ∀ k, (Q.assemble C).endPair y ≠ Q.innerPair C (Rep.extra k)) :
    ∃ x, (Q.assemble C).endPair (Rep.carry x) = (Q.assemble C).endPair y := by
  obtain ⟨u | k, hu⟩ := Rep.transfer_surjective C ((Q.assemble C).endPair y)
  · obtain ⟨x, rfl⟩ := (P.assemble C).exists_endPair u
    exact ⟨x, (Rep.oldClass_endPair C x).symm.trans hu⟩
  · exact absurd hu.symm (h k)

include hm in
omit [Fintype α] [Fintype α'] [Fintype ι] in
/-- Relatedness of all positions descends from the replaced gluing where the relation is
carried. -/
theorem allPositionsRelated_of_carry
    (hc : ∀ x y, ¬IsVertexPair x → ¬IsVertexPair y →
      R (Q.assemble C) (Rep.carry x) (Rep.carry y) → R (P.assemble C) x y)
    {w : (P.assemble C).EndPair}
    (h : AllPositionsRelated R (Q.assemble C) (Rep.oldClass C w)) :
    AllPositionsRelated R (P.assemble C) w := fun x y hx hy =>
  hc x y hx.not_isVertexPair hy.not_isVertexPair
    (h _ _ ((startsAt_carry C hm w x).2 hx) ((startsAt_carry C hm w y).2 hy))

end Replace

section Move

open Patch

variable (C : Context τ (Fin 2 × Fin 3))

include hR in
/-- Relatedness of all positions descends from the three tetrahedra to the two. -/
theorem IsPositionRelation.allPositionsRelated_move [Finite τ]
    {w : (twoBipyramid.assemble C).EndPair}
    (h : AllPositionsRelated R (threeBipyramid.assemble C) (bipyramidReplacement.oldClass C w)) :
    AllPositionsRelated R (twoBipyramid.assemble C) w :=
  allPositionsRelated_of_carry C rfl (fun x y hx hy => (hR.move C x y hx hy).2) h

include hR in
/-- Relatedness of all positions descends from the two tetrahedra to the three when the axis
starts and ends at the vertex. -/
theorem IsPositionRelation.allPositionsRelated_move_back [Finite τ]
    {w : (twoBipyramid.assemble C).EndPair}
    (h3 : (threeBipyramid.assemble C).cornerClass (.inr 0, 3) =
      bipyramidReplacement.oldClass C w)
    (h0 : (threeBipyramid.assemble C).cornerClass (.inr 0, 0) =
      bipyramidReplacement.oldClass C w)
    (h : AllPositionsRelated R (twoBipyramid.assemble C) w) :
    AllPositionsRelated R (threeBipyramid.assemble C) (bipyramidReplacement.oldClass C w) := by
  intro x y hx hy
  have key : ∀ z, (threeBipyramid.assemble C).StartsAt (bipyramidReplacement.oldClass C w) z →
      ∀ k, (threeBipyramid.assemble C).endPair z ≠
        threeBipyramid.innerPair C (bipyramidReplacement.extra k) := by
    intro z hz k hk
    have := StartsAt.of_endPair_eq (y := ((.inr (bipyramidReplacement.extra k).1 : τ ⊕ Fin 3),
      (bipyramidReplacement.extra k).2)) hz hk
    fin_cases k <;> exact this.2 (by first | exact h0 | exact h3)
  obtain ⟨x0, hx0⟩ := exists_carry_endPair_eq C (key x hx)
  obtain ⟨y0, hy0⟩ := exists_carry_endPair_eq C (key y hy)
  have hx1 := (startsAt_carry C rfl w x0).1 (hx.of_endPair_eq hx0.symm)
  have hy1 := (startsAt_carry C rfl w y0).1 (hy.of_endPair_eq hy0.symm)
  exact hR.congr ((hR.move C x0 y0 hx1.not_isVertexPair hy1.not_isVertexPair).1 (h _ _ hx1 hy1))
    hx0.symm hy0.symm hx.not_isVertexPair hy.not_isVertexPair

end Move

end TetrahedralGluing
