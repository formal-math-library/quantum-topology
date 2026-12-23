/-
All vertices that are no roots are lost by the four moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.LinkRelation
import Canon.Lemmas.Topology.TetrahedralGluing.PillowRemoval

/-!
# Removing vertices that are no roots

The positions at a vertex are compared by the relation that two positions are one or start at
vertices that can be lost.  It is a position relation and relates the edges at the corner of a
pillow, so it relates all positions at a material vertex.  After thickening there are two
different ones, hence the vertex can be lost, and every rooted gluing without spherical roots is
joined by the four moves to one whose vertices are all roots.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- A rooted step keeps the signs of the deficits at the roots. -/
theorem RootedStep.rootsNonneg_iff {X Y : Rooted} (h : RootedStep X Y)
    (hX : X.2.1.IsRooted X.2.2) : RootsNonneg X ↔ RootsNonneg Y := by
  have hroot := h.isRooted_iff.1 hX
  cases h with
  | @relabel σ σ' K S e π =>
    have : Finite σ := hX.finite
    let := Fintype.ofFinite σ
    let := Fintype.ofEquiv σ e
    simp only [RootsNonneg, Set.forall_mem_image, two_mul_edgeFrom_le_iff_deficit, deficit_relabel]
  | @move τ C S =>
    have : Finite (τ ⊕ Fin 2) := hX.finite
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
    let := Fintype.ofFinite τ
    simp only [RootsNonneg, Set.forall_mem_image, two_mul_edgeFrom_le_iff_deficit]
    exact forall₂_congr fun r hr => by
      rw [Patch.bipyramidTally.deficit_oldClass C rfl Patch.bipyramidTally_surplus r
        (hX.isVertex r hr)]
  | @cone τ _ C S =>
    have : Finite (τ ⊕ Fin 1) := hX.finite
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
    let := Fintype.ofFinite τ
    simp only [RootsNonneg, Set.forall_mem_image, two_mul_edgeFrom_le_iff_deficit]
    exact forall₂_congr fun r hr => by
      rw [Patch.coneTally.deficit_oldClass C rfl Patch.coneTally_surplus r (hX.isVertex r hr)]

/-- Equivalent rooted gluings have roots with deficits of the same signs. -/
theorem RootedEquivalent.rootsNonneg_iff {X Y : Rooted} (h : RootedEquivalent X Y)
    (hX : X.2.1.IsRooted X.2.2) : RootsNonneg X ↔ RootsNonneg Y := by
  induction h with
  | rel X Y h => exact h.rootsNonneg_iff hX
  | refl => rfl
  | symm X Y h ih => exact (ih ((RootedEquivalent.isRooted_iff h).2 hX)).symm
  | trans X Y Z h _ ih ih' => exact (ih hX).trans (ih' ((RootedEquivalent.isRooted_iff h).1 hX))

/-- Whenever the vertex is no root and no root is spherical, a vertex can be lost. -/
def ShrinksAt (K : TetrahedralGluing σ) (w : K.EndPair) : Prop :=
  ∀ S : Set K.EndPair, K.IsRooted S → RootsNonneg ⟨σ, K, S⟩ → w ∉ S → CanShrink ⟨σ, K, S⟩

/-- An exchange that carries the vertices bijectively and the roots by rooted moves keeps the
vertices at which gluings shrink. -/
theorem shrinksAt_iff_of_rootedEquivalent {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}
    {f : K.EndPair → L.EndPair} (hinj : Function.Injective f)
    (hvert : ∀ v, L.tail (f v) = f v ↔ K.tail v = v)
    (hsurj : ∀ u, L.tail u = u → ∃ v, f v = u)
    (heq : ∀ S : Set K.EndPair, (∀ r ∈ S, K.tail r = r) →
      RootedEquivalent ⟨σ, K, S⟩ ⟨σ', L, f '' S⟩) (w : K.EndPair) :
    ShrinksAt K w ↔ ShrinksAt L (f w) := by
  have hcard : Nat.card K.Vertices = Nat.card L.Vertices :=
    Nat.card_congr (Equiv.ofBijective (fun v : K.Vertices => (⟨f v, (hvert v).2 v.2⟩ : L.Vertices))
      ⟨fun u v h => Subtype.ext (hinj (congrArg Subtype.val h)), fun u => by
        obtain ⟨v, hv⟩ := hsurj u u.2
        exact ⟨⟨v, (hvert v).1 (by rw [hv, u.2])⟩, Subtype.ext hv⟩⟩)
  refine ⟨fun h S hS h0 hw => ?_, fun h S hS h0 hw => ?_⟩
  · have himg : f '' (f ⁻¹' S) = S :=
      Set.image_preimage_eq_of_subset fun r hr => hsurj r (hS.isVertex r hr)
    have he := heq (f ⁻¹' S) fun r hr => (hvert r).1 (hS.isVertex _ hr)
    rw [himg] at he
    have hK := he.isRooted_iff.2 hS
    exact (h _ hK ((he.rootsNonneg_iff hK).2 h0) hw).of_equivalent (.symm _ _ he) hcard.symm
  · have he := heq S hS.isVertex
    refine (h _ (he.isRooted_iff.1 hS) ((he.rootsNonneg_iff hS).1 h0) ?_).of_equivalent he hcard
    rintro ⟨r, hr, hrw⟩
    exact hw (hinj hrw ▸ hr)

/-- Relabelling keeps the vertices at which gluings shrink. -/
theorem shrinksAt_relabel (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4))
    (w : K.EndPair) :
    ShrinksAt (K.relabel e π) (K.relabelEndPair e π w) ↔ ShrinksAt K w :=
  (shrinksAt_iff_of_rootedEquivalent (K.relabelEndPair e π).injective
    (fun v => by rw [tail_relabelEndPair, EmbeddingLike.apply_eq_iff_eq])
    (fun u _ => (K.relabelEndPair e π).surjective u)
    (fun S _ => Relation.EqvGen.rel _ _ (.relabel K S e π)) w).symm

open Patch in
/-- A 2–3 move keeps the vertices at which gluings shrink. -/
theorem shrinksAt_move (C : Context τ (Fin 2 × Fin 3)) (w : (twoBipyramid.assemble C).EndPair) :
    ShrinksAt (threeBipyramid.assemble C) (bipyramidReplacement.oldClass C w) ↔
      ShrinksAt (twoBipyramid.assemble C) w :=
  (shrinksAt_iff_of_rootedEquivalent (bipyramidReplacement.oldClass_injective C rfl)
    (bipyramidReplacement.transfer_inl_isVertex C)
    (fun u hu => (bipyramidReplacement.exists_oldClass_eq C (by decide +kernel) u hu).imp
      fun _ => And.right)
    (fun S _ => Relation.EqvGen.rel _ _ (.move C S)) w).symm

open Patch in
/-- Thickening one of several tetrahedra keeps the vertices at which gluings shrink. -/
theorem shrinksAt_thick [Nonempty τ] (C : Context τ (Fin 4))
    (w : (tetrahedron.assemble C).EndPair) :
    ShrinksAt (thickTetrahedron.assemble C) (thickReplacement.oldClass C w) ↔
      ShrinksAt (tetrahedron.assemble C) w :=
  (shrinksAt_iff_of_rootedEquivalent (thickReplacement.oldClass_injective C rfl)
    (thickReplacement.transfer_inl_isVertex C)
    (fun u hu => (thickReplacement.exists_oldClass_eq C (by decide +kernel) u hu).imp
      fun _ => And.right)
    (fun _ hS => rootedEquivalent_thick C hS) w).symm

/-- Two positions are one oriented edge or both start at vertices at which gluings shrink. -/
def ShrinkRelated ⦃σ : Type⦄ (K : TetrahedralGluing σ) (x y : σ × Fin 4 × Fin 4) : Prop :=
  K.endPair x = K.endPair y ∨
    ShrinksAt K (K.cornerClass (x.1, x.2.1)) ∧ ShrinksAt K (K.cornerClass (y.1, y.2.1))

open Patch in
/-- `ShrinkRelated` is a position relation. -/
theorem isPositionRelation_shrinkRelated : IsPositionRelation @ShrinkRelated where
  refl _ _ _ _ _ := .inl rfl
  symm _ _ _ _ h := h.imp Eq.symm And.symm
  trans _ K x y z h h' := by
    have key : ∀ {a b}, K.endPair a = K.endPair b →
        K.cornerClass (a.1, a.2.1) = K.cornerClass (b.1, b.2.1) :=
      fun h => congrArg K.tail h
    rcases h with h | h <;> rcases h' with h' | h'
    · exact .inl (h.trans h')
    · exact .inr ⟨key h ▸ h'.1, h'.2⟩
    · exact .inr ⟨h.1, key h' ▸ h.2⟩
    · exact .inr ⟨h.1, h'.2⟩
  relabel σ σ' _ K e π x y _ _ h := by
    simp only [ShrinkRelated] at h ⊢
    rw [← relabelEndPair_endPair, ← relabelEndPair_endPair, EmbeddingLike.apply_eq_iff_eq,
      show (K.relabel e π).cornerClass ((pairMap e π x).1, (pairMap e π x).2.1) = _ from
        cornerClass_relabel K e π (x.1, x.2.1),
      show (K.relabel e π).cornerClass ((pairMap e π y).1, (pairMap e π y).2.1) = _ from
        cornerClass_relabel K e π (y.1, y.2.1), shrinksAt_relabel, shrinksAt_relabel] at h
    exact h
  fold σ _ K t a i j h hi hj _ := .inl (by
    have := K.endPair_map (t := t) hi hj
    rw [h] at this
    exact this.symm)
  move τ _ C x y _ _ := by
    simp only [ShrinkRelated, ← bipyramidReplacement.oldClass_endPair,
      (cornerClass_carry (Rep := bipyramidReplacement) C x).1,
      (cornerClass_carry (Rep := bipyramidReplacement) C y).1, shrinksAt_move,
      (bipyramidReplacement.oldClass_injective C rfl).eq_iff]
  thicken τ _ _ C x y _ _ := by
    simp only [ShrinkRelated, ← thickReplacement.oldClass_endPair,
      (cornerClass_carry (Rep := thickReplacement) C x).1,
      (cornerClass_carry (Rep := thickReplacement) C y).1, shrinksAt_thick,
      (thickReplacement.oldClass_injective C rfl).eq_iff]

/-- `ShrinkRelated` relates the edges at the corner of a pillow. -/
theorem relatesPillows_shrinkRelated : RelatesPillows @ShrinkRelated :=
  fun _ _ _ _ _ htt _ _ _ _ _ _ hM => .inr
    ⟨fun _ hS h0 hw => canShrink_pillow hS h0 htt hM hw,
      fun _ hS h0 hw => canShrink_pillow hS h0 htt hM hw⟩

open Patch in
/-- Gluings shrink at every material vertex with an edge to another vertex. -/
theorem shrinksAt_of_startsAt [Finite σ] [Nontrivial σ] {K : TetrahedralGluing σ} {w : K.EndPair}
    (hw : K.IsMaterial w) {x : σ × Fin 4 × Fin 4} (hx : K.StartsAt w x) : ShrinksAt K w := by
  obtain ⟨t, i, j⟩ := x
  obtain ⟨ρ, hρi, hρj⟩ : ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ j = 1 :=
    (by decide +kernel : ∀ i j : Fin 4, i ≠ j → ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ j = 1) i j
      hx.not_isVertexPair
  obtain ⟨τ, e, π, C, hC, e0, p0, -⟩ := K.exists_relabel_eq_tetrahedron t ρ
  have hne : Nonempty τ := by
    obtain ⟨s, hs⟩ := exists_ne t
    rcases h : e s with s' | z
    · exact ⟨s'⟩
    · exact absurd (e.injective (h.trans ((congrArg Sum.inr (Subsingleton.elim z 0)).trans
        e0.symm))) hs
  have : Finite (τ ⊕ Fin 1) := Finite.of_equiv _ e
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
  have hx' := (K.startsAt_pairMap e π w _).2 hx
  simp only [pairMap, e0, p0, hρi, hρj] at hx'
  rw [← shrinksAt_relabel K e π]
  have hw' := hw.relabel e π
  revert hw' hx'
  generalize K.relabelEndPair e π w = w'
  revert w'
  rw [hC]
  intro w' hx' hw'
  rw [← shrinksAt_thick]
  have hinj := thickReplacement.oldClass_injective C rfl
  have hm := hw'.replace C rfl thickTally thickTally_surplus
  have hy := (startsAt_carry C (Rep := thickReplacement) rfl w' (.inr 0, 0, 1)).2 hx'
  have hlab : ∀ c : Fin 4, thickTally.label (2, c) = some (0, c) := fun _ => rfl
  have hz : (thickTetrahedron.assemble C).StartsAt (thickReplacement.oldClass C w')
      (.inr 2, 0, 1) := by
    refine ⟨?_, fun he => hx'.2 ?_⟩
    · rw [cornerClass_label C thickTally (2, 0) (hlab 0), ← hx'.1]
    · rw [cornerClass_label C thickTally (2, 1) (hlab 1)] at he
      exact hinj he
  have : Nontrivial (τ ⊕ Fin 3) := Sum.inr_injective.nontrivial
  rcases isPositionRelation_shrinkRelated.allPositionsRelated relatesPillows_shrinkRelated _ _
    hm _ _ hy hz with h | h
  · rw [← thickReplacement.oldClass_endPair] at h
    exact absurd h.symm (thickReplacement.transfer_inr_ne_inl C 0
      ((tetrahedron.assemble C).endPair (.inr 0, 0, 1)))
  · have e1 : (thickTetrahedron.assemble C).cornerClass (.inr 2, 0) =
        thickReplacement.oldClass C w' := hz.1
    exact e1 ▸ h.2

/-- Moves join a rooted gluing without spherical roots to one all of whose vertices are roots. -/
theorem exists_rootedEquivalent_forall_mem (X : Rooted) (hX : X.2.1.IsRooted X.2.2)
    (h0 : RootsNonneg X) :
    ∃ Y, RootedEquivalent X Y ∧ Y.2.1.IsRooted Y.2.2 ∧ RootsNonneg Y ∧
      ∀ v, Y.2.1.tail v = v → v ∈ Y.2.2 := by
  induction hn : Nat.card X.2.1.Vertices using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    obtain ⟨σ, K, S⟩ := X
    by_cases hall : ∀ v, K.tail v = v → v ∈ S
    · exact ⟨_, Relation.EqvGen.refl _, hX, h0, hall⟩
    push Not at hall
    obtain ⟨v, hv, hvS⟩ := hall
    have := hX.finite
    have := hX.nontrivial
    obtain ⟨x, hx⟩ : ∃ x, K.StartsAt v x := by
      by_contra hno
      push Not at hno
      have key : ∀ u u', K.Linked u u' → (u = v ↔ u' = v) := by
        intro u u' h
        induction h with
        | rel u u' h =>
          obtain ⟨t, i, j, rfl, rfl⟩ := h
          exact ⟨fun hi => not_not.1 fun hj => hno (t, i, j) ⟨hi, hj⟩,
            fun hj => not_not.1 fun hi => hno (t, j, i) ⟨hj, hi⟩⟩
        | refl u => rfl
        | symm u u' _ ih => exact ih.symm
        | trans u u' u'' _ _ ih ih' => exact ih.trans ih'
      obtain ⟨c, rfl⟩ := exists_cornerClass hv
      obtain ⟨r, hr, hl⟩ := hX.exists_root c
      exact hvS ((key _ _ hl).1 rfl ▸ hr)
    obtain ⟨Y, hY, hlt⟩ :=
      shrinksAt_of_startsAt ⟨hX.noReversedEdge, hv, hX.spherical v hv hvS⟩ hx S hX h0 hvS
    obtain ⟨Z, hZ, hrest⟩ :=
      ih _ (hn ▸ hlt) Y (hY.isRooted_iff.1 hX) ((hY.rootsNonneg_iff hX).1 h0) rfl
    exact ⟨Z, hY.trans _ _ _ hZ, hrest⟩

end TetrahedralGluing
