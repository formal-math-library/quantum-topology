/-
The map of the survivor region, with the horizontal part and the strips.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CoreHomeomorph

/-!
# The core map

The points of a central cell on the sides at its corners form the horizontal part of the central
region, those on the sides along the edges its strips.  The map of the survivor region to the
crushed cores carries them to the places where a coordinate is `3/4`, resp. where two coordinates
add up to `1/16`.

## Main definitions and results

* `NormalSurfaces.cornerSides`, `NormalSurfaces.stripSides`: the two kinds of points.
* `NormalSurfaces.IsCentralData.exists_cellPoint`: the readings of the survivor region.
* `NormalSurfaces.IsCentralData.exists_coreMap`: the map.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type}

/-- A point of a central cell of the tetrahedron `t` is on a side of one of the given kinds. -/
def IsOnSide (x : τ × Fin 10 → ℕ) (η ε : ℝ) (t : τ) (q : τ → Option (Fin 3))
    (core : CoreSide → Prop) (prism : PrismSide → Prop) (y : stdSimplex ℝ (Fin 4)) : Prop :=
  (q t).elim (∃ i, core i ∧ coreForm x η ε t i (y : Fin 4 → ℝ) = 0) fun k =>
    ∃ c, y ∈ centralPrism x η ε t k c ∧ ∃ i, prism i ∧ prismForm x η ε t k c i (y : Fin 4 → ℝ) = 0

/-- The sides at the corners. -/
def IsCornerSide {α β γ : Type*} : α ⊕ β ⊕ γ → Prop
  | .inr (.inl _) => True
  | _ => False

/-- The sides along the edges. -/
def IsEdgeSide {α β γ : Type*} : α ⊕ β ⊕ γ → Prop
  | .inr (.inr _) => True
  | _ => False

variable (g : TetrahedralGluing τ) (q : τ → Option (Fin 3)) (x : τ × Fin 10 → ℕ) (η ε : ℝ)

/-- The points of the central region on sides at the corners. -/
def cornerSides : Set g.space :=
  {p | ∃ t, ∃ y ∈ centralCells x η ε t q, IsOnSide x η ε t q IsCornerSide IsCornerSide y ∧
    Quot.mk g.Glued ⟨t, y⟩ = p}

/-- The points of the central region on sides along the edges. -/
def stripSides : Set g.space :=
  {p | ∃ t, ∃ y ∈ centralCells x η ε t q, IsOnSide x η ε t q IsEdgeSide IsEdgeSide y ∧
    Quot.mk g.Glued ⟨t, y⟩ = p}

variable {g q x η ε} [Finite τ]

namespace IsCentralData

variable (H : IsCentralData g q x η ε)
include H

/-- A prism on a chain, read from either face, is a cell. -/
theorem exists_cellPoint_of_place {t : τ} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ centralCells x η ε t q) {b : Fin 4} (hb : (y : Fin 4 → ℝ) b = 0) (s : ChainPlace g q)
    (h : (t, b) = placeFace s ∨ (t, b) = chainTurn q (placeFace s)) :
    ∃ a : CellPoint g q x η ε, H.cellRep a = ⟨t, y⟩ := by
  obtain rfl : t = (placeFace s).1 := by
    rcases h with e | e
    exacts [congrArg Prod.fst e, congrArg Prod.fst e]
  simp only [centralCells, placeKind_spec s, Option.elim, mem_iUnion] at hy
  obtain ⟨c, hc⟩ := hy
  have hbc : b = (placeFace s).2 ∨ b = squareMate (placeKind s) (placeFace s).2 := by
    rcases h with e | e
    · exact .inl (congrArg Prod.snd e)
    · rw [chainTurn_placeFace] at e
      exact .inr (congrArg Prod.snd e)
  have hc' : c = (placeFace s).2 ∨ c = squareMate (placeKind s) (placeFace s).2 := by
    rcases prism_zero_coord H.margin hc hb with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases hbc with e' | e'
    · exact .inl (e.symm.trans e')
    · exact .inr (e.symm.trans e')
    · exact .inr (by rw [← e', e, squareMate_squareMate])
    · exact .inl ((squareMate (placeKind s)).injective (e.symm.trans e'))
  have hy' : y ∈ centralPrism x η ε (placeFace s).1 (placeKind s) (placeFace s).2 := by
    rcases hc' with rfl | rfl
    · exact hc
    · rwa [centralPrism_mate] at hc
  exact ⟨⟨.inr s, ⟨_, y.2.2, hy'⟩⟩, rfl⟩

/-- **All readings of a point of the survivor region are cell points.** -/
theorem exists_cellPoint {t : τ} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ centralCells x η ε t q)
    (a : CellPoint g q x η ε) (h : H.centralMap a = Quot.mk g.Glued ⟨t, y⟩) :
    ∃ a' : CellPoint g q x η ε, H.cellRep a' = ⟨t, y⟩ := by
  rcases (mk_eq_mk_iff_of_face fun _ _ => H.cell_zero_coord a.1 a.2).1 h with e | ⟨b, hb, e⟩
  · exact ⟨a, e.symm⟩
  rcases hq : q t with _ | k
  · have hy' : ∀ i, 0 ≤ coreForm x η ε t i (y : Fin 4 → ℝ) := by
      simp only [centralCells, hq, Option.elim] at hy
      exact hy
    exact ⟨⟨.inl ⟨t, hq⟩, ⟨_, y.2.2, hy'⟩⟩, rfl⟩
  replace hb : (a.2 : Fin 4 → ℝ) b = 0 := hb
  obtain ⟨ht, hval⟩ := Sigma.mk.inj_iff.1 e
  set b' := (g.partner (cellTet a.1, b)).2 with hb'
  have htb : (t, b') = g.partner (cellTet a.1, b) := Prod.ext ht rfl
  have hy0 : (y : Fin 4 → ℝ) b' = 0 := by
    rw [eq_of_heq hval]
    show (a.2 : Fin 4 → ℝ) ((g.vertexMap (cellTet a.1, b))⁻¹ b') = 0
    rw [hb', show (g.partner (cellTet a.1, b)).2 = g.vertexMap (cellTet a.1, b) b from
      (g.vertexMap_self _).symm, Perm.inv_def, symm_apply_apply, hb]
  obtain ⟨f, hf, j, hj, hj' | hj'⟩ := H.exists_face a hb
  · rw [hj'] at htb
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [chainFace_zero, g.partner_partner] at htb
      rw [show t = f.1.1 from congrArg Prod.fst htb, f.1.2] at hq
      cases hq
    · refine H.exists_cellPoint_of_place hy hy0
        ⟨⟨f, hf⟩, ⟨j - 1, show j - 1 < chainLength g f by omega⟩⟩ (.inr ?_)
      rw [chainTurn_placeFace_eq, htb]
      show g.partner (chainFace g f j) = g.partner (chainFace g f (j - 1 + 1))
      rw [Nat.sub_add_cancel hpos]
  · rw [hj', g.partner_partner] at htb
    rcases hj.lt_or_eq with hlt | heq
    · exact H.exists_cellPoint_of_place hy hy0 ⟨⟨f, hf⟩, ⟨j, hlt⟩⟩ (.inl htb)
    · rw [heq, chainFace_length] at htb
      rw [show t = (crushPartner g f).1.1 from congrArg Prod.fst htb,
        (crushPartner g f).1.2] at hq
      cases hq

/-- A cell point on a side at a corner goes to a point with a coordinate `3/4`. -/
theorem isOnSide_corner_iff (a : CellPoint g q x η ε) :
    IsOnSide x η ε (cellTet a.1) q IsCornerSide IsCornerSide (H.cellRep a).2 ↔
      ∃ b, H.imageCoord a.1 a.2 b = 3 / 4 := by
  obtain ⟨t | s, y⟩ := a
  · obtain ⟨-, hzero⟩ := H.exists_shrunkPoint t y
    simp only [IsOnSide, cellTet, t.2, Option.elim]
    constructor
    · rintro ⟨(b | b | P), hside, hb⟩
      · exact hside.elim
      · exact ⟨b, (sub_eq_zero.1 ((hzero (.inr (.inl b))).2 hb)).symm⟩
      · exact hside.elim
    · rintro ⟨b, hb⟩
      refine ⟨.inr (.inl b), trivial, (hzero (.inr (.inl b))).1 ?_⟩
      show 3 / 4 - H.imageCoord (.inl t) y b = 0
      rw [hb, sub_self]
  · obtain ⟨w, -, himg, hnn, hzero⟩ := H.exists_layerPoint s y
    simp only [IsOnSide, cellTet, placeKind_spec s, Option.elim]
    have h0 := hnn (.inl false)
    simp only [layerForm, Bool.false_eq_true, if_false] at h0
    constructor
    · rintro ⟨c, hc, (e | b | b), hside, hb⟩
      · exact hside.elim
      · obtain ⟨b', hb'⟩ : ∃ b', prismForm x η ε (placeFace s).1 (placeKind s) (placeFace s).2
            (.inr (.inl b')) (y : Fin 4 → ℝ) = 0 := by
          by_cases h : c = (placeFace s).2
          · exact ⟨b, h ▸ hb⟩
          by_cases h' : c = squareMate (placeKind s) (placeFace s).2
          · refine ⟨swap (placeFace s).2 (squareMate (placeKind s) (placeFace s).2) b, ?_⟩
            rw [← prismForm_mate (placeKind s) (placeFace s).2
              (.inr (.inl (swap (placeFace s).2 (squareMate (placeKind s) (placeFace s).2) b)))]
            simp only [swapSide, Sum.map_inr, Sum.map_inl, swap_apply_self]
            rw [← h']
            exact hb
          · exact (prism_pair_disjoint H.margin (H.squares_ne_zero (placeKind_spec s)) h h'
              y.2.1 y.2.2 hc).elim
        have hne : b' ≠ (placeFace s).2 := fun e => by simp [prismForm, e] at hb'
        have h := (hzero (.inr (.inl b'))).2 hb'
        simp only [layerForm, if_neg hne] at h
        refine ⟨(chainPerm g s.1.1 s.2)⁻¹ b', ?_⟩
        rw [himg, Perm.inv_def, apply_symm_apply]
        linarith
      · exact hside.elim
    · rintro ⟨b, hb⟩
      rw [himg] at hb
      have hne : chainPerm g s.1.1 s.2 b ≠ (placeFace s).2 := fun e => by
        rw [e] at hb
        linarith [chainDepth_le (g := g) (f := s.1.1) s.2.2.le]
      refine ⟨_, y.2.2, .inr (.inl (chainPerm g s.1.1 s.2 b)), trivial, (hzero _).1 ?_⟩
      simp only [layerForm, if_neg hne, hb, sub_self]

/-- A cell point on a side along an edge goes to a point with two coordinates adding up to
`1/16`. -/
theorem isOnSide_edge_iff (a : CellPoint g q x η ε) :
    IsOnSide x η ε (cellTet a.1) q IsEdgeSide IsEdgeSide (H.cellRep a).2 ↔
      ∃ b b', b ≠ b' ∧ H.imageCoord a.1 a.2 b + H.imageCoord a.1 a.2 b' = 1 / 16 := by
  obtain ⟨t | s, y⟩ := a
  · obtain ⟨-, hzero⟩ := H.exists_shrunkPoint t y
    simp only [IsOnSide, cellTet, t.2, Option.elim]
    constructor
    · rintro ⟨(b | b | P), hside, hb⟩
      · exact hside.elim
      · exact hside.elim
      · obtain ⟨b, b', hne, hP⟩ := Finset.card_eq_two.1 P.2
        have h := (hzero (.inr (.inr P))).2 hb
        simp only [shrunkForm, crushedForm, hP, Finset.sum_pair hne, sub_eq_zero] at h
        exact ⟨b, b', hne, h⟩
    · rintro ⟨b, b', hne, hb⟩
      refine ⟨.inr (.inr ⟨{b, b'}, Finset.card_pair hne⟩), trivial, (hzero _).1 ?_⟩
      simp only [shrunkForm, crushedForm, Finset.sum_pair hne, hb, sub_self]
  · obtain ⟨w, -, himg, hnn, hzero⟩ := H.exists_layerPoint s y
    simp only [IsOnSide, cellTet, placeKind_spec s, Option.elim]
    have h0 := hnn (.inl false)
    simp only [layerForm, Bool.false_eq_true, if_false] at h0
    have hwc : w (placeFace s).2 ≤ 1 / 64 := by
      linarith [chainDepth_le (g := g) (f := s.1.1) s.2.2.le]
    constructor
    · rintro ⟨c, hc, (e | b | b), hside, hb⟩
      · exact hside.elim
      · exact hside.elim
      · obtain ⟨b', hb'⟩ : ∃ b', prismForm x η ε (placeFace s).1 (placeKind s) (placeFace s).2
            (.inr (.inr b')) (y : Fin 4 → ℝ) = 0 := by
          by_cases h : c = (placeFace s).2
          · exact ⟨b, h ▸ hb⟩
          by_cases h' : c = squareMate (placeKind s) (placeFace s).2
          · refine ⟨swap (placeFace s).2 (squareMate (placeKind s) (placeFace s).2) b, ?_⟩
            rw [← prismForm_mate (placeKind s) (placeFace s).2
              (.inr (.inr (swap (placeFace s).2 (squareMate (placeKind s) (placeFace s).2) b)))]
            simp only [swapSide, Sum.map_inr, swap_apply_self]
            rw [← h']
            exact hb
          · exact (prism_pair_disjoint H.margin (H.squares_ne_zero (placeKind_spec s)) h h'
              y.2.1 y.2.2 hc).elim
        have hne : b' ≠ (placeFace s).2 := fun e => by simp [prismForm, e] at hb'
        have h := (hzero (.inr (.inr b'))).2 hb'
        simp only [layerForm, if_neg hne] at h
        refine ⟨s.1.1.2, (chainPerm g s.1.1 s.2)⁻¹ b', fun e => hne ?_, ?_⟩
        · have h' := congrArg (chainPerm g s.1.1 s.2) e
          rw [Perm.inv_def, apply_symm_apply, chainPerm_apply] at h'
          exact h'.symm
        · rw [himg, himg, Perm.inv_def, apply_symm_apply, chainPerm_apply]
          show w (placeFace s).2 + w b' = _
          linarith
    · rintro ⟨b, b', hne, hb⟩
      rw [himg, himg] at hb
      have key : ∀ u v : Fin 4, u ≠ v → w u + w v = 1 / 16 → u = (placeFace s).2 ∨
          v = (placeFace s).2 := by
        intro u v huv h
        by_contra hcon
        push Not at hcon
        have h1 := hnn (.inr (.inr u))
        have h2 := hnn (.inr (.inr v))
        simp only [layerForm, if_neg hcon.1, if_neg hcon.2] at h1 h2
        linarith
      rcases key _ _ ((chainPerm g s.1.1 s.2).injective.ne hne) hb with e | e
      · refine ⟨_, y.2.2, .inr (.inr (chainPerm g s.1.1 s.2 b')), trivial, (hzero _).1 ?_⟩
        have hne' : chainPerm g s.1.1 s.2 b' ≠ (placeFace s).2 :=
          e ▸ (chainPerm g s.1.1 s.2).injective.ne hne.symm
        rw [e] at hb
        simp only [layerForm, if_neg hne']
        linarith
      · refine ⟨_, y.2.2, .inr (.inr (chainPerm g s.1.1 s.2 b)), trivial, (hzero _).1 ?_⟩
        have hne' : chainPerm g s.1.1 s.2 b ≠ (placeFace s).2 :=
          e ▸ (chainPerm g s.1.1 s.2).injective.ne hne
        rw [e] at hb
        simp only [layerForm, if_neg hne']
        linarith

/-- Without surviving tetrahedra the survivor region is empty. -/
theorem survivorRegion_eq_empty [IsEmpty (Survivor q)] : survivorRegion g q x η ε = ∅ := by
  rw [← H.range_centralMap, range_eq_empty_iff]
  exact ⟨fun ⟨i, _⟩ => by
    rcases i with t | s
    exacts [isEmptyElim t, isEmptyElim s.1.1.1]⟩

/-- Sets of lifts which correspond pointwise correspond under the map. -/
theorem image_sides_eq {f : g.space → (crush g q).space}
    (hf : ∀ a, f (H.centralMap a) = H.imageMap a) {K : Set g.space}
    {P : (t : τ) → stdSimplex ℝ (Fin 4) → Prop}
    (hK : K = {p | ∃ t, ∃ y ∈ centralCells x η ε t q, P t y ∧ Quot.mk g.Glued ⟨t, y⟩ = p})
    {Q : (Fin 4 → ℝ) → Prop}
    (hPQ : ∀ a, P (cellTet a.1) (H.cellRep a).2 ↔ Q (H.imageCoord a.1 a.2)) :
    f '' (survivorRegion g q x η ε ∩ K) = {z | ∃ t, ∃ u ∈ crushedCore,
      Quot.mk (crush g q).Glued ⟨t, u⟩ = z ∧ Q (u : Fin 4 → ℝ)} := by
  subst hK
  ext z
  constructor
  · rintro ⟨p, ⟨hpR, t, y, hy, hP, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := H.range_centralMap.superset hpR
    obtain ⟨a', ha'⟩ := H.exists_cellPoint hy a ha
    refine ⟨imageTet a'.1, (H.imageRep a').2, (H.image_mem a'.1 a'.2).2, ?_, (hPQ a').1 ?_⟩
    · rw [← ha']
      exact (hf a').symm
    · obtain ⟨ht, hh⟩ := Sigma.mk.inj_iff.1 ha'
      obtain rfl : cellTet a'.1 = t := ht
      rw [show (H.cellRep a').2 = y from eq_of_heq hh]
      exact hP
  · rintro ⟨t, u, hu, rfl, hQu⟩
    obtain ⟨a, ha⟩ := H.exists_imageRep t hu
    have hQa : Q (H.imageCoord a.1 a.2) := by
      obtain ⟨-, hh⟩ := Sigma.mk.inj_iff.1 ha
      rw [show H.imageCoord a.1 a.2 = (u : Fin 4 → ℝ) from congrArg Subtype.val (eq_of_heq hh)]
      exact hQu
    refine ⟨H.centralMap a, ⟨H.range_centralMap.subset (mem_range_self a), _, (H.cellRep a).2, ?_,
      (hPQ a).2 hQa, rfl⟩, (hf a).trans (congrArg (Quot.mk (crush g q).Glued) ha)⟩
    obtain ⟨t' | s, y⟩ := a
    · simp only [cellRep, cellTet, centralCells, t'.2, Option.elim]
      exact y.2.2
    · simp only [cellRep, cellTet, centralCells, placeKind_spec s, Option.elim, mem_iUnion]
      exact ⟨_, y.2.2⟩

/-- **The core map.** -/
theorem exists_coreMap [Nonempty (crush g q).space] :
    ∃ f : g.space → (crush g q).space, ContinuousOn f (survivorRegion g q x η ε) ∧
      BijOn f (survivorRegion g q x η ε) (crushedRegion (crush g q)) ∧
      f '' (survivorRegion g q x η ε ∩ cornerSides g q x η ε) =
        {z | ∃ t, ∃ y ∈ crushedCore, Quot.mk (crush g q).Glued ⟨t, y⟩ = z ∧
          ∃ a, (y : Fin 4 → ℝ) a = 3 / 4} ∧
      f '' (survivorRegion g q x η ε ∩ stripSides g q x η ε) =
        {z | ∃ t, ∃ y ∈ crushedCore, Quot.mk (crush g q).Glued ⟨t, y⟩ = z ∧
          ∃ a b, a ≠ b ∧ (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b = 1 / 16} := by
  classical
  obtain ⟨Φ, hΦ⟩ := H.exists_coreHomeomorph
  let f : g.space → (crush g q).space := fun p =>
    if h : p ∈ survivorRegion g q x η ε then Φ ⟨p, h⟩ else Classical.arbitrary _
  have hval : ∀ p (h : p ∈ survivorRegion g q x η ε), f p = Φ ⟨p, h⟩ := fun p h => dif_pos h
  have hf : ∀ a, f (H.centralMap a) = H.imageMap a := fun a =>
    (hval _ (H.range_centralMap.subset (mem_range_self a))).trans (hΦ a)
  refine ⟨f, ?_, ⟨fun p hp => ?_, fun p hp p' hp' e => ?_, fun z hz => ?_⟩,
    H.image_sides_eq hf rfl (Q := fun u => ∃ b, u b = 3 / 4) H.isOnSide_corner_iff,
    H.image_sides_eq hf rfl (Q := fun u => ∃ b b', b ≠ b' ∧ u b + u b' = 1 / 16)
      H.isOnSide_edge_iff⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (survivorRegion g q x η ε).domRestrict f = fun p => (Φ p : (crush g q).space) :=
      funext fun p => hval p.1 p.2
    rw [this]
    exact continuous_subtype_val.comp Φ.continuous
  · rw [hval p hp]
    exact (Φ ⟨p, hp⟩).2
  · rw [hval p hp, hval p' hp'] at e
    exact congrArg Subtype.val (Φ.injective (Subtype.ext e))
  · refine ⟨Φ.symm ⟨z, hz⟩, (Φ.symm ⟨z, hz⟩).2, ?_⟩
    rw [hval _ (Φ.symm ⟨z, hz⟩).2]
    simp

end IsCentralData

end NormalSurfaces
