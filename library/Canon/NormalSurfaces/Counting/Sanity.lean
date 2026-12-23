/-
Tests for normal coordinates in partially glued tetrahedra.
-/
import Canon.NormalSurfaces.Counting
import Canon.NormalSurfaces.Triangulation.Sanity
import Canon.Complexity.Encoding.Sanity
import Canon.Topology.PiecewiseLinear.PartialGluing.Sanity
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Lemmas.NormalSurfaces.Counting.Components
import Canon.Lemmas.NormalSurfaces.Counting.MirrorDouble
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Models.DoubledTetrahedronLink
import Mathlib.Tactic

/-!
# Tests: normal coordinates for gluings with free faces

* In one free tetrahedron a flat triangle is a normal surface with boundary and has one
  coordinate; every vector matches there.  A twisted self-gluing carries corners along.
* In the doubled tetrahedron, a closed 3-manifold, the link of a corner is a surface with
  matching coordinates, a triangle on one side only does not match, and squares are told apart.
* For a gluing without free faces the coordinates are those of `HasPieceCoordinates` without
  octagons, give normal surfaces, and those of a surface satisfy both conditions on vectors.
* In every gluing, free faces or not, a vector is that of a surface exactly when it satisfies
  both conditions.  A bent triangle counts as a flat one.
* The coordinates of a surface are unique.  The codes determine what they write, and their
  length is polynomial in the number of tetrahedra and the bits of the entries.
-/

namespace NormalSurfaces.CountingSanity

open Set NormalSurface
open Canon.Models.DoubledTetrahedron
open PartialGluing.Sanity (free)
open TetrahedralGluing (cornerTriangle isDiscSeparating_cornerTriangle arcSum)

noncomputable section

/-- The vector with one entry 1, at the type `k` of every tetrahedron. -/
def unit {n : ℕ} (k : Fin 7) : Fin n × Fin 7 → ℕ := fun p => if p.2 = k then 1 else 0

/-- Every vector matches in a free tetrahedron. -/
theorem satisfiesMatching_ball (x : Fin 1 × Fin 7 → ℕ) : SatisfiesMatching (free 1) x :=
  fun _ _ _ _ h => by simp [free] at h

/-- Free faces give no equation: with all faces free every vector matches. -/
theorem satisfiesMatching_of_forall_free :
    ∀ G : PartialGluing 1, (∀ f, G.pairing f = none) → ∀ x, SatisfiesMatching G x :=
  fun _ hG _ t a u σ h => by simp [hG] at h

/-- The preimage of a set of the free tetrahedron. -/
theorem preimage_ball {T : Set (stdSimplex ℝ (Fin 4))} (t : Fin 1) (y : stdSimplex ℝ (Fin 4)) :
    Quot.mk (free 1).Glued ⟨t, y⟩ ∈ Quot.mk (free 1).Glued '' {p | p.2 ∈ T} ↔ y ∈ T := by
  constructor
  · rintro ⟨p, hp, he⟩
    let f : (free 1).space → Σ _ : Fin 1, stdSimplex ℝ (Fin 4) :=
      Quot.lift id fun x y ⟨a, g, σ, h, _⟩ => by simp [free] at h
    have : p = ⟨t, y⟩ := congrArg f he
    subst this; exact hp
  · exact fun hy => ⟨⟨t, y⟩, hy, rfl⟩

/-- In a free tetrahedron the image of a flat triangle at the corner 0 under a homeomorphism that
keeps every face is one disc of the type 0: discs need not be flat. -/
theorem hasNormalCoordinates_ball_image (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
    (hφ : IsFacePreserving φ) :
    HasNormalCoordinates (free 1)
      (Quot.mk (free 1).Glued '' {p | p.2 ∈ φ '' cornerTriangle 0 2}) (unit 0) := by
  intro t
  obtain ⟨ψ, c, hψ, hneg, hpos, hT⟩ :=
    isDiscSeparating_cornerTriangle 0 (by norm_num : (1 : ℝ) < 2)
  have hdisc : IsDiscSeparating {0} (φ '' cornerTriangle 0 2) :=
    ⟨ψ.trans φ, c, fun x a => (hφ _ a).trans (hψ x a), hneg, hpos, by
      rw [hT, image_image]; rfl⟩
  refine ⟨fun _ => φ '' cornerTriangle 0 2, ?_, ?_, ?_⟩
  · rintro ⟨k, j⟩
    by_cases hk : k = 0
    · subst hk; exact hdisc
    · exact absurd j.2 (by simp [unit, hk])
  · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
    by_cases hk : k = 0
    · by_cases hk' : k' = 0
      · subst hk hk'
        exact absurd (by congr 1; exact Subsingleton.elim (α := Fin 1) j j') hne
      · exact absurd j'.2 (by simp [unit, hk'])
    · exact absurd j.2 (by simp [unit, hk])
  · refine Subset.antisymm (fun y hy => mem_iUnion.2 ⟨⟨0, ⟨0, by simp [unit]⟩⟩,
      (preimage_ball t y).1 hy⟩) (fun y hy => ?_)
    obtain ⟨-, hy⟩ := mem_iUnion.1 hy
    exact (preimage_ball t y).2 hy

/-- In a free tetrahedron a flat triangle at the corner 0 is one disc of the type 0. -/
theorem hasNormalCoordinates_ball :
    HasNormalCoordinates (free 1) (Quot.mk (free 1).Glued '' {p | p.2 ∈ cornerTriangle 0 2})
      (unit 0) := by
  simpa using hasNormalCoordinates_ball_image (Homeomorph.refl _) isFacePreserving_refl

/-- One triangle does not count twice: the discs of a system are disjoint. -/
theorem not_hasNormalCoordinates_ball_twice :
    ∀ (G : PartialGluing 1) (S : Set G.space),
      (∀ t, {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} =
        {y : stdSimplex ℝ (Fin 4) | 2 * (y : Fin 4 → ℝ) 0 = 1}) →
        ¬ HasNormalCoordinates G S fun p => if p.2 = 0 then 2 else 0 := by
  intro G S hS h
  obtain ⟨D, hD, hdis, hU⟩ := h 0
  rw [hS, show {y : stdSimplex ℝ (Fin 4) | 2 * (y : Fin 4 → ℝ) 0 = 1} = cornerTriangle 0 2 from
    Set.ext fun y => TetrahedralGluing.mem_cornerTriangle.symm] at hU
  have hne : ∀ j, (D ⟨0, j⟩ ∩ edgeOf 0 1).Nonempty := fun j =>
    ((show IsDiscSeparating {0} (D ⟨0, j⟩) from hD ⟨0, j⟩).inter_edgeOf_nonempty_iff
      (show (0 : Fin 4) ≠ 1 by decide)).2 (by decide)
  obtain ⟨x, hx, hxe⟩ := hne ⟨0, by simp⟩
  obtain ⟨y, hy, hye⟩ := hne ⟨1, by simp⟩
  have hxy : x = y :=
    (TetrahedralGluing.isNormalDisc_cornerTriangle 0 one_lt_two).inter_edgeOf_subsingleton
      (show (0 : Fin 4) ≠ 1 by decide) ⟨hU ▸ mem_iUnion.2 ⟨_, hx⟩, hxe⟩
      ⟨hU ▸ mem_iUnion.2 ⟨_, hy⟩, hye⟩
  exact Set.disjoint_left.1 (hdis fun e => by simp at e) hx (hxy ▸ hy)

/-- A triangle at the corner 0 is no triangle at the corner 1. -/
theorem not_hasNormalCoordinates_ball_other_corner :
    ¬ HasNormalCoordinates (free 1) (Quot.mk (free 1).Glued '' {p | p.2 ∈ cornerTriangle 0 2})
      (unit 1) := by
  intro h
  obtain ⟨D, hD, -, hU⟩ := h 0
  replace hU : cornerTriangle 0 2 = ⋃ p, D p := (Set.ext (preimage_ball 0)).symm.trans hU
  obtain ⟨x, hx, hxe⟩ := ((show IsDiscSeparating {1} (D ⟨1, ⟨0, by simp [unit]⟩⟩) from
    hD ⟨1, ⟨0, by simp [unit]⟩⟩).inter_edgeOf_nonempty_iff
      (show (1 : Fin 4) ≠ 2 by decide)).2 (by decide)
  exact absurd (((isDiscSeparating_cornerTriangle 0
    (by norm_num : (1 : ℝ) < 2)).inter_edgeOf_nonempty_iff
    (show (1 : Fin 4) ≠ 2 by decide)).1 ⟨x, hU ▸ mem_iUnion.2 ⟨_, hx⟩, hxe⟩) (by decide)

/-- A square of the type 5 misses the edge 02 and crosses the edge 01. -/
theorem discSide_square (D : Set (stdSimplex ℝ (Fin 4))) (h : IsDiscSeparating (discSide 5) D) :
    ¬ (D ∩ edgeOf 0 2).Nonempty ∧ (D ∩ edgeOf 0 1).Nonempty := by
  rw [h.inter_edgeOf_nonempty_iff (by decide), h.inter_edgeOf_nonempty_iff (by decide)]
  decide

/-- In a free tetrahedron the middle square that separates `01` from `23` is one disc of the
type 4. -/
theorem hasNormalCoordinates_ball_square :
    HasNormalCoordinates (free 1) (Quot.mk (free 1).Glued ''
      {p | affineValue ![-1, -1, 1, 1] p.2 = 0}) (unit 4) := by
  intro t
  have hdisc : IsDiscSeparating {0, 1}
      {y : stdSimplex ℝ (Fin 4) | affineValue ![-1, -1, 1, 1] y = 0} := by
    refine ⟨Homeomorph.refl _, ![-1, -1, 1, 1], isFacePreserving_refl, ?_, ?_, by simp⟩
    · intro i hi; fin_cases i <;> simp at hi ⊢
    · intro i hi; fin_cases i <;> simp at hi ⊢
  refine ⟨fun _ => {y | affineValue ![-1, -1, 1, 1] y = 0}, ?_, ?_, ?_⟩
  · rintro ⟨k, j⟩
    by_cases hk : k = 4
    · subst hk; exact hdisc
    · exact absurd j.2 (by simp [unit, hk])
  · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
    by_cases hk : k = 4
    · by_cases hk' : k' = 4
      · subst hk hk'
        exact absurd (by congr 1; exact Subsingleton.elim (α := Fin 1) j j') hne
      · exact absurd j'.2 (by simp [unit, hk'])
    · exact absurd j.2 (by simp [unit, hk])
  · refine Subset.antisymm (fun y hy => mem_iUnion.2 ⟨⟨4, ⟨0, by simp [unit]⟩⟩, ?_⟩)
      (fun y hy => ?_)
    · obtain ⟨p, hp, he⟩ := hy
      let f : (free 1).space → Σ _ : Fin 1, stdSimplex ℝ (Fin 4) :=
        Quot.lift id fun x y ⟨a, g, σ, h, _⟩ => by simp [free] at h
      have : p = ⟨t, y⟩ := congrArg f he
      subst this; exact hp
    · obtain ⟨-, hy⟩ := mem_iUnion.1 hy
      exact ⟨⟨t, y⟩, hy, rfl⟩

/-- In the doubled tetrahedron equal coordinates on both sides match. -/
theorem satisfiesMatching_double (k : Fin 7) :
    SatisfiesMatching doubleGluing.toPartialGluing (unit k) := by
  intro t a u σ h b hb
  simp only [TetrahedralGluing.toPartialGluing, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- In the doubled tetrahedron a triangle on one side alone does not match. -/
theorem not_satisfiesMatching_one_side :
    ¬ SatisfiesMatching doubleGluing.toPartialGluing
      (fun p => if p = (0, 0) then 1 else 0) := fun h => by
  have := h 0 1 (doubleGluing.partner (0, 1)) (doubleGluing.vertexMap (0, 1)) rfl 0 (by decide)
  simp [arcsAt, doubleGluing, discSide] at this

/-- A fold that exchanges the labels 0 and 1 refuses the triangle at the corner 0 alone. -/
theorem not_satisfiesMatching_folded_triangle :
    ∀ G : PartialGluing 1, G.pairing (0, 0) = some ((0, 1), Equiv.swap 0 1) →
      ¬ SatisfiesMatching G (fun p => if p.2 = 0 then 1 else 0) := fun _ hG h =>
  absurd (h 0 0 (0, 1) (Equiv.swap 0 1) hG 1 (by decide)) (by decide)

/-- The fold keeps the triangle at the corner 2. -/
theorem satisfiesMatching_folded_triangle :
    SatisfiesMatching PartialGluing.Sanity.folded (unit 2) := by
  unfold SatisfiesMatching PartialGluing.Sanity.folded
  decide

/-- The fold exchanges the square types 5 and 6, so refuses one of them alone. -/
theorem not_satisfiesMatching_folded_square :
    ¬ SatisfiesMatching PartialGluing.Sanity.folded (unit 5) := fun h =>
  absurd (h 0 0 (0, 1) (Equiv.swap 0 1) rfl 2 (by decide)) (by decide)

/-- The fold accepts the square types 5 and 6 in equal numbers. -/
theorem satisfiesMatching_folded_squares :
    SatisfiesMatching PartialGluing.Sanity.folded (fun p => if 5 ≤ p.2.val then 1 else 0) := by
  unfold SatisfiesMatching PartialGluing.Sanity.folded
  decide

/-- The arcs of squares and triangles at the corners of some faces. -/
theorem arcsAt_square : arcsAt (unit (n := 1) 4) 0 0 1 = 1 ∧ arcsAt (unit (n := 1) 4) 0 0 2 = 0 ∧
    arcsAt (unit (n := 1) 6) 0 2 1 = 1 ∧ arcsAt (unit (n := 1) 5) 0 3 1 = 1 ∧
    arcsAt (unit (n := 1) 2) 0 3 2 = 1 ∧ arcsAt (unit (n := 1) 2) 0 3 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- One type alone has one square type. -/
theorem hasOneSquareType_unit {n : ℕ} (k : Fin 7) : HasOneSquareType (unit (n := n) k) :=
  fun t i j _ _ hi hj => by
    simp only [unit, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi hj
    exact hi.trans hj.symm

/-- Triangles of all types may come with one type of square. -/
theorem hasOneSquareType_triangles :
    HasOneSquareType (fun p : Fin 1 × Fin 7 => if p.2.val < 5 then 3 else 0) := by
  intro t k l hk hl h h'
  simp only [ne_eq, ite_eq_right_iff, OfNat.ofNat_ne_zero, imp_false, not_not] at h h'
  exact Fin.ext (by omega)

/-- Different tetrahedra may carry different types of square. -/
theorem hasOneSquareType_per_tetrahedron :
    HasOneSquareType (fun p : Fin 2 × Fin 7 => if p.2.val = 4 + p.1.val then 1 else 0) := by
  unfold HasOneSquareType
  decide

/-- Two types of squares in one tetrahedron are not allowed. -/
theorem not_hasOneSquareType :
    ¬ HasOneSquareType (fun p : Fin 1 × Fin 7 => if p.2 = 4 ∨ p.2 = 6 then 1 else 0) := fun h =>
  absurd (h 0 4 6 (by decide) (by decide) (by simp) (by simp)) (by decide)

/-- Equal vectors are coordinates of the same sets. -/
theorem HasNormalCoordinates.congr {n : ℕ} {G : PartialGluing n} {S : Set G.space}
    {x y : Fin n × Fin 7 → ℕ} (h : HasNormalCoordinates G S x) (hxy : ∀ p, x p = y p) :
    HasNormalCoordinates G S y :=
  funext hxy ▸ h

/-- Without free faces: the piece coordinates with no octagon. -/
theorem hasNormalCoordinates_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) (S : Set g.space)
    (S' : Set g.toPartialGluing.space) (x : Fin n × Fin 10 → ℕ)
    (h8 : ∀ t k, 7 ≤ (k : Fin 10).val → x (t, k) = 0)
    (hS : ∀ t, {y | Quot.mk g.toPartialGluing.Glued ⟨t, y⟩ ∈ S'} = g.tetrahedronPart t S) :
    g.HasPieceCoordinates S x ↔
      HasNormalCoordinates g.toPartialGluing S' fun p => x (p.1, p.2.castLE (by norm_num)) := by
  have htype : ∀ (k : Fin 7) D, IsPieceOfType (k.castLE (by norm_num)) D ↔
      IsDiscSeparating (discSide k) D := by
    intro k D; fin_cases k <;> rfl
  refine forall_congr' fun t => ?_
  constructor
  · rintro ⟨D, hD, hd, hU⟩
    refine ⟨fun p => D ⟨p.1.castLE (by norm_num), p.2⟩, fun p =>
      (htype p.1 _).1 (hD ⟨p.1.castLE (by norm_num), p.2⟩), ?_, ?_⟩
    · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
      refine hd fun he => hne ?_
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
      cases Fin.castLE_injective _ h1
      cases h2; rfl
    · rw [hS, hU]
      refine Subset.antisymm (iUnion_subset ?_) (iUnion_subset fun p => subset_iUnion_of_subset
        ⟨p.1.castLE (by norm_num), p.2⟩ subset_rfl)
      rintro ⟨k, j⟩
      have hk : k.val < 7 := by
        by_contra hk
        exact absurd j.2 (by simp [h8 t k (by omega)])
      exact subset_iUnion_of_subset ⟨⟨k.val, hk⟩, j⟩ subset_rfl
  · rintro ⟨D, hD, hd, hU⟩
    have hk : ∀ p : Σ k : Fin 10, Fin (x (t, k)), p.1.val < 7 := fun p => by
      by_contra hk
      exact absurd p.2.2 (by simp [h8 t p.1 (by omega)])
    refine ⟨fun p => D ⟨⟨p.1.val, hk p⟩, p.2⟩, fun p => ?_, ?_, ?_⟩
    · exact (htype ⟨p.1.val, hk p⟩ _).2 (hD ⟨⟨p.1.val, hk p⟩, p.2⟩)
    · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
      refine hd fun he => hne ?_
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
      have : k = k' := Fin.ext (congrArg (fun q : Fin 7 => q.val) h1)
      subst this
      cases h2; rfl
    · rw [← hS, hU]
      exact Subset.antisymm (iUnion_subset fun p => subset_iUnion_of_subset
        ⟨p.1.castLE (by norm_num), p.2⟩ subset_rfl)
        (iUnion_subset fun p => subset_iUnion_of_subset ⟨⟨p.1.val, hk p⟩, p.2⟩ subset_rfl)

/-- The arcs at a corner are those of the piece coordinates. -/
theorem arcsAt_eq_arcSum {n : ℕ} (x : Fin n × Fin 10 → ℕ)
    (h8 : ∀ t k, 7 ≤ (k : Fin 10).val → x (t, k) = 0) (t : Fin n) {a b : Fin 4} (hab : b ≠ a) :
    arcsAt (fun p => x (p.1, p.2.castLE (by norm_num))) t a b = arcSum x (t, a) b := by
  have h7 := h8 t 7 (by decide)
  have h8' := h8 t 8 (by decide)
  have h9 := h8 t 9 (by decide)
  simp only [arcsAt, arcSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | (simp [arcNumber, discSide, h7, h8', h9, Fin.castLE])

/-- The coordinates of a surface in a gluing of all faces satisfy both conditions. -/
theorem satisfiesMatching_of_hasPieceCoordinates {n : ℕ} (g : TetrahedralGluing (Fin n))
    {S : Set g.space} {x : Fin n × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S x)
    (h8 : ∀ t k, 7 ≤ (k : Fin 10).val → x (t, k) = 0) :
    SatisfiesMatching g.toPartialGluing (fun p => x (p.1, p.2.castLE (by norm_num))) ∧
      HasOneSquareType (fun p : Fin n × Fin 7 => x (p.1, p.2.castLE (by norm_num))) := by
  refine ⟨fun t a u σ h b hb => ?_, fun t k l hk hl hxk hxl => ?_⟩
  · simp only [TetrahedralGluing.toPartialGluing, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb' : g.vertexMap (t, a) b ≠ (g.partner (t, a)).2 := fun e =>
      hb ((g.vertexMap (t, a)).injective (e.trans (g.vertexMap_self (t, a)).symm))
    rw [arcsAt_eq_arcSum x h8 t hb, arcsAt_eq_arcSum x h8 _ hb']
    exact g.arcSum_eq_of_hasPieceCoordinates hx (t, a) b
  · by_contra hkl
    rcases TetrahedralGluing.HasPieceCoordinates.isCompatible g hx
      (fun t => by simp [fun j : Fin 3 => h8 t (j.natAdd 7) (by simp)]) t
      (k.castLE (by norm_num)) (l.castLE (by norm_num)) hk hl
      (fun e => hkl (Fin.castLE_injective _ e)) with h | h
    · exact hxk h
    · exact hxl h

/-- In the doubled tetrahedron, read as a partial gluing, the link of the corner `0` has one
triangle in each tetrahedron. -/
theorem exists_hasNormalCoordinates_double :
    ∃ S : Set doubleGluing.toPartialGluing.space,
      HasNormalCoordinates doubleGluing.toPartialGluing S (unit 0) := by
  let f : doubleGluing.toPartialGluing.space → doubleGluing.space :=
    Quot.lift (Quot.mk _) fun x y h =>
      Quot.sound ((PartialGluing.Sanity.glued_toPartialGluing doubleGluing x y).1 h)
  refine ⟨f ⁻¹' TetrahedralGluing.doubleLink 0 2, HasNormalCoordinates.congr
    ((hasNormalCoordinates_iff doubleGluing (TetrahedralGluing.doubleLink 0 2) _
      (fun p => if p.2 = 0 then 1 else 0) ?_ fun t => rfl).1 ?_) ?_⟩
  · intro t k hk
    refine if_neg fun e => ?_
    have e : k = 0 := e
    subst e
    simp at hk
  · intro t
    refine ⟨fun _ => cornerTriangle 0 2, ?_, ?_, ?_⟩
    · rintro ⟨k, j⟩
      by_cases hk : k = 0
      · subst hk; exact isDiscSeparating_cornerTriangle 0 (by norm_num)
      · exact absurd j.2 (by simp [hk])
    · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
      by_cases hk : k = 0
      · by_cases hk' : k' = 0
        · subst hk hk'
          exact absurd (by congr 1; exact Subsingleton.elim (α := Fin 1) j j') hne
        · exact absurd j'.2 (by simp [hk'])
      · exact absurd j.2 (by simp [hk])
    · rw [TetrahedralGluing.doubleLink, TetrahedralGluing.tetrahedronPart_doubleSet]
      exact Subset.antisymm (fun x hx => mem_iUnion.2 ⟨⟨0, ⟨0, by simp⟩⟩, hx⟩)
        (iUnion_subset fun _ => subset_rfl)
  · intro p
    obtain ⟨t, k⟩ := p
    fin_cases k <;> rfl

/-- The coordinates of a surface are determined by it, in every gluing: seen in one tetrahedron at
a time, doubled, they are piece coordinates. -/
theorem hasNormalCoordinates_unique {n : ℕ} {G : PartialGluing n} {S : Set G.space}
    {x y : Fin n × Fin 7 → ℕ} (hx : HasNormalCoordinates G S x)
    (hy : HasNormalCoordinates G S y) : x = y := by
  funext ⟨t, k⟩
  let f : doubleGluing.toPartialGluing.space → doubleGluing.space :=
    Quot.lift (Quot.mk _) fun u v h =>
      Quot.sound ((PartialGluing.Sanity.glued_toPartialGluing doubleGluing u v).1 h)
  let Z : Set (stdSimplex ℝ (Fin 4)) := {u | Quot.mk G.Glued ⟨t, u⟩ ∈ S}
  have key : ∀ z : Fin n × Fin 7 → ℕ, HasNormalCoordinates G S z →
      doubleGluing.HasPieceCoordinates (TetrahedralGluing.doubleSet Z)
        fun p => if h : p.2.val < 7 then z (t, ⟨p.2.val, h⟩) else 0 := fun z hz => by
    refine (hasNormalCoordinates_iff doubleGluing (TetrahedralGluing.doubleSet Z)
      (f ⁻¹' TetrahedralGluing.doubleSet Z) _ (fun _ k hk => dif_neg (Nat.not_lt.2 hk))
      fun _ => rfl).2 (HasNormalCoordinates.congr (x := fun p => z (t, p.2)) (fun _ => hz t) ?_)
    intro p
    simp
  have h := congrFun (TetrahedralGluing.HasPieceCoordinates.unique _ (key x hx) (key y hy))
    (0, k.castLE (by norm_num))
  simpa using h

/-- A set with normal coordinates consists of disjoint normal discs in every tetrahedron. -/
theorem HasNormalCoordinates.isNormalPieces {n : ℕ} {G : PartialGluing n} {S : Set G.space}
    {x : Fin n × Fin 7 → ℕ} (h : HasNormalCoordinates G S x) (t : Fin n) :
    IsNormalPieces {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} := by
  obtain ⟨D, hD, hd, hU⟩ := h t
  have hs : ∀ k, (discSide k).Nonempty ∧ discSide k ≠ Finset.univ := by decide
  refine ⟨range D, finite_range D, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    exact hd fun he => hne (congrArg D he)
  · rintro _ ⟨p, rfl⟩
    exact (hD p).isNormalDisc (hs p.1).1 (hs p.1).2
  · rw [hU, sUnion_range]

/-- Seen in one tetrahedron at a time, doubled, normal coordinates in any gluing are ten piece
coordinates without octagons. -/
theorem hasNormalCoordinates_iff_forall_pieces {n : ℕ} {G : PartialGluing n} {S : Set G.space}
    (z : Fin n × Fin 10 → ℕ) (h8 : ∀ t k, 7 ≤ (k : Fin 10).val → z (t, k) = 0) :
    HasNormalCoordinates G S (fun p => z (p.1, p.2.castLE (by norm_num))) ↔
      ∀ t, ∃ D : (Σ k : Fin 10, Fin (z (t, k))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
          {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p := by
  let f : doubleGluing.toPartialGluing.space → doubleGluing.space :=
    Quot.lift (Quot.mk _) fun u v h =>
      Quot.sound ((PartialGluing.Sanity.glued_toPartialGluing doubleGluing u v).1 h)
  refine forall_congr' fun t => ?_
  let Z : Set (stdSimplex ℝ (Fin 4)) := {u | Quot.mk G.Glued ⟨t, u⟩ ∈ S}
  have key := hasNormalCoordinates_iff doubleGluing (TetrahedralGluing.doubleSet Z)
    (f ⁻¹' TetrahedralGluing.doubleSet Z) (fun p => z (t, p.2)) (fun _ => h8 t) fun _ => rfl
  refine ⟨fun h => ?_, fun h => key.1 (fun s => ?_) 0⟩
  · have := key.2 (fun _ => h) 0
    rwa [TetrahedralGluing.tetrahedronPart_doubleSet] at this
  · rw [TetrahedralGluing.tetrahedronPart_doubleSet]
    exact h

/-- In every gluing, with free faces or without, the coordinates of a surface satisfy both
conditions on vectors: in the mirror double they are the piece coordinates of its preimage. -/
theorem satisfiesMatching_of_hasNormalCoordinates {n : ℕ} {G : PartialGluing n}
    {S : Set G.space} {x : Fin n × Fin 7 → ℕ} (h : HasNormalCoordinates G S x) :
    SatisfiesMatching G x ∧ HasOneSquareType x := by
  let z : Fin n × Fin 10 → ℕ := fun p => if h : p.2.val < 7 then x (p.1, ⟨p.2.val, h⟩) else 0
  have h8 : ∀ t k, 7 ≤ (k : Fin 10).val → z (t, k) = 0 := fun _ k hk =>
    dif_neg (Nat.not_lt.2 hk)
  have hx : (fun p => z (p.1, p.2.castLE (by norm_num))) = x := funext fun p => by simp [z]
  rw [← hx] at h ⊢
  have hy : (mirrorDouble G).HasPieceCoordinates (foldMap G ⁻¹' S) (mirrorCoordinates z) :=
    hasPieceCoordinates_foldMap_preimage G ((hasNormalCoordinates_iff_forall_pieces z h8).1 h)
  refine ⟨fun t a u σ hp b hb => ?_, fun t k l hk hl hxk hxl => ?_⟩
  · have harc := (mirrorDouble G).arcSum_eq_of_hasPieceCoordinates hy ((t, false), a) b
    rw [show (mirrorDouble G).partner ((t, false), a) = ((u.1, false), u.2) from
        congrArg Prod.fst (mirrorPair_of_some G hp),
      show (mirrorDouble G).vertexMap ((t, false), a) = σ from
        congrArg Prod.snd (mirrorPair_of_some G hp), arcSum_mirrorCoordinates,
      arcSum_mirrorCoordinates] at harc
    have hb' : σ b ≠ u.2 := fun eb =>
      hb (σ.injective (eb.trans (G.pairing_opposite _ _ _ hp).symm))
    rw [arcsAt_eq_arcSum z h8 t hb, arcsAt_eq_arcSum z h8 u.1 hb']
    exact harc
  · by_contra hkl
    rcases TetrahedralGluing.HasPieceCoordinates.isCompatible (mirrorDouble G) hy
      (fun t => by simp [mirrorCoordinates, fun j : Fin 3 => h8 t.1 (j.natAdd 7) (by simp)])
      (t, false) (k.castLE (by norm_num)) (l.castLE (by norm_num)) hk hl
      (fun e => hkl (Fin.castLE_injective _ e)) with h0 | h0
    · exact hxk h0
    · exact hxl h0

/-- **Haken's description of normal surfaces by vectors.**  In every gluing a vector is that of
some surface exactly when it matches and has one square type in each tetrahedron. -/
theorem exists_hasNormalCoordinates_iff {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) :
    (∃ S, HasNormalCoordinates G S x) ↔ SatisfiesMatching G x ∧ HasOneSquareType x := by
  refine ⟨fun ⟨S, h⟩ => satisfiesMatching_of_hasNormalCoordinates h, fun ⟨hm, hs⟩ => ?_⟩
  let z : Fin n × Fin 10 → ℕ := fun p => if h : p.2.val < 7 then x (p.1, ⟨p.2.val, h⟩) else 0
  have h8 : ∀ t k, 7 ≤ (k : Fin 10).val → z (t, k) = 0 := fun _ k hk =>
    dif_neg (Nat.not_lt.2 hk)
  have hx : (fun p => z (p.1, p.2.castLE (by norm_num))) = x := funext fun p => by simp [z]
  obtain ⟨S, hS⟩ := exists_pieces_of_matching (G := G) (x := z)
    (fun t k l hk hl hne => by
      by_contra! hc
      have hk7 : k.val < 7 := not_le.1 fun h => hc.1 (h8 t k h)
      have hl7 : l.val < 7 := not_le.1 fun h => hc.2 (h8 t l h)
      simp only [z, hk7, hl7, dite_true] at hc
      exact hne (Fin.ext (congrArg Fin.val (hs t ⟨k, hk7⟩ ⟨l, hl7⟩ hk hl hc.1 hc.2) :)))
    (fun t => by simp [fun j : Fin 3 => h8 t (j.natAdd 7) (by simp)])
    (fun t a u σ hp b => by
      by_cases hab : b = a
      · subst hab
        simp [arcSum, arcNumber, G.pairing_opposite _ _ _ hp]
      · have hb' : σ b ≠ u.2 := fun eb =>
          hab (σ.injective (eb.trans (G.pairing_opposite _ _ _ hp).symm))
        rw [← arcsAt_eq_arcSum z h8 t hab, show u = (u.1, u.2) from rfl,
          ← arcsAt_eq_arcSum z h8 u.1 hb', hx]
        exact hm t a u σ hp b hab)
  exact ⟨S, hx ▸ (hasNormalCoordinates_iff_forall_pieces z h8).2 hS⟩

/-- A set with normal coordinates is compact. -/
theorem HasNormalCoordinates.isCompact {n : ℕ} {G : PartialGluing n} {S : Set G.space}
    {x : Fin n × Fin 7 → ℕ} (h : HasNormalCoordinates G S x) : IsCompact S := by
  choose D hD _ hU using h
  have hS : S = ⋃ t, (fun y => Quot.mk G.Glued ⟨t, y⟩) '' ⋃ p, D t p := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun t => ?_)
    · obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
      exact mem_iUnion.2 ⟨t, y, (hU t).subset hz, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hU t).superset hy
  rw [hS]
  refine isCompact_iUnion fun t => IsCompact.image (isCompact_iUnion fun p => ?_)
    (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4))))
  obtain ⟨φ, c, -, -, -, he⟩ := hD t p
  rw [he]
  refine ((isClosed_eq ?_ continuous_const).isCompact).image φ.continuous
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

/-- The zero vector is that of the empty surface alone. -/
theorem hasNormalCoordinates_zero_iff {n : ℕ} (G : PartialGluing n) (S : Set G.space) :
    HasNormalCoordinates G S (fun _ => 0) ↔ S = ∅ := by
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun p => Quot.inductionOn p fun y hy => ?_
    obtain ⟨D, -, -, hU⟩ := h y.1
    obtain ⟨p, -⟩ := mem_iUnion.1 (hU.subset (show y.2 ∈ _ from hy))
    exact p.2.elim0
  · rintro rfl t
    exact ⟨fun p => p.2.elim0, fun p => p.2.elim0, fun p => p.2.elim0,
      (iUnion_eq_empty.2 fun p : Σ k : Fin 7, Fin 0 => p.2.elim0).symm ▸ rfl⟩

/-- The numbers of an input: the gluing, then the coordinates tetrahedron by tetrahedron. -/
theorem inputList_double (x : Fin 2 × Fin 7 → ℕ) :
    inputList doubleGluing.toPartialGluing x = doubleGluing.numberList ++
      (List.ofFn fun k => x (0, k)) ++ List.ofFn fun k => x (1, k) := by
  simp [inputList, TetrahedralGluing.numberList, List.finRange_succ, List.append_assoc]

/-- The word of one free tetrahedron with one square. -/
theorem inputCode_ball : inputCode (free 1) (unit 4) =
    Complexity.natListCode [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] := rfl

/-- The word of three components of two types. -/
theorem componentListCode_sphere_pair :
    componentListCode (3, [((2, true), 2), ((-1, false), 1)]) =
      Complexity.intListCode [3, 2, 1, 2, -1, 0, 1] := rfl

/-- The code is at least as long as the number of coordinates. -/
theorem inputCode_length_le {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) :
    7 * n ≤ (inputCode G x).length := by
  have h : ∀ l : List ℕ, l.length ≤ (Complexity.natListCode l).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [Complexity.natListCode] at ih ⊢; omega
  refine le_trans ?_ (h _)
  simp [inputList]
  omega

/-- The word of two tetrahedra lists the coordinates of both. -/
theorem inputCode_second_tetrahedron : ∀ (G : PartialGluing 2) (x : Fin 2 × Fin 7 → ℕ),
    inputCode G x = Complexity.natListCode ((2 :: (List.finRange 2).flatMap fun t =>
        (List.finRange 4).flatMap fun a => PartialGluing.faceEntry (G.pairing (t, a))) ++
      [x (0, 0), x (0, 1), x (0, 2), x (0, 3), x (0, 4), x (0, 5), x (0, 6),
        x (1, 0), x (1, 1), x (1, 2), x (1, 3), x (1, 4), x (1, 5), x (1, 6)]) := by
  intro G x
  simp [inputCode, inputList, List.finRange_succ, List.ofFn_succ]

/-- The doubled tetrahedron with the link of a corner is an input of the counting problem: a
triangulated closed 3-manifold with a vector that matches and has one square type. -/
theorem link_double_is_input :
    IsCompactManifoldTriangulation doubleGluing.toPartialGluing ∧
      SatisfiesMatching doubleGluing.toPartialGluing (unit 0) ∧
      HasOneSquareType (unit (n := 2) 0) :=
  ⟨TriangulationSanity.isCompactManifoldTriangulation_double, satisfiesMatching_double 0,
    hasOneSquareType_unit 0⟩

/-- A free tetrahedron with a triangle at a corner is an input with boundary. -/
theorem triangle_ball_is_input :
    IsCompactManifoldTriangulation (free 1) ∧ SatisfiesMatching (free 1) (unit 0) ∧
      HasOneSquareType (unit (n := 1) 0) :=
  ⟨TriangulationSanity.isCompactManifoldTriangulation_free, satisfiesMatching_ball _,
    hasOneSquareType_unit 0⟩

/-- The code of an input determines the gluing and the vector. -/
theorem inputCode_injective {n m : ℕ} {G : PartialGluing n} {H : PartialGluing m}
    {x : Fin n × Fin 7 → ℕ} {y : Fin m × Fin 7 → ℕ} (h : inputCode G x = inputCode H y) :
    ∃ e : n = m, e ▸ G = H ∧ e ▸ x = y := by
  have h' := Complexity.natListCode_injective h
  simp only [inputList, List.cons_append, List.cons.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  rw [PartialGluing.Sanity.flatMap_faces G.pairing,
    PartialGluing.Sanity.flatMap_faces H.pairing] at h'
  obtain ⟨hall, hx⟩ :=
    PartialGluing.Sanity.flatMap_faceEntry_inj (u := G.pairing) (v := H.pairing) _ h'
  refine ⟨rfl, ?_, funext fun p => ?_⟩
  · obtain ⟨q, _, _, _⟩ := G
    obtain ⟨q', _, _, _⟩ := H
    have : q = q' := funext fun f =>
      hall f (List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
    subst this
    rfl
  · have key : ∀ (l : List (Fin n)), l.flatMap (fun t => List.ofFn fun k => x (t, k)) =
        l.flatMap (fun t => List.ofFn fun k => y (t, k)) → ∀ t ∈ l, ∀ k, x (t, k) = y (t, k) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro he
        obtain ⟨h1, h2⟩ := List.append_inj he (by simp)
        intro t ht k
        rcases List.mem_cons.1 ht with rfl | ht
        · exact congrFun (List.ofFn_inj.1 h1) k
        · exact ih h2 t ht k
    exact key _ hx p.1 (List.mem_finRange _) p.2

/-- The code of an input is the word of the gluing followed by the coordinates. -/
theorem inputCode_eq_code_append {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) :
    inputCode G x = G.code ++
      Complexity.natListCode ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)) :=
  Complexity.natListCode_append _ _

/-- An answer is determined by its word. -/
theorem componentListCode_injective : Function.Injective componentListCode := fun r r' h => by
  obtain ⟨a, l⟩ := r
  obtain ⟨b, l'⟩ := r'
  have h' := Complexity.intListCode_injective h
  simp only [List.cons.injEq, Nat.cast_inj] at h'
  obtain ⟨rfl, h'⟩ := h'
  suffices l = l' by rw [this]
  clear h
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons e l' => simp at h'
  | cons e l ih => cases l' with
    | nil => simp at h'
    | cons e' l' =>
      obtain ⟨⟨c, o⟩, k⟩ := e
      obtain ⟨⟨c', o'⟩, k'⟩ := e'
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        Nat.cast_inj] at h'
      obtain ⟨rfl, ho, rfl, h'⟩ := h'
      obtain rfl : o = o' := by cases o <;> cases o' <;> simp at ho ⊢
      rw [ih l' h']

/-- With every entry at most `2 ^ B` the code has length bounded by a polynomial in `n` and `B`. -/
theorem inputCode_length_le_of_le {n B : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ)
    (hx : ∀ p, x p ≤ 2 ^ B) : (inputCode G x).length ≤ (35 * n + 1) * (n + B + 6) := by
  have hlog : ∀ a ∈ inputList G x, Nat.log 2 a + 2 ≤ n + B + 6 := by
    intro a ha
    simp only [inputList, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_ofFn] at ha
    rcases ha with rfl | ⟨t, -, b, -, hab⟩ | ⟨t, -, k, rfl⟩
    · have := Nat.log_le_self 2 a; omega
    · have : a ≤ n + 4 := by
        revert hab
        rcases G.pairing (t, b) with _ | ⟨⟨s, c⟩, σ⟩
        · simp [PartialGluing.faceEntry]; omega
        · simp only [PartialGluing.faceEntry, List.mem_cons, List.mem_ofFn]
          rintro (rfl | rfl | rfl | ⟨i, rfl⟩) <;> omega
      have := Nat.log_le_self 2 a
      omega
    · have := Nat.log_mono_right (b := 2) (hx (t, k))
      rw [Nat.log_pow one_lt_two] at this
      omega
  have hlen : (inputList G x).length ≤ 35 * n + 1 := by
    have h7 : ∀ o : Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4)),
        (PartialGluing.faceEntry o).length ≤ 7 := by
      rintro (_ | ⟨g, σ⟩) <;> simp [PartialGluing.faceEntry]
    have hsum : ∀ l : List (Fin n), (l.flatMap fun t =>
        (List.finRange 4).flatMap fun a => PartialGluing.faceEntry (G.pairing (t, a))).length ≤
        28 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.finRange_succ,
          List.finRange_zero, List.flatMap_nil, List.map_cons, List.map_nil, List.length_nil] at *
        have := h7 (G.pairing (t, 0))
        have := h7 (G.pairing (t, Fin.succ 0))
        have := h7 (G.pairing (t, Fin.succ (Fin.succ 0)))
        have := h7 (G.pairing (t, Fin.succ (Fin.succ (Fin.succ 0))))
        omega
    have := hsum (List.finRange n)
    simp [inputList] at this ⊢
    omega
  rw [inputCode, Complexity.length_natListCode]
  refine (List.sum_le_card_nsmul _ (n + B + 6) ?_).trans ?_
  · simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hlog a ha
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hlen

/-- Every entry takes at least its number of binary digits in the code. -/
theorem log_le_inputCode_length {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ)
    (p : Fin n × Fin 7) : Nat.log 2 (x p) ≤ (inputCode G x).length := by
  rw [inputCode, Complexity.length_natListCode]
  refine le_trans (Nat.le_add_right _ 2) (List.single_le_sum (fun _ _ => Nat.zero_le _) _ ?_)
  refine List.mem_map.2 ⟨x p, ?_, rfl⟩
  simp only [inputList, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_ofFn]
  exact Or.inr (Or.inr ⟨p.1, List.mem_finRange _, p.2, rfl⟩)

end

end NormalSurfaces.CountingSanity
