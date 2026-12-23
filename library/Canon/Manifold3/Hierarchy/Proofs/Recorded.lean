/-
Flat surfaces of listed complexes are recorded by their numbers.
-/
import Canon.Bridge.Proofs.NormalSurface.Coordinates
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Manifold3.Hierarchy.Proofs.Sound

/-!
# The flat surface of numbers on a listed complex

Numbers of discs on the tetrahedra of a list, agreeing on common edges, have flat discs whose
union meets every tetrahedron in just these discs.  When it is a properly embedded surface it is
thus a normal surface of the triangulation of the list, recorded by the numbers.

## Main results

* `NormalSurfaces.Haken.exists_discForm`: a flat disc is the zero set of a form with signs.
* `NormalSurfaces.Haken.exists_isRecordedBy_flat`: the flat surface is recorded.

This file contains lemmas and an auxiliary definition only.
-/

open Set Function NormalSurface AbstractSimplicialComplex TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

/-- A flat disc is where a linear form with the signs of its type vanishes. -/
theorem exists_discForm {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    (hx : IsFlatCoordinates g x) {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ a : Fin 4 → ℝ, (∀ b ∈ separatedCorners k, a b < 0) ∧
      (∀ b, b ∉ separatedCorners k → 0 < a b) ∧
      ∀ y : stdSimplex ℝ (Fin 4), y ∈ flatPiece x t k j ↔ ∑ b, a b * (y : Fin 4 → ℝ) b = 0 := by
  obtain ⟨k, hk7⟩ := k
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  by_cases hk : k < 4
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hsep : separatedCorners ⟨a.val, hk7⟩ = {a} :=
      (by decide : ∀ (a : Fin 4) (h : a.val < 7), separatedCorners ⟨a.val, h⟩ = {a}) a hk7
    refine ⟨fun b => (edgeGaps x t a b : ℝ) - (j + 1), fun b hb => ?_, fun b hb => ?_, fun y => ?_⟩
    · beta_reduce
      rw [hsep, Finset.mem_singleton] at hb
      rw [hb, edgeGaps_self]
      push_cast
      linarith
    · have hab : a ≠ b := fun e => hb (hsep ▸ e ▸ Finset.mem_singleton_self a)
      have hjt : (j : ℝ) + 1 ≤ triangles x t a := by exact_mod_cast Nat.succ_le_of_lt hj
      have : ((triangles x t a + 1 : ℕ) : ℝ) ≤ edgeGaps x t a b :=
        Nat.cast_le.2 (by rw [hx.edgeGaps_eq hab]; omega)
      push_cast at this
      linarith
    · simp only [mem_flatPiece_iff, discLevel, dif_pos hk, cornerLevel, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum, mul_one, sub_eq_zero, Fin.eta]
      simp [mul_comm]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    have hsep : ∀ c, c ∈ separatedCorners ⟨l.val + 4, hk7⟩ ↔ IsNearSide l c := fun c =>
      (by decide : ∀ (l : Fin 3) (c : Fin 4),
        c ∈ separatedCorners ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ ↔ IsNearSide l c) l c
    have hjl : (j : ℝ) + 1 ≤ squares x t l := by exact_mod_cast Nat.succ_le_of_lt hj
    refine ⟨fun b => (if IsNearSide l b then -(triangles x t b : ℝ)
        else triangles x t b + squares x t l + 1) - (j + 1), fun b hb => ?_, fun b hb => ?_,
      fun y => ?_⟩
    · beta_reduce
      rw [if_pos ((hsep b).1 hb)]
      have : (0 : ℝ) ≤ triangles x t b := Nat.cast_nonneg _
      linarith
    · beta_reduce
      rw [if_neg fun h => hb ((hsep b).2 h)]
      have : (0 : ℝ) ≤ triangles x t b := Nat.cast_nonneg _
      linarith
    · simp only [mem_flatPiece_iff, discLevel, dif_neg hk, Nat.add_sub_cancel, squareLevel,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum, mul_one, sub_eq_zero]
      simp [mul_comm]

/-- The corners on the marked side of a disc type are the marked ranks. -/
theorem filter_cutRanks (k : Fin 7) :
    (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = separatedCorners k := by
  revert k
  decide

/-- The triangulation of the space of a list on the numbers of its used labels. -/
private noncomputable abbrev labelTriangulation (c : ℕ × List (List ℕ)) :
    TriangulationB (tetrahedraSpace c) :=
  TriangulationB.ofHomeomorph (usedComplex c)
    ((Homeomorph.setCongr rfl).trans (listTriangulation c).homeo)

section Labels

variable {c : ℕ × List (List ℕ)} {τ : Type} {V : τ → Fin 4 → Fin (c.1 + 1)}
  {σ : τ → Fin 4 → Fin (usedLabels c).length}
  (hσ : ∀ t b, labelAt (d := c) (σ t b) = V t b) (hinj : ∀ t, Injective (σ t))

include hinj in
/-- Placed points lie on the face of the labels of their tetrahedron. -/
private theorem placeMap_mem_closedFace (t : τ) (y : stdSimplex ℝ (Fin 4)) :
    placeMap σ t y ∈ closedFace (Finset.univ.image (σ t)) := by
  classical
  have hzero : ∀ i, i ∉ Finset.univ.image (σ t) → placeMap σ t y i = 0 := fun i hi =>
    placeMap_apply_of_notMem t _ fun b hb =>
      hi (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩)
  have hval := placeMap_apply_label (V := σ) hinj t (y : Fin 4 → ℝ)
  refine ⟨⟨fun i => ?_, ?_⟩, hzero⟩
  · by_cases hi : i ∈ Finset.univ.image (σ t)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hi
      rw [hval]
      exact coord_nonneg y b
    · rw [hzero i hi]
  · rw [← Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi,
      Finset.sum_image fun a _ b _ h => hinj t h]
    exact (Finset.sum_congr rfl fun b _ => hval b).trans (coord_sum y)

include hinj in
/-- A point on the face of the labels of a tetrahedron is placed. -/
private theorem exists_placeMap_eq {t : τ} {z : Fin (usedLabels c).length → ℝ}
    (hz : z ∈ closedFace (Finset.univ.image (σ t))) :
    ∃ y : stdSimplex ℝ (Fin 4), placeMap σ t y = z := by
  classical
  refine ⟨⟨fun b => z (σ t b), fun b => hz.1.1 _, ?_⟩, funext fun i => ?_⟩
  · rw [← Finset.sum_image (f := z) (fun a _ b _ h => hinj t h),
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz.2 i hi]
    exact hz.1.2
  · by_cases hi : i ∈ Finset.univ.image (σ t)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hi
      exact placeMap_apply_label hinj t _ b
    · rw [hz.2 i hi, placeMap_apply_of_notMem t _ fun b hb =>
        hi (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩)]

include hσ hinj in
/-- Spreading placed weights over the labels places them on the labels. -/
private theorem spreadWeights_placeMap (hV : ∀ t, Injective (V t)) (t : τ)
    (y : stdSimplex ℝ (Fin 4)) : spreadWeights (placeMap σ t y) = placeMap V t y := by
  classical
  funext v
  by_cases hv : ∃ b, V t b = v
  · obtain ⟨b, rfl⟩ := hv
    rw [← hσ, spreadWeights_labelAt, placeMap_apply_label hinj, hσ, placeMap_apply_label hV]
  · rw [placeMap_apply_of_notMem t _ fun b hb => hv ⟨b, hb⟩]
    refine Finset.sum_eq_zero fun i hi => placeMap_apply_of_notMem t _ fun b hb => hv ⟨b, ?_⟩
    rw [← hσ, hb]
    exact (Finset.mem_filter.1 hi).2

include hσ hinj in
/-- The tetrahedra of the triangulation are the placed tetrahedra. -/
private theorem mem_simplex_labelTriangulation (hV : ∀ t, Injective (V t)) {t : τ}
    (hF : Finset.univ.image (σ t) ∈ (labelTriangulation c).complex) (p : tetrahedraSpace c) :
    p ∈ (labelTriangulation c).simplex (Finset.univ.image (σ t)) ↔
      ∃ y : stdSimplex ℝ (Fin 4), placeMap V t y = (p : Fin (c.1 + 1) → ℝ) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy⟩ := exists_placeMap_eq hinj hz
    exact ⟨y, (spreadWeights_placeMap hσ hinj hV t y).symm.trans (congrArg spreadWeights hy)⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨_, closedFace_subset_realization (labelTriangulation c).complex hF
        (placeMap_mem_closedFace hinj t y)⟩, placeMap_mem_closedFace hinj t y,
      Subtype.ext ((spreadWeights_placeMap hσ hinj hV t y).trans hy)⟩

include hσ in
/-- Every tetrahedron of the triangulation has the labels of one of the tetrahedra. -/
private theorem exists_image_eq
    (hall : ∀ s : Finset (Fin (c.1 + 1)), s.card = 4 →
      ∀ l ∈ c.2, (∀ v ∈ s, (v : ℕ) ∈ l) → ∃ t, Finset.univ.image (V t) = s)
    (s : {s : Finset (Fin (labelTriangulation c).numVertices) //
      s ∈ (labelTriangulation c).complex ∧ s.card = 4}) :
    ∃ t, Finset.univ.image (σ t) = s.1 := by
  classical
  obtain ⟨-, l, hl, hsub⟩ := s.2.1
  obtain ⟨t, ht⟩ := hall (s.1.image labelAt)
    (by rw [Finset.card_image_of_injective _ strictMono_labelAt.injective]; exact s.2.2) l hl
    fun v hv => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 (hsub hi)).2
  refine ⟨t, Finset.image_injective strictMono_labelAt.injective ?_⟩
  simp only [Finset.image_image]
  rw [← ht]
  exact Finset.image_congr fun b _ => hσ t b

include hσ in
/-- A flat disc of numbers is an elementary disc of the triangulation. -/
private theorem isElementaryDisc_flatPiece (hσm : ∀ t, StrictMono (σ t)) {x : τ × Fin 10 → ℕ}
    (hx : IsLabelledNumbers V x) (t : τ)
    (hF : Finset.univ.image (σ t) ∈ (labelTriangulation c).complex ∧
      (Finset.univ.image (σ t)).card = 4)
    {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) :
    (labelTriangulation c).IsElementaryDisc ⟨Finset.univ.image (σ t), hF⟩ k
      {p | ∃ y : stdSimplex ℝ (Fin 4), y ∈ flatPiece x t k j ∧
        placeMap V t y = (p : Fin (c.1 + 1) → ℝ)} := by
  classical
  have hinj : ∀ t, Injective (σ t) := fun t => (hσm t).injective
  obtain ⟨a, hneg, hpos, hiff⟩ :=
    exists_discForm hx.numbers.isFlatCoordinates (t := (t, false)) (k := k) (j := j) hj
  have hiff' : ∀ y : stdSimplex ℝ (Fin 4),
      y ∈ flatPiece x t k j ↔ ∑ b, a b * (y : Fin 4 → ℝ) b = 0 := hiff
  have hcut : discCut (Finset.univ.image (σ t)) k = (separatedCorners k).image (σ t) := by
    rw [discCut_eq_map hF.2, filter_cutRanks, Finset.map_eq_image]
    exact congrArg (fun f => (separatedCorners k).image f)
      (Finset.orderEmbOfFin_unique hF.2 (fun b => Finset.mem_image_of_mem _
        (Finset.mem_univ b)) (hσm t)).symm
  let a' : Fin (usedLabels c).length → ℝ := extend (σ t) a 0
  have ha : ∀ b, a' (σ t b) = a b := (hinj t).extend_apply a 0
  have hface := placeMap_mem_closedFace hinj t
  have hsum : ∀ (y : stdSimplex ℝ (Fin 4)),
      ∑ i, a' i * placeMap σ t y i = ∑ b, a b * (y : Fin 4 → ℝ) b := fun y => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (σ t))) fun i _ hi => by
        rw [(hface y).2 i hi, mul_zero],
      Finset.sum_image fun a _ b _ h => hinj t h]
    exact Finset.sum_congr rfl fun b _ => by rw [ha, placeMap_apply_label hinj]
  have hspread := spreadWeights_placeMap hσ hinj hx.label_injective t
  refine ⟨id, a', continuousOn_id, injOn_id _, fun s _ => image_id _, fun i hi => ?_,
    fun i hi => ?_, ?_⟩
  · rw [hcut] at hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
    rw [ha]
    exact hneg b hb
  · obtain ⟨hiF, hic⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hiF
    rw [ha]
    exact hpos b fun hb => hic (hcut ▸ Finset.mem_image_of_mem _ hb)
  · rw [image_id]
    ext p
    constructor
    · rintro ⟨y, hy, hp⟩
      refine ⟨⟨_, closedFace_subset_realization (labelTriangulation c).complex hF.1 (hface y)⟩,
        ⟨hface y, ?_⟩, Subtype.ext ((hspread y).trans hp)⟩
      exact (hsum y).trans ((hiff' y).1 hy)
    · rintro ⟨z, ⟨hzF, hz0⟩, rfl⟩
      obtain ⟨y, hy⟩ := exists_placeMap_eq hinj hzF
      refine ⟨y, (hiff' y).2 ?_, (hspread y).symm.trans (congrArg spreadWeights hy)⟩
      rw [← hsum, hy]
      exact hz0

end Labels

/-- Flat discs of one tetrahedron with a common point are one disc. -/
private theorem eq_of_mem_flatPiece {c : ℕ × List (List ℕ)} {τ : Type}
    {V : τ → Fin 4 → Fin (c.1 + 1)} {x : τ × Fin 10 → ℕ} (hx : IsLabelledNumbers V x) {t : τ}
    {q q' : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ flatPiece x t q.1 q.2) (hy' : y ∈ flatPiece x t q'.1 q'.2) : q = q' := by
  obtain ⟨k, j⟩ := q
  obtain ⟨k', j'⟩ := q'
  rw [mem_flatPiece_iff] at hy hy'
  obtain ⟨rfl, hjj⟩ := hx.numbers.eq_of_near j.isLt j'.isLt
    (by rw [hy]; norm_num) (by rw [hy']; norm_num)
  rw [Fin.ext hjj]

/-- The pieces of a finite union of disjoint closed connected sets are these sets. -/
private theorem pieces_sUnion_range {X ι : Type*} [TopologicalSpace X] [Finite ι] {D : ι → Set X}
    (hcl : ∀ i, IsClosed (D i)) (hcon : ∀ i, IsPreconnected (D i)) (hne : ∀ i, (D i).Nonempty)
    (hdisj : ∀ i i', (D i ∩ D i').Nonempty → i = i') :
    TriangulationB.pieces (⋃₀ range D) = range D := by
  have hcl' : ∀ C ∈ range D, IsClosed C := forall_mem_range.2 hcl
  have hcon' : ∀ C ∈ range D, IsPreconnected C := forall_mem_range.2 hcon
  have hd : ∀ C ∈ range D, ∀ C' ∈ range D, (C ∩ C').Nonempty → C = C' := by
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h
    rw [hdisj i i' h]
  ext C
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨C, hC, hpC⟩ := mem_sUnion.mp hp
    rwa [connectedComponentIn_sUnion_eq (finite_range _) hcl' hcon' hd hC hpC]
  · rintro ⟨i, rfl⟩
    obtain ⟨p, hp⟩ := hne i
    exact ⟨p, mem_sUnion.mpr ⟨_, mem_range_self i, hp⟩,
      (connectedComponentIn_sUnion_eq (finite_range _) hcl' hcon' hd (mem_range_self i) hp).symm⟩

/-- **The flat surface of numbers is recorded by them.**  The tetrahedra `V` of a list are those
of its four element faces, with increasing labels; numbers on them agree on common edges; `S` is
the union of their flat discs and a properly embedded surface. -/
theorem exists_isRecordedBy_flat {c : ℕ × List (List ℕ)} {τ : Type}
    {V : τ → Fin 4 → Fin (c.1 + 1)} (hmono : ∀ t, StrictMono (V t))
    {x : τ × Fin 10 → ℕ} (hx : IsLabelledNumbers V x)
    (hmem : ∀ t, ∃ l ∈ c.2, ∀ b, (V t b : ℕ) ∈ l)
    (hall : ∀ s : Finset (Fin (c.1 + 1)), s.card = 4 →
      ∀ l ∈ c.2, (∀ v ∈ s, (v : ℕ) ∈ l) → ∃ t, Finset.univ.image (V t) = s)
    {S : Set (tetrahedraSpace c)}
    (hS : ∀ p : tetrahedraSpace c, p ∈ S ↔ ∃ t, ∃ y : stdSimplex ℝ (Fin 4),
      y ∈ flatBand x t {0} ∧ placeMap V t y = (p : Fin (c.1 + 1) → ℝ))
    (hproper : IsProperSurface S) {w : List (List ℕ × ℕ × ℕ)}
    (hw : ∀ t (k : Fin 7),
      Manifold3.discWeight w (Finset.univ.image fun b => (V t b : ℕ)) k =
        x (t, k.castLE (by norm_num))) :
    IsRecordedIn c w S := by
  classical
  refine ⟨labelTriangulation c, fun i => (labelAt i : ℕ),
    isListedVia_ofHomeomorph_usedComplex c _, fun p v a ha => ?_, ?_⟩
  · obtain rfl : a = labelAt v := Fin.ext ha
    exact spreadWeights_labelAt _ v
  set T := labelTriangulation c
  -- the numbers of the labels of the tetrahedra
  have hnum : ∀ t b, ∃ i, labelAt (d := c) i = V t b := fun t b =>
    let ⟨_, hl, hb⟩ := hmem t
    exists_labelAt_eq hl (hb b)
  choose σ hσ using hnum
  have hσm : ∀ t, StrictMono (σ t) := fun t a b hab =>
    strictMono_labelAt.lt_iff_lt.1 (by rw [hσ, hσ]; exact hmono t hab)
  let F : τ → Finset (Fin (usedLabels c).length) := fun t => Finset.univ.image (σ t)
  have hF4 : ∀ t, (F t).card = 4 := fun t => by
    simp [F, Finset.card_image_of_injective _ (hσm t).injective]
  have hFK : ∀ t, F t ∈ T.complex ∧ (F t).card = 4 := fun t => by
    obtain ⟨l, hl, hb⟩ := hmem t
    refine ⟨⟨Finset.card_pos.1 (by rw [hF4]; norm_num), l, hl, fun i hi => ?_⟩, hF4 t⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hσ]; exact hb b⟩
  -- every tetrahedron is one of them
  have hcov : ∀ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
      ∃ t, F t = s.1 := exists_image_eq hσ hall
  -- the discs in a tetrahedron
  have hinj : ∀ t, Injective (σ t) := fun t => (hσm t).injective
  have hsim : ∀ t p, p ∈ T.simplex (F t) ↔
      ∃ y : stdSimplex ℝ (Fin 4), placeMap V t y = (p : Fin (c.1 + 1) → ℝ) := fun t p =>
    mem_simplex_labelTriangulation hσ hinj hx.label_injective (hFK t).1 p
  let D : ∀ t, (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) → Set (tetrahedraSpace c) :=
    fun t q => {p | ∃ y : stdSimplex ℝ (Fin 4), y ∈ flatPiece x t q.1 q.2 ∧
      placeMap V t y = (p : Fin (c.1 + 1) → ℝ)}
  have hdisc : ∀ t q, T.IsElementaryDisc ⟨F t, hFK t⟩ q.1 (D t q) := fun t q =>
    isElementaryDisc_flatPiece hσ hσm hx t (hFK t) q.2.isLt
  have hpart : ∀ t, S ∩ T.simplex (F t) = ⋃₀ range (D t) := by
    intro t
    ext p
    rw [sUnion_range, mem_inter_iff, hS, hsim, mem_iUnion]
    constructor
    · rintro ⟨⟨u, y', hy', hu⟩, y, hy⟩
      have hb := (hx.mem_flatBand_iff (R := {0}) (by simp) (by simp) (hy.trans hu.symm)).1 hy'
      rw [flatBand_singleton] at hb
      simp only [mem_iUnion] at hb
      obtain ⟨k, j, hj, hyj⟩ := hb
      exact ⟨⟨k, j, hj⟩, y, hyj, hy⟩
    · rintro ⟨q, y, hy, hp⟩
      refine ⟨⟨t, y, ?_, hp⟩, y, hp⟩
      rw [flatBand_singleton]
      simp only [mem_iUnion]
      exact ⟨q.1, q.2, q.2.isLt, hy⟩
  have hdisj : ∀ t q q', (D t q ∩ D t q').Nonempty → q = q' := fun t q q' ⟨_, ⟨y, hy, hp⟩,
      y', hy', hp'⟩ => by
    rw [← Subtype.ext (placeMap_injective hx.label_injective t (hp.trans hp'.symm))] at hy'
    exact eq_of_mem_flatPiece hx hy hy'
  have hpieces : ∀ t, TriangulationB.pieces (S ∩ T.simplex (F t)) = range (D t) := fun t => by
    rw [hpart]
    exact pieces_sUnion_range (fun q => (hdisc t q).basic.1.isClosed)
      (fun q => (hdisc t q).basic.2.1) (fun q => (hdisc t q).basic.2.2.1) (hdisj t)
  refine ⟨⟨hproper, fun p hp => ?_, fun s => ?_⟩, fun s k => ?_⟩
  · obtain ⟨t, y, -, hy⟩ := (hS p).1 hp
    exact mem_iUnion.2 ⟨⟨F t, hFK t⟩, (hsim t p).2 ⟨y, hy⟩⟩
  · obtain ⟨t, ht⟩ := hcov s
    obtain rfl : (⟨F t, hFK t⟩ : {s : Finset (Fin T.numVertices) //
        s ∈ T.complex ∧ s.card = 4}) = s := Subtype.ext ht
    rw [hpieces]
    refine ⟨finite_range _, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact ⟨q.1, hdisc t q⟩
  · obtain ⟨t, ht⟩ := hcov s
    obtain rfl : (⟨F t, hFK t⟩ : {s : Finset (Fin T.numVertices) //
        s ∈ T.complex ∧ s.card = 4}) = s := Subtype.ext ht
    have hset : {C | C ∈ TriangulationB.pieces (S ∩ T.simplex (F t)) ∧
        T.IsElementaryDisc ⟨F t, hFK t⟩ k C} = range fun j => D t ⟨k, j⟩ := by
      rw [hpieces]
      ext C
      constructor
      · rintro ⟨⟨⟨k', j⟩, rfl⟩, hk⟩
        obtain rfl : k = k' := hk.type_eq (hdisc t ⟨k', j⟩)
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨mem_range_self _, hdisc t ⟨k, j⟩⟩
    refine Eq.trans (congrArg ncard hset) ?_
    rw [ncard_range_of_injective, Nat.card_fin]
    · refine (hw t k).symm.trans (congrArg (Manifold3.discWeight w · k) ?_)
      simp only [F, Finset.image_image]
      exact Finset.image_congr fun b _ => congrArg Fin.val (hσ t b).symm
    · intro i j h
      obtain ⟨p, hp⟩ := (hdisc t ⟨k, i⟩).basic.2.2.1
      exact sigma_mk_injective (i := k) (hdisj t ⟨k, i⟩ ⟨k, j⟩ ⟨p, hp, h.subset hp⟩)

end NormalSurfaces.Haken
