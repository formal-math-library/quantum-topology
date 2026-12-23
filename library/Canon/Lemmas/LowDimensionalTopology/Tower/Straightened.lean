/-
Cells with straightenings onto simplices.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeExtension
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Straightened cells

A cell `X` with rim `B` is straightened to a simplex with `K` pieces if a map with `K` pieces takes
`X` onto the simplex and `B` onto its boundary and has an inverse with `K` pieces.  Bounded maps of
rims then extend over straightened cells by coning.  Cells on which the maps agree glue.

## Main definitions

* `LowDimensionalTopology.Tower.IsStraightened`

## Main results

* `LowDimensionalTopology.Tower.IsStraightened.exists_extension`: the extension over a cell.
* `LowDimensionalTopology.Tower.exists_glue_pair`: the union of two maps.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι ι' V W E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The cell `X` with rim `B` is carried onto the simplex `b` and its boundary by a map with `K`
pieces that has an inverse with `K` pieces. -/
def IsStraightened (K : ℕ) (b : AffineBasis ι ℝ E) (X B : Set V) : Prop :=
  B ⊆ X ∧ ∃ (h : V → E) (hi : E → V), InvOn hi h X (convexHull ℝ (range b)) ∧
    BijOn h X (convexHull ℝ (range b)) ∧ h '' B = frontier (convexHull ℝ (range b)) ∧
    ContinuousOn h X ∧ ContinuousOn hi (convexHull ℝ (range b)) ∧
    HasPiecesOn K h X ∧ HasPiecesOn K hi (convexHull ℝ (range b))

/-- More pieces may be allowed. -/
theorem IsStraightened.mono {K L : ℕ} {b : AffineBasis ι ℝ E} {X B : Set V}
    (h : IsStraightened K b X B) (hKL : K ≤ L) : IsStraightened L b X B := by
  obtain ⟨hB, f, fi, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨hB, f, fi, h₁, h₂, h₃, h₄, h₅, h₆.mono hKL, h₇.mono hKL⟩

/-- A straightened cell is compact. -/
theorem IsStraightened.isCompact [Finite ι] {K : ℕ} {b : AffineBasis ι ℝ E} {X B : Set V}
    (h : IsStraightened K b X B) : IsCompact X := by
  obtain ⟨-, f, fi, hinv, hbij, -, -, hic, -, -⟩ := h
  have himg : fi '' convexHull ℝ (range b) = X := by
    rw [← hbij.image_eq, ← image_comp]
    exact (image_congr hinv.left).trans (image_id X)
  exact himg ▸ ((finite_range b).isCompact_convexHull ℝ).image_of_continuousOn hic

/-- **The extension over a cell.**  A map with `N` pieces of the rim of one straightened cell onto
that of another extends to the cells with `n K ^ 4 N` pieces, `n` the number of corners. -/
theorem IsStraightened.exists_extension [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
    [Nontrivial E] [FiniteDimensional ℝ E] {K N : ℕ} {b : AffineBasis ι ℝ E}
    {b' : AffineBasis ι' ℝ F} {X B : Set V} {X' B' : Set W} (hX : IsStraightened K b X B)
    (hX' : IsStraightened K b' X' B') {g : V → W} (hg : HasPiecesOn N g B)
    (hgc : ContinuousOn g B) (hgb : BijOn g B B') :
    ∃ f, HasPiecesOn (Fintype.card ι * K ^ 4 * N) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      EqOn f g B := by
  classical
  obtain ⟨hB, h, hi, hinv, hXb, hS, hc, hic, hh, hhi⟩ := hX
  obtain ⟨hB', h', hi', hinv', hXb', hS', hc', hic', hh', hhi'⟩ := hX'
  set C := convexHull ℝ (range b)
  set C' := convexHull ℝ (range b')
  have hfr : frontier C ⊆ C := ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset
  have hfr' : frontier C' ⊆ C' :=
    ((finite_range b').isCompact_convexHull ℝ).isClosed.frontier_subset
  have hl : {y | coneLevel b y = 1} = frontier C ∧ {y | coneLevel b y ≤ 1} = C :=
    ⟨Set.ext fun _ => coneLevel_eq_one_iff _, Set.ext fun _ => coneLevel_le_one_iff _⟩
  have hl' : {y | coneLevel b' y = 1} = frontier C' ∧ {y | coneLevel b' y ≤ 1} = C' :=
    ⟨Set.ext fun _ => coneLevel_eq_one_iff _, Set.ext fun _ => coneLevel_le_one_iff _⟩
  have hiB : BijOn hi (frontier C) B := by
    refine ⟨fun y hy => ?_, (hinv.symm.left.injOn).mono hfr, fun x hx =>
      ⟨h x, hS ▸ mem_image_of_mem h hx, hinv.left (hB hx)⟩⟩
    obtain ⟨x, hx, rfl⟩ := hS.symm ▸ hy
    rwa [hinv.left (hB hx)]
  have hsm : BijOn (h' ∘ g ∘ hi) (frontier C) (frontier C') :=
    (hS' ▸ (hXb'.injOn.mono hB').bijOn_image).comp (hgb.comp hiB)
  obtain ⟨A, hA⟩ : HasPiecesOn (K * (N * K)) (h' ∘ g ∘ hi) (frontier C) :=
    (hh'.mono_set hB').comp (hg.comp (hhi.mono_set hfr) hiB.mapsTo)
      (hgb.mapsTo.comp hiB.mapsTo)
  -- continue the map of the boundary to all of space with the same pieces
  obtain ⟨y₀, hy₀⟩ : (frontier C).Nonempty := by
    rcases (frontier C).eq_empty_or_nonempty with he | he
    · rw [frontier_eq_empty_iff] at he
      rcases he with he | he
      · exact absurd he ((range_nonempty b).convexHull.ne_empty)
      · exact absurd (he ▸ ((finite_range b).isCompact_convexHull ℝ).isBounded)
          (NormedSpace.unbounded_univ ℝ E)
    · exact he
  obtain ⟨i₀, -⟩ := hA y₀ hy₀
  let G := (frontier C).piecewise (h' ∘ g ∘ hi) (A i₀)
  have hG : EqOn G (h' ∘ g ∘ hi) (frontier C) := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hGA : ∀ y, ∃ i, G y = A i y := fun y => by
    by_cases hy : y ∈ frontier C
    · exact (hA y hy).imp fun i hi => (hG hy).trans hi
    · exact ⟨i₀, piecewise_eq_of_notMem _ _ _ hy⟩
  have hGb : BijOn G {y | coneLevel b y = 1} {y | coneLevel b' y = 1} := by
    rw [hl.1, hl'.1]
    exact hsm.congr hG.symm
  have hcone : Continuous (coneExtend b (coneCentre b') G) := by
    refine continuousOn_coneExtend b _ ?_ ?_
    · rw [hl.1]
      exact ((hc'.mono hB').comp (hgc.comp (hic.mono hfr) hiB.mapsTo)
        (hgb.mapsTo.comp hiB.mapsTo)).congr hG
    · rw [hGb.image_eq, hl'.1]
      exact ((finite_range b').isCompact_convexHull ℝ).isBounded.subset hfr'
  have hmid := bijOn_coneExtend b b' hGb
  rw [hl.2, hl'.2] at hmid
  refine ⟨hi' ∘ coneExtend b (coneCentre b') G ∘ h, ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨M, hM⟩ := exists_coneExtend_pieces b (coneCentre b') A hGA
    have hcp : HasPiecesOn (Fintype.card ι * (K * (N * K))) (coneExtend b (coneCentre b') G) C :=
      ⟨M, fun y _ => hM y⟩
    refine (hhi'.comp (hcp.comp hh hXb.mapsTo) (hmid.mapsTo.comp hXb.mapsTo)).mono (le_of_eq ?_)
    ring
  · exact hic'.comp (hcone.comp_continuousOn hc) (hmid.mapsTo.comp hXb.mapsTo)
  · have hback : BijOn hi' C' X' := hinv'.symm.bijOn
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hXb'.surjOn hy
        rwa [hinv'.left hx]) hXb'.mapsTo
    exact hback.comp (hmid.comp hXb)
  · have hy : h x ∈ frontier C := hS ▸ mem_image_of_mem h hx
    simp only [Function.comp_apply]
    rw [coneExtend_eq b _ _ ((Set.ext_iff.1 hl.1 _).2 hy), hG hy, Function.comp_apply,
      Function.comp_apply, hinv.left (hB hx), hinv'.left (hB' (hgb.mapsTo hx))]

/-- Maps of two closed sets that agree where they meet and carry the meeting onto the meeting of
the images glue. -/
theorem exists_glue_pair {K L : ℕ} {A B : Set V} {A' B' : Set W} {f g : V → W}
    (hA : IsClosed A) (hB : IsClosed B) (hf : HasPiecesOn K f A) (hg : HasPiecesOn L g B)
    (hfc : ContinuousOn f A) (hgc : ContinuousOn g B) (hfb : BijOn f A A') (hgb : BijOn g B B')
    (hfg : EqOn f g (A ∩ B)) (hmeet : f '' (A ∩ B) = A' ∩ B') :
    ∃ F, HasPiecesOn (K + L) F (A ∪ B) ∧ ContinuousOn F (A ∪ B) ∧
      BijOn F (A ∪ B) (A' ∪ B') ∧ EqOn F f A ∧ EqOn F g B := by
  classical
  have hFA : EqOn (A.piecewise f g) f A := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hFB : EqOn (A.piecewise f g) g B := fun x hx => by
    by_cases hxA : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hxA, hfg ⟨hxA, hx⟩]
    · rw [piecewise_eq_of_notMem _ _ _ hxA]
  have hcross : ∀ x ∈ A, ∀ y ∈ B, f x = g y → x = y := fun x hx y hy he => by
    obtain ⟨z, hz, hzx⟩ : f x ∈ f '' (A ∩ B) :=
      hmeet ▸ ⟨hfb.mapsTo hx, he ▸ hgb.mapsTo hy⟩
    obtain rfl := hfb.injOn hz.1 hx hzx
    exact hgb.injOn hz.2 hy ((hfg hz).symm.trans he)
  refine ⟨A.piecewise f g, (hf.congr hFA.symm).union (hg.congr hFB.symm), ?_, ⟨?_, ?_, ?_⟩,
    hFA, hFB⟩
  · exact (hfc.congr hFA).union_of_isClosed (hgc.congr hFB) hA hB
  · rintro x (hx | hx)
    · exact Or.inl (hFA hx ▸ hfb.mapsTo hx)
    · exact Or.inr (hFB hx ▸ hgb.mapsTo hx)
  · rintro x (hx | hx) y (hy | hy) he
    · exact hfb.injOn hx hy (by rwa [hFA hx, hFA hy] at he)
    · exact hcross x hx y hy (by rwa [hFA hx, hFB hy] at he)
    · exact (hcross y hy x hx (by rw [hFB hx, hFA hy] at he; exact he.symm)).symm
    · exact hgb.injOn hx hy (by rwa [hFB hx, hFB hy] at he)
  · rintro z (hz | hz)
    · obtain ⟨x, hx, rfl⟩ := hfb.surjOn hz
      exact ⟨x, Or.inl hx, hFA hx⟩
    · obtain ⟨x, hx, rfl⟩ := hgb.surjOn hz
      exact ⟨x, Or.inr hx, hFB hx⟩

end LowDimensionalTopology.Tower
