/-
A patterned complex cut along flat discs, as a computed patterned list.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.SidePattern

/-!
# The cut of a patterned complex

A listed complex with a pattern is cut along flat discs.  The new pattern consists of the old one
and of the edges of the bands in a second pattern, the boundary in the use that is meant, so of
both copies of the rims.  It is a computed list of faces of the cut list.

## Main definitions and results

* `NormalSurfaces.Retriangulate.cutPattern`, with `primrec_cutPattern`.
* `NormalSurfaces.Retriangulate.IsLabelledNumbers.exists_homeomorph_cutPattern`: the cut list
  with this pattern is the cut complex with that pattern.
-/

open Set Function NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

/-- The pattern of the cut list: what is left of `Γ`, and the edges of the bands in `B`. -/
def cutPattern (d : ℕ × List (List ℕ)) (l : List ℕ) (Γ B : List (List ℕ)) : List (List ℕ) :=
  chainPattern (d.1 + 1) (cutCells d l) Γ ++
    sidePattern (d.1 + 1) (cutCells d l) (fun i => decide (4 ≤ i)) B

/-- The pattern of the cut list is primitive recursive. -/
theorem primrec_cutPattern :
    Primrec fun x : ((ℕ × List (List ℕ)) × List ℕ) × (List (List ℕ) × List (List ℕ)) =>
      cutPattern x.1.1 x.1.2 x.2.1 x.2.2 := by
  have h : Primrec fun x : ((ℕ × List (List ℕ)) × List ℕ) × (List (List ℕ) × List (List ℕ)) =>
      (x.1.1.1 + 1, cutCells x.1.1 x.1.2) :=
    Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (primrec_cutCells.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
  have hmark : Primrec fun i : ℕ => decide (4 ≤ i) :=
    (Primrec.nat_le.comp (Primrec.const 4) Primrec.id).decide
  exact (Primrec.list_append.comp
    (primrec_chainPattern.comp (Primrec.pair h (Primrec.fst.comp Primrec.snd)) :)
    ((primrec_sidePattern hmark).comp (Primrec.pair h (Primrec.snd.comp Primrec.snd)) :)).of_eq
      fun _ => rfl

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- A placed tetrahedron lies among the weights. -/
theorem placeMap_mem_stdSimplex (t : Fin (tetraList d).length) {y : Fin 4 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) : placeMap V t y ∈ stdSimplex ℝ (Fin (d.1 + 1)) := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hy.1 b) (by split_ifs <;> norm_num)
  · rw [← hy.2]
    simp [placeMap, Finset.sum_comm (γ := Fin (d.1 + 1)), Pi.single_apply]

/-- **The cut list with its pattern is the cut complex with the pattern that it inherits.** -/
theorem IsLabelledNumbers.exists_homeomorph_cutPattern
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (h : IsLabelledNumbers V x) (Γ B : List (List ℕ)) :
    ∃ φ : Manifold3.tetrahedraSpace (cutList d (coordinateList x)) ≃ₜ ↥(cutComplement V x),
      ∀ z : Manifold3.tetrahedraSpace (cutList d (coordinateList x)),
        (z : Fin ((cutList d (coordinateList x)).1 + 1) → ℝ) ∈ Manifold3.tetrahedraSpace
            ((cutList d (coordinateList x)).1, cutPattern d (coordinateList x) Γ B) ↔
          (φ z : Fin (d.1 + 1) → ℝ) ∈ Manifold3.tetrahedraSpace (d.1, Γ) ∨
            ((φ z : Fin (d.1 + 1) → ℝ) ∈ Manifold3.tetrahedraSpace (d.1, B) ∧
              (φ z : Fin (d.1 + 1) → ℝ) ∈ ⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
                flatBand x t {r | |r| ≤ 1 / 4}) := by
  classical
  have hl := IsLabelledNumbers.isCellListing (x := x) hV
  obtain ⟨φ, hφ⟩ := hl.exists_homeomorph h.isCellFamily
  have hsub : ∀ p : Σ t, Position x t, cell positionForm (fun _ => sumOne)
      (fun p => placeMap V p.1) p ⊆ stdSimplex ℝ (Fin (d.1 + 1)) := by
    rintro p _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    exact placeMap_mem_stdSimplex p.1 (mem_stdSimplex_of_mem_cutBody ⟨hy, hy0⟩)
  refine ⟨φ.trans (Homeomorph.setCongr iUnion_cell), fun z => ?_⟩
  have hz : (φ z : Fin (d.1 + 1) → ℝ) ∈ stdSimplex ℝ (Fin (d.1 + 1)) := by
    obtain ⟨p, hp⟩ := mem_iUnion.1 (φ z).2
    exact hsub p hp
  obtain ⟨h1, h2, h3, h4⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  -- a marked side is the edge of a band
  have hband : (φ z : Fin (d.1 + 1) → ℝ) ∈ (⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
      flatBand x t {r | |r| ≤ 1 / 4}) ↔
      ∃ (p : Σ t, Position x t) (i : Fin 4 ⊕ PositionSide p.2), decide (4 ≤ sideCode i) = true ∧
        ∃ y, (y ∈ sumOne ∧ ∀ k, 0 ≤ positionForm p k y) ∧
          placeMap V p.1 y = (φ z : Fin (d.1 + 1) → ℝ) ∧ positionForm p i y = 0 := by
    constructor
    · intro hb
      obtain ⟨t, y, hy, he⟩ := mem_iUnion.1 hb
      obtain ⟨q, w, ⟨hw, hw0⟩, hwe⟩ := mem_iUnion.1 (φ z).2
      have hopen : y ∉ flatBand x t {r | |r| < 1 / 4} :=
        h.notMem_flatBand_of_mem_cell (y := ⟨w, mem_stdSimplex_of_mem_cutBody ⟨hw, hw0⟩⟩)
          ⟨hw, hw0⟩ (hwe.trans he.symm)
      obtain ⟨p, hp⟩ := exists_position hopen
      obtain ⟨i, hi⟩ := exists_side_of_mem_flatBand hp hy
      exact ⟨⟨t, p⟩, .inr i, decide_eq_true (Nat.le_add_right 4 _), y, ⟨hp.1, hp.2⟩, he, hi⟩
    · rintro ⟨⟨t, p⟩, i, hi, y, ⟨hy, hy0⟩, he, hzero⟩
      rcases i with a | q
      · exact absurd (of_decide_eq_true hi) (not_le.2 a.isLt)
      · exact mem_iUnion.2 ⟨t, ⟨y, mem_stdSimplex_of_mem_cutBody ⟨hy, hy0⟩⟩,
          mem_flatBand_of_side hzero, he⟩
  have hmem : ∀ L L' : List (List ℕ), (z : Fin ((cutList d (coordinateList x)).1 + 1) → ℝ) ∈
      Manifold3.tetrahedraSpace ((cutList d (coordinateList x)).1, L ++ L') ↔
      (z : Fin ((cutList d (coordinateList x)).1 + 1) → ℝ) ∈
          Manifold3.tetrahedraSpace ((cutList d (coordinateList x)).1, L) ∨
        (z : Fin ((cutList d (coordinateList x)).1 + 1) → ℝ) ∈
          Manifold3.tetrahedraSpace ((cutList d (coordinateList x)).1, L') := fun L L' => by
    simp only [Haken.mem_tetrahedraSpace_list, List.mem_append, or_and_right, exists_or, and_or_left]
  refine (hmem _ _).trans (or_congr ?_ ?_)
  · exact ((hφ z).symm ▸ hl.mem_chainPattern_iff h.isCellFamily hsub Γ z.2 ((hφ z) ▸ hz)).symm
  · exact ((and_congr_right fun _ => hband).trans ((hφ z).symm ▸ hl.mem_sidePattern_iff
      h.isCellFamily hsub (fun i => decide (4 ≤ i)) B z.2 ((hφ z) ▸ hz))).symm

end NormalSurfaces.Retriangulate
