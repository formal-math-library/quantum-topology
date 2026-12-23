/-
The prisms of chains read from their products.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.ChainWalk
import Canon.Lemmas.NormalSurfaces.Crushing.CoreMap

/-!
# Spots in the prisms of chains

A frame reads a truncated triangle times an interval as the product of a face, and the cell map by
flags carries the product onto the prism read from a face of a deleted tetrahedron.

## Main definitions and results

* `NormalSurfaces.hexCoord`, `NormalSurfaces.faceKind`, `NormalSurfaces.IsCentralData.prismSpot`.
* `NormalSurfaces.IsCentralData.prismSpot_spec`, `NormalSurfaces.IsCentralData.exists_prismSpot`,
  `NormalSurfaces.IsCentralData.continuousOn_prismSpot`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The point with the coordinates `h` in a truncated triangle and `u` along the line, read in
the frame `ρ`. -/
def hexCoord (c₀ : Fin 4) (ρ : Perm (Fin 4)) (h : Fin 3 → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  fun b => Fin.insertNth (α := fun _ => ℝ) c₀ u h (ρ⁻¹ b)

/-- In the frame the line coordinate is the one at the distinguished corner. -/
theorem hexCoord_self (c₀ : Fin 4) (ρ : Perm (Fin 4)) (h : Fin 3 → ℝ) (u : ℝ) :
    hexCoord c₀ ρ h u (ρ c₀) = u := by simp [hexCoord]

/-- In the frame the other coordinates are those in the truncated triangle. -/
theorem hexCoord_succAbove (c₀ : Fin 4) (ρ : Perm (Fin 4)) (h : Fin 3 → ℝ) (u : ℝ) (a : Fin 3) :
    hexCoord c₀ ρ h u (ρ (c₀.succAbove a)) = h a := by simp [hexCoord]

/-- The coordinates in a frame depend continuously on the point. -/
theorem continuous_hexCoord (c₀ : Fin 4) (ρ : Perm (Fin 4)) :
    Continuous fun z : (Fin 3 → ℝ) × ℝ => hexCoord c₀ ρ z.1 z.2 := by
  refine continuous_pi fun b => ?_
  obtain ⟨i, rfl⟩ := ρ.surjective b
  rcases Fin.eq_self_or_eq_succAbove c₀ i with rfl | ⟨a, rfl⟩
  · simpa [hexCoord_self] using continuous_snd
  · simp only [hexCoord_succAbove]
    fun_prop

/-- Truncated triangle times interval is the product with its forms. -/
theorem hexCoord_mem {c₀ c : Fin 4} {ρ : Perm (Fin 4)} (hρ : ρ c₀ = c) {h : Fin 3 → ℝ}
    (hh : h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4}) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    hexCoord c₀ ρ h u ∈ {y | y ∈ productPlane c ∧ ∀ i, 0 ≤ productForm c i y} := by
  subst hρ
  refine ⟨?_, fun i => ?_⟩
  · show ∑ b, hexCoord c₀ ρ h u b - hexCoord c₀ ρ h u (ρ c₀) = 1
    rw [← Equiv.sum_comp ρ, Fin.sum_univ_succAbove _ c₀]
    simp only [hexCoord_self, hexCoord_succAbove, hh.1.2]
    ring
  rcases i with e | b | b
  · cases e <;> simp [productForm, hexCoord_self, hu.1, hu.2]
  all_goals
    obtain ⟨i, rfl⟩ := ρ.surjective b
    rcases Fin.eq_self_or_eq_succAbove c₀ i with rfl | ⟨a, rfl⟩
    · simp [productForm]
    · have := hh.1.1 a
      have := hh.2 a
      simp [productForm, hexCoord_succAbove, Fin.succAbove_ne]
      linarith

/-- Every point of the product has such coordinates. -/
theorem exists_hexCoord {c₀ c : Fin 4} {ρ : Perm (Fin 4)} (hρ : ρ c₀ = c) {w : Fin 4 → ℝ}
    (hw : w ∈ {y | y ∈ productPlane c ∧ ∀ i, 0 ≤ productForm c i y}) :
    ∃ h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4}, ∃ u ∈ Icc (0 : ℝ) 1,
      hexCoord c₀ ρ h u = w := by
  subst hρ
  obtain ⟨hsum, hf⟩ := hw
  have hne : ∀ a, ρ (c₀.succAbove a) ≠ ρ c₀ := fun a => ρ.injective.ne (Fin.succAbove_ne _ _)
  refine ⟨fun a => w (ρ (c₀.succAbove a)), ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩, w (ρ c₀),
    ⟨?_, ?_⟩, funext fun b => ?_⟩
  · simpa [productForm, hne a] using hf (.inr (.inr (ρ (c₀.succAbove a))))
  · have h : ∑ b, w b - w (ρ c₀) = 1 := hsum
    rw [← Equiv.sum_comp ρ, Fin.sum_univ_succAbove _ c₀] at h
    linarith
  · have h := hf (.inr (.inl (ρ (c₀.succAbove a))))
    simp only [productForm, if_neg (hne a)] at h
    show w (ρ (c₀.succAbove a)) ≤ 3 / 4
    linarith
  · simpa [productForm] using hf (.inl false)
  · have h := hf (.inl true)
    simp only [productForm, if_true] at h
    linarith
  · obtain ⟨i, rfl⟩ := ρ.surjective b
    rcases Fin.eq_self_or_eq_succAbove c₀ i with rfl | ⟨a, rfl⟩
    · exact hexCoord_self _ _ _ _
    · exact hexCoord_succAbove _ _ _ _ a

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)}
  {x : τ × Fin 10 → ℕ} {η ε : ℝ}

/-- The type of the squares beside a face of a deleted tetrahedron. -/
def faceKind (q : τ → Option (Fin 3)) (F : τ × Fin 4) : Fin 3 := (q F.1).getD 0

omit [Finite τ] in
/-- A deleted tetrahedron has squares of the type beside its face. -/
theorem faceKind_spec {F : τ × Fin 4} (h : q F.1 ≠ none) : q F.1 = some (faceKind q F) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h
  simp [faceKind, hk]

omit [Finite τ] in
/-- In a deleted tetrahedron the turn is to the mate across its squares. -/
theorem chainTurn_eq {F : τ × Fin 4} (h : q F.1 ≠ none) :
    chainTurn q F = (F.1, squareMate (faceKind q F) F.2) := by
  simp [chainTurn, faceKind_spec h]

namespace IsCentralData

variable (H : IsCentralData g q x η ε)
include H

omit [Finite τ] in
/-- The corners of the prism read from a face of a deleted tetrahedron. -/
theorem facePrismModel {F : τ × Fin 4} (h : q F.1 ≠ none) :
    IsCornerModel (prismCorner F.2) (prismForm x η ε F.1 (faceKind q F) F.2) sumOne
      fun j : PrismLabel F.2 =>
        if j.1 then rimVertex x η ε F.1 (swap F.2 (squareMate (faceKind q F) F.2) * j.2.1)
        else rimVertex x η ε F.1 j.2.1 :=
  isCornerModel_centralPrism H.flat H.margin
    fun l hl => H.choice.squares_eq_zero H.flat (faceKind_spec h) l hl

open Classical in
/-- The point of the prism read from `F` that corresponds to a point of the product; a fixed
corner outside. -/
noncomputable def prismSpot (F : τ × Fin 4) (w : Fin 4 → ℝ) : stdSimplex ℝ (Fin 4) :=
  if h : q F.1 ≠ none ∧ w ∈ {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y} then
    ⟨cellMap (isCornerModel_product F.2) (H.facePrismModel h.1) ⟨w, h.2⟩,
      prism_coords_nonneg H.margin
        (cellMap (isCornerModel_product F.2) (H.facePrismModel h.1) ⟨w, h.2⟩).2.2,
      (cellMap (isCornerModel_product F.2) (H.facePrismModel h.1) ⟨w, h.2⟩).2.1⟩
  else ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

omit [Finite τ] in
/-- On the product the spot is the cell map to the prism. -/
theorem coe_prismSpot {F : τ × Fin 4} (hF : q F.1 ≠ none) {w : Fin 4 → ℝ}
    (hw : w ∈ {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y}) :
    (H.prismSpot F w : Fin 4 → ℝ) =
      cellMap (isCornerModel_product F.2) (H.facePrismModel hF) ⟨w, hw⟩ := by
  rw [prismSpot, dif_pos ⟨hF, hw⟩]
  rfl

omit [Finite τ] in
/-- The spot is a point of the prism, its sides those of the product. -/
theorem prismSpot_spec {F : τ × Fin 4} (hF : q F.1 ≠ none) {w : Fin 4 → ℝ}
    (hw : w ∈ {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y}) :
    H.prismSpot F w ∈ centralPrism x η ε F.1 (faceKind q F) F.2 ∧
      ∀ i, prismForm x η ε F.1 (faceKind q F) F.2 i (H.prismSpot F w : Fin 4 → ℝ) = 0 ↔
        productForm F.2 i w = 0 := by
  have e := H.coe_prismSpot hF hw
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [e]
    exact (cellMap (isCornerModel_product F.2) (H.facePrismModel hF) ⟨w, hw⟩).2.2 i
  · rw [e]
    exact cellMap_form_eq_zero_iff (isCornerModel_product F.2) (H.facePrismModel hF) ⟨w, hw⟩ i

omit [Finite τ] in
/-- Different points of the product have different spots. -/
theorem prismSpot_injOn {F : τ × Fin 4} (hF : q F.1 ≠ none) :
    InjOn (H.prismSpot F) {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y} :=
  fun w hw w' hw' h => congrArg Subtype.val
    ((cellMap (isCornerModel_product F.2) (H.facePrismModel hF)).injective
      (Subtype.ext ((H.coe_prismSpot hF hw).symm.trans
        ((congrArg Subtype.val h).trans (H.coe_prismSpot hF hw')))) :
      (⟨w, hw⟩ : {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y}) = ⟨w', hw'⟩)

omit [Finite τ] in
/-- Every point of the prism is a spot. -/
theorem exists_prismSpot {F : τ × Fin 4} (hF : q F.1 ≠ none) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ centralPrism x η ε F.1 (faceKind q F) F.2) :
    ∃ w ∈ {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y}, H.prismSpot F w = y := by
  set e := cellMap (isCornerModel_product F.2) (H.facePrismModel hF)
  refine ⟨_, (e.symm ⟨_, y.2.2, hy⟩).2, Subtype.ext ?_⟩
  exact (H.coe_prismSpot hF (e.symm ⟨_, y.2.2, hy⟩).2).trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨_, y.2.2, hy⟩))

omit [Finite τ] in
/-- The spot is continuous on the product. -/
theorem continuousOn_prismSpot {F : τ × Fin 4} (hF : q F.1 ≠ none) :
    ContinuousOn (H.prismSpot F)
      {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  refine (continuous_subtype_val.comp
    (cellMap (isCornerModel_product F.2) (H.facePrismModel hF)).continuous).congr fun w => ?_
  exact (H.coe_prismSpot hF w.2).symm

end IsCentralData

end NormalSurfaces
