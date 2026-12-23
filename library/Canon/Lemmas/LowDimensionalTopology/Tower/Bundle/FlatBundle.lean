/-
The parallel cells of a cut complex are a bundle over a small base.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatCounts
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelLabels

/-!
# The bundle of the parallel cells

In the list of the chains of faces of a complex cut along flat discs the parallel cells are a
product with an interval over a cellular surface.  Its flags are as many as the discs; the
simplices outside, the special cells, the components and the defect are bounded by a polynomial in
the tetrahedra and the defect of the flat surface.  The labels on the band ends are those at the
ends, and the weights of a label do not depend on its level.  Corners are unique and labels know
their cells as far as a model needs.

## Main results

* `LowDimensionalTopology.Tower.chainPoint_mem_band_iff`: the band ends are a marked subcomplex.
* `LowDimensionalTopology.Tower.isSeparatedPart_baseLabels`: the labels are a separated part.
* `LowDimensionalTopology.Tower.exists_flat_base`: the bundle, with its counts and its marking.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The bound for the base of a cut complex. -/
def flatBound {τ : Type} [Fintype τ] {N : ℕ} (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : ℕ :=
  2 ^ 80 * (Fintype.card τ + 1) ^ 2 + flatDefect V x

/-- **A point is on the band ends when the labels at which it has weight are.** -/
theorem chainPoint_mem_band_iff {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}
    (h : IsLabelledNumbers V x) {A : Type*} [Fintype A] [DecidableEq A]
    {f : A → Finset (Fin N → ℝ)} {y : A → ℝ} (hy : y ∈ cutWeights V x f) :
    chainPoint f y ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔
      ∀ a, y a ≠ 0 → centreOf (f a) ∈ placedBand V x {r | |r| ≤ 1 / 4} := by
  rw [← collapseMap_mem_disc_iff h hy, collapseMap_mem_disc_iff_forall h hy]
  refine forall₂_congr fun a ha => ?_
  have hmem : Pi.single a (1 : ℝ) ∈ cutWeights V x f := by
    refine ⟨single_mem_stdSimplex ℝ a, fun b hb => ?_, fun b c hb hc => ?_⟩
    · obtain rfl : b = a := by_contra fun g => hb (Pi.single_eq_of_ne g _)
      exact hy.2.1 b ha
    · obtain rfl : b = a := by_contra fun g => hb (Pi.single_eq_of_ne g _)
      obtain rfl : c = b := by_contra fun g => hc (Pi.single_eq_of_ne g _)
      exact Or.inl subset_rfl
  rw [collapseMap_mem_disc_iff h hmem]
  refine iff_of_eq (congrArg (· ∈ _) ?_)
  simp [chainPoint, Pi.single_apply]

/-- A linear map that takes the vertices to the centres of their faces takes a point to the point
of its chain. -/
theorem linearMap_eq_chainPoint {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    {f : A → Finset (Fin N → ℝ)} {L : (A → ℝ) →ₗ[ℝ] Fin N → ℝ}
    (hL : ∀ a, L (Pi.single a 1) = centreOf (f a)) (y : A → ℝ) : L y = chainPoint f y := by
  conv_lhs => rw [pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, hL, chainPoint]

/-- **The labels of the parallel cells are a separated part.** -/
theorem isSeparatedPart_baseLabels {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ}
    {V : τ → Fin 4 → Fin N} {cells : List (List (List ℕ × List ℕ))} {point : List ℕ → Fin N → ℝ}
    {code : ∀ p : Σ t, Position x t, Fin 4 ⊕ PositionSide p.2 → ℕ}
    (hl : IsCellListing positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1)
      cells point code) (h : IsLabelledNumbers V x) (htwo : IsTriangleAtMostTwo V)
    (hlink : IsEdgeLinked V) :
    (baseLabels hl h htwo).IsSeparatedPart (chainList cells).2 :=
  ⟨isPartOf_baseLabels hl h htwo hlink,
    fun _ _ h₀ h₂ => (RoomFlag.eq_or_eq_se h htwo h₀ h₂).imp Eq.symm id,
    fun _ _ _ _ he => cellOf_one_eq_of_lab_eq hl h htwo he,
    fun _ _ _ _ _ hk he hc => cellOf_zero_eq_of_lab_eq hl h htwo hk he hc⟩

/-- **The parallel cells of a cut complex are a bundle over a small base.** -/
theorem exists_flat_base {d : ℕ × List (List ℕ)} {x : Fin (tetraList d).length × Fin 10 → ℕ}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (h : IsLabelledNumbers V x) (htwo : IsTriangleAtMostTwo V) (hlink : IsEdgeLinked V) :
    ∃ (Φ : Type) (_ : Fintype Φ) (B : Bundle.FlagSurface Φ)
      (L : Bundle.ProductLabels B ((chainList (cutCells d (coordinateList x))).1 + 1)),
      let f := IsCellListing.labelFace (cutCells d (coordinateList x)) (keyPoint (d.1 + 1))
      let M := (chainList (cutCells d (coordinateList x))).2
      L.IsSeparatedPart M ∧ Nat.card Φ ≤ 64 * ∑ t, ∑ k : Fin 10, x (t, k) ∧
      {m | m ∈ M ∧ ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j}.ncard ≤ flatBound V x ∧
      {φ | ∃ k, L.IsSpecial M k φ}.ncard ≤ flatBound V x ∧
      (∀ k, (B.cellOf k '' {φ | L.IsSpecial M k φ}).ncard ≤ flatBound V x) ∧
      Nat.card B.Component ≤ flatBound V x ∧ B.eulerDefect ≤ flatBound V x ∧
      (∀ φ k l, centreOf (f (L.lab φ k l)) ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔ l ≠ none) ∧
      (∀ φ k l l' i, centreOf (f (L.lab φ k l)) i = 0 ↔ centreOf (f (L.lab φ k l')) i = 0) ∧
      ∀ φ k, L.IsSpecial M k φ → ∃ ψ, B.cellOf k ψ = B.cellOf k φ ∧ B.sf ψ = ψ := by
  classical
  have hl := IsLabelledNumbers.isCellListing (x := x) hV
  refine ⟨RoomFlag x, Fintype.ofFinite _, baseSurface h htwo, baseLabels hl h htwo, ?_⟩
  intro f M
  have ht₂ : Fintype.card (Fin (tetraList d).length) ^ 2 ≤
      (Fintype.card (Fin (tetraList d).length) + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_succ _) 2
  have hout := ncard_outside_le hl h htwo
  have hspec := ncard_special_le hl h htwo
  have hcomp := card_component_le hl h htwo hlink
  have heul := two_mul_eulerDefect_le hl h htwo
  have ht₁ : Fintype.card (Fin (tetraList d).length) ≤
      (Fintype.card (Fin (tetraList d).length) + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
  have hclass : Nat.card (EndClass V x) ≤ flatDefect V x := Nat.le_add_left _ _
  have hflags : ∀ φ k l, f ((baseLabels hl h htwo).lab φ k l) = φ.overFace V k l :=
    fun φ k l => φ.labelFace_label hl h k l
  refine ⟨isSeparatedPart_baseLabels hl h htwo hlink,
    card_roomFlag_le h, ?_, ?_, fun k => ?_, ?_, ?_,
    fun φ k l => ?_, fun φ k l l' i => ?_,
    fun φ k => exists_across_eq_self_of_special hl h htwo hlink⟩
  · exact hout.trans (by rw [flatBound]; omega)
  · exact hspec.trans (by rw [flatBound]; omega)
  · refine (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_ncard
      (t := {φ | ∃ k, (baseLabels hl h htwo).IsSpecial M k φ}) (fun φ hφ => ⟨k, hφ⟩)
      (Set.toFinite _)).trans (hspec.trans ?_))
    rw [flatBound]; omega
  · exact hcomp.trans (by rw [flatBound]; omega)
  · rw [flatBound]; omega
  · rw [hflags]
    exact centreOf_overFace_mem_band_iff h φ k l
  · rw [hflags, hflags, centreOf_apply_eq_zero_iff h (φ.isFaceOf_overFace h k l),
      centreOf_apply_eq_zero_iff h (φ.isFaceOf_overFace h k l'), faceSupport_overFace h,
      faceSupport_overFace h]

end LowDimensionalTopology.Tower
