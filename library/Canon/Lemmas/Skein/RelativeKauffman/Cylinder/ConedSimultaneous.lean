/-
Simultaneous coning of finitely many relative links of the cylinder that agree near the framed
points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedClass
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Zones

/-!
# Simultaneous coning

Finitely many parametrised relative links of the cylinder that agree on an open set containing
the framed points are made coned, to one depth, by removing one common set and adding one common
set inside the open set (`Skein.RelKauffmanCylinder.exists_coned_simultaneous`).

All the parametrisations are first made to agree near the ends with the first one, end by end;
then all are blended with the cones over their ends, with one profile and to one depth.  The set
removed is the end zone of the first parametrisation, the set added its blended end zone.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- **Simultaneous coning.**  Finitely many parametrised relative links that agree on an
open set `U` containing the framed points are made coned, to one depth, by changing all of them
in the same way inside `U`: the same set `E` is removed from each and the same set `NE` added.
Away from the ends the parametrisations are kept, and each new link is isotopic to the old one.
From `exists_reparam_family` (all parametrisations are first made to agree near the ends with the
first one),
`exists_isRelLinkParam_endBlend` and `exists_isProfile`. -/
theorem exists_coned_simultaneous {k : ℕ} (ξ : Fin k → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {U : Set E3} (hU : IsOpen U) (hξU : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U)
    {r : ℕ} {n m : Fin r → ℕ} (b : ∀ l, Fin (n l) → ℝ × ℝ → E3)
    (a : ∀ l, Fin (m l) → ℝ × ℝ → E3)
    (h : ∀ l, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b l) (a l))
    (hagree : ∀ l l', (bandSet (b l) ∪ arcSet (a l)) ∩ U = (bandSet (b l') ∪ arcSet (a l')) ∩ U)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (ε : ℝ) (E NE : Set E3) (a' : ∀ l, Fin (m l) → ℝ × ℝ → E3), 0 < ε ∧ E ⊆ U ∧ NE ⊆ U ∧
      ∀ l, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b l) (a' l) ∧ IsConed ε (a' l) ∧
        (∀ j s t, η₀ ≤ s → s ≤ 1 - η₀ → |t| ≤ 1 → a' l j (s, t) = a l j (s, t)) ∧
        bandSet (b l) ∪ arcSet (a' l) = ((bandSet (b l) ∪ arcSet (a l)) \ E) ∪ NE ∧
        Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (bandSet (b l) ∪ arcSet (a l))
          (bandSet (b l) ∪ arcSet (a' l)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, ∅, ∅, a, one_pos, empty_subset _, empty_subset _, fun l => l.elim0⟩
  -- every parametrisation is made to agree near the ends with the first one
  have hGR := fun l => exists_reparam_family ξ hξ (h l) (h ⟨0, hr⟩) hU hξU (hagree l ⟨0, hr⟩) hη₀
  choose η A hη _ hAfam hAimg _ hAmid hAgerm hAgerm' using hGR
  have hA1 : ∀ l, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b l) (A l 1) := fun l =>
    (hAfam l).2.2 1 ⟨zero_le_one, le_rfl⟩
  have hsame : ∀ l, arcSet (A l 1) = arcSet (a l) := fun l => by
    rw [arcSet_eq_iUnion_image, arcSet_eq_iUnion_image]
    exact iUnion_congr (hAimg l 1 ⟨zero_le_one, le_rfl⟩)
  -- one profile for all the links
  have hEND := fun l => exists_isRelLinkParam_endBlend ξ hξ hside _ _ (isRelFamily_const (hA1 l))
  choose δ hδ hprof using hEND
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_of_finite δ hδ
  obtain ⟨X, χ, hX, hχ⟩ := exists_isProfile hδ₀
  have hX0 : 0 < X := one_pos.trans hX
  choose ε₀ hε₀ hblend using fun l => hprof l X χ (hχ.mono_rate (hδ₀le l))
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_pos_le_of_finite ε₀ hε₀
  obtain ⟨η₁, hη₁, hη₁le⟩ := exists_pos_le_of_finite η hη
  obtain ⟨θ₀, hθ₀, hzone⟩ := exists_endZone_blendZone_subset (h ⟨0, hr⟩) hU hξU
  -- the depth of the blend
  obtain ⟨W, hW0, hW2, hWη, hWη₀, hWθ⟩ :
      ∃ W : ℝ, 0 < W ∧ W ≤ 1 / 2 ∧ W ≤ η₁ ∧ W ≤ η₀ ∧ W ≤ θ₀ :=
    ⟨min (min (1 / 2) η₁) (min η₀ θ₀), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hε, hεle, hεX⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε * X ≤ W := by
    refine ⟨min ε₁ (W / X), lt_min hε₁ (div_pos hW0 hX0), min_le_left _ _, ?_⟩
    calc min ε₁ (W / X) * X ≤ W / X * X := mul_le_mul_of_nonneg_right (min_le_right _ _) hX0.le
      _ = W := div_mul_cancel₀ W hX0.ne'
  have hεX2 : ε * X ≤ 1 / 2 := hεX.trans hW2
  have hεXη : ∀ l, ε * X ≤ η l := fun l => hεX.trans (hWη.trans (hη₁le l))
  have hτ : ∀ l, ∀ τ ∈ Icc (0 : ℝ) 1,
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b l) fun j => endBlend χ ε (A l 1 j) τ := fun l τ hτ =>
    hblend l ε ⟨hε, hεle.trans (hε₁le l)⟩ τ hτ 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨ε, endZone (a ⟨0, hr⟩) (ε * X), blendZone χ ε (a ⟨0, hr⟩) (ε * X),
    fun l j => endBlend χ ε (A l 1 j) 1, hε, (hzone _ (hεX.trans hWθ)).1,
    (hzone _ (hεX.trans hWθ)).2 χ ε hχ.mem, fun l =>
      ⟨hτ l 1 ⟨zero_le_one, le_rfl⟩, isConed_endBlend hχ hε hεX2 _, ?_, ?_, ?_⟩⟩
  · -- nothing changes away from the ends
    intro j s t hs hs' ht
    change endBlend χ ε (A l 1 j) 1 (s, t) = a l j (s, t)
    rw [endBlend_of_mem_middle hχ hε _ 1 ((hεX.trans hWη₀).trans hs)
      (hs'.trans (sub_le_sub_left (hεX.trans hWη₀) 1))]
    exact hAmid l 1 j s t hs hs' ht
  · -- the same set is removed and the same set is added
    have hsymm : ∀ j' e', ∃ j e, ∀ s ∈ Icc (0 : ℝ) (η l), ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a ⟨0, hr⟩) j' e' (s, t) = endGerm (A l 1) j e (s, t) := fun j' e' =>
      let ⟨j, e, hje⟩ := hAgerm' l j' e'
      ⟨j, e, fun s hs t ht => (hje s hs t ht).symm⟩
    have hE : endZone (A l 1) (ε * X) = endZone (a ⟨0, hr⟩) (ε * X) :=
      Subset.antisymm (endZone_subset_of_germs (hεXη l) (hAgerm l))
        (endZone_subset_of_germs (hεXη l) hsymm)
    have hNE : blendZone χ ε (A l 1) (ε * X) = blendZone χ ε (a ⟨0, hr⟩) (ε * X) :=
      Subset.antisymm (blendZone_subset_of_germs χ ε (hεXη l) (hAgerm l))
        (blendZone_subset_of_germs χ ε (hεXη l) hsymm)
    change bandSet (b l) ∪ arcSet (fun j => endBlend χ ε (A l 1 j) 1) = _
    rw [bandSet_union_arcSet_endBlend hχ hε hεX2 (hA1 l), hsame l, hE, hNE]
  · -- the blends are an isotopy
    have h1 := relIsotopic_endBlend (hA1 l) hχ.contDiff (hτ l)
    rwa [hsame l] at h1

end RelKauffmanCylinder

end Skein
