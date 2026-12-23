/-
An octagonal sphere gives a sphere to crush in the subdivision.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Sphere
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Coordinates

/-!
# The crushing step at an octagon

Coordinates on the subdivision that live where the coordinates of an octagonal sphere do come from
coordinates on the gluing.  Hence, if they support no extreme crushing sphere of the gluing, the
subdivision has one with a square in each of the four tetrahedra round the segment between the new
    points.

## Main results

* `NormalSurfaces.exists_eq_octagonCoordinates`: the coordinates come from the gluing.
* `NormalSurfaces.exists_crushingSphere_octagonSubdivision`: the sphere to crush.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Equiv TetrahedralGluing NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) {t₀ : Fin n} {π : Perm (Fin 4)}

/-- Where the five numbers are read off in the eight. -/
def octagonSource : Fin 5 → Fin 8 × Fin 10 :=
  ![(4, 0), (6, 1), (4, 2), (5, 3), (4, 6)]

/-- The five numbers can be read off. -/
theorem octagonTerms_octagonSource : ∀ c,
    octagonTerms (octagonSource c).1 (octagonSource c).2 = {c} := by
  decide

/-- The equations of the inner faces leave five free numbers. -/
theorem eq_sum_octagonTerms (w : Fin 8 → Fin 10 → ℕ)
    (h0 : ∀ k m, octagonTerms k m = ∅ → w k m = 0)
    (he : ∀ k j a a', octagonNeighbour k a = some (j, a') → ∀ b,
      ∑ m, arcNumber m a b * w k m = ∑ m, arcNumber m a' (swap a a' b) * w j m)
    (k : Fin 8) (m : Fin 10) :
    w k m = ∑ c ∈ octagonTerms k m, w (octagonSource c).1 (octagonSource c).2 := by
  let S := fun k a b => (Finset.univ : Finset (Fin 10)).filter fun m =>
    arcNumber m a b = 1 ∧ octagonTerms k m ≠ ∅
  have hS : ∀ k a b, ∑ m, arcNumber m a b * w k m = ∑ m ∈ S k a b, w k m := fun k a b => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := arcNumber_le_one m a b
    split_ifs with h
    · rw [h.1, one_mul]
    · by_cases hm : octagonTerms k m = ∅
      · simp [h0 k m hm]
      · simp [show arcNumber m a b = 0 by by_contra e; exact h ⟨by omega, hm⟩]
  have step : ∀ k j a a', octagonNeighbour k a = some (j, a') → ∀ b s t, S k a b = s →
      S j a' (swap a a' b) = t → ∑ m ∈ s, w k m = ∑ m ∈ t, w j m :=
    fun k j a a' h b s t hs ht => by rw [← hs, ← ht, ← hS, ← hS, he k j a a' h b]
  have e1 : w 0 0 = w 4 0 + w 4 6 := by
    simpa using step 0 4 1 3 rfl 0 {0} {0, 6} (by decide) (by decide)
  have e2 : w 0 2 = w 4 2 := by
    simpa using step 0 4 1 3 rfl 2 {2} {2} (by decide) (by decide)
  have e3 : w 0 1 = w 6 1 + w 6 5 := by
    simpa using step 0 6 0 3 rfl 1 {1} {1, 5} (by decide) (by decide)
  have e4 : w 0 2 = w 6 2 := by
    simpa using step 0 6 0 3 rfl 2 {2} {2} (by decide) (by decide)
  have e5 : w 1 0 = w 5 0 + w 5 5 := by
    simpa using step 1 5 1 2 rfl 0 {0} {0, 5} (by decide) (by decide)
  have e6 : w 1 3 = w 5 3 := by
    simpa using step 1 5 1 2 rfl 3 {3} {3} (by decide) (by decide)
  have e7 : w 1 1 = w 7 1 + w 7 6 := by
    simpa using step 1 7 0 2 rfl 1 {1} {1, 6} (by decide) (by decide)
  have e8 : w 1 3 = w 7 3 := by
    simpa using step 1 7 0 2 rfl 3 {3} {3} (by decide) (by decide)
  have e9 : w 2 0 = w 5 0 := by
    simpa using step 2 5 2 1 rfl 0 {0} {0} (by decide) (by decide)
  have e10 : w 2 3 = w 5 3 + w 5 5 := by
    simpa using step 2 5 2 1 rfl 3 {3} {3, 5} (by decide) (by decide)
  have e11 : w 2 0 = w 4 0 := by
    simpa using step 2 4 3 1 rfl 0 {0} {0} (by decide) (by decide)
  have e12 : w 2 2 = w 4 2 + w 4 6 := by
    simpa using step 2 4 3 1 rfl 2 {2} {2, 6} (by decide) (by decide)
  have e13 : w 3 1 = w 7 1 := by
    simpa using step 3 7 2 0 rfl 1 {1} {1} (by decide) (by decide)
  have e14 : w 3 3 = w 7 3 + w 7 6 := by
    simpa using step 3 7 2 0 rfl 3 {3} {3, 6} (by decide) (by decide)
  have e15 : w 3 1 = w 6 1 := by
    simpa using step 3 6 3 0 rfl 1 {1} {1} (by decide) (by decide)
  have e16 : w 3 2 = w 6 2 + w 6 5 := by
    simpa using step 3 6 3 0 rfl 2 {2} {2, 5} (by decide) (by decide)
  have e17 : w 4 6 = w 5 5 := by
    simpa using step 4 5 2 3 rfl 1 {6} {5} (by decide) (by decide)
  have e18 : w 6 5 = w 7 6 := by
    simpa using step 6 7 2 3 rfl 0 {5} {6} (by decide) (by decide)
  have e19 : w 4 6 = w 6 5 := by
    simpa using step 4 6 0 1 rfl 3 {6} {5} (by decide) (by decide)
  by_cases hm : octagonTerms k m = ∅
  · rw [hm, h0 k m hm, Finset.sum_empty]
  fin_cases k <;> fin_cases m <;>
    first
      | exact absurd rfl hm
      | (simp [octagonTerms, octagonSource]; omega)
      | simp [octagonTerms, octagonSource]

/-- **Solutions on the subdivision without pieces outside the supported types come from the
gluing.** -/
theorem exists_eq_octagonCoordinates {z : Fin (n + 7) × Fin 10 → ℕ}
    (hz : SolvesAll (octagonSubdivision g t₀ π).matchingEquations z)
    (h0 : ∀ k m, octagonTerms k m = ∅ → z (octagonCellIndex t₀ k, m) = 0) :
    ∃ y : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations y ∧
      (∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → y (t₀, m) = 0) ∧
        z = octagonCoordinates t₀ π y := by
  rw [solvesAll_matchingEquations_iff] at hz
  let y : Fin n × Fin 10 → ℕ := fun p => if p.1 = t₀ then
      ∑ c, if cutType π c = p.2 then
        z (octagonCellIndex t₀ (octagonSource c).1, (octagonSource c).2) else 0
    else z (Fin.castAdd 7 p.1, p.2)
  have hy : ∀ c, y (t₀, cutType π c) =
      z (octagonCellIndex t₀ (octagonSource c).1, (octagonSource c).2) := fun c => by
    simp [y, (cutType_injective π).eq_iff]
  have hmid : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → y (t₀, m) = 0 := fun m hm hne => by
    simp only [y, if_true]
    refine Finset.sum_eq_zero fun c _ => if_neg fun e => ?_
    subst e
    unfold cutType at hm hne
    split_ifs at hm hne with h
    · simp only [Fin.val_castLE] at hm
      have := (π ⟨c, h⟩).isLt
      omega
    · exact hne rfl
  have eqn : ∀ (k j : Fin 8) (a a' : Fin 4), octagonNeighbour k a = some (j, a') → ∀ b,
      ∑ m, arcNumber m a b * z (octagonCellIndex t₀ k, m) =
        ∑ m, arcNumber m a' (swap a a' b) * z (octagonCellIndex t₀ j, m) := fun k j a a' h b => by
    obtain ⟨h1, h2⟩ := octagonSubdivision_inner g t₀ π h
    simpa [arcSum, h1, h2] using hz (octagonCellIndex t₀ k, a) b
  have hcell : ∀ k m, z (octagonCellIndex t₀ k, m) =
      ∑ c ∈ octagonTerms k m, z (octagonCellIndex t₀ (octagonSource c).1, (octagonSource c).2) :=
    eq_sum_octagonTerms (fun k m => z (octagonCellIndex t₀ k, m)) h0 eqn
  have hzy : z = octagonCoordinates t₀ π y := funext fun ⟨s, m⟩ => by
    obtain ⟨⟨t, ht⟩ | k, rfl⟩ := (octagonIndex t₀).surjective s
    · simp [octagonIndex, octagonCoordinates_castAdd ht, y, ht]
    · simp [octagonIndex, octagonCoordinates_octagonCellIndex, hy, hcell k m]
  refine ⟨y, ?_, hmid, hzy⟩
  rw [solvesAll_matchingEquations_iff]
  intro f b
  obtain ⟨h1, h2⟩ := octagonSubdivision_outer g t₀ π f
  have h := hz (octagonFace t₀ π f) (octagonFrame t₀ π f.1 b)
  rw [h1, h2, hzy] at h
  simpa [arcSum_octagonFace hmid] using h

/-- The squares round the new segment are in types `5` and `6`. -/
theorem octagonTerms_square : ∀ k : Fin 8, 4 ≤ k.val → ∃ j : Fin 3,
    octagonTerms k ⟨j.val + 4, by omega⟩ = {4} := by
  decide

/-- **A sphere to crush in the subdivision.**  If coordinates with octagons in one tetrahedron
only, of one type, have positive Euler characteristic and miss a corner of each vertex, and support
no extreme crushing sphere of the gluing, then the subdivision at that octagon has an extreme
crushing sphere supported by them, with squares in the four tetrahedra round the new segment. -/
theorem exists_crushingSphere_octagonSubdivision (hs : HasSigns g)
    (hex : ∀ c : Fin n → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hex' : ∀ c : Fin (n + 7) → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (octagonSubdivision g t₀ π) c →
        IsExactCocycle (octagonSubdivision g t₀ π) c)
    {x : Fin n × Fin 10 → ℕ} (hx : SolvesAll g.matchingEquations x) (hc : IsCompatible x)
    (hoct : x (t₀, octagonType π) ≠ 0)
    (ho : ∀ t, t ≠ t₀ → ∀ m : Fin 10, 7 ≤ m.val → x (t, m) = 0) {χ : ℤ}
    (hχ : g.HasEulerCharacteristic x χ) (hpos : 0 < χ)
    (hlink : ∀ c : Fin n × Fin 4, ∃ d : Fin n × Fin 4,
      g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
        x (d.1, d.2.castLE (by norm_num)) = 0)
    (hnone : ∀ y, IsExtremeSolution g.matchingEquations y → (∀ i, y i ≠ 0 → x i ≠ 0) →
      ¬IsCrushingSphere g y) :
    ∃ z, IsExtremeSolution (octagonSubdivision g t₀ π).matchingEquations z ∧
      IsCrushingSphere (octagonSubdivision g t₀ π) z ∧
      (∀ i, z i ≠ 0 → octagonCoordinates t₀ π x i ≠ 0) ∧
      ∀ k : Fin 8, 4 ≤ k.val → squareTypes z (octagonCellIndex t₀ k) ≠ none := by
  have hxm : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0 := fun m hm hne =>
    (hc t₀ m (octagonType π) hm (by simp [IsMiddleType, octagonType]; omega) hne).resolve_right
      hoct
  obtain ⟨μ, hμ⟩ := hs
  obtain ⟨μ', hμ'⟩ := hasSigns_octagonSubdivision g (t₀ := t₀) (π := π) ⟨μ, hμ⟩
  obtain ⟨z, hz, hsupp, hcrush⟩ := exists_extreme_crushingSphere
    (hasNoReversedEdge_of_isSigning hμ') ⟨μ', hμ'⟩ hex'
    (solvesAll_octagonCoordinates g hxm hx) (isCompatible_octagonCoordinates hc)
    (octagonCount_octagonCoordinates ho) (hasEulerCharacteristic_octagonCoordinates g hxm hx hχ)
    hpos (exists_corner_octagonCoordinates g hlink)
  have h0 : ∀ k m, octagonTerms k m = ∅ → z (octagonCellIndex t₀ k, m) = 0 := fun k m h =>
    by_contra fun e => hsupp _ e (by simp [octagonCoordinates_octagonCellIndex, h])
  obtain ⟨y, hy, hym, rfl⟩ := exists_eq_octagonCoordinates g hcrush.solves h0
  have hsupp0 : ∀ i, y i ≠ 0 → x i ≠ 0 := by
    rintro ⟨t, m⟩ e
    by_cases ht : t = t₀
    · subst ht
      by_cases hm : 4 ≤ m.val
      · obtain rfl : m = octagonType π := by_contra fun h => e (hym m hm h)
        exact hoct
      · obtain ⟨c, hc⟩ : ∃ c, cutType π c = m :=
          ⟨(π⁻¹ ⟨m, by omega⟩).castLE (by norm_num), by simp [cutType]⟩
        subst hc
        simpa [octagonCoordinates_octagonCellIndex, octagonTerms_octagonSource] using
          hsupp (octagonCellIndex t (octagonSource c).1, (octagonSource c).2)
            (by simpa [octagonCoordinates_octagonCellIndex, octagonTerms_octagonSource] using e)
    · simpa [octagonCoordinates_castAdd ht] using
        hsupp (Fin.castAdd 7 t, m) (by simpa [octagonCoordinates_castAdd ht] using e)
  refine ⟨_, hz, hcrush, hsupp, fun k hk => ?_⟩
  obtain ⟨j, hj⟩ := octagonTerms_square k hk
  rw [ne_eq, squareTypes_eq_none_iff]
  intro hnoSquare
  have hy4 : y (t₀, octagonType π) = 0 := by
    simpa [octagonCoordinates_octagonCellIndex, hj, cutType] using hnoSquare j
  -- then the sphere lives on the gluing
  have hyc : IsCompatible y := isCompatible_of_support_subset hc hsupp0
  have hym' : ∀ m : Fin 10, 4 ≤ m.val → y (t₀, m) = 0 := fun m hm =>
    if h : m = octagonType π then h ▸ hy4 else hym m hm h
  have hyo : octagonCount y = 0 := by
    have h : ∀ (t : Fin n) (m : Fin 10), 7 ≤ m.val → y (t, m) = 0 := fun t m hm => by
      by_cases ht : t = t₀
      · exact ht ▸ hym' m (by omega)
      · exact by_contra fun e => hsupp0 _ e (ho t ht m hm)
    simp [octagonCount, h _ 7 (by decide), h _ 8 (by decide), h _ 9 (by decide)]
  obtain ⟨χ', hχ'⟩ := g.exists_hasEulerCharacteristic
    ((solvesAll_matchingEquations_iff g y).1 hy)
  have h2 := (hasEulerCharacteristic_octagonCoordinates g hym hy hχ').unique _ hcrush.euler
  have hylink : ∀ c : Fin n × Fin 4, ∃ d : Fin n × Fin 4,
      g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
        y (d.1, d.2.castLE (by norm_num)) = 0 := fun c => by
    obtain ⟨d, hd, hd0⟩ := hlink c
    exact ⟨d, hd, by_contra fun e => hsupp0 _ e hd0⟩
  obtain ⟨w, hw, hwy, hwc⟩ := exists_extreme_crushingSphere (hasNoReversedEdge_of_isSigning hμ)
    ⟨μ, hμ⟩ hex hy hyc hyo hχ' (by omega) hylink
  exact hnone w hw (fun i e => hsupp0 i (hwy i e)) hwc

end NormalSurfaces
