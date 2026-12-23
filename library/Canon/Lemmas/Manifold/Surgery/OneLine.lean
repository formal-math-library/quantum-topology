/-
A single line is not the result of a surgery on two lines along a framed zero-sphere with one
foot on each line.
-/
import Canon.Manifold.Surgery
import Canon.Lemmas.Manifold.Surgery.TwoLines
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.DiscreteSubset

/-!
# One line is not two lines reconnected

A surgery on two lines `ℝ¹ ⊔ ℝ¹` along a framed `0`-sphere whose core consists of the two
origins removes the origins, which leaves four rays, and joins them through a handle `D¹ × S⁰`,
whose belt sphere has at most two points.  A single line is not the result: a line minus two
points has only three pieces, and the identification of the complement of the belt sphere with
the four rays would be a continuous map of three connected pieces onto four rays.
-/

open scoped Manifold Topology ContDiff
open Module Metric Set

noncomputable section

namespace Manifold

/-- A single line is not the result of a surgery on two lines along a framed `0`-sphere whose
core consists of the origins of the two lines. -/
theorem FramedSphere.Embedding.not_isSurgery_line_of_core_eq
    (S : FramedSphere.Embedding ((Orientation.euclidean 1).sum (Orientation.euclidean 1)) 0 1)
    (hcore : S.core = {z | twoLinesCoord z = 0})
    (o' : Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1))) : ¬ S.IsSurgery o' := by
  rintro ⟨i, B, ⟨g, -, -, -, hB, -⟩, hi, -, -, himg⟩
  have hext : ∀ y y' : EuclideanSpace ℝ (Fin 1), y 0 = y' 0 → y = y' := fun y y' h => by
    ext j
    rw [Fin.fin_one_eq_zero j]
    exact h
  -- the belt sphere consists of the two points `P` and `Q`
  have hBmem : ∀ y, y ∈ B ↔ y = g (0, sphereZeroPos) ∨ y = g (0, sphereZeroNeg) := by
    intro y
    rw [hB]
    constructor
    · rintro ⟨⟨x, u⟩, ⟨hx, -⟩, rfl⟩
      obtain rfl : x = 0 := hx
      rcases coe_sphere_zero_apply_eq_one_or u with h | h
      · left
        rw [sphere_zero_ext (x := u) (y := sphereZeroPos) (by rw [h, coe_sphereZeroPos_apply])]
      · right
        rw [sphere_zero_ext (x := u) (y := sphereZeroNeg) (by rw [h, coe_sphereZeroNeg_apply])]
    · rintro (rfl | rfl)
      · exact ⟨(0, sphereZeroPos), ⟨rfl, mem_univ _⟩, rfl⟩
      · exact ⟨(0, sphereZeroNeg), ⟨rfl, mem_univ _⟩, rfl⟩
  -- a function on the two lines that separates the four rays
  let c : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) → ℝ := fun z =>
    twoLinesCoord z / |twoLinesCoord z| + Sum.elim (fun _ => 0) (fun _ => 3) z
  have hc : ContinuousOn c S.coreᶜ := by
    intro z hz
    have hz0 : twoLinesCoord z ≠ 0 := by
      rw [hcore] at hz
      exact hz
    refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
    · exact continuous_twoLinesCoord.continuousAt.div
        (continuous_abs.continuousAt.comp continuous_twoLinesCoord.continuousAt)
        (abs_ne_zero.2 hz0)
    · exact (Continuous.sumElim continuous_const continuous_const).continuousAt
  have hT : MapsTo c S.coreᶜ ({-1, 1, 2, 4} : Set ℝ) := by
    intro z hz
    have hz0 : twoLinesCoord z ≠ 0 := by
      rw [hcore] at hz
      exact hz
    have h1 : twoLinesCoord z / |twoLinesCoord z| = 1 ∨
        twoLinesCoord z / |twoLinesCoord z| = -1 := by
      rcases lt_or_gt_of_ne hz0 with h | h
      · right
        rw [abs_of_neg h, div_neg, div_self hz0]
      · left
        rw [abs_of_pos h, div_self hz0]
    rcases z with t | t <;> rcases h1 with h | h <;> simp only [c, h, Sum.elim_inl, Sum.elim_inr]
      <;> norm_num
  have hdisc : IsDiscrete ({-1, 1, 2, 4} : Set ℝ) :=
    isDiscrete_iff_discreteTopology.2 inferInstance
  -- on a convex piece of the line that avoids the belt sphere the function is constant
  have hconst : ∀ K : Set ℝ, Convex ℝ K → (g (0, sphereZeroPos)) 0 ∉ K →
      (g (0, sphereZeroNeg)) 0 ∉ K → ∀ y y' : EuclideanSpace ℝ (Fin 1), y 0 ∈ K → y' 0 ∈ K →
        c (i y) = c (i y') := by
    intro K hK hP hQ y y' hy hy'
    have hA : IsPreconnected
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ⁻¹' K) :=
      (hK.linear_preimage
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap
        ).isPreconnected
    have hAB : (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ⁻¹' K ⊆
        Bᶜ := by
      intro x hx hxB
      rcases (hBmem x).1 hxB with rfl | rfl
      · exact hP hx
      · exact hQ hx
    have hmaps : MapsTo i
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ⁻¹' K)
        S.coreᶜ := fun x hx => by
      rw [← himg]
      exact mem_image_of_mem i (hAB hx)
    exact hA.constant_of_mapsTo hdisc (f := c ∘ i) (hc.comp ((IsLocalDiffeomorphOn.contMDiffOn hi).continuousOn.mono hAB) hmaps)
      (fun x hx => hT (hmaps hx)) hy hy'
  -- the four rays are reached from the complement of the belt sphere
  have hreach : ∀ z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1),
      twoLinesCoord z ≠ 0 → ∃ y ∈ Bᶜ, i y = z := by
    intro z hz
    have hz' : z ∈ i '' Bᶜ := by
      rw [himg, hcore]
      exact hz
    exact hz'
  let z : Fin 4 → EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) :=
    ![Sum.inl (EuclideanSpace.single 0 1), Sum.inl (EuclideanSpace.single 0 (-1)),
      Sum.inr (EuclideanSpace.single 0 1), Sum.inr (EuclideanSpace.single 0 (-1))]
  have hz : ∀ j, twoLinesCoord (z j) ≠ 0 := by
    intro j
    fin_cases j <;> simp [z, twoLinesCoord]
  have hcz : ∀ j, c (z j) = (![1, -1, 4, 2] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j <;> simp [z, c, twoLinesCoord] <;> norm_num
  choose y hyB hy using fun j => hreach (z j) (hz j)
  -- the line minus the belt sphere has three pieces
  set a := min ((g (0, sphereZeroPos)) 0) ((g (0, sphereZeroNeg)) 0) with ha
  set b := max ((g (0, sphereZeroPos)) 0) ((g (0, sphereZeroNeg)) 0) with hb
  have hPab : (g (0, sphereZeroPos)) 0 = a ∨ (g (0, sphereZeroPos)) 0 = b := by
    rcases le_total ((g (0, sphereZeroPos)) 0) ((g (0, sphereZeroNeg)) 0) with h | h
    · left
      rw [ha, min_eq_left h]
    · right
      rw [hb, max_eq_left h]
  have hQab : (g (0, sphereZeroNeg)) 0 = a ∨ (g (0, sphereZeroNeg)) 0 = b := by
    rcases le_total ((g (0, sphereZeroPos)) 0) ((g (0, sphereZeroNeg)) 0) with h | h
    · right
      rw [hb, max_eq_right h]
    · left
      rw [ha, min_eq_right h]
  have hab : a ≤ b := min_le_max
  have hya : ∀ j, (y j) 0 ≠ a := by
    intro j h
    refine hyB j ((hBmem (y j)).2 ?_)
    rcases min_choice ((g (0, sphereZeroPos)) 0) ((g (0, sphereZeroNeg)) 0) with h' | h'
    · left
      exact hext _ _ (h.trans (ha.trans h'))
    · right
      exact hext _ _ (h.trans (ha.trans h'))
  have hyb : ∀ j, (y j) 0 ≠ b := by
    intro j h
    refine hyB j ((hBmem (y j)).2 ?_)
    rcases max_choice ((g (0, sphereZeroPos)) 0) ((g (0, sphereZeroNeg)) 0) with h' | h'
    · left
      exact hext _ _ (h.trans (hb.trans h'))
    · right
      exact hext _ _ (h.trans (hb.trans h'))
  let K : Fin 3 → Set ℝ := ![Iio a, Ioo a b, Ioi b]
  have hK : ∀ p, Convex ℝ (K p) ∧ (g (0, sphereZeroPos)) 0 ∉ K p ∧
      (g (0, sphereZeroNeg)) 0 ∉ K p := by
    intro p
    fin_cases p
    · refine ⟨convex_Iio a, ?_, ?_⟩
      · rcases hPab with h | h <;> simp [K, h, hab]
      · rcases hQab with h | h <;> simp [K, h, hab]
    · refine ⟨convex_Ioo a b, ?_, ?_⟩
      · rcases hPab with h | h <;> simp [K, h]
      · rcases hQab with h | h <;> simp [K, h]
    · refine ⟨convex_Ioi b, ?_, ?_⟩
      · rcases hPab with h | h <;> simp [K, h, hab]
      · rcases hQab with h | h <;> simp [K, h, hab]
  have hpiece : ∀ j, ∃ p, (y j) 0 ∈ K p := by
    intro j
    rcases lt_or_gt_of_ne (hya j) with h | h
    · exact ⟨0, h⟩
    · rcases lt_or_gt_of_ne (hyb j) with h' | h'
      · exact ⟨1, h, h'⟩
      · exact ⟨2, h'⟩
  choose p hp using hpiece
  obtain ⟨j, j', hne, hpp⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp)
  have hval := hconst (K (p j)) (hK (p j)).1 (hK (p j)).2.1 (hK (p j)).2.2 (y j) (y j') (hp j)
    (hpp ▸ hp j')
  rw [hy j, hy j', hcz, hcz] at hval
  fin_cases j <;> fin_cases j' <;> simp at hne hval <;> norm_num at hval

end Manifold
