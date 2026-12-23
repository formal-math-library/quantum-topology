/-
Components of the pieces of a cut disc.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundRegions
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle

/-!
# Pieces of a cut disc

The components of a disjoint union of connected open sets are these sets, and a convex piece of the
plane is an open disc.

## Main results

* `Published3.connectedComponentIn_eq_of_partition`: components of a disjoint union.
* `Published3.nonempty_homeomorph_preimage`: convex pieces of a subset of the plane.
* `Published3.discInterior_spec`: the inside of the closed unit disc.
* `Published3.diameter`, `Published3.radius`, `Published3.chord`: paths in it.
-/

open Set Metric

namespace Published3

/-- The components of a disjoint union of preconnected open sets are these sets. -/
theorem connectedComponentIn_eq_of_partition {X κ : Type*} [TopologicalSpace X] {U : Set X}
    {V : κ → Set X} (ho : ∀ k, IsOpen (V k)) (hc : ∀ k, IsPreconnected (V k))
    (hd : Pairwise fun j k => Disjoint (V j) (V k)) (hU : U = ⋃ k, V k) {k : κ} {x : X}
    (hx : x ∈ V k) : connectedComponentIn U x = V k := by
  have hk : V k ⊆ U := hU ▸ subset_iUnion V k
  refine Subset.antisymm ?_ ((hc k).subset_connectedComponentIn hx hk)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho k)
    (isOpen_biUnion fun j (_ : j ∈ {j | j ≠ k}) => ho j) ?_ (fun y hy => ?_)
    ⟨x, mem_connectedComponentIn (hk hx), hx⟩
  · exact disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hU ▸ connectedComponentIn_subset _ _ hy)
    by_cases h : j = k
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_biUnion h hj)

/-- An open bounded convex piece of a subset of the plane is an open disc. -/
theorem nonempty_homeomorph_preimage {S V : Set ℂ} (hV : V ⊆ S) (ho : IsOpen V) (hc : Convex ℝ V)
    (hne : V.Nonempty) (hb : Bornology.IsBounded V) :
    Nonempty ((Subtype.val ⁻¹' V : Set S) ≃ₜ ℂ) := by
  obtain ⟨e⟩ := FloerAnalysis.HS.nonempty_homeomorph_ball_of_convex ho hc hne hb
  have h : Subtype.val '' (Subtype.val ⁻¹' V : Set S) = V := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hV]
  exact ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)).trans
    (e.trans Homeomorph.unitBall.symm)⟩

/-- A preconnected piece of a subset stays preconnected in the subspace. -/
theorem isPreconnected_preimage {X : Type*} [TopologicalSpace X] {S V : Set X} (hV : V ⊆ S)
    (hc : IsPreconnected V) : IsPreconnected (Subtype.val ⁻¹' V : Set S) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hV]

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-- The inside of the closed unit disc is connected and homeomorphic to the plane. -/
theorem discInterior_spec :
    IsPreconnected (TopManifold.boundary 2 Disc)ᶜ ∧
      Nonempty (((TopManifold.boundary 2 Disc)ᶜ : Set _) ≃ₜ ℂ) := by
  have h : (TopManifold.boundary 2 Disc)ᶜ = Subtype.val ⁻¹' ball (0 : ℂ) 1 := by
    rw [TopManifold.boundary_complexClosedBall]
    ext z
    have := mem_closedBall_zero_iff.1 z.2
    simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_ball_zero_iff]
    exact ⟨fun h => lt_of_le_of_ne this h, fun h => h.ne⟩
  rw [h]
  exact ⟨isPreconnected_preimage ball_subset_closedBall (convex_ball 0 1).isPreconnected,
    nonempty_homeomorph_preimage ball_subset_closedBall isOpen_ball (convex_ball 0 1)
      ⟨0, mem_ball_self one_pos⟩ isBounded_ball⟩

/-- The point `r u` of the disc, for `r` in `[-1, 1]` and a direction `u`. -/
theorem mul_mem_disc (u : Circle) {r : ℝ} (hr : |r| ≤ 1) : (r : ℂ) * u ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
  exact hr

/-- The diameter of the disc in the direction `u`. -/
noncomputable def diameter (u : Circle) : C(unitInterval, Disc) where
  toFun t := ⟨((2 * t - 1 : ℝ) : ℂ) * u,
    mul_mem_disc u (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩
  continuous_toFun := by fun_prop

/-- The radius of the disc in the direction `u`. -/
noncomputable def radius (u : Circle) : C(unitInterval, Disc) where
  toFun t := ⟨((t : ℝ) : ℂ) * u, mul_mem_disc u (abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩)⟩
  continuous_toFun := by fun_prop

/-- A diameter is on the circle in its ends. -/
theorem diameter_mem_boundary_iff (u : Circle) (t : unitInterval) :
    diameter u t ∈ TopManifold.boundary 2 Disc ↔ t = 0 ∨ t = 1 := by
  rw [TopManifold.boundary_complexClosedBall]
  change ‖((2 * t - 1 : ℝ) : ℂ) * u‖ = 1 ↔ _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_eq one_pos.le]
  constructor
  · rintro (h | h)
    · exact Or.inr (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))
    · exact Or.inl (Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith))
  · rintro (rfl | rfl)
    · exact Or.inr (by norm_num)
    · exact Or.inl (by norm_num)

/-- A diameter is a simple path. -/
theorem diameter_injective (u : Circle) : Function.Injective (diameter u) := fun s t hst => by
  have h1 : ((2 * s - 1 : ℝ) : ℂ) * u = ((2 * t - 1 : ℝ) : ℂ) * u := congrArg Subtype.val hst
  have h2 := Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero u) h1)
  exact Subtype.ext (by linarith)

/-- A radius is a simple path. -/
theorem radius_injective (u : Circle) : Function.Injective (radius u) := fun s t hst => by
  have h1 : ((s : ℝ) : ℂ) * u = ((t : ℝ) : ℂ) * u := congrArg Subtype.val hst
  exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero u) h1))

/-- Half the length of the chord at the height `h`, squared. -/
theorem sq_sqrt_one_sub_sq (h : Ioo (-1 : ℝ) 1) :
    0 < √(1 - (h : ℝ) ^ 2) ∧ √(1 - (h : ℝ) ^ 2) ^ 2 = 1 - (h : ℝ) ^ 2 := by
  have h1 : 0 < 1 - (h : ℝ) ^ 2 := by nlinarith [h.2.1, h.2.2]
  exact ⟨Real.sqrt_pos.2 h1, Real.sq_sqrt h1.le⟩

/-- The horizontal chord of the disc at the height `h`. -/
noncomputable def chord (h : Ioo (-1 : ℝ) 1) : C(unitInterval, Disc) where
  toFun t := ⟨⟨(2 * t - 1) * √(1 - h ^ 2), h⟩, by
    have ht : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    nlinarith [sq_sqrt_one_sub_sq h, h.2.1, h.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun t : unitInterval => ((2 * (t : ℝ) - 1) * √(1 - (h : ℝ) ^ 2), (h : ℝ)))
      (by fun_prop)

/-- A chord is on the circle in its ends. -/
theorem chord_mem_boundary_iff (h : Ioo (-1 : ℝ) 1) (t : unitInterval) :
    chord h t ∈ TopManifold.boundary 2 Disc ↔ t = 0 ∨ t = 1 := by
  obtain ⟨h0, hs⟩ := sq_sqrt_one_sub_sq h
  rw [TopManifold.boundary_complexClosedBall]
  change ‖(⟨(2 * t - 1) * √(1 - h ^ 2), h⟩ : ℂ)‖ = 1 ↔ _
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mk]
  have key : (2 * (t : ℝ) - 1) * √(1 - (h : ℝ) ^ 2) * ((2 * t - 1) * √(1 - h ^ 2)) + h * h - 1 =
      4 * t * (t - 1) * √(1 - (h : ℝ) ^ 2) ^ 2 := by
    nlinarith
  constructor
  · intro h1
    rw [h1, sub_self] at key
    rcases mul_eq_zero.1 key.symm with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (Subtype.ext (by simpa using h3))
      · exact Or.inr (Subtype.ext (by simpa [sub_eq_zero] using h3))
    · exact absurd h2 (by positivity)
  · rintro (rfl | rfl) <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at key ⊢ <;> linarith

/-- A point of the disc is on a chord exactly if it has its height. -/
theorem mem_range_chord_iff (h : Ioo (-1 : ℝ) 1) (z : Disc) :
    z ∈ range (chord h) ↔ (z : ℂ).im = h := by
  obtain ⟨h0, hs⟩ := sq_sqrt_one_sub_sq h
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hz
    have h1 : (z : ℂ).re ^ 2 ≤ √(1 - (h : ℝ) ^ 2) ^ 2 := by
      have := mem_closedBall_zero_iff.1 z.2
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        hz] at this
      nlinarith
    obtain ⟨h2, h3⟩ := abs_le.1 (abs_le_of_sq_le_sq h1 h0.le)
    refine ⟨⟨((z : ℂ).re / √(1 - (h : ℝ) ^ 2) + 1) / 2, ?_, ?_⟩,
      Subtype.ext (Complex.ext ?_ hz.symm)⟩
    · have : -1 ≤ (z : ℂ).re / √(1 - (h : ℝ) ^ 2) := by rw [le_div_iff₀ h0]; linarith
      linarith
    · have : (z : ℂ).re / √(1 - (h : ℝ) ^ 2) ≤ 1 := by rw [div_le_one h0]; exact h3
      linarith
    · change (2 * (((z : ℂ).re / √(1 - (h : ℝ) ^ 2) + 1) / 2) - 1) * √(1 - (h : ℝ) ^ 2) = _
      field_simp
      ring

/-- A chord is a simple path. -/
theorem chord_injective (h : Ioo (-1 : ℝ) 1) : Function.Injective (chord h) := fun s t hst => by
  have h1 := mul_right_cancel₀ (sq_sqrt_one_sub_sq h).1.ne'
    (congrArg (fun z : Disc => (z : ℂ).re) hst)
  exact Subtype.ext (by linarith)

end Published3
