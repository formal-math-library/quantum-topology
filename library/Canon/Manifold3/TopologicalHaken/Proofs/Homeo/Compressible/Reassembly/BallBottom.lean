/-
A ball with a marked disc in its sphere is a cylinder over the disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.CylinderPush
import Canon.Lemmas.TopologicalFour.Skyscraper.Pattern.BallCylinder
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall

/-!
# A ball with a disc in its sphere

A plane embedded in the boundary sphere of a closed ball has in it the unit disc, the annulus
between the radii one and two, and leaves a closed rest.  So the ball is a product of the disc and
an interval whose bottom is the disc with its parameter.

## Main results

* `LowDimensionalTopology.exists_ballCylinder_bottom`.
-/

open Set Metric Topology Function
open TopologicalFour.Skyscraper (intervalEnd)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc Cylinder)

/-- The radial coordinates of the annulus between the radii one and two. -/
theorem injective_annulusPoint :
    Injective fun q : Circle × Icc (0 : ℝ) 1 => ((1 + (q.2 : ℝ)) : ℂ) * (q.1 : ℂ) := by
  rintro ⟨z, t⟩ ⟨w, s⟩ h
  have h1 : (1 + (t : ℝ)) = 1 + s := by
    have := congrArg norm h
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.1]),
      Real.norm_of_nonneg (by linarith [s.2.1])] at this
    exact this
  obtain rfl : t = s := Subtype.ext (by linarith)
  refine Prod.ext (Circle.coe_injective (mul_left_cancel₀ ?_ h)) rfl
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  linarith [t.2.1]

/-- **A ball with a plane in its sphere is a cylinder whose bottom is the disc of the plane.** -/
theorem exists_ballCylinder_bottom {B : Type*} [TopologicalSpace B]
    (h : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {p : ℂ → Canon.manifoldBoundary 3 B} (hp : IsOpenEmbedding p) :
    ∃ β : Cylinder ≃ₜ B, ∀ z : Disc, β (z, ⟨0, left_mem_Icc.2 zero_le_one⟩) = p z := by
  classical
  have hS : Canon.manifoldBoundary 3 B =
      {x | ‖(h x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    ext x
    rw [← h.injective.mem_set_image, Canon.image_manifoldBoundary,
      Canon.mem_manifoldBoundary_closedBall_iff]
    rfl
  have : CompactSpace B := h.symm.compactSpace
  have : T2Space B := h.symm.t2Space
  let q : ℂ → B := fun w => (p w : B)
  have hq : Continuous q := continuous_subtype_val.comp hp.continuous
  have hqi : Injective q := Subtype.val_injective.comp hp.injective
  let e : C(Circle × Icc (0 : ℝ) 1, B) :=
    ⟨fun r => q (((1 + (r.2 : ℝ)) : ℂ) * (r.1 : ℂ)), hq.comp (by fun_prop)⟩
  have hnorm : ∀ r : Circle × Icc (0 : ℝ) 1, ‖((1 + (r.2 : ℝ)) : ℂ) * (r.1 : ℂ)‖ = 1 + r.2 :=
    fun r => by
      rw [norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [r.2.2.1])]
  have hann : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∃ r, e r = q w := fun w h1 h2 => by
    refine ⟨(⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩,
      ⟨‖w‖ - 1, by linarith, by linarith⟩), congrArg q ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
    · show ((1 + (‖w‖ - 1 : ℝ)) : ℂ) * (w / (‖w‖ : ℂ)) = w
      push_cast
      rw [add_sub_cancel, mul_div_cancel₀]
      exact_mod_cast (by linarith : ‖w‖ ≠ 0)
  let D : Bool → Set B := fun b =>
    bif b then Canon.manifoldBoundary 3 B \ q '' ball 0 2 else q '' closedBall 0 1
  have hD : ∀ b, IsClosed (D b) := by
    rintro (_ | _)
    · exact ((isCompact_closedBall 0 1).image hq).isClosed
    · show IsClosed (Canon.manifoldBoundary 3 B \ q '' ball 0 2)
      rw [show Canon.manifoldBoundary 3 B \ q '' ball 0 2 =
          Subtype.val '' (p '' ball 0 2)ᶜ by
        ext x
        constructor
        · rintro ⟨hx, hn⟩
          exact ⟨⟨x, hx⟩, fun ⟨w, hw, e⟩ => hn ⟨w, hw, congrArg Subtype.val e⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2, fun ⟨w, hw, e⟩ => hy ⟨w, hw, Subtype.ext e⟩⟩]
      exact Canon.isClosed_manifoldBoundary.isClosedMap_subtype_val _
        (hp.isOpenMap _ isOpen_ball).isClosed_compl
  have hmem : ∀ w, q w ∈ Canon.manifoldBoundary 3 B := fun w => (p w).2
  obtain ⟨ψ, hψe, hψD⟩ := TopologicalFour.Skyscraper.exists_homeomorph_ballCylinder h e
    (hqi.comp injective_annulusPoint) hD
    (disjoint_left.2 fun x hx hx' => by
      obtain ⟨w, hw, rfl⟩ := hx
      exact hx'.2 ⟨w, closedBall_subset_ball one_lt_two hw, rfl⟩)
    (by
      rw [← hS]
      refine Subset.antisymm (union_subset (union_subset ?_ sdiff_subset) ?_) fun x hx => ?_
      · rintro _ ⟨w, -, rfl⟩
        exact hmem w
      · rintro _ ⟨r, rfl⟩
        exact hmem _
      · by_cases hx2 : x ∈ q '' ball 0 2
        · obtain ⟨w, hw, rfl⟩ := hx2
          rcases le_total ‖w‖ 1 with h1 | h1
          · exact Or.inl (Or.inl ⟨w, mem_closedBall_zero_iff.2 h1, rfl⟩)
          · exact Or.inr (hann w h1 (mem_ball_zero_iff.1 hw).le)
        · exact Or.inl (Or.inr ⟨hx, hx2⟩))
    (by
      rintro (_ | _) <;> ext x
      · constructor
        · rintro ⟨⟨w, hw, rfl⟩, r, hr⟩
          have h1 := hnorm r
          rw [hqi hr] at h1
          refine ⟨r, Subtype.ext (le_antisymm ?_ r.2.2.1), hr⟩
          show (r.2 : ℝ) ≤ 0
          linarith [mem_closedBall_zero_iff.1 hw]
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩, mem_range_self r⟩
          rw [hnorm, show r.2 = intervalEnd false from hr]
          simp [intervalEnd]
      · constructor
        · rintro ⟨⟨-, hn⟩, r, rfl⟩
          refine ⟨r, Subtype.ext (le_antisymm r.2.2.2 (not_lt.1 fun hlt => hn ⟨_, ?_, rfl⟩)), rfl⟩
          rw [mem_ball_zero_iff, hnorm]
          have : (r.2 : ℝ) < 1 := hlt
          linarith
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨hmem _, fun ⟨w, hw, hw'⟩ => ?_⟩, mem_range_self r⟩
          have h1 := hnorm r
          rw [← hqi hw', show r.2 = intervalEnd true from hr] at h1
          rw [mem_ball_zero_iff, h1] at hw
          simp [intervalEnd] at hw
          linarith)
    (by
      rintro (_ | _)
      · refine ⟨q 0, ⟨0, mem_closedBall_self zero_le_one, rfl⟩, fun ⟨r, hr⟩ => ?_⟩
        have h1 := hnorm r
        rw [hqi hr, norm_zero] at h1
        linarith [r.2.2.1]
      · refine ⟨q 3, ⟨hmem _, fun ⟨w, hw, hw'⟩ => ?_⟩, fun ⟨r, hr⟩ => ?_⟩
        · rw [hqi hw', mem_ball_zero_iff] at hw
          norm_num at hw
        · have h1 := hnorm r
          rw [hqi hr] at h1
          norm_num at h1
          linarith [r.2.2.2])
  -- the parameter of the bottom
  have hbot : ∀ z : Disc, (ψ (q z)).2 = intervalEnd false := fun z => by
    have h1 : ψ (q z) ∈ ψ '' D false := mem_image_of_mem ψ ⟨z, z.2, rfl⟩
    rw [hψD] at h1
    exact h1
  have hzero : intervalEnd false = (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) := rfl
  let g : Disc → Disc := fun z => (ψ (q z)).1
  have hgc : Continuous g :=
    continuous_fst.comp (ψ.continuous.comp (hq.comp continuous_subtype_val))
  have hg : Bijective g := by
    refine ⟨fun z w hzw => Subtype.ext (hqi (ψ.injective (Prod.ext hzw ?_))), fun w => ?_⟩
    · rw [hbot, hbot]
    · have h1 : ((w, intervalEnd false) : Cylinder) ∈ ψ '' D false := by
        rw [hψD]
        rfl
      obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := h1
      exact ⟨⟨z, hz⟩, congrArg Prod.fst hzw⟩
  let G : Disc ≃ₜ Disc := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
  refine ⟨(G.prodCongr (Homeomorph.refl _)).trans ψ.symm, fun z => ?_⟩
  show ψ.symm (g z, _) = q z
  rw [Homeomorph.symm_apply_eq]
  exact Prod.ext rfl ((hbot z).trans hzero).symm

end LowDimensionalTopology

end
