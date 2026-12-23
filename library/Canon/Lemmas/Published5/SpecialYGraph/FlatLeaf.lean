/-
The core of a flat leaf of a Y-clasper, with tubes of any framing.
-/
import Canon.Lemmas.Clasper.SeparatedY
import Canon.Lemmas.Published5.SpecialYGraph.TwistedLeaf

/-!
# Knots in the flat leaves of a Y-clasper

The core of a flat leaf is a round circle.  It has a tube of any framing, and the parallel of a tube
of framing `0` can be taken in the leaf.

* `Published5.SpecialLeaf.exists_flatKnot`: this in a chart of a 3-manifold.
* `Published5.SpecialLeaf.exists_separatedKnot`: the same for the Y-claspers in parallel planes of
  Euclidean space.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {j : ℝ × ℂ → M}

/-- **The flat leaf.**  An orientation preserving embedding of the model space into a 3-manifold
carries the core of each flat leaf to a knot with a tube of any framing `κ`.  This knot touches the
end of the edge and bounds a disc that meets the clasper in this leaf only.  For `κ = 0` the band
between the knot and its parallel lies in the leaf. -/
theorem exists_flatKnot (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hji : Function.Injective j)
    (hjo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o j) (l : Fin 3) (κ : ℤ) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K) (D : Set M),
      (∀ t, K 0 t ∈ j '' (leafPlace l '' stdAnnulus)) ∧ (κ = 0 → ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
        T 0 (t, (s : ℂ)) ∈ j '' (leafPlace l '' stdAnnulus)) ∧
      K 0 0 ∈ j '' (slotRot l '' stdBand) ∧ T.PreservesOrientation o ∧ T.HasFraming 0 κ ∧
      Knot.IsSeifertSurface K D ∧ Surface.IsOfType D 0 1 0 ∧
      D ∩ j '' pieces id ⊆ j '' (leafPlace l '' stdAnnulus) := by
  have hne : ∀ e : ℂ, ‖e‖ = 1 → e ≠ 0 := fun e he => norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have hpow : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ (fun z : ℂ => z ^ κ) e := fun e he => by
    rcases κ with n | n
    · simpa using contDiffAt_id.pow n
    · simp only [zpow_negSucc]
      exact (contDiffAt_id.pow (n + 1)).inv (pow_ne_zero _ (hne e he))
  obtain ⟨K, T, hT, hK, hTo, hfr, hKD, hD⟩ := exists_ribbonKnot (F := j ∘ leafPlace l)
    (V := fun e => -(1 / 4 * e ^ κ)) (κ := κ) (o := o) (hj.comp (contDiff_leafPlace l).contMDiff)
    (hji.comp (injective_leafPlace l))
    (fun p => (hjo _).comp (preservesAt_leafPlace l _) (hj.mdifferentiable (by simp) _)
      ((contDiff_leafPlace l).contMDiff.mdifferentiable (by simp) _))
    (fun e he => (contDiffAt_const.mul (hpow e he)).neg)
    (fun e he => neg_ne_zero.2 (mul_ne_zero (by norm_num) (zpow_ne_zero κ (hne e he))))
    (fun e he => by norm_num [he]) fun e he => by
      rw [neg_mul, neg_neg, mul_assoc, ← zpow_add₀ (hne e he), add_neg_cancel, zpow_zero, mul_one,
        Complex.mem_slitPlane_iff]
      norm_num
  refine ⟨K, T, _, fun t => ?_, fun h0 t s hs => ?_, ?_, hTo, hfr, hKD, hD, ?_⟩
  · refine ⟨_, ⟨_, mem_stdAnnulus_ray (Complex.norm_exp_ofReal_mul_I t) (r := 2) ?_, rfl⟩, ?_⟩
    · norm_num
    · rw [hK, Complex.ofReal_ofNat]
      rfl
  · subst h0
    refine ⟨_, ⟨_, mem_stdAnnulus_ray (Complex.norm_exp_ofReal_mul_I t) (r := 2 - s / 4) ?_, rfl⟩,
      ?_⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rw [hT t s hs, Function.comp_apply, roundTube]
      congr 2
      refine Prod.ext ?_ ?_
      · simp
      · simp
        ring
  · rw [hK, Function.comp_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    refine ⟨_, ⟨(0, 16 / 5), ⟨rfl, ?_, ?_, ?_⟩, rfl⟩, ?_⟩ <;> norm_num [leafPlace, stdFlip]
  · rw [image_comp, ← image_inter hji]
    refine image_mono ?_
    rintro _ ⟨⟨⟨h, ζ⟩, ⟨h0, hζ⟩, rfl⟩, hmem⟩
    obtain rfl : h = 0 := h0
    have hζ' : ‖ζ‖ ≤ 2 := hζ
    rw [← image_id stdAnnulus]
    refine mem_leaf_of_mem_pieces
      (fun p hp => stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp)) rfl
      ((Complex.re_le_norm ζ).trans hζ') (fun h => ?_) hmem
    have h1 : ζ.im = 0 := by
      have h2 := Complex.sq_norm ζ
      have h3 : ζ.re = 2 := h
      rw [Complex.normSq_apply, h3] at h2
      nlinarith [norm_nonneg ζ, mul_self_nonneg ζ.im]
    exact Prod.ext rfl (Complex.ext h h1)

/-- The core of a leaf of the Y-clasper in the plane `x = v` has a tube of any framing. -/
theorem exists_separatedKnot {m : ℕ} (v : Fin m) (l : Fin 3) (κ : ℤ) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K)
      (D : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ t, K 0 t ∈ (separatedY v).leaf l) ∧ (κ = 0 → ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
        T 0 (t, (s : ℂ)) ∈ (separatedY v).leaf l) ∧ K 0 0 ∈ (separatedY v).edge l ∧
      T.PreservesOrientation (Manifold.Orientation.euclidean 3) ∧ T.HasFraming 0 κ ∧
      Knot.IsSeifertSurface K D ∧ Surface.IsOfType D 0 1 0 ∧
      D ∩ (separatedY v).carrier ⊆ (separatedY v).leaf l := by
  have h : (separatedY v).carrier = planePut (v : ℕ) '' pieces id := by
    rw [separatedY, GraphClasper.carrier_map, flatY_carrier, pieces, image_id]
    rfl
  rw [h]
  exact exists_flatKnot (contMDiff_planePut _) (injective_planePut _) (preserves_planePut _) l κ

end Published5.SpecialLeaf
