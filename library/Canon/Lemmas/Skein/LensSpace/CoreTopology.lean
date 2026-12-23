/-
Topology of the cores of a presentation of a lens space.
-/
import Canon.Lemmas.Skein.LensSpace.Cover

/-!
# The cores of a presentation of a lens space are closed and nowhere dense

Let `π` present the oriented manifold `M` as the lens space `L(p, q)` (`Skein.Lens.IsCover`).
The manifold `M` is compact, of dimension three, and its two cores, the images of the circles
`w = 0` and `z = 0` of the sphere, are compact and have empty interior; when `M` is Hausdorff
they are closed, so that their complements are open subsets of `M`.

## Main results

* `Skein.Lens.IsCover.finrank_eq`, `Skein.Lens.IsCover.compactSpace`.
* `Skein.Lens.IsCover.isCompact_coreA`, `Skein.Lens.IsCover.isClosed_coreA`,
  `Skein.Lens.IsCover.interior_coreA` and the same for the second core;
  `Skein.Lens.IsCover.interior_coreA_union_coreB`.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### The two circles of the sphere -/

/-- The first complex coordinate is a continuous function on the sphere. -/
theorem continuous_fstC_coe :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      fstC (x : EuclideanSpace ℝ (Fin 4)) := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      Complex.equivRealProdCLM.symm (v 0, v 1) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))
  exact h.comp continuous_subtype_val

/-- The second complex coordinate is a continuous function on the sphere. -/
theorem continuous_sndC_coe :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      sndC (x : EuclideanSpace ℝ (Fin 4)) := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      Complex.equivRealProdCLM.symm (v 2, v 3) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 2).prodMk (PiLp.continuous_apply 2 _ 3))
  exact h.comp continuous_subtype_val

/-- The circle `w = 0` of the sphere is compact. -/
theorem isCompact_setOf_sndC_eq_zero :
    IsCompact {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      sndC (x : EuclideanSpace ℝ (Fin 4)) = 0} :=
  (isClosed_eq continuous_sndC_coe continuous_const).isCompact

/-- The circle `z = 0` of the sphere is compact. -/
theorem isCompact_setOf_fstC_eq_zero :
    IsCompact {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      fstC (x : EuclideanSpace ℝ (Fin 4)) = 0} :=
  (isClosed_eq continuous_fstC_coe continuous_const).isCompact

/-- Every neighbourhood of a point of the sphere contains a point off the circle `w = 0`. -/
theorem exists_mem_sndC_ne_zero {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hV : IsOpen V) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ V) :
    ∃ y ∈ V, sndC (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  by_cases hx0 : sndC (x : EuclideanSpace ℝ (Fin 4)) = 0
  · have hz : fstC (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
      intro h0
      have hn := norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [h0, hx0, norm_zero, mem_sphere_zero_iff_norm.1 x.2] at hn
      norm_num at hn
    have hne : ∀ t : ℝ, vec (fstC (x : EuclideanSpace ℝ (Fin 4))) (t : ℂ) ≠ 0 :=
      fun t => vec_ne_zero_of_left hz _
    have hc : Continuous fun t : ℝ =>
        RP3.unitize (vec (fstC (x : EuclideanSpace ℝ (Fin 4))) (t : ℂ)) :=
      (RP3.contMDiff_unitize_comp (J := 𝓘(ℝ, ℝ))
        (contDiff_vec contDiff_const Complex.ofRealCLM.contDiff).contMDiff hne).continuous
    have h0 : RP3.unitize (vec (fstC (x : EuclideanSpace ℝ (Fin 4))) ((0 : ℝ) : ℂ)) = x := by
      rw [Complex.ofReal_zero, ← hx0, vec_fstC_sndC, RP3.unitize_coe]
    have hopen : IsOpen ((fun t : ℝ =>
        RP3.unitize (vec (fstC (x : EuclideanSpace ℝ (Fin 4))) (t : ℂ))) ⁻¹' V) :=
      hV.preimage hc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by rw [mem_preimage, h0]; exact hx)
    have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨_, hball hmem, ?_⟩
    rw [RP3.coe_unitize (hne _), sndC_smul, sndC_vec]
    refine mul_ne_zero ?_ ?_
    · exact Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (hne _)))
    · exact Complex.ofReal_ne_zero.2 (by positivity)
  · exact ⟨x, hx, hx0⟩

/-- Every neighbourhood of a point of the sphere contains a point off the circle `z = 0`. -/
theorem exists_mem_fstC_ne_zero {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hV : IsOpen V) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ V) :
    ∃ y ∈ V, fstC (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  by_cases hx0 : fstC (x : EuclideanSpace ℝ (Fin 4)) = 0
  · have hw : sndC (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
      intro h0
      have hn := norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [h0, hx0, norm_zero, mem_sphere_zero_iff_norm.1 x.2] at hn
      norm_num at hn
    have hne : ∀ t : ℝ, vec (t : ℂ) (sndC (x : EuclideanSpace ℝ (Fin 4))) ≠ 0 := fun t h0 => by
      have h1 := congrArg sndC h0
      rw [sndC_vec] at h1
      exact hw (h1.trans (Complex.ext (by simp [sndC]) (by simp [sndC])))
    have hc : Continuous fun t : ℝ =>
        RP3.unitize (vec (t : ℂ) (sndC (x : EuclideanSpace ℝ (Fin 4)))) :=
      (RP3.contMDiff_unitize_comp (J := 𝓘(ℝ, ℝ))
        (contDiff_vec Complex.ofRealCLM.contDiff contDiff_const).contMDiff hne).continuous
    have h0 : RP3.unitize (vec ((0 : ℝ) : ℂ) (sndC (x : EuclideanSpace ℝ (Fin 4)))) = x := by
      rw [Complex.ofReal_zero, ← hx0, vec_fstC_sndC, RP3.unitize_coe]
    have hopen : IsOpen ((fun t : ℝ =>
        RP3.unitize (vec (t : ℂ) (sndC (x : EuclideanSpace ℝ (Fin 4))))) ⁻¹' V) :=
      hV.preimage hc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by rw [mem_preimage, h0]; exact hx)
    have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨_, hball hmem, ?_⟩
    rw [RP3.coe_unitize (hne _), fstC_smul, fstC_vec]
    refine mul_ne_zero ?_ ?_
    · exact Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (hne _)))
    · exact Complex.ofReal_ne_zero.2 (by positivity)
  · exact ⟨x, hx, hx0⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A presentation of a lens space is continuous. -/
theorem continuous (h : IsCover p q o π) : Continuous π :=
  h.contMDiff.continuous

/-- A manifold presented as a lens space has dimension three. -/
theorem finrank_eq (h : IsCover p q o π) : Module.finrank ℝ E = 3 := by
  obtain ⟨B, -, -⟩ := h.preserves (RP3.unitize 0)
  have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
  rw [← B'.finrank_eq, finrank_euclideanSpace_fin]

/-- A manifold presented as a lens space is compact. -/
theorem compactSpace (h : IsCover p q o π) : CompactSpace M :=
  h.surjective.compactSpace h.continuous

/-- The first core of a presentation of a lens space is compact. -/
theorem isCompact_coreA (h : IsCover p q o π) : IsCompact (coreA π) :=
  isCompact_setOf_sndC_eq_zero.image h.continuous

/-- The second core of a presentation of a lens space is compact. -/
theorem isCompact_coreB (h : IsCover p q o π) : IsCompact (coreB π) :=
  isCompact_setOf_fstC_eq_zero.image h.continuous

/-- The first core of a presentation of a Hausdorff manifold as a lens space is closed. -/
theorem isClosed_coreA [T2Space M] (h : IsCover p q o π) : IsClosed (coreA π) :=
  h.isCompact_coreA.isClosed

/-- The second core of a presentation of a Hausdorff manifold as a lens space is closed. -/
theorem isClosed_coreB [T2Space M] (h : IsCover p q o π) : IsClosed (coreB π) :=
  h.isCompact_coreB.isClosed

/-- The first core of a presentation of a lens space has empty interior. -/
theorem interior_coreA (h : IsCover p q o π) : interior (coreA π) = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨x, rfl⟩ := h.surjective y
  obtain ⟨x', hx', hx'0⟩ := exists_mem_sndC_ne_zero (isOpen_interior.preimage h.continuous)
    (show x ∈ π ⁻¹' interior (coreA π) from hy)
  exact hx'0 ((h.mem_coreA_iff x').1 (interior_subset hx'))

/-- The second core of a presentation of a lens space has empty interior. -/
theorem interior_coreB (h : IsCover p q o π) : interior (coreB π) = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨x, rfl⟩ := h.surjective y
  obtain ⟨x', hx', hx'0⟩ := exists_mem_fstC_ne_zero (isOpen_interior.preimage h.continuous)
    (show x ∈ π ⁻¹' interior (coreB π) from hy)
  exact hx'0 ((h.mem_coreB_iff x').1 (interior_subset hx'))

/-- The union of the two cores of a presentation of a Hausdorff manifold as a lens space has
empty interior. -/
theorem interior_coreA_union_coreB [T2Space M] (h : IsCover p q o π) :
    interior (coreA π ∪ coreB π) = ∅ :=
  interior_union_isClosed_of_interior_empty h.isClosed_coreA h.interior_coreB |>.trans
    h.interior_coreA

end IsCover

end Skein.Lens
