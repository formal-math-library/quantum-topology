/-
A flow pushing an embedded surface into its interior.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.StableMappingClass.Gluing.DefiningFunction
import Canon.Lemmas.StableMappingClass.Gluing.Homotopy

/-!
# Pushing an embedded surface into itself

Let `e : S → X` be an orientation-preserving closed embedding of compact surfaces whose image
misses the boundary of `X`.  A vector field along which a defining function of the image increases
at unit speed on the image of `∂S`, cut off away from the boundary of `X`, has a flow which for
positive time carries the image of `e` into its interior.

## Main results

* `StableMappingClass.exists_inwardFlow`: the flow.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Bundle

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H' X]
  [IsManifold I' ∞ X] {o' : Manifold.Orientation I' X} {e : S → X}

/-- **The inward flow.**  For positive time it carries the image of `e` into the part of it
outside the image of the boundary; it fixes the boundary of `X`. -/
theorem exists_inwardFlow (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) (hd : Disjoint (range e) (I'.boundary X)) :
    ∃ Θ : ℝ → X → X, ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ (fun p : ℝ × X => Θ p.1 p.2) ∧
      (∀ y, Θ 0 y = y) ∧ (∀ s t y, Θ (s + t) y = Θ s (Θ t y)) ∧
      (∀ t, ∀ y ∈ I'.boundary X, Θ t y = y) ∧
      (∀ t, 0 ≤ t → ∀ y ∈ range e, Θ t y ∈ range e) ∧
      ∀ t, 0 < t → ∀ y ∈ range e, Θ t y ∉ e '' (𝓡∂ 2).boundary S := by
  have hed := bijective_mfderiv_of_preserves heo
  have hint : ∀ x, I'.IsInteriorPoint (e x) := fun x => by
    rw [I'.isInteriorPoint_iff_not_isBoundaryPoint]
    exact disjoint_left.1 hd ⟨x, rfl⟩
  obtain ⟨h, W, hhs, hWo, hKW, hWr, hK0⟩ :=
    exists_definingFunction hes hcl.injective hed fun b _ => hint b
  set K : Set X := e '' (𝓡∂ 2).boundary S with hKdef
  have hKc : IsCompact K :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact.image
      hes.continuous
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one hhs hKc.isClosed
    (by rintro _ ⟨b, hb, rfl⟩; exact (hK0 b hb).2)
  have hKint : K ⊆ I'.interior X := by rintro _ ⟨b, -, rfl⟩; exact hint b
  obtain ⟨O, hO, hKO, hOc⟩ := normal_exists_closure_subset hKc.isClosed
    (I'.isOpen_interior (M := X) (n := ∞) (by simp)) hKint
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I' (n := (⊤ : ℕ∞))
    hO.isClosed_compl hKc.isClosed (disjoint_left.2 fun y hy hyK => hy (hKO hyK))
  have hVs : ContMDiff I' I'.tangent ∞
      (fun y => (⟨y, χ y • Y y⟩ : TangentBundle I' X)) :=
    χ.contMDiff.smul_section hY
  obtain ⟨Θ, hΘs, hΘ0, hΘc, hΘg, hΘf, -, -⟩ :=
    Manifold.exists_contMDiff_flow hVs (K := closure O) isClosed_closure.isCompact
      (fun y hy => hOc hy) (fun y hy => by
        rw [hχ0 fun hyO => hy (subset_closure hyO)]
        exact zero_smul ℝ _)
  have hfr := frontier_range_subset hcl hes heo
  -- along an orbit through the image of the boundary the function increases at unit speed
  have hder : ∀ y t, Θ t y ∈ K → h (Θ t y) = 0 ∧ HasDerivAt (fun s => h (Θ s y)) 1 t := by
    intro y t ht
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb, hbe⟩ := ht
      rw [← hbe]
      exact (hK0 b hb).1
    · have := Manifold.hasDerivAt_comp_of_hasMFDerivAt (f := h) (γ := fun s => Θ s y)
        ((hhs _).mdifferentiableAt (by simp)) (hΘc y t)
      rw [map_smul, hY1 _ ht, hχ1 ht] at this
      exact this.congr_deriv (one_smul ℝ _)
  have hcont : ∀ y, Continuous fun t => Θ t y := fun y =>
    hΘs.continuous.comp (continuous_id.prodMk continuous_const)
  have hslope : ∀ y t, Θ t y ∈ K → ∀ᶠ s in 𝓝[≠] t, 0 < (s - t)⁻¹ * h (Θ s y) := fun y t ht => by
    obtain ⟨h0, h1⟩ := hder y t ht
    have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [h2] with s hs
    rwa [slope_def_field, h0, sub_zero, div_eq_inv_mul] at hs
  have hstay : ∀ t, 0 ≤ t → ∀ y ∈ range e, Θ t y ∈ range e := fun t ht y hy => by
    refine IsClosed.mem_of_ge_of_forall_exists_gt
      (s := {s | Θ s y ∈ range e}) ((hcl.isClosed_range.preimage (hcont y)).inter isClosed_Icc)
      (by simpa [hΘ0] using hy) ht fun s hs => ?_
    by_cases hsK : Θ s y ∈ K
    · have h1 : ∀ᶠ r in 𝓝[>] s, Θ r y ∈ range e := by
        filter_upwards [(hslope y s hsK).filter_mono (nhdsGT_le_nhdsNE s), self_mem_nhdsWithin,
          ((hcont y).tendsto s).mono_left nhdsWithin_le_nhds |>.eventually
            (hWo.mem_nhds (hKW hsK))] with r hr hsr hrW
        exact (hWr _ hrW).2
          (pos_of_mul_pos_right hr (inv_pos.2 (sub_pos.2 hsr)).le).le
      exact (h1.and (Ioc_mem_nhdsGT hs.2.2)).exists
    · have h1 : ∀ᶠ r in 𝓝[>] s, Θ r y ∈ range e :=
        ((hcont y).tendsto s).mono_left nhdsWithin_le_nhds |>.eventually
          (mem_interior_iff_mem_nhds.1 (by_contra fun hn => hsK (hfr ⟨subset_closure hs.1, hn⟩)))
      exact (h1.and (Ioc_mem_nhdsGT hs.2.2)).exists
  refine ⟨Θ, hΘs, hΘ0, hΘg, fun t y hy => hΘf t y fun hyO => ?_, hstay, fun t ht y hy hK => ?_⟩
  · have := hOc hyO
    rw [← I'.compl_boundary] at this
    exact this hy
  · have h1 : ∀ᶠ r in 𝓝[<] t, Θ r y ∉ range e := by
      filter_upwards [(hslope y t hK).filter_mono (nhdsLT_le_nhdsNE t), self_mem_nhdsWithin,
        ((hcont y).tendsto t).mono_left nhdsWithin_le_nhds |>.eventually
          (hWo.mem_nhds (hKW hK))] with r hr hrt hrW hre
      exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (sub_neg.2 hrt).le)
        ((hWr _ hrW).1 hre)).not_gt hr
    obtain ⟨r, hr, hr0⟩ := (h1.and (Ioo_mem_nhdsLT ht)).exists
    exact hr (hstay r hr0.1.le y hy)

end StableMappingClass
