/-
The image of the coordinates at a seam does not see the points on the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CentredFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Strata

/-!
# The region of the coordinates at a seam

Near a configuration the coordinates at a seam take the values of a set which is only cut out by
the points off the seam, as those on it move in open sets.  So a configuration stays in it when
points of the seam are moved by the relative coordinates of a stratum.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.coordsHeight`: the height.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.exists_region`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- The height in coordinates at a seam: the first coordinate. -/
def coordsHeight (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin (n + 2))

theorem coordsHeight_single (n : ℕ) : coordsHeight n (EuclideanSpace.single 0 1) = 1 := by
  simp [coordsHeight]

variable {n k m : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {u₀ : ConfigurationVector (n + 1) k m}

/-- **Near a configuration only the points off the seam cut out the image of the coordinates.** -/
theorem SeamCentring.exists_region (hs : IsCompact s)
    (hsA : s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀) (hu₀ : u₀ ∈ s) :
    ∃ U, IsOpen U ∧ K.coords u₀ ∈ U ∧
      (∀ w ∈ U, ∀ v, coordsHeight n (w.1 v) = 0 → K.base (Sum.inl v) ∈ seam) ∧
      ∀ w ∈ U, ∀ w' ∈ U, w.2 = w'.2 → (∀ v, K.base (Sum.inl v) ∉ seam → w.1 v = w'.1 v) →
        w ∈ K.coords '' s → w' ∈ K.coords '' s := by
  classical
  set w₀ := K.coords u₀
  set g : ConfigurationVector (n + 1) k m → ConfigurationVector (n + 1) k m →
      ConfigurationVector (n + 1) k m := fun u w =>
    (fun v => if K.base (Sum.inl v) ∈ seam then extChartAt (𝓡∂ (n + 2)) (c v)
        ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm (w.1 v)))
      else u.1 v, u.2)
  have hpos : ∀ v, w₀.1 v = K.patch (Sum.inl v)
      (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) (bulkPoints P c u₀ v)) := fun v => rfl
  have hy₀ : ∀ v, (K.patch (Sum.inl v)).symm (w₀.1 v) =
      extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) (bulkPoints P c u₀ v) := fun v => by
    rw [hpos]
    exact (K.patch _).left_inv (K.mem_patch u₀ hu₀ (Sum.inl v))
  -- the moved configuration depends continuously on the data
  have hga : ∀ v, K.base (Sum.inl v) ∈ seam → ∀ᶠ y in 𝓝 (w₀.1 v),
      y ∈ (K.patch (Sum.inl v)).target ∧
        (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm y) ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).source := by
    intro v hv
    have htg : w₀.1 v ∈ (K.patch (Sum.inl v)).target := by
      rw [hpos]
      exact (K.patch _).map_source (K.mem_patch u₀ hu₀ (Sum.inl v))
    refine ((K.patch _).open_target.eventually_mem htg).and ?_
    have hin := (K.seam_patch _ hv _ ((K.patch _).map_target htg)).1
    have hc : ContinuousAt ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm ∘
        (K.patch (Sum.inl v)).symm) (w₀.1 v) :=
      (continuousAt_extChartAt_symm'' (interior_subset hin)).comp
        ((K.patch _).continuousAt_symm htg)
    refine hc.eventually_mem ((isOpen_extChartAt_source (c v)).mem_nhds ?_)
    rw [comp_apply, hy₀, show bulkPoints P c u₀ v = chartPoint P c e u₀ (Sum.inl v) from rfl,
      (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u₀ hu₀ (Sum.inl v))]
    exact (extChartAt (𝓡∂ (n + 2)) (c v)).map_target (K.bulk_mem u₀ hu₀ v)
  have hg0 : g u₀ w₀ = u₀ := by
    refine Prod.ext (funext fun v => ?_) rfl
    simp only [g]
    split_ifs with h
    · rw [hy₀, show bulkPoints P c u₀ v = chartPoint P c e u₀ (Sum.inl v) from rfl,
        (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u₀ hu₀ (Sum.inl v))]
      exact (extChartAt (𝓡∂ (n + 2)) (c v)).right_inv (K.bulk_mem u₀ hu₀ v)
    · rfl
  have hgc : ContinuousAt (uncurry g) (u₀, w₀) := by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun v => ?_) (continuous_snd.comp
      continuous_fst).continuousAt
    by_cases h : K.base (Sum.inl v) ∈ seam
    · simp only [h, if_true]
      obtain ⟨h1, h2⟩ := (hga v h).self_of_nhds
      have hin := (K.seam_patch _ h _ ((K.patch _).map_target h1)).1
      have h3 : ContinuousAt ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm ∘
          (K.patch (Sum.inl v)).symm) (w₀.1 v) :=
        (continuousAt_extChartAt_symm'' (interior_subset hin)).comp
          ((K.patch _).continuousAt_symm h1)
      have h4 := ContinuousAt.comp (x := w₀.1 v) (g := extChartAt (𝓡∂ (n + 2)) (c v))
        (continuousAt_extChartAt' h2) h3
      exact h4.comp_of_eq
        ((continuous_apply v).comp (continuous_fst.comp continuous_snd)).continuousAt rfl
    · simp only [h, if_false]
      exact ((continuous_apply v).comp (continuous_fst.comp continuous_fst)).continuousAt
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hsA
  have hev : ∀ᶠ p in 𝓝 (u₀, w₀), uncurry g p ∈ O :=
    hgc.eventually_mem (show O ∈ 𝓝 (uncurry g (u₀, w₀)) by
      rw [show uncurry g (u₀, w₀) = g u₀ w₀ from rfl, hg0]; exact hO)
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pu, hpu, pw, hpw, hgO⟩ := hev
  obtain ⟨I, hI, hIu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (((K.continuousOn_coordsInv hs) _ (mem_image_of_mem _ hu₀)).preimage_mem_nhdsWithin
      (show {u | pu u} ∈ 𝓝 (K.coordsInv w₀) by rw [K.coordsInv_coords hu₀]; exact hpu))
  have hoff : ∀ᶠ w : ConfigurationVector (n + 1) k m in 𝓝 w₀, ∀ v,
      K.base (Sum.inl v) ∉ seam → coordsHeight n (w.1 v) ≠ 0 := by
    refine eventually_all.2 fun v => ?_
    by_cases h : K.base (Sum.inl v) ∈ seam
    · exact Eventually.of_forall fun w hn => absurd h hn
    · have h0 : coordsHeight n (w₀.1 v) ≠ 0 := ((K.shift_patch _ h).2 u₀ hu₀).2
      have hcv : ContinuousAt (fun w : ConfigurationVector (n + 1) k m =>
          coordsHeight n (w.1 v)) w₀ :=
        ((coordsHeight n).continuous.comp ((continuous_apply v).comp continuous_fst)).continuousAt
      exact (hcv.eventually_ne h0).mono fun w hw _ => hw
  have hgood : ∀ᶠ w : ConfigurationVector (n + 1) k m in 𝓝 w₀, ∀ v,
      K.base (Sum.inl v) ∈ seam → w.1 v ∈ (K.patch (Sum.inl v)).target ∧
        (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm (w.1 v)) ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).source := by
    refine eventually_all.2 fun v => ?_
    by_cases h : K.base (Sum.inl v) ∈ seam
    · exact (((continuous_apply v).comp continuous_fst).continuousAt.eventually (hga v h)).mono
        fun w hw _ => hw
    · exact Eventually.of_forall fun w hn => absurd hn h
  set V := I ∩ {w | pw w} ∩ {w | ∀ v, K.base (Sum.inl v) ∉ seam → coordsHeight n (w.1 v) ≠ 0} ∩
    {w | ∀ v, K.base (Sum.inl v) ∈ seam → w.1 v ∈ (K.patch (Sum.inl v)).target ∧
        (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm (w.1 v)) ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).source}
  have hV : V ∈ 𝓝 w₀ := inter_mem (inter_mem (inter_mem hI hpw) hoff) hgood
  refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV,
    fun w hw v h0 => by_contra fun hn => (interior_subset hw).1.2 v hn h0,
    fun w hw w' hw' h2 heq ⟨u, hu, hcu⟩ => ?_⟩
  have hwV := (interior_subset hw)
  obtain ⟨⟨⟨-, hw'pw⟩, -⟩, hw'g⟩ := interior_subset hw'
  have hupu : pu u := by
    have h := hIu ⟨hwV.1.1.1, ⟨u, hu, hcu⟩⟩
    rwa [← hcu, mem_preimage, K.coordsInv_coords hu] at h
  set u' := g u w'
  have hu' : u' ∈ s := by
    refine hOs ⟨hgO hupu hw'pw, fun v => ?_⟩
    simp only [u', g]
    split_ifs with h
    · exact extChartAt_target_subset_range (c v)
        ((extChartAt (𝓡∂ (n + 2)) (c v)).map_source (hw'g v h).2)
    · exact extChartAt_target_subset_range (c v) (K.bulk_mem u hu v)
  refine ⟨u', hu', Prod.ext (funext fun v => ?_) ?_⟩
  · by_cases h : K.base (Sum.inl v) ∈ seam
    · obtain ⟨h1, h1'⟩ := hw'g v h
      have hin := interior_subset (K.seam_patch _ h _ ((K.patch _).map_target h1)).1
      have hb : bulkPoints P c u' v = (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm (w'.1 v)) := by
        simp only [bulkPoints, u', g, h, if_true]
        exact (extChartAt (𝓡∂ (n + 2)) (c v)).left_inv h1'
      show K.patch (Sum.inl v)
        (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) (bulkPoints P c u' v)) = _
      rw [hb, (extChartAt (𝓡∂ (n + 2)) _).right_inv hin, (K.patch _).right_inv h1]
    · have hb : bulkPoints P c u' v = bulkPoints P c u v := by
        simp only [bulkPoints, u', g, h, if_false]
      show K.patch (Sum.inl v)
        (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) (bulkPoints P c u' v)) = _
      rw [hb, ← heq v h, ← hcu]
      rfl
  · rw [← h2, ← hcu]
    rfl

end QuantisationTheory.BVBFV.ClusterLimit

end
