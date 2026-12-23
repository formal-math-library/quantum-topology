/-
Compact sets of a manifold with boundary are determined by periods.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.BoxSimplices
import Canon.Lemmas.Manifold.DeRhamPeriods.Engine

/-!
# Periods on a manifold with boundary

Let `R` be a part of the boundary which is closed and open in it.  The forms which vanish on the
vectors tangent to `R` integrate to zero over the smooth chains in `R`.  Over a convex box of a
chart every relative cycle of positive degree is a relative boundary and every two points differ
by one, and chains are deformed to chains of curved simplices; so the box is determined by
periods, and by Mayer-Vietoris every compact manifold is.

## Main results

* `Manifold.DeRhamPeriods.integralVanishesOn_tangentialZero`
* `Manifold.DeRhamPeriods.mem_relBoundaries_chartBox`
* `Manifold.DeRhamPeriods.isPeriodDetermined_univ`
* `Manifold.DeRhamPeriods.canSmooth_smoothMapsOfClass`
-/

open Set Filter SingularSubdivision Finsupp Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {R : Set M}

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The derivative of a simplex in the boundary is tangent to the boundary. -/
theorem mfderivWithin_affine_apply_zero [IsManifold (𝓡∂ n) ∞ M] (hRb : R ⊆ (𝓡∂ n).boundary M)
    {k : ℕ} {f : (Fin k → ℝ) → M} (hf : ∀ y, f y ∈ R) {x : Fin k → ℝ} (hx : x ∈ affineSimplex k)
    (v : Fin k → ℝ) :
    (show EuclideanSpace ℝ (Fin n) from
      mfderivWithin 𝓘(ℝ, Fin k → ℝ) (𝓡∂ n) f (affineSimplex k) x v) 0 = 0 := by
  by_cases hd : MDifferentiableWithinAt 𝓘(ℝ, Fin k → ℝ) (𝓡∂ n) f (affineSimplex k) x
  swap
  · rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt hd]
    rfl
  set h : (Fin k → ℝ) → EuclideanSpace ℝ (Fin n) := fun y => extChartAt (𝓡∂ n) (f x) (f y)
  have hh : DifferentiableWithinAt ℝ h (affineSimplex k) x := by
    simpa [writtenInExtChartAt, h, Function.comp_def, chartAt_self_eq] using
      hd.differentiableWithinAt_writtenInExtChartAt
  have hD : mfderivWithin 𝓘(ℝ, Fin k → ℝ) (𝓡∂ n) f (affineSimplex k) x v =
      fderivWithin ℝ h (affineSimplex k) x v := by
    rw [hd.mfderivWithin]
    simp [writtenInExtChartAt, h, Function.comp_def, chartAt_self_eq]
    rfl
  have hev : (fun y => (h y 0 : ℝ)) =ᶠ[𝓝[affineSimplex k] x] fun _ => (0 : ℝ) := by
    filter_upwards [hd.continuousWithinAt.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := 𝓡∂ n) (f x))] with y hy
    exact (isBoundaryPoint_iff_extChartAt_apply_zero hy).1 (hRb (hf y))
  have hu : UniqueDiffWithinAt ℝ (affineSimplex k) x :=
    uniqueDiffOn_convex (AffineSimplex.convex k) (AffineSimplex.interior_nonempty k) x hx
  have h0 := hev.fderivWithin_eq (𝕜 := ℝ) (hev.self_of_nhdsWithin hx)
  rw [show (fun y => h y 0) =
    ⇑(EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ h from rfl,
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.comp_hasFDerivWithinAt x
      hh.hasFDerivWithinAt).fderivWithin hu, fderivWithin_fun_const] at h0
  exact (congrArg (fun u : EuclideanSpace ℝ (Fin n) => u 0) hD).trans (congrArg (fun L => L v) h0)

/-- **Forms which vanish on the vectors tangent to `R` integrate to zero over the chains in
`R`.** -/
theorem integralVanishesOn_tangentialZero (hRb : R ⊆ (𝓡∂ n).boundary M) :
    IntegralVanishesOn (I := 𝓡∂ n) (tangentialZero R) R := by
  intro k U _ η hη c hc
  simp only [schainIntegral, linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  show c σ • _ = (0 : ℝ)
  erw [dif_pos (hc.1 hσ)]
  refine smul_eq_zero_of_right _
    (MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_)
  have hmem : ∀ y, SmoothSimplex.affine (𝓡∂ n) (⟨σ, hc.1 hσ⟩ : SmoothSimplex (𝓡∂ n) M k) y ∈
      U ∩ R := fun y => hc.2 hσ (affine_mem_range (hc.1 hσ) y)
  exact (hη _ (hmem x).1).2 (hmem x).2 _ fun j =>
    mfderivWithin_affine_apply_zero hRb (fun y => (hmem y).2) hx _

variable {c : M} {B : Fin n → Set ℝ}

/-- Two points over a box differ by a relative boundary. -/
theorem single_sub_single_mem_relBoundaries (hB : IsChartBox c B) {x y : M}
    (hx : x ∈ chartBox c B) (hy : y ∈ chartBox c B) :
    single (ContinuousMap.const (Splx 0) x) 1 - single (ContinuousMap.const (Splx 0) y) 1 ∈
      relBoundaries (𝓡∂ n) R (chartBox c B) 0 := by
  set d : TupleComplex.Chain M 1 := single ![x] 1 - single ![y] 1
  have hd : d ∈ tuplesIn (chartBox c B) 1 := sub_mem
    (single_mem_supported ℤ _ fun l => by fin_cases l; exact hx)
    (single_mem_supported ℤ _ fun l => by fin_cases l; exact hy)
  have hd0 : TupleComplex.bdry M 0 d = 0 := by
    simp only [d, map_sub, TupleComplex.bdry_single]
    exact sub_eq_zero.2 (Finset.sum_congr rfl fun i _ => by
      rw [Subsingleton.elim (![x] ∘ i.succAbove) (![y] ∘ i.succAbove)])
  have he : boxChain c B 0 d =
      single (ContinuousMap.const (Splx 0) x) 1 - single (ContinuousMap.const (Splx 0) y) 1 := by
    simp only [d, map_sub, boxChain, lmapDomain_apply, mapDomain_single,
      boxSimplex_zero hB (v := ![x]) (fun l => by fin_cases l; exact hx),
      boxSimplex_zero hB (v := ![y]) (fun l => by fin_cases l; exact hy), Matrix.cons_val_zero]
  have hcone := cone_mem_tuplesIn hx hd
  have hbd := TupleComplex.bdry_cone x 0 d
  rw [hd0, map_zero, sub_zero] at hbd
  rw [← he, ← hbd, ← sbdry_boxChain hB hcone]
  exact sbdry_mem_relBoundaries (boxChain_mem_smoothIn hB hcone)

section Boxes

variable (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRb hRo

/-- **A relative cycle of positive degree over a box is a relative boundary.** -/
theorem mem_relBoundaries_chartBox (hB : IsChartBox c B) {q : ℕ} {z : SChain M (q + 1)}
    (hz : z ∈ relCycles (𝓡∂ n) R (chartBox c B) (q + 1)) :
    z ∈ relBoundaries (𝓡∂ n) R (chartBox c B) (q + 1) := by
  classical
  rcases (chartBox c B).eq_empty_or_nonempty with hW | hW
  · have : z = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ => by
      have := hz.1.2 hσ ⟨stdSimplex.vertex 0, rfl⟩
      rwa [hW] at this
    rw [this]
    exact zero_mem _
  obtain ⟨p, hp, hpR⟩ : ∃ p ∈ chartBox c B, (chartBox c B ∩ R).Nonempty → p ∈ R := by
    by_cases h : (chartBox c B ∩ R).Nonempty
    · exact ⟨h.some, h.some_mem.1, fun _ => h.some_mem.2⟩
    · exact ⟨hW.some, hW.some_mem, fun h' => absurd h' h⟩
  obtain ⟨⟨hzs, hzW⟩, hzR⟩ := hz
  have hdz : sbdry M q z ∈ chainsIn (chartBox c B ∩ R) q := by
    rw [chainsIn_inter]
    exact ⟨sbdry_mem_chainsIn hzW, hzR⟩
  set T := vertexChain (q + 1) z
  have hT := vertexChain_mem hzW
  have hcT : TupleComplex.cone p (q + 1) (vertexChain q (sbdry M q z)) ∈
      tuplesIn (chartBox c B ∩ R) (q + 2) := by
    by_cases h : (chartBox c B ∩ R).Nonempty
    · exact cone_mem_tuplesIn (S := chartBox c B ∩ R) ⟨hp, hpR h⟩ (vertexChain_mem hdz)
    · have : sbdry M q z = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
        fun σ hσ => h (Exists.intro (σ (stdSimplex.vertex 0)) (hdz hσ (mem_range_self _)))
      rw [this, map_zero, map_zero]
      exact zero_mem _
  have hbd := TupleComplex.bdry_cone p (q + 1) T
  rw [bdry_vertexChain] at hbd
  have hmove : boxChain c B (q + 1) T =
      sbdry M (q + 1) (boxChain c B (q + 2) (TupleComplex.cone p (q + 2) T)) +
        boxChain c B (q + 1) (TupleComplex.cone p (q + 1) (vertexChain q (sbdry M q z))) := by
    rw [sbdry_boxChain hB (cone_mem_tuplesIn hp hT), hbd, map_sub]
    abel
  have hz' : z = boxChain c B (q + 1) T - sbdry M (q + 1) (boxPrism c B (q + 1) z) -
      boxPrism c B q (sbdry M q z) := by
    rw [sub_sub, sbdry_boxPrism hB hzW]
    abel
  rw [hz', hmove]
  refine sub_mem (sub_mem (add_mem
    (sbdry_mem_relBoundaries (boxChain_mem_smoothIn hB (cone_mem_tuplesIn hp hT)))
    (Submodule.mem_sup_right (boxChain_mem_smoothIn_wall hRc hRb hRo hB hcT)))
    (sbdry_mem_relBoundaries (boxPrism_mem_smoothIn hB ⟨hzs, hzW⟩))) (Submodule.mem_sup_right ?_)
  exact ⟨(boxPrism_mem_smoothIn hB (sbdry_mem_smoothIn ⟨hzs, hzW⟩)).1,
    boxPrism_mem_wall hRc hRb hRo hB hdz⟩

omit hRc hRb hRo in
/-- The constant forms of degree zero are closed, and satisfy the condition off `R`. -/
theorem constOfIsEmpty_mem_cocyclesOn {U : Set M} (hU : ∀ x ∈ U, x ∉ R) (r : ℝ) :
    (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ n) x) (Fin 0) r) ∈
      cocyclesOn (I := 𝓡∂ n) (tangentialZero R) U 0 := by
  set η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin 0]→L[ℝ] ℝ :=
    fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ n) x) (Fin 0) r
  have h : ∀ x : M, formInChartB (𝓡∂ n) x η = fun _ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) r := fun x =>
    funext fun z => ContinuousAlternatingMap.ext fun v => by rw [formInChart_apply]; rfl
  refine ⟨fun x hx => ⟨?_, fun hxR => absurd hxR (hU x hx)⟩, fun x _ => ?_⟩
  · rw [h]
    exact contDiffWithinAt_const
  · refine ContinuousAlternatingMap.ext fun v => ?_
    show extDerivWithin (formInChartB (𝓡∂ n) x η) (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) v = 0
    rw [h]
    simp only [extDerivWithin, fderivWithin_fun_const, Pi.zero_apply]
    refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _).trans ?_
    exact Finset.sum_eq_zero fun _ _ => smul_zero _

/-- Near the compact pieces of a box the chains of a family of simplices closed under affine maps
and the deformations in boxes are smoothed. -/
theorem canSmooth_of_exists_chartBox {A : ∀ j, Set C(Splx j, M)} {K : Set M}
    (hbox : ∀ {B : Fin n → Set ℝ}, IsChartBox c B → ∀ ⦃j⦄ ⦃σ : C(Splx j, M)⦄, σ ∈ A j →
      range σ ⊆ chartBox c B → boxHomotopy c B j σ ∈ A (j + 1 + j))
    (hA : IsAffineStable A)
    (h : ∀ U, IsOpen U → K ⊆ U →
      ∃ B : Fin n → Set ℝ, IsChartBox c B ∧ K ⊆ chartBox c B ∧ chartBox c B ⊆ U) :
    CanSmooth (𝓡∂ n) R A K := fun U hU hKU => by
  obtain ⟨B, hB, hKB, hBU⟩ := h U hU hKU
  refine ⟨_, hB.isOpen_chartBox, hKB, hBU, fun k d hd hdd => ⟨boxPrism c B (k + 1) d,
    ⟨chainsIn_mono hBU (boxPrism_mem_chainsIn hB hd.1),
      boxPrism_mem_supported fun σ hσ w => hA (hbox hB (hd.2 hσ) (hd.1 hσ)) w⟩, ?_⟩⟩
  have e := sbdry_boxPrism hB hd.1
  rw [show d + sbdry M (k + 1) (boxPrism c B (k + 1) d) =
    boxChain c B (k + 1) (vertexChain (k + 1) d) - boxPrism c B k (sbdry M k d) by
      linear_combination (norm := abel) e]
  exact sub_mem (smoothChains_le R (boxChain_mem_smoothIn hB (vertexChain_mem hd.1)).1)
    (boxPrism_mem_relSmoothChains hRc hRb hRo hB (sbdry_mem_chainsIn hd.1) hdd)

/-- The compact pieces of a box in the domain of a chart are determined by periods. -/
theorem isPeriodDetermined_of_exists_chartBox [T2Space M] [SigmaCompactSpace M] {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U →
      ∃ B : Fin n → Set ℝ, IsChartBox c B ∧ K ⊆ chartBox c B ∧ chartBox c B ⊆ U) :
    IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R K where
  exists_primitive q U hU hKU η hη hz := by
    obtain ⟨B, hB, hKB, hBU⟩ := h U hU hKU
    cases q with
    | zero =>
      exact ⟨U, hU, hKU, subset_rfl, fun x hx => eq_zero_of_forall_schainIntegral_zero hz hx⟩
    | succ l =>
      exact ⟨_, hB.isOpen_chartBox, hKB, hBU, cocyclesOn_le_coboundariesOn_of_convex hRc hRb hRo
        (isOpen_boxSet hB.isOpen) (convex_boxSet hB.convex) hB.subset_target l
        (cocyclesOn_mono hBU hη)⟩
  exists_form q U hU hKU f hf := by
    classical
    obtain ⟨B, hB, hKB, hBU⟩ := h U hU hKU
    refine ⟨_, hB.isOpen_chartBox, hKB, hBU, ?_⟩
    cases q with
    | succ l =>
      exact ⟨0, zero_mem _, fun z hz => by
        rw [schainIntegral_zero,
          hf z (relBoundaries_mono hBU (mem_relBoundaries_chartBox hRc hRb hRo hB hz))]⟩
    | zero =>
      have hpt : ∀ x ∈ chartBox c B, ∀ y ∈ chartBox c B,
          f (single (ContinuousMap.const (Splx 0) x) 1) =
            f (single (ContinuousMap.const (Splx 0) y) 1) := fun x hx y hy => sub_eq_zero.1 <| by
        rw [← map_sub]
        exact hf _ (relBoundaries_mono hBU (single_sub_single_mem_relBoundaries hB hx hy))
      by_cases hR : (chartBox c B ∩ R).Nonempty
      · refine ⟨0, zero_mem _, fun z hz => ?_⟩
        rw [schainIntegral_zero]
        refine (eq_zero_of_mem_chainsIn_zero f (fun x hx => ?_) hz.2).symm
        rw [hpt x hx _ hR.some_mem.1]
        refine hf _ (Submodule.mem_sup_right ⟨mem_smoothChains_zero _, single_mem_chainsIn ?_ 1⟩)
        rintro _ ⟨_, rfl⟩
        exact ⟨hBU hR.some_mem.1, hR.some_mem.2⟩
      · rcases (chartBox c B).eq_empty_or_nonempty with hW | hW
        · refine ⟨0, zero_mem _, fun z hz => ?_⟩
          rw [schainIntegral_zero]
          exact (eq_zero_of_mem_chainsIn_zero f (fun x hx => absurd hx (by simp [hW])) hz.2).symm
        · set r := f (single (ContinuousMap.const (Splx 0) hW.some) 1)
          refine ⟨_, constOfIsEmpty_mem_cocyclesOn (fun x hx hxR => hR ⟨x, hx, hxR⟩) r,
            fun z hz => sub_eq_zero.1 (eq_zero_of_mem_chainsIn_zero
              (schainIntegral (𝓡∂ n) _ - f) (fun x hx => ?_) hz.2)⟩
          rw [LinearMap.sub_apply, schainIntegral_single_zero, one_smul, hpt x hx _ hW.some_mem]
          exact sub_self r
  exists_smoothing :=
    canSmooth_of_exists_chartBox hRc hRb hRo
      (fun _ _ _ _ _ => mem_univ _) isAffineStable_univ h

omit hRc hRb hRo

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- A property of compact sets which holds for the empty set and the compact pieces of boxes,
passes to unions along intersections and to sets with such sets arbitrarily close above them,
holds for the compact sets in the domain of a chart. -/
theorem induction_subset_source {Q : Set M → Prop} (h0 : Q ∅)
    (hu : ∀ K₁ K₂, IsCompact K₁ → IsCompact K₂ → Q K₁ → Q K₂ → Q (K₁ ∩ K₂) → Q (K₁ ∪ K₂))
    (hbet : ∀ K, (∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ Q K') → Q K)
    (hbox : ∀ c K, (∀ U, IsOpen U → K ⊆ U →
      ∃ B : Fin n → Set ℝ, IsChartBox c B ∧ K ⊆ chartBox c B ∧ chartBox c B ⊆ U) → Q K)
    {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡∂ n) c).source) : Q K := by
  set e := extChartAt (𝓡∂ n) c
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  set 𝒞 : Set (Set M) := (fun p : (Fin n → ℝ) × (Fin n → ℝ) => e.symm '' (L ⁻¹' Icc p.1 p.2)) ''
    {p | L ⁻¹' Icc p.1 p.2 ⊆ e.target}
  have hcomp : ∀ D ∈ 𝒞, IsCompact D := by
    rintro _ ⟨p, hp, rfl⟩
    exact (L.toHomeomorph.isCompact_preimage.2 isCompact_Icc).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono hp)
  have hinter : ∀ D ∈ 𝒞, ∀ D' ∈ 𝒞, D ∩ D' ∈ 𝒞 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
    refine ⟨(p.1 ⊔ p'.1, p.2 ⊓ p'.2), ?_, ?_⟩
    · show L ⁻¹' Icc _ _ ⊆ e.target
      rw [← Icc_inter_Icc, preimage_inter]
      exact inter_subset_left.trans hp
    · show e.symm '' (L ⁻¹' Icc _ _) = _
      rw [← Icc_inter_Icc, preimage_inter]
      exact e.symm.injOn.image_inter hp hp'
  have hcells : ∀ D ∈ 𝒞, Q D := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    refine hbox c _ fun U hU hKU => ?_
    obtain ⟨G, hG, hGsub, hGsup⟩ := exists_isOpen_inter_range (n := n) c hU
    obtain ⟨δ, hδ, hδG⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open
      (hG.preimage L.symm.continuous) fun w hw => by
        have hw' : L.symm w ∈ L ⁻¹' Icc a b := by simpa using hw
        exact hGsup ⟨hab hw', hKU (mem_image_of_mem _ hw')⟩
    by_cases hne : a ≤ b
    swap
    · refine ⟨fun _ => ∅, ⟨fun _ => isOpen_empty, fun _ => convex_empty,
        fun z hz => (hz.1 0).elim⟩, ?_, fun x hx => (hx.2 0).elim⟩
      rintro _ ⟨z, hz, rfl⟩
      exact absurd (hz.1.trans hz.2) hne
    set B : Fin n → Set ℝ := fun i => Ioo (a i - δ / 2) (b i + δ / 2)
    have hBG : boxSet B ∩ range (𝓡∂ n) ⊆ e.target ∩ e.symm ⁻¹' U := fun z hz => by
      refine hGsub ⟨?_, hz.2⟩
      have : L z ∈ thickening δ (Icc a b) := by
        refine mem_thickening_iff.2 ⟨a ⊔ (b ⊓ L z), ⟨le_sup_left, sup_le hne inf_le_left⟩, ?_⟩
        refine (dist_pi_lt_iff hδ).2 fun i => ?_
        have hz1 : z i ∈ Ioo (a i - δ / 2) (b i + δ / 2) := hz.1 i
        have hne' : a i ≤ b i := hne i
        show dist (z i) (max (a i) (min (b i) (z i))) < δ
        rw [Real.dist_eq, abs_lt]
        obtain ⟨h1, h2⟩ := hz1
        constructor <;>
        rcases le_total (b i) (z i) with h | h <;>
        rcases le_total (a i) (z i) with h' | h' <;>
        simp [h, h', hne'] <;> linarith
      simpa using hδG this
    refine ⟨B, ⟨fun _ => isOpen_Ioo, fun _ => convex_Ioo _ _, fun z hz => (hBG hz).1⟩, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hab hz), ?_⟩
      rw [mem_preimage, e.right_inv (hab hz)]
      exact fun i => ⟨by linarith [hz.1 i, show L z i = z i from rfl],
        by linarith [hz.2 i, show L z i = z i from rfl]⟩
    · intro x hx
      have := (hBG (coords_mem hx)).2
      rwa [mem_preimage, e.left_inv hx.1] at this
  refine hbet K fun U hU hKU => ?_
  obtain ⟨G, hG, hGsub, hGsup⟩ := exists_isOpen_inter_range (n := n) c hU
  have hsmall : ∀ x ∈ K, ∃ r > (0 : ℝ), closedBall (L (e x)) r ⊆ L.symm ⁻¹' G := fun x hx => by
    refine nhds_basis_closedBall.mem_iff.1 ((hG.preimage L.symm.continuous).mem_nhds ?_)
    simpa using hGsup ⟨e.map_source (hKc hx), by
      rw [mem_preimage, e.left_inv (hKc hx)]; exact hKU hx⟩
  choose r hr hrG using hsmall
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
    (fun x hx => e.source ∩ (L ∘ e) ⁻¹' ball (L (e x)) (r x hx)) fun x hx =>
      inter_mem ((isOpen_extChartAt_source c).mem_nhds (hKc hx))
        ((L.continuous.continuousAt.comp (continuousAt_extChartAt' (hKc hx))).preimage_mem_nhds
          (ball_mem_nhds _ (hr x hx)))
  -- the lower ends, cut off at the wall
  set lo : (x : M) → x ∈ K → Fin n → ℝ := fun x hx i =>
    if i = 0 then max 0 (L (e x) i - r x hx) else L (e x) i - r x hx
  set hi : (x : M) → x ∈ K → Fin n → ℝ := fun x hx i => L (e x) i + r x hx
  have hsub : ∀ x hx, L ⁻¹' Icc (lo x hx) (hi x hx) ⊆ G ∩ range (𝓡∂ n) := fun x hx z hz => by
    refine ⟨?_, ?_⟩
    · have : L z ∈ closedBall (L (e x)) (r x hx) := by
        rw [mem_closedBall, dist_pi_le_iff (hr x hx).le]
        intro i
        have h1 := hz.1 i
        have h2 : L z i ≤ L (e x) i + r x hx := hz.2 i
        rw [Real.dist_eq, abs_le]
        simp only [lo] at h1
        split_ifs at h1 with hi0
        · constructor <;> linarith [le_max_right 0 (L (e x) i - r x hx)]
        · constructor <;> linarith
      simpa using hrG x hx this
    · rw [range_modelWithCornersEuclideanHalfSpace]
      have := hz.1 0
      simp only [lo, if_pos] at this
      exact (le_max_left _ _).trans this
  refine ⟨⋃ a ∈ s, e.symm '' (L ⁻¹' Icc (lo a.1 a.2) (hi a.1 a.2)), fun x hx => ?_,
    iUnion₂_subset fun a _ => ?_,
    biUnion_induction h0 hu 𝒞 hcomp hinter hcells s _ fun a _ => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
    refine mem_iUnion₂.2 ⟨a, ha, e x, ⟨fun i => ?_, fun i => ?_⟩, e.left_inv hxa.1⟩
    · have h := (abs_lt.1 (((dist_pi_lt_iff (hr a.1 a.2)).1 hxa.2 i))).1
      simp only [Function.comp_apply] at h
      simp only [lo]
      split_ifs with hi0
      · subst hi0
        refine max_le ?_ (by linarith)
        have := extChartAt_target_subset_range c (e.map_source hxa.1)
        rw [range_modelWithCornersEuclideanHalfSpace] at this
        exact this
      · linarith
    · have h := (abs_lt.1 (((dist_pi_lt_iff (hr a.1 a.2)).1 hxa.2 i))).2
      simp only [Function.comp_apply] at h
      simp only [hi]
      linarith
  · rintro _ ⟨z, hz, rfl⟩
    exact (hGsub (hsub a.1 a.2 hz)).2
  · exact ⟨(lo a.1 a.2, hi a.1 a.2), fun z hz => (hGsub (hsub a.1 a.2 hz)).1, rfl⟩

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- A property of compact sets which holds for the empty set and the compact pieces of boxes,
passes to unions along intersections and to sets with such sets arbitrarily close above them,
holds for a compact manifold. -/
theorem induction_chartBox [T2Space M] [CompactSpace M] {Q : Set M → Prop} (h0 : Q ∅)
    (hu : ∀ K₁ K₂, IsCompact K₁ → IsCompact K₂ → Q K₁ → Q K₂ → Q (K₁ ∩ K₂) → Q (K₁ ∪ K₂))
    (hbet : ∀ K, (∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ Q K') → Q K)
    (hbox : ∀ c K, (∀ U, IsOpen U → K ⊆ U →
      ∃ B : Fin n → Set ℝ, IsChartBox c B ∧ K ⊆ chartBox c B ∧ chartBox c B ⊆ U) → Q K) :
    Q univ := by
  have hnhds : ∀ x : M, ∃ L, IsCompact L ∧ L ∈ 𝓝 x ∧ L ⊆ (extChartAt (𝓡∂ n) x).source := fun x => by
    obtain ⟨L, hL, hxL, hLs⟩ := exists_compact_subset (isOpen_extChartAt_source (I := 𝓡∂ n) x)
      (mem_extChartAt_source x)
    exact ⟨L, hL, mem_interior_iff_mem_nhds.1 hxL, hLs⟩
  choose L hLc hLn hLs using hnhds
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover L fun x _ => hLn x
  rw [← univ_subset_iff.1 hs]
  exact biUnion_induction h0 hu
    {D | IsCompact D ∧ ∃ c, D ⊆ (extChartAt (𝓡∂ n) c).source} (fun D hD => hD.1)
    (fun D hD D' hD' => ⟨hD.1.inter hD'.1, hD.2.imp fun _ h => inter_subset_left.trans h⟩)
    (fun D hD => hD.2.elim fun _ h => induction_subset_source h0 hu hbet hbox hD.1 h)
    s L fun x _ => ⟨hLc x, x, hLs x⟩

end Boxes

variable (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRb hRo

/-- **A compact manifold with boundary is determined by periods relative to a part of its boundary
which is closed and open in it.** -/
theorem isPeriodDetermined_univ [T2Space M] [CompactSpace M] :
    IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R (univ : Set M) :=
  induction_chartBox isPeriodDetermined_empty
    (fun _ _ hc₁ hc₂ a b d =>
      IsPeriodDetermined.union (isStableUnderExtDeriv_tangentialZero hRb hRo)
        (integralVanishesOn_tangentialZero hRb) hc₁ hc₂ a b d)
    (fun _ h => isPeriodDetermined_of_forall_exists_between h)
    fun _ _ h => isPeriodDetermined_of_exists_chartBox hRc hRb hRo h

/-- **On a compact manifold with boundary the chains of class `C^r` are smoothed relative to a
part of the boundary which is closed and open in it.** -/
theorem canSmooth_smoothMapsOfClass [T2Space M] [CompactSpace M] {r : WithTop ℕ∞} (hr : r ≤ ∞) :
    CanSmooth (𝓡∂ n) R (fun j => smoothMapsOfClass (𝓡∂ n) M r j) (univ : Set M) :=
  induction_chartBox canSmooth_empty
    (fun _ _ hc₁ hc₂ a b d =>
      a.union (isAffineStable_smoothMapsOfClass (𝓡∂ n) M r) hc₁ hc₂ b d)
    (fun _ h => canSmooth_of_forall_exists_between h)
    fun _ _ h => canSmooth_of_exists_chartBox hRc hRb hRo
      (fun hB _ _ hσ hσB => boxHomotopy_mem_smoothMapsOfClass hr hB hσB hσ)
      (isAffineStable_smoothMapsOfClass (𝓡∂ n) M r) h

end Manifold.DeRhamPeriods
