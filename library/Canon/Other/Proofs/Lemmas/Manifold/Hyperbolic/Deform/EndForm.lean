import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndExtension
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameForms
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.StaircaseCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain

/-!
# The two-form of a cocycle that vanishes on the ends

The staircase form of an equivariant cocycle that vanishes on the strips below the horoballs
extends by zero to a closed equivariant two-form on hyperbolic space, which is square integrable
because it is supported in a set that is compact modulo the group.

## Main results

* `Canon.CoreCover.endHoroball`
* `Canon.CoreCover.IsPartition.exists_closed_extension`
-/

noncomputable section

open Set Topology MeasureTheory Filter
open scoped MatrixGroups ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon

open UpperHalfSpace3 EquivariantForm CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- An equivariant continuous two-form supported in the core is square integrable. -/
theorem IsCuspData.isSquareIntegrable_of_eq_zero (hD : IsCuspData Γ g h m l τ) {α : Form 2}
    (hα : ContDiffOn ℝ ∞ α upperHalf) (hequ : IsEquivariant Γ α)
    (h0 : ∀ p, p ∉ coreRegion Γ g h → α p.toEuclidean = 0) : IsSquareIntegrable Γ α := by
  have := hD.properlyDiscontinuous
  have := countable_of_properlyDiscontinuous Γ
  refine ⟨hequ, fun u =>
    ((ContinuousAlternatingMap.apply ℝ Space Sl2 u).continuous.comp_continuousOn hα.continuousOn).aestronglyMeasurable isOpen_upperHalf.measurableSet, ?_⟩
  have hU : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
  obtain ⟨Ω, -, hΩ⟩ := hU.exists_isFundamentalDomain
  refine ⟨Ω, hΩ, ?_⟩
  obtain ⟨K, hK, -, hcov⟩ := hD.exists_isCompact_closedCoreRegion
  have hK' : IsCompact (toEuclidean '' K) := hK.image continuous_toEuclidean
  have hKu : toEuclidean '' K ⊆ upperHalf := image_subset_iff.2 fun p _ =>
    toEuclidean_mem_upperHalf p
  obtain ⟨M, hM⟩ :=
    hK'.exists_bound_of_continuousOn ((contDiffOn_twoField hα).continuousOn.mono hKu)
  set S : Set UpperHalfSpace3 := ⋃ γ : Γ, (fun p => γ • p) ⁻¹' K
  have hS : MeasurableSet S := .iUnion fun γ =>
    (hK.isClosed.preimage (continuous_const_smul γ)).measurableSet
  have hbd : ∀ p, ENNReal.ofReal (normSq α p.toEuclidean) ≤
      S.indicator (fun _ => ENNReal.ofReal (2 * M ^ 2)) p := by
    intro p
    rw [normSq_two]
    by_cases hp : p ∈ coreRegion Γ g h
    · obtain ⟨γ, hγ⟩ := hcov p (coreRegion_subset_closedCoreRegion hp)
      rw [indicator_of_mem (mem_iUnion.2 ⟨γ, hγ⟩)]
      have h1 := hequ.isInvariantField_twoField γ p.toEuclidean (toEuclidean_mem_upperHalf p)
      have h2 := hM _ (mem_image_of_mem toEuclidean hγ)
      rw [chartMap_toEuclidean] at h1
      rw [show γ • p = γ.1 p from rfl, h1,
        isTransport_twoTransport.norm_map γ _ (toEuclidean_mem_upperHalf p)] at h2
      gcongr
    · have h2 : twoField α p.toEuclidean = 0 := by
        refine PiLp.ext fun c => ?_
        simp [twoField, frameForm_apply, h0 p hp]
      simp [h2]
  refine (lintegral_mono hbd).trans_lt ?_
  rw [lintegral_indicator_const hS, Measure.restrict_apply hS]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hfin : hyperbolicMeasure K < ⊤ := by
    rw [← toEuclidean_injective.preimage_image K,
      measurePreserving_toEuclidean.measure_preimage hK'.measurableSet.nullMeasurableSet]
    exact halfMeasure_lt_top_of_isCompact hK' hKu
  refine lt_of_le_of_lt ?_ hfin
  rw [hΩ.measure_eq_tsum K]
  refine le_trans (measure_mono fun x hx => ?_) (measure_iUnion_le _)
  obtain ⟨⟨γ, hγ⟩, hxΩ⟩ := And.intro (mem_iUnion.1 hx.1) hx.2
  exact mem_iUnion.2 ⟨γ⁻¹, ⟨γ • x, hγ, inv_smul_smul γ x⟩, hxΩ⟩

namespace CoreCover

/-- The horoball `i` enlarged by `r`, in coordinates. -/
def endHoroball (g : ι → SL(2, ℂ)) (h : ι → ℝ) (r : ℝ) (i : ι) : Set Space :=
  upperHalf ∩ chartMap (toIsometryEquiv (g i))⁻¹ ⁻¹' {w | h i * Real.exp (-r) < w 2}

/-- The enlarged horoball is open. -/
theorem isOpen_endHoroball (i : ι) : IsOpen (endHoroball g h r i) :=
  (contDiffOn_chartMap _).continuousOn.isOpen_inter_preimage isOpen_upperHalf
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

/-- A point is in the enlarged horoball if it is high enough in the frame. -/
theorem toEuclidean_mem_endHoroball {i : ι} {p : UpperHalfSpace3} :
    p.toEuclidean ∈ endHoroball g h r i ↔ h i * Real.exp (-r) < ((g i)⁻¹ • p).height := by
  simp only [endHoroball, mem_inter_iff, mem_preimage, mem_ofPred_eq, chartMap_toEuclidean,
    toEuclidean_mem_upperHalf, true_and]
  have : (toIsometryEquiv (g i))⁻¹ p = (g i)⁻¹ • p :=
    ((toIsometryEquiv (g i)).symm_apply_eq).2 (smul_inv_smul (g i) p).symm
  rw [this]
  rfl

/-- In the core the enlarged horoball is the strip. -/
theorem mem_endStrip_of_mem_coreRegion {i : ι} {p : UpperHalfSpace3} (hp : p ∈ coreRegion Γ g h)
    (hi : p.toEuclidean ∈ endHoroball g h r i) : p ∈ endStrip g h r i :=
  ⟨toEuclidean_mem_endHoroball.1 hi, by simpa using hp i 1⟩

/-- Cells with a common point in the enlarged horoball meet in the strip. -/
theorem endMeets_of_mem_endHoroball {i : ι} {n : ℕ} {s : Fin (n + 1) → Γ × V} {v : Space}
    (hv : ∀ j, v ∈ toEuclidean '' cell g h c r (s j)) (hi : v ∈ endHoroball g h r i) :
    EndMeets g h c r i s := by
  obtain ⟨p, hp, rfl⟩ := hv 0
  exact ⟨p, mem_iInter.2 fun j => toEuclidean_injective.mem_set_image.1 (hv j),
    mem_endStrip_of_mem_coreRegion hp.2 hi⟩

namespace IsPartition

variable {χ : Γ × V → Space → ℝ} (hχ : IsPartition g h c r χ)
include hχ

variable [Finite ι] (hD : IsCuspData Γ g h m l τ) {y : (Fin 3 → Γ × V) → Sl2}
  (hy : y ∈ cochains g h c r 2) (hyv : ∀ i s, EndMeets g h c r i s → y s = 0)
include hD hy hyv

omit hy in
/-- In the strip the averages of a cocycle that vanishes there vanish. -/
theorem homotopy_eq_zero_endHoroball {i : ι} {s : Fin 2 → Γ × V} {v : Space}
    (h0 : v ∈ toEuclidean '' cell g h c r (s 0)) (h1 : v ∈ toEuclidean '' cell g h c r (s 1))
    (hi : v ∈ endHoroball g h r i) : homotopy χ (constForm y) s v = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_cases hx : χ x v = 0
  · rw [hx]
    exact zero_smul ℝ _
  have hm := (hχ.isAdapted hD).mem_of_mem_tsupport x v ((hχ.isAdapted hD).apply_subset _ h0)
    (subset_tsupport _ hx)
  show χ x v • ContinuousAlternatingMap.constOfIsEmpty ℝ Space (Fin 0) (y (Fin.cons x s)) = 0
  have hall : ∀ j, v ∈ toEuclidean '' cell g h c r ((Fin.cons x s : Fin 3 → Γ × V) j) := fun j => by
    fin_cases j <;> assumption
  rw [hyv i (Fin.cons x s) (endMeets_of_mem_endHoroball hall hi)]
  ext1 u
  exact smul_zero (A := Sl2) (χ x v)

omit hy in
/-- In the strip the averages of the steps of a cocycle that vanishes there vanish. -/
theorem homotopy_step_eq_zero_endHoroball {i : ι} {x : Γ × V} {v : Space}
    (hx : v ∈ toEuclidean '' cell g h c r x) (hi : v ∈ endHoroball g h r i) :
    homotopy χ (step χ (constForm y)) ![x] v = 0 := by
  have hA := hχ.isAdapted hD
  refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
  by_cases hz : χ z v = 0
  · rw [hz]
    exact zero_smul ℝ _
  have hzm := hA.mem_of_mem_tsupport z v (hA.apply_subset _ hx) (subset_tsupport _ hz)
  have key := IsAdapted.step_eq_zero (F := constForm y) (χ := χ)
    (((hA.isOpen_apply x).inter (hA.isOpen_apply z)).inter (isOpen_endHoroball (g := g) (h := h)
      (r := r) i)) (Fin.cons z ![x]) (fun w ⟨u, hu, ⟨⟨hux, huz⟩, hui⟩⟩ v' _ => by
        have hw := hA.mem_of_mem_tsupport w u (hA.apply_subset _ hux) hu
        have hall : ∀ j, u ∈ toEuclidean ''
            cell g h c r ((Fin.cons w (Fin.cons z ![x]) : Fin 3 → Γ × V) j) := fun j => by
          fin_cases j <;> assumption
        rw [constForm, hyv i (Fin.cons w (Fin.cons z ![x])) (endMeets_of_mem_endHoroball hall hui)]
        ext1 u
        rfl) (show v ∈ _ from ⟨⟨hx, hzm⟩, hi⟩)
  show χ z v • step χ (constForm y) (Fin.cons z ![x]) v = 0
  rw [key, smul_zero]

/-- **The closed extension**: the two-form of the cocycle, extended by zero, is smooth, closed and
square integrable, and it vanishes in the enlarged horoballs. -/
theorem exists_closed_extension [Finite V] (hC : IsCoreCover Γ g h c r)
    (hd : coboundary g h c r 2 y = 0) :
    ∃ α : Form 2, ContDiffOn ℝ ∞ α upperHalf ∧ (∀ v ∈ upperHalf, extDeriv α v = 0) ∧
      IsSquareIntegrable Γ α ∧
      (∀ v ∈ toEuclidean '' coreRegion Γ g h, α v = twoForm χ y v) ∧
      ∀ i, ∀ v ∈ endHoroball g h r i, α v = 0 := by
  have hA := hχ.isAdapted hD
  set W : Set Space := toEuclidean '' coreRegion Γ g h
  set α : Form 2 := W.indicator (twoForm χ y) with hα
  have hWu : W ⊆ upperHalf := hA.subset_upperHalf
  have hzero : ∀ i, ∀ v ∈ endHoroball g h r i, α v = 0 := fun i v hi => by
    by_cases hv : v ∈ W
    · rw [hα, indicator_of_mem hv]
      exact hA.twoForm_eq_zero_of_mem hv fun s hs =>
        hyv i s (endMeets_of_mem_endHoroball hs hi)
    · exact indicator_of_notMem hv _
  have hequ : IsEquivariant Γ α := fun γ v hv u => by
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    have hiff : chartMap γ.1 p.toEuclidean ∈ W ↔ p.toEuclidean ∈ W := by
      simp only [W, chartMap_toEuclidean, toEuclidean_injective.mem_set_image]
      exact smul_mem_coreRegion_iff γ
    by_cases hp : p.toEuclidean ∈ W
    · rw [hα, indicator_of_mem hp, indicator_of_mem (hiff.2 hp)]
      exact hχ.isEquivariant_twoForm hD hy γ _ hv u
    · rw [hα, indicator_of_notMem hp, indicator_of_notMem (mt hiff.1 hp)]
      exact (map_zero _).symm
  -- near a point outside the core the form is zero
  have hloc : ∀ v ∈ upperHalf, v ∉ W → α =ᶠ[𝓝 v] fun _ => 0 := fun v hv hW => by
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    obtain ⟨i, γ, hle⟩ : ∃ i, ∃ γ : Γ, h i ≤ ((g i)⁻¹ • γ • p).height := by
      by_contra hne
      push Not at hne
      exact hW ⟨p, hne, rfl⟩
    have hp : (γ • p).toEuclidean ∈ endHoroball g h r i := toEuclidean_mem_endHoroball.2
      ((mul_lt_of_lt_one_right (hD.height_pos i)
        (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hC.radius_pos))).trans_le hle)
    have hN : upperHalf ∩ chartMap γ.1 ⁻¹' endHoroball g h r i ∈ 𝓝 p.toEuclidean :=
      ((contDiffOn_chartMap _).continuousOn.isOpen_inter_preimage isOpen_upperHalf
        (isOpen_endHoroball i)).mem_nhds ⟨hv, by rwa [mem_preimage, chartMap_toEuclidean]⟩
    refine Filter.mem_of_superset hN fun w hw => ?_
    obtain ⟨q, rfl⟩ := exists_toEuclidean_eq hw.1
    show α q.toEuclidean = 0
    by_cases hq : q.toEuclidean ∈ W
    · rw [hα, indicator_of_mem hq]
      refine hA.twoForm_eq_zero_of_mem hq fun s hs => ?_
      have hall : ∀ j, (γ • q).toEuclidean ∈
          toEuclidean '' cell g h c r (CoreCover.translate γ s j) := fun j =>
        mem_image_of_mem _ ((smul_mem_cell_iff γ (s j)).2
          (toEuclidean_injective.mem_set_image.1 (hs j)))
      have hγq : (γ • q).toEuclidean ∈ endHoroball g h r i := by
        have h1 := hw.2
        rwa [mem_preimage, chartMap_toEuclidean] at h1
      have hs' : EndMeets g h c r i (CoreCover.translate γ s) :=
        endMeets_of_mem_endHoroball hall hγq
      have h1 := hyv i _ hs'
      rw [hy.2] at h1
      have h2 := congrArg (Sl2.adjoint γ.1⁻¹) h1
      rwa [map_zero, ← Sl2.adjoint_mul, inv_mul_cancel, Sl2.adjoint_one] at h2
    · exact indicator_of_notMem hq _
  have hcore : ∀ v ∈ W, α =ᶠ[𝓝 v] twoForm χ y := fun v hv =>
    Filter.mem_of_superset (hA.isOpen.mem_nhds hv) fun w hw => indicator_of_mem hw _
  have hsm : ContDiffOn ℝ ∞ α upperHalf := fun v hv => by
    by_cases hW : v ∈ W
    · exact ((hA.contDiffOn_twoForm.contDiffAt (isOpen_upperHalf.mem_nhds hv)).congr_of_eventuallyEq
        (hcore v hW)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hloc v hv hW)).contDiffWithinAt
  refine ⟨α, hsm, fun v hv => ?_, ?_, fun v hv => indicator_of_mem hv _, hzero⟩
  · by_cases hW : v ∈ W
    · rw [(hcore v hW).extDeriv_eq]
      exact hχ.extDeriv_twoForm hD hd hW
    · rw [(hloc v hv hW).extDeriv_eq, extDeriv, fderiv_fun_const, Pi.zero_apply,
        ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, _root_.map_zero]
  · exact hD.isSquareIntegrable_of_eq_zero hsm hequ fun p hp => indicator_of_notMem
      (fun hmem => hp (toEuclidean_injective.mem_set_image.1 hmem)) _

end IsPartition

end CoreCover

end Canon

end
