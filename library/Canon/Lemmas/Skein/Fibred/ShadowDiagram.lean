/-
The shadow diagram of a core system with regular shadows over a surface.
-/
import Canon.Lemmas.Skein.Fibred.CrossingChart
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.Column
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# The shadow diagram of regular cores

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface and let the
shadows on `F` of a core system of `M` be regular.  This file shows that the union of the shadows
is a link diagram on `F` whose marked pair of corners at each crossing is the pair swept
counterclockwise from the upper to the lower branch, in every fibre chart: a shadow diagram of
the cores (`Skein.Fibred.IsShadowDiagram`).

Near a point of the shadow which is not a crossing the shadow is an arc, and near a crossing it
is the union of the two axes of a system of corner coordinates; both follow from the inverse
function theorem and from the compactness of the cores.  The marked pair of corners is defined in
one fibre chart about the crossing.  It is the same in every other fibre chart: the transition
between two fibre charts preserves the orientation of `M`, so the order of the heights of the two
points over the crossing is the same in both charts exactly if the change of base charts
preserves the orientation of the plane, and the change of corner coordinates fixes the two
branches.

## Main results

* `Skein.Fibred.IsFibreChart.planeDet_mul_chartHeight_sub_pos`: two fibre charts order the points
  of a fibre in the same way exactly if the change of base charts has positive determinant.
* `Skein.Fibred.IsRegularOver.isArcAt_shadow`: the shadow is an arc off the crossings.
* `Skein.Fibred.IsRegularOver.isCrossingAt_shadow`: the shadow is a crossing at a double point.
* `Skein.Fibred.IsRegularOver.eventuallyEq_cornerSet`: the pair of corners swept from the upper
  to the lower branch does not depend on the fibre chart.
* `Skein.Fibred.exists_isShadowDiagram`: core systems with regular shadows have a shadow diagram.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

/-! ### Heights in two fibre charts -/

section Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

open Reidemeister

/-- The derivative of the transition between two fibre charts at a point over `y`, followed by
the vertical projection, is the vertical projection followed by the linear map which carries the
velocities of shadows at `y` in the first base chart to those in the second. -/
theorem IsFibreChart.shadowL_fderiv_transition (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {y : F}
    {L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ (σ : ℝ → M) (s : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ s → I.IsInteriorPoint (σ s) →
      p (σ s) = y → deriv (fun t => e' (p (σ t))) s = L (deriv (fun t => e (p (σ t))) s))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : p (ψ q) = y) (hqr : ψ q ∈ range ψ')
    (w : EuclideanSpace ℝ (Fin 3)) :
    shadowL (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) q w) = L (shadowL w) := by
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hτ
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa using h1.const_add q
  have hline0 : q + (0 : ℝ) • w = q := by simp
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => ψ (q + t • w)) 0 := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => q + t • w :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact h.contMDiff.contMDiffAt.comp (0 : ℝ) hc.contMDiff.contMDiffAt
  have key := hL (fun t => ψ (q + t • w)) 0 hsm (h.isInteriorPoint _) (by
    show p (ψ (q + (0 : ℝ) • w)) = y
    rw [hline0, hq])
  -- the velocity of the shadow in the first chart
  have e1 : deriv (fun t : ℝ => e (p (ψ (q + t • w)))) 0 = shadowL w := by
    have hfun : (fun t : ℝ => e (p (ψ (q + t • w)))) = fun t : ℝ => shadowL (q + t • w) :=
      funext fun t => h.chart_proj _
    rw [hfun]
    exact (shadowL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
  -- the velocity of the shadow in the second chart
  have e2 : deriv (fun t : ℝ => e' (p (ψ (q + t • w)))) 0 = shadowL (fderiv ℝ τ q w) := by
    have hd : HasFDerivAt τ (fderiv ℝ τ q) (q + (0 : ℝ) • w) := by
      rw [hline0]
      exact ((h.contDiffAt_transition h' hqr).differentiableAt (by simp)).hasFDerivAt
    have hc := shadowL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd.comp_hasDerivAt (0 : ℝ) hline)
    have hev : (fun t : ℝ => e' (p (ψ (q + t • w)))) =ᶠ[𝓝 0]
        ⇑shadowL ∘ τ ∘ fun t : ℝ => q + t • w := by
      have hcont : ContinuousAt (fun t : ℝ => ψ (q + t • w)) 0 :=
        h.contMDiff.continuous.continuousAt.comp hline.continuousAt
      have hmem : ψ (q + (0 : ℝ) • w) ∈ range ψ' := by rwa [hline0]
      filter_upwards [hcont.preimage_mem_nhds (h'.isOpen_range.mem_nhds hmem)] with t ht
      exact h'.chart_proj_fibreInv ht
    rw [hev.deriv_eq]
    exact hc.deriv
  rw [← e2, key, e1]

/-- **Heights in two fibre charts.**  Let `L` be the linear map which carries the velocities of
shadows at `y` in the base chart of a first fibre chart to those in the base chart of a second
one.  If the determinant of `L` is positive, the two charts order the points of the fibre over
`y` in the same way, and if it is negative, in opposite ways: for two different interior points
over `y`, the determinant times the product of the two differences of heights is positive. -/
theorem IsFibreChart.planeDet_mul_chartHeight_sub_pos (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {y : F} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    {L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ (σ : ℝ → M) (s : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ s → I.IsInteriorPoint (σ s) →
      p (σ s) = y → deriv (fun t => e' (p (σ t))) s = L (deriv (fun t => e (p (σ t))) s))
    {x₁ x₂ : M} (hx₁ : I.IsInteriorPoint x₁) (hx₂ : I.IsInteriorPoint x₂) (hp₁ : p x₁ = y)
    (hp₂ : p x₂ = y) (hne : x₁ ≠ x₂) :
    0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) *
      ((chartHeight ψ x₁ - chartHeight ψ x₂) * (chartHeight ψ' x₁ - chartHeight ψ' x₂)) := by
  set D : ℝ := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) with hD
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hτ
  -- the vertical line over `y` in the first chart
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 3) := fun z => planeLift (e y) + heightLift z with hℓ
  have hℓ2 : ∀ z, ℓ z 2 = z := fun z => by
    simp [hℓ, planeLift, heightLift, ContinuousLinearMap.toSpanSingleton_apply]
  have hpℓ : ∀ z, p (ψ (ℓ z)) = y := fun z => by
    rw [h.proj, shadow_planeLift_add_heightLift, e.left_inv hy]
  have hmem : ∀ z, ψ (ℓ z) ∈ range ψ' := fun z =>
    h'.mem_range _ (h.isInteriorPoint _) (by rw [hpℓ]; exact hy')
  have hℓd : ∀ z, HasDerivAt ℓ (EuclideanSpace.single 2 (1 : ℝ)) z := fun z => by
    have h1 : HasDerivAt (fun z : ℝ => heightLift z) (heightLift 1) z := heightLift.hasDerivAt
    have h2 : heightLift 1 = EuclideanSpace.single 2 (1 : ℝ) := by
      simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]
    rw [h2] at h1
    exact h1.const_add _
  -- the height in the second chart along the line
  set f : ℝ → ℝ := fun z => τ (ℓ z) 2 with hf
  have hfd : ∀ z, HasDerivAt f (fderiv ℝ τ (ℓ z) (EuclideanSpace.single 2 1) 2) z := fun z => by
    have h1 : HasFDerivAt τ (fderiv ℝ τ (ℓ z)) (ℓ z) :=
      ((h.contDiffAt_transition h' (hmem z)).differentiableAt (by simp)).hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt z
      (h1.comp_hasDerivAt z (hℓd z))
  have hsign : ∀ z, 0 < D * deriv f z := fun z => by
    have hpos := h.planeDet_mul_fderiv_transition_pos h' (hmem z)
    rw [h.shadowL_fderiv_transition h' hL (hpℓ z) (hmem z),
      h.shadowL_fderiv_transition h' hL (hpℓ z) (hmem z)] at hpos
    have s0 : shadowL (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    have s1 : shadowL (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [s0, s1] at hpos
    rw [(hfd z).deriv]
    exact hpos
  -- the two points on the line
  have hpt : ∀ x : M, I.IsInteriorPoint x → p x = y →
      ψ (ℓ (chartHeight ψ x)) = x ∧ chartHeight ψ' x = f (chartHeight ψ x) := by
    intro x hx hpx
    have hxr : x ∈ range ψ := h.mem_range x hx (by rw [hpx]; exact hy)
    have hxr' : x ∈ range ψ' := h'.mem_range x hx (by rw [hpx]; exact hy')
    have hq : ℓ (chartHeight ψ x) = fibreInv ψ x := by
      have h1 := planeLift_add_heightLift (fibreInv ψ x)
      have h2 : (!₂[fibreInv ψ x 0, fibreInv ψ x 1] : EuclideanSpace ℝ (Fin 2)) = e y := by
        rw [← hpx, h.chart_proj_fibreInv hxr]
        ext i
        fin_cases i <;> simp
      rw [h2] at h1
      rw [hℓ, h.chartHeight_eq hxr]
      exact h1
    have hψ : ψ (ℓ (chartHeight ψ x)) = x := by rw [hq, h.apply_fibreInv hxr]
    refine ⟨hψ, ?_⟩
    rw [h'.chartHeight_eq hxr', hf]
    show fibreInv ψ' x 2 = fibreInv ψ' (ψ (ℓ (chartHeight ψ x))) 2
    rw [hψ]
  obtain ⟨hψ₁, hf₁⟩ := hpt x₁ hx₁ hp₁
  obtain ⟨hψ₂, hf₂⟩ := hpt x₂ hx₂ hp₂
  have hz : chartHeight ψ x₁ ≠ chartHeight ψ x₂ := by
    intro hz
    apply hne
    rw [← hψ₁, ← hψ₂, hz]
  rw [hf₁, hf₂]
  rcases lt_trichotomy D 0 with hDneg | hD0 | hDpos
  · have hanti : StrictAnti f := strictAnti_of_deriv_neg fun z => by
      have := hsign z
      nlinarith
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have := hanti hlt
      have h3 : (chartHeight ψ x₁ - chartHeight ψ x₂) *
          (f (chartHeight ψ x₁) - f (chartHeight ψ x₂)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      exact mul_pos_of_neg_of_neg hDneg h3
    · have := hanti hgt
      have h3 : (chartHeight ψ x₁ - chartHeight ψ x₂) *
          (f (chartHeight ψ x₁) - f (chartHeight ψ x₂)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      exact mul_pos_of_neg_of_neg hDneg h3
  · have := hsign 0
    rw [hD0, zero_mul] at this
    exact absurd this (lt_irrefl _)
  · have hmono : StrictMono f := strictMono_of_deriv_pos fun z => by
      have := hsign z
      nlinarith
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have := hmono hlt
      exact mul_pos hDpos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · have := hmono hgt
      exact mul_pos hDpos (mul_pos (by linarith) (by linarith))

end Height

/-! ### The shadow of a core system -/

section Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The shadow of a core, read in the base chart of a fibre chart, is smooth near every parameter
whose shadow lies in the domain of the chart. -/
theorem IsFibreChart.eventually_contDiffAt_comp_core (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source) :
    ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ (fun t => e (p (c i t))) t := by
  filter_upwards [(hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds hs)] with t ht
  exact h.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i t) ht

/-- The shadow of a core stays in the domain of a chart of the base for parameters near one whose
shadow lies there. -/
theorem IsFibred.exists_forall_comp_core_mem_source (hp : IsFibred o p) (hc : IsCoreSystem I c)
    {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a : ℝ, |a| < ρ → p (c i (s + a)) ∈ e.source := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs))
  refine ⟨ρ, hρ, fun a ha => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  simpa using ha

/-- The union of the shadows of the curves of a core system is compact. -/
theorem IsFibred.isCompact_shadow (hp : IsFibred o p) (hc : IsCoreSystem I c) :
    IsCompact {y | ∃ i s, p (c i s) = y} := by
  have h : {y | ∃ i s, p (c i s) = y} = ⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1 := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, s, rfl⟩
      refine ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      have := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at this
      rw [this]
    · rintro ⟨i, s, -, rfl⟩
      exact ⟨i, s, rfl⟩
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image (hp.continuous_comp_core hc i)

/-- **Cores with shadow near a point.**  Every point `y` of the base has an open neighbourhood
`W` such that every point of the cores with shadow in `W` has its parameter within `δ` of a
parameter of the same core with shadow `y`. -/
theorem IsFibred.exists_isOpen_forall_near [T2Space F] (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (y : F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set F, IsOpen W ∧ y ∈ W ∧
      ∀ j t, p (c j t) ∈ W → ∃ t', p (c j t') = y ∧ |t - t'| < δ := by
  set U : Fin n → Set ℝ := fun j => {t | ∃ t', p (c j t') = y ∧ |t - t'| < δ} with hU
  have hUo : ∀ j, IsOpen (U j) := by
    intro j
    have hUj : U j = ⋃ t' ∈ {t' | p (c j t') = y}, Metric.ball t' δ := by
      ext t
      simp [hU, Real.dist_eq]
    rw [hUj]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hclosed : ∀ j, IsClosed ((fun s => p (c j s)) '' (Icc (0 : ℝ) 1 \ U j)) := fun j =>
    ((isCompact_Icc.diff (hUo j)).image (hp.continuous_comp_core hc j)).isClosed
  refine ⟨⋂ j, ((fun s => p (c j s)) '' (Icc (0 : ℝ) 1 \ U j))ᶜ,
    isOpen_iInter_of_finite fun j => (hclosed j).isOpen_compl, ?_, fun j t ht => ?_⟩
  · rw [mem_iInter]
    rintro j ⟨s, ⟨-, hsU⟩, hs⟩
    exact hsU ⟨s, hs, by simpa using hδ⟩
  · rw [mem_iInter] at ht
    have hfr : c j (Int.fract t) = c j t := by
      have := hc.apply_add_intCast j (Int.fract t) ⌊t⌋
      rw [Int.fract_add_floor] at this
      exact this.symm
    have hmem : Int.fract t ∈ U j := by
      by_contra hcon
      exact ht j ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hcon⟩,
        by simp only [hfr]⟩
    obtain ⟨t', ht', hd⟩ := hmem
    refine ⟨t' + ⌊t⌋, by rw [hc.apply_add_intCast]; exact ht', ?_⟩
    have e1 : t - (t' + ⌊t⌋) = Int.fract t - t' := by
      rw [← Int.self_sub_floor]
      ring
    rw [e1]
    exact hd

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The shadow is an arc off the crossings.**  Near a point of the shadow of a core system with
regular shadows which is not a crossing, the shadow is a smooth arc. -/
theorem IsRegularOver.isArcAt_shadow [T2Space F] (hp : IsSmoothlyFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ) {i : Fin n} {s : ℝ}
    (hy : p (c i s) ∉ crossingSet p c) :
    IsArcAt {y | ∃ i s, p (c i s) = y} (p (c i s)) := by
  obtain ⟨e, ψ, h, hs⟩ := hp.1 (c i s) (hc.2.2.2.2 i s)
  have he : IsSmoothChart (𝓡 2) e := hp.2 e ψ h
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (p (c i t)) with hγ₁
  have hT : deriv γ₁ s ≠ 0 := hreg.1 e ψ h i s (mem_univ _) hs
  -- a line across the shadow
  set N : EuclideanSpace ℝ (Fin 2) := !₂[-(deriv γ₁ s 1), deriv γ₁ s 0] with hN
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => γ₁ s + (t - s) • N with hγ₂
  have hγ : γ₁ s = γ₂ s := by simp [hγ₂]
  have hγ₂sm : ContDiff ℝ ∞ γ₂ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hγ₂d : deriv γ₂ s = N := by
    have h1 : HasDerivAt (fun t : ℝ => (t - s) • N) ((1 : ℝ) • N) s :=
      ((hasDerivAt_id s).sub_const s).smul_const N
    have h2 := h1.const_add (γ₁ s)
    rw [one_smul] at h2
    exact h2.deriv
  have hdet : planeDet (deriv γ₁ s) (deriv γ₂ s) ≠ 0 := by
    rw [hγ₂d]
    intro h0
    apply hT
    have h1 : deriv γ₁ s 0 * deriv γ₁ s 0 + deriv γ₁ s 1 * deriv γ₁ s 1 = 0 := by
      simpa [planeDet, hN] using h0
    ext k
    fin_cases k
    · show deriv γ₁ s 0 = 0
      nlinarith [mul_self_nonneg (deriv γ₁ s 0), mul_self_nonneg (deriv γ₁ s 1)]
    · show deriv γ₁ s 1 = 0
      nlinarith [mul_self_nonneg (deriv γ₁ s 0), mul_self_nonneg (deriv γ₁ s 1)]
  obtain ⟨κ, hκ, hκsm⟩ := exists_isCrossingChart he
    (h.eventually_contDiffAt_comp_core hp.1 hc hs)
    (Eventually.of_forall fun t => hγ₂sm.contDiffAt) hs hγ hdet
  obtain ⟨r, hr, huniq⟩ := hκ.exists_forall_eq
  obtain ⟨ρ, hρ, hsrc⟩ := hp.1.exists_forall_comp_core_mem_source hc hs
  set δ : ℝ := min r ρ with hδdef
  have hδ : 0 < δ := lt_min hr hρ
  obtain ⟨W, hWo, hyW, hcol⟩ := hp.1.exists_isOpen_forall_near hc (p (c i s)) hδ
  set U : Set F := W ∩ (κ.source ∩ κ ⁻¹' {x | |x 0| < δ ∧ |x 1| < δ}) with hU
  have hUo : IsOpen U := hWo.inter (κ.isOpen_inter_preimage (isOpen_plane_box δ))
  refine isArcAt_iff.2 ⟨κ.restrOpen U hUo, hκsm.restrOpen U hUo, ?_, hκ.apply_self,
    fun q hq => ?_⟩
  · rw [κ.restrOpen_source]
    refine ⟨hκ.mem_source, hyW, hκ.mem_source, ?_⟩
    rw [mem_preimage, hκ.apply_self]
    exact ⟨by simpa using hδ, by simpa using hδ⟩
  · rw [κ.restrOpen_source] at hq
    obtain ⟨hqκ, hqW, -, hq0, hq1⟩ := hq
    change q ∈ {y | ∃ i s, p (c i s) = y} ↔ κ q 1 = 0
    constructor
    · rintro ⟨j, t, rfl⟩
      obtain ⟨t', ht', hd⟩ := hcol j t hqW
      have hsame : i = j ∧ ∃ k : ℤ, t' = s + k := by
        by_contra hne
        exact hy ⟨i, j, s, t', rfl, ht', hne⟩
      obtain ⟨rfl, k, rfl⟩ := hsame
      have hpt : c i t = c i (s + (t - (s + k))) := by
        have := hc.apply_add_intCast i (s + (t - (s + k))) k
        rw [← this]
        congr 1
        ring
      have heq : e (p (c i t)) =
          cornerMap γ₁ γ₂ s s (EuclideanSpace.single 0 (t - (s + k))) := by
        rw [cornerMap_of_apply_one_eq_zero hγ (by simp), hpt]
        simp [hγ₁]
      rw [huniq (EuclideanSpace.single 0 (t - (s + k)))
        (by simpa using hd.trans_le (min_le_left _ _)) (by simpa using hr) _ hqκ heq]
      simp
    · intro h1
      have heq := hκ.apply_eq q hqκ
      rw [cornerMap_of_apply_one_eq_zero hγ h1] at heq
      have hmem : p (c i (s + κ q 0)) ∈ e.source := hsrc _ (hq0.trans_le (min_le_right _ _))
      exact ⟨i, s + κ q 0, (e.injOn (hκ.source_subset hqκ) hmem heq).symm⟩

/-- The reflection of the plane is smooth. -/
theorem contDiff_planeMirror : ContDiff ℝ ∞ planeMirror := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-v 0, v 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa using (contDiff_euclidean.1 contDiff_id (0 : Fin 2)).neg
    · simpa using contDiff_euclidean.1 contDiff_id (1 : Fin 2)
  exact h

/-- **The shadow is a crossing at a double point.**  Let two different parameter points of a core
system with regular shadows have the same shadow, and let `κ` be smooth corner coordinates there
for the two branches read in the base chart of a fibre chart.  Then near this point the shadow is
a transverse crossing of two arcs, and the pair of opposite corners on which the product of the
two corner coordinates has the sign of the determinant of the two velocities is a pair of
opposite corners of this crossing. -/
theorem IsRegularOver.isCrossingAt_shadow [T2Space F] (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ) (h : IsFibreChart o p e ψ)
    {i j : Fin n} {s s' : ℝ} (hij : p (c i s) = p (c j s'))
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k)) (hs : p (c i s) ∈ e.source)
    {κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hκ : IsCrossingChart e (fun t => e (p (c i t))) (fun t => e (p (c j t))) s s' (p (c i s)) κ)
    (hκsm : IsSmoothChart (𝓡 2) κ) :
    IsCrossingAt {y | ∃ i s, p (c i s) = y} (p (c i s))
      ((fun q => 0 < κ q 0 * (planeDet (deriv (fun t => e (p (c i t))) s)
        (deriv (fun t => e (p (c j t))) s') * κ q 1) : F → Prop) :
          Filter.Germ (𝓝 (p (c i s))) Prop) := by
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (p (c i t)) with hγ₁
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (p (c j t)) with hγ₂
  have hγ : γ₁ s = γ₂ s' := by
    show e (p (c i s)) = e (p (c j s'))
    rw [hij]
  set d : ℝ := planeDet (deriv γ₁ s) (deriv γ₂ s') with hd
  have hd0 : d ≠ 0 :=
    planeDet_ne_zero_of_linearIndependent (hreg.2.1 e ψ h i j s s' (mem_univ _) hs hij hne)
  have hs' : p (c j s') ∈ e.source := hij ▸ hs
  obtain ⟨r, hr, huniq⟩ := hκ.exists_forall_eq
  obtain ⟨ρ₁, hρ₁, hsrc₁⟩ := hp.exists_forall_comp_core_mem_source hc hs
  obtain ⟨ρ₂, hρ₂, hsrc₂⟩ := hp.exists_forall_comp_core_mem_source hc hs'
  set δ : ℝ := min r (min ρ₁ ρ₂) with hδdef
  have hδ : 0 < δ := lt_min hr (lt_min hρ₁ hρ₂)
  have hδr : δ ≤ r := min_le_left _ _
  have hδ₁ : δ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, hWo, hyW, hcol⟩ := hreg.exists_isOpen_column hp hc hij hne hδ
  set U : Set F := W ∩ (κ.source ∩ κ ⁻¹' {x | |x 0| < δ ∧ |x 1| < δ}) with hU
  have hUo : IsOpen U := hWo.inter (κ.isOpen_inter_preimage (isOpen_plane_box δ))
  have hmem : p (c i s) ∈ (κ.restrOpen U hUo).source := by
    rw [κ.restrOpen_source]
    refine ⟨hκ.mem_source, hyW, hκ.mem_source, ?_⟩
    rw [mem_preimage, hκ.apply_self]
    exact ⟨by simpa using hδ, by simpa using hδ⟩
  -- in the corner coordinates the shadow is the union of the two axes
  have hK : ∀ q ∈ (κ.restrOpen U hUo).source,
      (q ∈ {y | ∃ i s, p (c i s) = y} ↔ κ q 0 = 0 ∨ κ q 1 = 0) := by
    intro q hq
    rw [κ.restrOpen_source] at hq
    obtain ⟨hqκ, hqW, -, hq0, hq1⟩ := hq
    constructor
    · rintro ⟨j', t, rfl⟩
      rcases hcol j' t hqW with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩
      · right
        have hpt : c j' t = c j' (s + (t - s - k)) := by
          have := hc.apply_add_intCast j' (s + (t - s - k)) k
          rw [← this]
          congr 1
          ring
        have heq : e (p (c j' t)) =
            cornerMap γ₁ γ₂ s s' (EuclideanSpace.single 0 (t - s - k)) := by
          rw [cornerMap_of_apply_one_eq_zero hγ (by simp), hpt]
          simp [hγ₁]
        rw [huniq (EuclideanSpace.single 0 (t - s - k)) (by simpa using hk.trans_le hδr)
          (by simpa using hr) _ hqκ heq]
        simp
      · left
        have hpt : c j' t = c j' (s' + (t - s' - k)) := by
          have := hc.apply_add_intCast j' (s' + (t - s' - k)) k
          rw [← this]
          congr 1
          ring
        have heq : e (p (c j' t)) =
            cornerMap γ₁ γ₂ s s' (EuclideanSpace.single 1 (t - s' - k)) := by
          rw [cornerMap_of_apply_zero_eq_zero (by simp), hpt]
          simp [hγ₂]
        rw [huniq (EuclideanSpace.single 1 (t - s' - k)) (by simpa using hr)
          (by simpa using hk.trans_le hδr) _ hqκ heq]
        simp
    · rintro (h0 | h1)
      · have heq := hκ.apply_eq q hqκ
        rw [cornerMap_of_apply_zero_eq_zero h0] at heq
        exact ⟨j, s' + κ q 1, (e.injOn (hκ.source_subset hqκ)
          (hsrc₂ _ (hq1.trans_le hδ₂)) heq).symm⟩
      · have heq := hκ.apply_eq q hqκ
        rw [cornerMap_of_apply_one_eq_zero hγ h1] at heq
        exact ⟨i, s + κ q 0, (e.injOn (hκ.source_subset hqκ)
          (hsrc₁ _ (hq0.trans_le hδ₁)) heq).symm⟩
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · -- the determinant is negative: reflect the first coordinate
    have hm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ planeMirror.toOpenPartialHomeomorph
        planeMirror.toOpenPartialHomeomorph.source :=
      contDiff_planeMirror.contMDiff.contMDiffOn
    have hm' : ContMDiffOn (𝓡 2) (𝓡 2) ∞ planeMirror.toOpenPartialHomeomorph.symm
        planeMirror.toOpenPartialHomeomorph.target :=
      contDiff_planeMirror.contMDiff.contMDiffOn
    have hval : ∀ q, (κ.restrOpen U hUo ≫ₕ planeMirror.toOpenPartialHomeomorph) q =
        !₂[-(κ q 0), κ q 1] := fun q => rfl
    have hsrcm : (κ.restrOpen U hUo ≫ₕ planeMirror.toOpenPartialHomeomorph).source =
        (κ.restrOpen U hUo).source := by simp
    refine isCrossingAt_iff.2 ⟨κ.restrOpen U hUo ≫ₕ planeMirror.toOpenPartialHomeomorph,
      (hκsm.restrOpen U hUo).trans hm hm', by rw [hsrcm]; exact hmem, ?_, fun q hq => ?_, ?_⟩
    · rw [hval, hκ.apply_self]
      ext k
      fin_cases k <;> simp
    · rw [hsrcm] at hq
      rw [hK q hq, hval]
      simp
    · refine Filter.Germ.coe_eq.2 (Eventually.of_forall fun q => propext ?_)
      show 0 < κ q 0 * (d * κ q 1) ↔ 0 < -(κ q 0) * κ q 1
      have e1 : κ q 0 * (d * κ q 1) = -d * (-(κ q 0) * κ q 1) := by ring
      rw [e1]
      exact mul_pos_iff_of_pos_left (neg_pos.2 hneg)
  · refine isCrossingAt_iff.2 ⟨κ.restrOpen U hUo, hκsm.restrOpen U hUo, hmem, hκ.apply_self,
      hK, ?_⟩
    refine Filter.Germ.coe_eq.2 (Eventually.of_forall fun q => propext ?_)
    show 0 < κ q 0 * (d * κ q 1) ↔ 0 < κ q 0 * κ q 1
    rw [mul_left_comm]
    exact mul_pos_iff_of_pos_left hpos

/-- **The pair of corners swept from the upper to the lower branch does not depend on the fibre
chart.**  Let two different parameter points `(i, s)`, `(j, s')` of a core system with regular
shadows have the same shadow, let `(i, s)` be the upper one in a fibre chart over `e₀`, and let
`κ₀` be corner coordinates for the two branches read in `e₀`, the upper branch first.  In any
other fibre chart over a chart `e`, whichever of the two points is the upper one there, the pair
of opposite corners swept from the upper to the lower branch read in `e` is, near the crossing
and for all small sizes, the set on which the product of the two coordinates of `κ₀` has the
sign of the determinant of the two velocities read in `e₀`. -/
theorem IsRegularOver.eventuallyEq_cornerSet (hp : IsSmoothlyFibred o p) (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ)
    {e₀ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ ψ : EuclideanSpace ℝ (Fin 3) → M} (h₀ : IsFibreChart o p e₀ ψ₀)
    (h : IsFibreChart o p e ψ) {i j : Fin n} {s s' : ℝ} (hij : p (c i s) = p (c j s'))
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k)) (hs₀ : p (c i s) ∈ e₀.source)
    (hs : p (c i s) ∈ e.source) (hup₀ : chartHeight ψ₀ (c j s') < chartHeight ψ₀ (c i s))
    {κ₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hκ₀ : IsCrossingChart e₀ (fun t => e₀ (p (c i t))) (fun t => e₀ (p (c j t))) s s'
      (p (c i s)) κ₀) :
    (chartHeight ψ (c j s') < chartHeight ψ (c i s) → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      (fun q => q ∈ cornerSet e (fun t => e (p (c i t))) (fun t => e (p (c j t))) s s' η)
        =ᶠ[𝓝 (p (c i s))] fun q => 0 < κ₀ q 0 * (planeDet (deriv (fun t => e₀ (p (c i t))) s)
          (deriv (fun t => e₀ (p (c j t))) s') * κ₀ q 1)) ∧
    (chartHeight ψ (c i s) < chartHeight ψ (c j s') → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      (fun q => q ∈ cornerSet e (fun t => e (p (c j t))) (fun t => e (p (c i t))) s' s η)
        =ᶠ[𝓝 (p (c i s))] fun q => 0 < κ₀ q 0 * (planeDet (deriv (fun t => e₀ (p (c i t))) s)
          (deriv (fun t => e₀ (p (c j t))) s') * κ₀ q 1)) := by
  obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h hs₀ hs
  set D : ℝ := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) with hD
  set d₀ : ℝ := planeDet (deriv (fun t => e₀ (p (c i t))) s)
    (deriv (fun t => e₀ (p (c j t))) s') with hd₀
  have hT₁ : deriv (fun t => e (p (c i t))) s = L (deriv (fun t => e₀ (p (c i t))) s) :=
    hL (c i) s (hc.1 i).contMDiffAt (hc.2.2.2.2 i s) rfl
  have hT₂ : deriv (fun t => e (p (c j t))) s' = L (deriv (fun t => e₀ (p (c j t))) s') :=
    hL (c j) s' (hc.1 j).contMDiffAt (hc.2.2.2.2 j s') hij.symm
  have hd : planeDet (deriv (fun t => e (p (c i t))) s) (deriv (fun t => e (p (c j t))) s') =
      D * d₀ := by
    rw [hT₁, hT₂]
    exact planeDet_map (LinearMap.toContinuousLinearMap
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) _ _
  have hxne : c i s ≠ c j s' := fun hx => hne (hc.2.2.2.1 i j s s' hx)
  have hheight := h₀.planeDet_mul_chartHeight_sub_pos h hs₀ hs hL (hc.2.2.2.2 i s)
    (hc.2.2.2.2 j s') rfl hij.symm hxne
  have hdne : D * d₀ ≠ 0 := by
    rw [← hd]
    exact planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e ψ h i j s s' (mem_univ _) hs hij hne)
  have hs' : p (c j s') ∈ e.source := hij ▸ hs
  have hγ : (fun t => e (p (c i t))) s = (fun t => e (p (c j t))) s' := by
    show e (p (c i s)) = e (p (c j s'))
    rw [hij]
  -- corner coordinates in the second chart
  obtain ⟨κ, hκ, -⟩ := exists_isCrossingChart (hp.2 e ψ h)
    (h.eventually_contDiffAt_comp_core hp.1 hc hs) (h.eventually_contDiffAt_comp_core hp.1 hc hs')
    hs hγ (by rw [hd]; exact hdne)
  have hsign := IsCrossingChart.eventually_sign_eq (α := fun t => p (c i t))
    (β := fun t => p (c j t)) (hp.1.continuous_comp_core hc i).continuousAt
    (hp.1.continuous_comp_core hc j).continuousAt hij hκ₀ hκ
  obtain ⟨η₁, hη₁, hgerm⟩ := hκ.exists_eventuallyEq
  constructor
  · intro hup
    have hDpos : 0 < D :=
      (mul_pos_iff_of_pos_right (mul_pos (sub_pos.2 hup₀) (sub_pos.2 hup))).1 hheight
    refine ⟨η₁, hη₁, fun η hη => ?_⟩
    have h2 := hgerm η hη.1 hη.2.le fun x => 0 < x 0 *
      (planeDet (deriv (fun t => e (p (c i t))) s) (deriv (fun t => e (p (c j t))) s') * x 1)
    have h3 : (fun q => q ∈ cornerSet e (fun t => e (p (c i t))) (fun t => e (p (c j t)))
        s s' η) = fun q => q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2), |x 0| < η ∧
          |x 1| < η ∧ 0 < x 0 * (planeDet (deriv (fun t => e (p (c i t))) s)
            (deriv (fun t => e (p (c j t))) s') * x 1) ∧
          e q = cornerMap (fun t => e (p (c i t))) (fun t => e (p (c j t))) s s' x :=
      funext fun q => propext mem_cornerSet_iff
    rw [h3]
    filter_upwards [h2, hsign] with q hq hsq
    rw [hq]
    exact propext (mul_mul_pos_iff_of_sign_eq (hsq 0) (hsq 1)
      (by rw [hd, sign_mul, sign_pos hDpos, one_mul]))
  · intro hup
    have hDneg : D < 0 := by
      have h1 : (chartHeight ψ₀ (c i s) - chartHeight ψ₀ (c j s')) *
          (chartHeight ψ (c i s) - chartHeight ψ (c j s')) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.2 hup₀) (sub_neg.2 hup)
      by_contra hcon
      have h2 : D * ((chartHeight ψ₀ (c i s) - chartHeight ψ₀ (c j s')) *
          (chartHeight ψ (c i s) - chartHeight ψ (c j s'))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) h1.le
      exact absurd hheight (not_lt.2 h2)
    refine ⟨η₁, hη₁, fun η hη => ?_⟩
    have h2 := hgerm η hη.1 hη.2.le fun x => 0 < x 1 *
      (planeDet (deriv (fun t => e (p (c j t))) s') (deriv (fun t => e (p (c i t))) s) * x 0)
    have h3 : (fun q => q ∈ cornerSet e (fun t => e (p (c j t))) (fun t => e (p (c i t)))
        s' s η) = fun q => q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2), |x 0| < η ∧
          |x 1| < η ∧ 0 < x 1 * (planeDet (deriv (fun t => e (p (c j t))) s')
            (deriv (fun t => e (p (c i t))) s) * x 0) ∧
          e q = cornerMap (fun t => e (p (c i t))) (fun t => e (p (c j t))) s s' x :=
      funext fun q => propext (mem_cornerSet_swap_iff hγ)
    rw [h3]
    filter_upwards [h2, hsign] with q hq hsq
    rw [hq]
    have hsw : planeDet (deriv (fun t => e (p (c j t))) s') (deriv (fun t => e (p (c i t))) s) =
        -D * d₀ := by
      rw [planeDet_swap, hd, neg_mul]
    have e1 : κ₀ q 1 * (d₀ * κ₀ q 0) = κ₀ q 0 * (d₀ * κ₀ q 1) := by ring
    rw [← e1]
    exact propext (mul_mul_pos_iff_of_sign_eq (hsq 1) (hsq 0)
      (by rw [hsw, sign_mul, sign_pos (neg_pos.2 hDneg), one_mul]))

/-- **The marked pair of corners at a crossing.**  Let two different parameter points of a core
system with regular shadows have the same shadow, the first being the upper one in some fibre
chart.  Then there is a germ of a subset of the surface at this point which is a pair of opposite
corners of the crossing of the shadow and which, in every fibre chart and for every pair of
parameter points over the crossing, is the pair of corners swept from the upper to the lower
branch, of all small sizes. -/
theorem IsRegularOver.exists_mark_of_chartHeight_lt [T2Space F] (hp : IsSmoothlyFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ)
    {e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → M} (h₀ : IsFibreChart o p e₀ ψ₀) {i j : Fin n} {s s' : ℝ}
    (hij : p (c i s) = p (c j s')) (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k))
    (hs₀ : p (c i s) ∈ e₀.source) (hup₀ : chartHeight ψ₀ (c j s') < chartHeight ψ₀ (c i s)) :
    ∃ m : Filter.Germ (𝓝 (p (c i s))) Prop,
      IsCrossingAt {y | ∃ i s, p (c i s) = y} (p (c i s)) m ∧
      ∀ e ψ, IsFibreChart o p e ψ → ∀ i' j' t t', p (c i' t) = p (c i s) →
        p (c j' t') = p (c i s) → p (c i s) ∈ e.source → ¬ (i' = j' ∧ ∃ k : ℤ, t' = t + k) →
        chartHeight ψ (c j' t') < chartHeight ψ (c i' t) →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
          m = ((fun q => q ∈ cornerSet e (fun u => e (p (c i' u))) (fun u => e (p (c j' u)))
            t t' η : F → Prop) : Filter.Germ (𝓝 (p (c i s))) Prop) := by
  have hs₀' : p (c j s') ∈ e₀.source := hij ▸ hs₀
  have hγ₀ : (fun t => e₀ (p (c i t))) s = (fun t => e₀ (p (c j t))) s' := by
    show e₀ (p (c i s)) = e₀ (p (c j s'))
    rw [hij]
  obtain ⟨κ₀, hκ₀, hκ₀sm⟩ := exists_isCrossingChart (hp.2 e₀ ψ₀ h₀)
    (h₀.eventually_contDiffAt_comp_core hp.1 hc hs₀)
    (h₀.eventually_contDiffAt_comp_core hp.1 hc hs₀') hs₀ hγ₀
    (planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e₀ ψ₀ h₀ i j s s' (mem_univ _) hs₀ hij hne))
  refine ⟨_, hreg.isCrossingAt_shadow hp.1 hc h₀ hij hne hs₀ hκ₀ hκ₀sm, ?_⟩
  intro e ψ h i' j' t t' hi' hj' hs hne' hup
  -- the parameter points over the crossing are the two given ones
  have key : ∀ (a : Fin n) (u : ℝ), p (c a u) = p (c i s) →
      (a = i ∧ ∃ m : ℤ, u = s + m) ∨ (a = j ∧ ∃ m : ℤ, u = s' + m) := by
    intro a u hu
    rcases hreg.2.2 i j a s s' u (mem_univ _) hij (hij.symm.trans hu.symm) with
      h1 | ⟨h1, m, hm⟩ | ⟨h1, m, hm⟩
    · exact absurd h1 hne
    · exact Or.inr ⟨h1.symm, m, hm⟩
    · exact Or.inl ⟨h1.symm, m, hm⟩
  have hper : ∀ (a : Fin n) (u : ℝ),
      (fun t => e (p (c a t))) (u + 1) = (fun t => e (p (c a t))) u := fun a u => by
    show e (p (c a (u + 1))) = e (p (c a u))
    rw [hc.2.1 a u]
  have both := hreg.eventuallyEq_cornerSet hp hc h₀ h hij hne hs₀ hs hup₀ hκ₀
  rcases key i' t hi' with ⟨hi, m₁, ht⟩ | ⟨hi, m₁, ht⟩ <;>
    rcases key j' t' hj' with ⟨hj, m₂, ht'⟩ | ⟨hj, m₂, ht'⟩
  · refine absurd ⟨hi.trans hj.symm, m₂ - m₁, ?_⟩ hne'
    rw [ht, ht']
    push_cast
    ring
  · subst hi hj ht ht'
    rw [hc.apply_add_intCast, hc.apply_add_intCast] at hup
    obtain ⟨η₀, hη₀, hev⟩ := both.1 hup
    refine ⟨η₀, hη₀, fun η hη => ?_⟩
    rw [cornerSet_add_intCast (hper _) (hper _) m₁ m₂ η]
    exact Filter.Germ.coe_eq.2 (hev η hη).symm
  · subst hi hj ht ht'
    rw [hc.apply_add_intCast, hc.apply_add_intCast] at hup
    obtain ⟨η₀, hη₀, hev⟩ := both.2 hup
    refine ⟨η₀, hη₀, fun η hη => ?_⟩
    rw [cornerSet_add_intCast (hper _) (hper _) m₁ m₂ η]
    exact Filter.Germ.coe_eq.2 (hev η hη).symm
  · refine absurd ⟨hi.trans hj.symm, m₂ - m₁, ?_⟩ hne'
    rw [ht, ht']
    push_cast
    ring

/-- **The marked pair of corners at a crossing of the shadow.**  At every crossing of the shadow
of a core system with regular shadows there is a germ of a subset of the surface which is a pair
of opposite corners of the crossing and which, in every fibre chart, is the pair of corners swept
from the upper to the lower branch, of all small sizes. -/
theorem IsRegularOver.exists_mark [T2Space F] (hp : IsSmoothlyFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ) {y : F}
    (hy : y ∈ crossingSet p c) :
    ∃ m : Filter.Germ (𝓝 y) Prop, IsCrossingAt {y | ∃ i s, p (c i s) = y} y m ∧
      ∀ e ψ, IsFibreChart o p e ψ → ∀ i j s s', p (c i s) = y → p (c j s') = y →
        y ∈ e.source → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
        chartHeight ψ (c j s') < chartHeight ψ (c i s) →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
          m = ((fun q => q ∈ cornerSet e (fun t => e (p (c i t))) (fun t => e (p (c j t)))
            s s' η : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
  obtain ⟨i, j, s, s', h1, h2, hne⟩ := hy
  obtain ⟨e₀, ψ₀, h₀, hs₀⟩ := hp.1 (c i s) (hc.2.2.2.2 i s)
  have hij : p (c i s) = p (c j s') := h1.trans h2.symm
  have hxne : c i s ≠ c j s' := fun hx => hne (hc.2.2.2.1 i j s s' hx)
  -- the two points over the crossing have different heights
  have hhne : chartHeight ψ₀ (c i s) ≠ chartHeight ψ₀ (c j s') := by
    intro heq
    have hpos := h₀.planeDet_mul_chartHeight_sub_pos h₀ hs₀ hs₀
      (L := LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (fun σ s _ _ _ => rfl)
      (hc.2.2.2.2 i s) (hc.2.2.2.2 j s') rfl hij.symm hxne
    rw [heq, sub_self, zero_mul, mul_zero] at hpos
    exact lt_irrefl _ hpos
  rcases lt_or_gt_of_ne hhne with hlt | hgt
  · have hne' : ¬ (j = i ∧ ∃ k : ℤ, s = s' + k) := by
      rintro ⟨hji, k, hk⟩
      refine hne ⟨hji.symm, -k, ?_⟩
      rw [hk]
      push_cast
      ring
    subst h2
    exact hreg.exists_mark_of_chartHeight_lt hp hc h₀ hij.symm hne' (hij ▸ hs₀) hlt
  · subst h1
    exact hreg.exists_mark_of_chartHeight_lt hp hc h₀ hij hne hs₀ hgt

end Shadow

/-! ### The shadow diagram -/

section Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **Core systems with regular shadows have a shadow diagram.**  Let `p : M → F` be smoothly
fibred over the surface `F` and let the shadows of a core system of `M` be regular.  Then the
union of the shadows, with the pair of opposite corners swept from the upper to the lower branch
marked at every crossing, is a link diagram on `F`. -/
theorem exists_isShadowDiagram [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) : ∃ D, IsShadowDiagram o p c D := by
  classical
  choose m hm1 hm2 using fun (y : F) (hy : y ∈ crossingSet p c) => hreg.exists_mark hp hc hy
  set mark : (y : F) → Filter.Germ (𝓝 y) Prop := fun y =>
    if hy : y ∈ crossingSet p c then m y hy
    else ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) with hmark
  refine ⟨{ carrier := {y | ∃ i s, p (c i s) = y}
            mark := mark
            isCompact_carrier := hp.1.isCompact_shadow hc
            local_model := ?_
            mark_eq := ?_
            end_mem := ?_ }, rfl, ?_⟩
  · rintro y ⟨i, s, rfl⟩
    by_cases hy : p (c i s) ∈ crossingSet p c
    · right
      left
      simp only [hmark, dif_pos hy]
      exact hm1 _ hy
    · left
      exact hreg.isArcAt_shadow hp hc hy
  · intro y hy
    by_cases hyc : y ∈ crossingSet p c
    · exfalso
      apply hy
      simp only [hmark, dif_pos hyc]
      exact hm1 y hyc
    · simp only [hmark, dif_neg hyc]
  · rintro y ⟨i, s, rfl⟩ hb
    exfalso
    obtain ⟨e, ψ, h, hs⟩ := hp.1 (c i s) (hc.2.2.2.2 i s)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_isSmoothChart (hp.2 e ψ h) hs) hb
  · intro e ψ h i j s s' hij hs hne hup
    have hy : p (c i s) ∈ crossingSet p c := ⟨i, j, s, s', rfl, hij.symm, hne⟩
    show ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, mark (p (c i s)) = _
    simp only [hmark, dif_pos hy]
    exact hm2 _ hy e ψ h i j s s' rfl hij.symm hs hne hup

end Diagram

end Skein.Fibred
