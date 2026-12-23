/-
An open set around the image of a tangency, seen in half-disc coordinates.
-/
import Canon.Lemmas.SkeinCount.Stability.Crossing
import Canon.Lemmas.SkeinCount.Tangency.HalfDisc

/-!
# The open set around a tangency

Where an injective curve is transverse except at one boundary point, the image of this point has
small open neighbourhoods whose frontier contains no interior hit of the chain and whose preimage
lies in given half-disc coordinates.

## Main results

* `SkeinsOnBranes.NodalMap.exists_open_halfDisc`: the neighbourhood and its preimage in the
  half-disc.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Around the image of a boundary point of an injective curve, transverse elsewhere, there is an
open set without hit of the chain on its frontier whose preimage is in a half-disc.  The part of the
half-disc which goes there is open and reaches the diameter near its centre. -/
theorem NodalMap.exists_open_halfDisc [T2Space X] (u : NodalMap E X) {s : ℝ} {p : u.carrier}
    (hdim : finrank ℝ E = 6) (htr : u.IsTransverseOff B s {p})
    (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) (hJt : (σ s).IsTamed J)
    (hJc : B.IsCompatible s J) (hinj : Function.Injective u.toFun) {R : ℝ} {χ : ℂ → u.carrier}
    {τ : ℂ → EuclideanSpace ℝ (Fin 2)} (hχ : u.IsHalfDiscParam p R χ τ) {W : Set X}
    (hW : W ∈ 𝓝 (u.toFun p)) :
    ∃ O : Set X, IsOpen O ∧ u.toFun p ∈ O ∧ closure O ⊆ W ∧
      (∀ q ∈ (𝓡∂ 2).interior u.carrier, ∀ w, u.toFun q = B.chainMap s w →
        u.toFun q ∉ frontier O) ∧
      (∀ q, u.toFun q ∈ closure O → ∃ z : ℂ, ‖z‖ < R ∧ 0 ≤ z.im ∧ χ z = q) ∧
      IsOpen {z : ℂ | ‖z‖ < R ∧ 0 < z.im ∧ u.toFun (χ z) ∈ O} ∧
      (∀ z ∈ closure {z : ℂ | ‖z‖ < R ∧ 0 < z.im ∧ u.toFun (χ z) ∈ O},
        ‖z‖ < R ∧ u.toFun (χ z) ∈ closure O) ∧
      ∃ ρ, 0 < ρ ∧ ρ < R ∧ ∀ x ∈ Icc (-ρ) ρ, ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im →
        z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im ∧ u.toFun (χ z) ∈ O} := by
  have hR := hχ.pos
  have hu : Continuous u.toFun := u.contMDiff_toFun.continuous
  have hhalf : R / 2 < R := half_lt_self hR
  set Q : Set u.carrier := (χ '' {z | ‖z‖ < R / 2 ∧ 0 ≤ z.im})ᶜ
  have hQc : IsClosed (u.toFun '' Q) :=
    ((hχ.isOpen_image _ hhalf.le).isClosed_compl.isCompact.image hu).isClosed
  have hpQ : u.toFun p ∉ u.toFun '' Q := fun h =>
    (hinj.mem_set_image.1 h) ⟨0, ⟨by simpa using hR, le_rfl⟩, hχ.map_zero⟩
  obtain ⟨O, hO, hpO, hcl, hfr⟩ := u.exists_open_frontier_avoid hdim htr hhol hJt hJc
    (fun q hq => congrArg u.toFun hq) (inter_mem hW (hQc.isOpen_compl.mem_nhds hpQ))
  have hpre : ∀ q, u.toFun q ∈ closure O → ∃ z : ℂ, (‖z‖ < R / 2 ∧ 0 ≤ z.im) ∧ χ z = q :=
    fun q hq => not_not.1 fun h => (hcl hq).2 ⟨q, h, rfl⟩
  have hsub : {z : ℂ | ‖z‖ < R ∧ 0 < z.im ∧ u.toFun (χ z) ∈ O} ⊆ halfDisc (R / 2) := by
    rintro z ⟨hz, hi, hzO⟩
    obtain ⟨w, hw, hwz⟩ := hpre _ (subset_closure hzO)
    rw [← hχ.injOn ⟨hw.1.le.trans hhalf.le, hw.2⟩ ⟨hz.le, hi.le⟩ hwz]
    exact ⟨hw.1.le, hw.2⟩
  have hcont : ContinuousOn (fun z => u.toFun (χ z)) (halfDisc R) :=
    hu.comp_continuousOn hχ.continuousOn
  refine ⟨O, hO, hpO, hcl.trans inter_subset_left, hfr, fun q hq => ?_, ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨z, hz, hzq⟩ := hpre q hq
    exact ⟨z, hz.1.trans hhalf, hz.2, hzq⟩
  · have h1 : IsOpen {z : ℂ | ‖z‖ < R ∧ 0 < z.im} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have h2 : {z : ℂ | ‖z‖ < R ∧ 0 < z.im ∧ u.toFun (χ z) ∈ O} =
        {z : ℂ | ‖z‖ < R ∧ 0 < z.im} ∩ (fun z => u.toFun (χ z)) ⁻¹' O :=
      Set.ext fun z => and_assoc.symm
    rw [h2]
    exact (hcont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩).isOpen_inter_preimage h1 hO
  · have hcd : IsClosed (halfDisc (R / 2)) :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im)
    have h1 := closure_minimal hsub hcd hz
    refine ⟨h1.1.trans_lt hhalf, ?_⟩
    exact ((hcont z ⟨h1.1.trans hhalf.le, h1.2⟩).mono fun w hw =>
      ⟨hw.1.le, hw.2.1.le⟩).mem_closure hz fun w hw => hw.2.2
  · have h0 : ∀ᶠ z in 𝓝[halfDisc R] (0 : ℂ), u.toFun (χ z) ∈ O :=
      (hcont 0 ⟨by simpa using hR.le, le_rfl⟩).eventually_mem
        (hO.mem_nhds (show u.toFun (χ 0) ∈ O from hχ.map_zero.symm ▸ hpO))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h0)
    have hm : 0 < min ε R := lt_min hε hR
    refine ⟨min ε R / 2, half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _),
      fun x hx => ?_⟩
    have hxm : ‖(x : ℂ)‖ < min ε R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.2 hx).trans_lt (half_lt_self hm)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxm] with z hz hi
    have hzR : ‖z‖ < R := (show ‖z‖ < min ε R from hz).trans_le (min_le_right _ _)
    exact ⟨hzR, hi, hball z (by simpa using (show ‖z‖ < min ε R from hz).trans_le (min_le_left _ _))
      ⟨hzR.le, hi.le⟩⟩

end SkeinsOnBranes
