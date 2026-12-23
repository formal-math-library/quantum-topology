/-
Supports of normal fields along holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Supports of normal fields

Functions that are constant on the normal discs of a holomorphic curve have the values at the
centres. The linearised equation of the curve is local, so its values have compact supports too.

## Main results

* `SeibergWitten.VortexSurface.tsupport_spread_subset`: supports of functions on normal discs.
* `SeibergWitten.VortexSurface.curveOperator_congr`: the linearised equation is local.
* `SeibergWitten.VortexSurface.isTestField_curveOperator`: its values are smooth with compact
  support.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Support

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {d : ℝ} {σ : ℝ → Y → ℍ[ℝ]}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : ℝ → Y → W} {Z : Set (ℝ × Y)}

include hd

/-- The values of a function on normal discs at the centres. -/
theorem spread_of_eq_zero {t : ℝ} {y : Y} (h0 : σ t y = 0) : spread σ d foot η t y = η t y := by
  rw [spread, tubeCutoff, h0, norm_zero, mul_zero, zero_div, sub_zero,
    Real.smoothTransition.one_of_one_le one_le_two, one_smul, hd.eq_self (t, y) h0]

/-- The centres of normal discs where a function does not vanish. -/
theorem mem_of_tsupport_spread
    (h : tsupport (fun p : ℝ × Y => spread σ d foot η p.1 p.2) ⊆ curveRegion σ d foot Z) {t : ℝ}
    {y : Y} (h0 : σ t y = 0) (hη : (t, y) ∈ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2) :
    (t, y) ∈ Z := by
  have h1 : ‖σ t y‖ < d → foot (t, y) ∈ Z := h hη
  rw [h0, norm_zero, hd.eq_self (t, y) h0] at h1
  exact h1 hd.pos

/-- The support of a function on normal discs. -/
theorem tsupport_spread_subset (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (hZ : IsClosed Z)
    (h : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ Z) :
    tsupport (fun p : ℝ × Y => spread σ d foot η p.1 p.2) ⊆ curveRegion σ d foot Z := by
  intro p hp hpd
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.norm continuous_const
  by_contra hpZ
  obtain ⟨⟨q, hq⟩, hqd, hqZ⟩ := mem_closure_iff_nhds'.1 hp _ (inter_mem (hU.mem_nhds hpd)
    ((hd.contMDiffOn.continuousOn.continuousAt (hU.mem_nhds hpd)).preimage_mem_nhds
      (hZ.isOpen_compl.mem_nhds hpZ)))
  exact hqZ (h _ _ (hd.eq_zero q hqd) fun h0 => hq (by simp only [spread, h0, smul_zero]))

end Support

section Local

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ P B η η' : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- The linearised equation depends on the normal field near the point. -/
theorem curveOperator_congr (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), η p.1 p.2 = η' p.1 p.2) :
    curveOperator he u P B σ η t y = curveOperator he u P B σ η' t y := by
  have h1 : ∀ᶠ s in 𝓝 t, η s y = η' s y :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  have h2 : ∀ᶠ z in 𝓝 y, η t z = η' t z :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h
  have h3 (k : Fin 3) : frameDeriv e k (η t) y = frameDeriv e k (η' t) y :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e k y)) (EventuallyEq.mfderiv_eq h2)
  simp only [curveOperator, pathDirac, h3, EventuallyEq.deriv_eq h1, h.self_of_nhds]

/-- The linearised equation on the field zero. -/
theorem curveOperator_zero : curveOperator he u P B σ (fun _ _ => 0) t y = 0 := by
  have h1 := dirac_smul he u y 0 0 0 0
  rw [zero_smul, zero_smul, zero_smul] at h1
  have h2 : (fun i => frameDeriv e i (fun _ : Y => (0 : ℍ[ℝ])) y) = 0 :=
    funext fun i => by
      simp only [frameDeriv, mfderiv_const]
      rfl
  simp [curveOperator, pathDirac, normalVector, h1, h2]

section Smooth

variable {Ω : Set (ℝ × Y)} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hn

/-- Normal fields with compact support. -/
theorem isTestField_normalField {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hη : IsTestField Ω (spread σ d foot η)) : IsTestField Ω (normalField he u v σ d foot η) := by
  have h1 (p : ℝ × Y) (hp : normalField he u v σ d foot η p.1 p.2 ≠ 0) :
      spread σ d foot η p.1 p.2 ≠ 0 := fun h => hp (by simp [normalField, h, alphaPart])
  exact ⟨(contMDiff_alphaMap hn hv).clm_apply hη.1, hη.2.1.mono h1,
    (closure_mono h1).trans hη.2.2⟩

/-- **The values of the linearised equation** on normal fields with compact support. -/
theorem isTestField_curveOperator
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
    (hη : IsTestField Ω η) : IsTestField Ω (curveOperator he u P B σ η) := by
  have h1 : tsupport (fun p : ℝ × Y => curveOperator he u P B σ η p.1 p.2) ⊆
      tsupport fun p : ℝ × Y => η p.1 p.2 := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra h
    refine hp ((curveOperator_congr (η' := fun _ _ => 0) ?_).trans curveOperator_zero)
    exact notMem_tsupport_iff_eventuallyEq.1 h
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      normalVector e σ p.1 p.2 (η p.1 p.2) := by
    have h3 : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => ⟪q.1, q.2⟫ := contDiff_fst.inner ℝ contDiff_snd
    exact ContMDiff.sum fun k _ => (h3.comp_contMDiff
      ((contMDiff_pathDeriv he hσ (unit k)).prodMk_space hη.1)).smul contMDiff_const
  have h3 : IsSmoothFunctionFamily fun t y => star (normalVector e σ t y (η t y)) :=
    IsSmoothFunctionFamily.clm_comp (u := fun t y => normalVector e σ t y (η t y)) h2
      starQuaternionCLM
  exact ⟨(contMDiff_pathDirac hn hP hη.1).sub
    (LargeField.isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) h3 hB),
    hη.2.1.of_isClosed_subset isClosed_closure h1, h1.trans hη.2.2⟩

end Smooth

end Local

/-- Finite sums of smooth functions with compact supports. -/
theorem IsTestField.sum {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {ι : Type*} [Fintype ι] {Ω : Set (ℝ × Y)}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ι → ℝ → Y → W}
    (h : ∀ j, IsTestField Ω (V j)) : IsTestField Ω fun t y => ∑ j, V j t y := by
  have h1 : tsupport (fun p : ℝ × Y => ∑ j, V j p.1 p.2) ⊆
      ⋃ j, tsupport fun p : ℝ × Y => V j p.1 p.2 := by
    refine closure_minimal (fun p hp => ?_) (isClosed_iUnion_of_finite fun j => isClosed_closure)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact mem_iUnion.2 ⟨j, subset_tsupport _ hj⟩
  refine ⟨ContMDiff.sum fun j _ => (h j).1, ?_, h1.trans (iUnion_subset fun j => (h j).2.2)⟩
  exact (isCompact_iUnion fun j => (h j).2.1).of_isClosed_subset isClosed_closure h1

end SeibergWitten.VortexSurface
