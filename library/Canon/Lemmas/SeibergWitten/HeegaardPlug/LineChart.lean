/-
Coordinates along the lines of the fields of a sequence of solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Coordinates along the lines of the fields

The lines of the fields of a plug through the Heegaard surface, and those outside the plug, give
coordinates with values in the product of a surface and an interval.

## Main definitions

* `SeibergWitten.HeegaardPlug.lineChart p t`: coordinates of the product near `(p, t)`.
* `SeibergWitten.HeegaardPlug.PathSequence.IsLineChart P D φ`: coordinates along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.isLineChart_page`,
  `SeibergWitten.HeegaardPlug.IsPlugSequence.isLineChart_back`: these coordinates for a plug.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Coordinates of the product of a surface with the line near the point `(p, t)`. -/
def lineChart (p : X) (t : ℝ) : OpenPartialHomeomorph (ℂ × ℝ) (X × ℝ) :=
  ((Homeomorph.addLeft (chartAt ℂ p p)).prodCongr
    (Homeomorph.addLeft t)).toOpenPartialHomeomorph.trans ((chartAt ℂ p).symm.prod (.refl ℝ))

theorem lineChart_apply (p : X) (t : ℝ) (q : ℂ × ℝ) :
    lineChart p t q = ((chartAt ℂ p).symm (chartAt ℂ p p + q.1), t + q.2) := rfl

theorem mem_lineChart_source {p : X} {t : ℝ} {q : ℂ × ℝ} :
    q ∈ (lineChart p t).source ↔ chartAt ℂ p p + q.1 ∈ (chartAt ℂ p).target := by
  simp [lineChart]

section

variable [IsManifold 𝓘(ℝ, ℂ) ∞ X] {p : X} {t : ℝ}

theorem isSmoothChart_lineChart :
    IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (lineChart p t) := by
  refine ⟨((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).comp
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn fun _ => mem_lineChart_source.1).prodMk
      (contDiff_const.add contDiff_snd).contMDiff.contMDiffOn, ?_⟩
  refine ContMDiffOn.prodMk_space (f := fun x : X × ℝ => -chartAt ℂ p p + chartAt ℂ p x.1)
    (g := fun x : X × ℝ => -t + x.2) (contMDiffOn_const.add ?_)
      (contMDiffOn_const.add contMDiffOn_snd)
  exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).comp contMDiffOn_fst fun x hx => by
    simpa [lineChart] using hx

theorem mfderiv_lineChart {q : ℂ × ℝ} (hq : q ∈ (lineChart p t).source) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (lineChart p t) q (0, 1) = ((0 : ℂ), (1 : ℝ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) (fun q : ℂ × ℝ => chartAt ℂ p p + q.1) q
    (.fst ℝ ℂ ℝ) := (hasFDerivAt_fst.const_add _).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℂ × ℝ => t + q.2) q (.snd ℝ ℂ ℝ) :=
    (hasFDerivAt_snd.const_add _).hasMFDerivAt
  have h3 := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := 1) (x := p)).contMDiffAt
    ((chartAt ℂ p).open_target.mem_nhds (mem_lineChart_source.1 hq))).mdifferentiableAt one_ne_zero
  have h4 := ((h3.hasMFDerivAt.comp q h1).prodMk h2).mfderiv
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm (chartAt ℂ p p + q.1)
  have h5 : (A.comp (.fst ℝ ℂ ℝ)).prod (.snd ℝ ℂ ℝ) (0, 1) = (0, 1) := by simp
  exact (congrArg (fun L => L (0, 1)) h4).trans h5

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- The coordinates `φ` run along the lines of the fields of the sequence `P` for large `n`, and the
fields are steady there. -/
structure PathSequence.IsLineChart (P : PathSequence o) (D : ℝ)
    (φ : OpenPartialHomeomorph (X × ℝ) M) : Prop where
  isSmoothChart : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) φ
  isSteadyAt (x : X × ℝ) (hx : x ∈ φ.source) : P.IsSteadyAt D (φ x)
  eventually_eq (x : X × ℝ) (hx : x ∈ φ.source) : ∀ᶠ q in atTop ×ˢ 𝓝 x,
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) φ q.2 ((0 : ℂ), (1 : ℝ)) =
      (P.field q.1).vector ((P.field q.1).field (φ q.2)) (φ q.2)

namespace PathSequence.IsLineChart

variable {P : PathSequence o} {D t : ℝ} {φ : OpenPartialHomeomorph (X × ℝ) M} {p : X}

/-- The lines in these coordinates. -/
theorem hasMFDerivAt (hφ : P.IsLineChart D φ) {s : ℝ} (hs : (p, s) ∈ φ.source) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => φ (p, s)) s ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) φ (p, s) ((0 : ℂ), (1 : ℝ)))) := by
  have h1 := (hφ.isSmoothChart.contMDiffOn.contMDiffAt
    (φ.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p, s)) s
    ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) := (hasMFDerivAt_const p s).prodMk (hasMFDerivAt_id s)
  exact (h1.hasMFDerivAt.comp s h2).congr_mfderiv (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)

/-- Flow boxes in these coordinates. -/
theorem mfderiv_trans [IsManifold 𝓘(ℝ, ℂ) ∞ X] (hφ : P.IsLineChart D φ) {q : ℂ × ℝ}
    (hq : q ∈ ((lineChart p t).trans φ).source) : ∀ᶠ r in atTop ×ˢ 𝓝 q,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ((lineChart p t).trans φ) r.2 (0, 1) =
        (P.field r.1).vector ((P.field r.1).field ((lineChart p t).trans φ r.2))
          ((lineChart p t).trans φ r.2) := by
  have h1 : Tendsto (lineChart p t) (𝓝 q) (𝓝 (lineChart p t q)) := (lineChart p t).continuousAt hq.1
  have h2 : Tendsto (fun r : ℕ × ℂ × ℝ => (r.1, lineChart p t r.2)) (atTop ×ˢ 𝓝 q)
      (atTop ×ˢ 𝓝 (lineChart p t q)) := tendsto_fst.prodMk (h1.comp tendsto_snd)
  filter_upwards [h2.eventually (hφ.eventually_eq _ hq.2), tendsto_snd.eventually
    (((lineChart p t).trans φ).open_source.mem_nhds hq)] with r hr hr'
  have h3 := mfderiv_comp r.2 ((hφ.isSmoothChart.contMDiffOn.contMDiffAt
    (φ.open_source.mem_nhds hr'.2)).mdifferentiableAt (by simp))
    ((isSmoothChart_lineChart.contMDiffOn.contMDiffAt
      ((lineChart p t).open_source.mem_nhds hr'.1)).mdifferentiableAt (by simp))
  refine (congrArg (fun L => L (0, 1)) h3).trans (Eq.trans ?_ hr)
  exact congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) φ (lineChart p t r.2))
    (mfderiv_lineChart hr'.1)

end PathSequence.IsLineChart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} [CompactSpace M] {A : ℕ → Set M} {D : ℝ}
  {P : PathSequence o}

namespace IsPlugSequence

/-- **The lines through the surface** of a plug. -/
theorem isLineChart_page (h : IsPlugSequence F A D P) : P.IsLineChart D (F 0).page where
  isSmoothChart := (F 0).isSmoothChart_page
  isSteadyAt x hx := h.isSteadyAt (.inl (.inl ((F 0).page.map_source hx)))
  eventually_eq x hx := by
    obtain ⟨N, hN⟩ := (h.isSteadyAt (.inl (.inl ((F 0).page.map_source hx)))).exists_eq
    obtain ⟨m, hm, hmN⟩ :=
      ((h.isThinning.eventually_notMem x hx).and (eventually_ge_atTop N)).exists
    have h1 := ((F 0).page.continuousAt hx).eventually hN
    filter_upwards [(eventually_ge_atTop N).prod_mk
      (h1.and (inter_mem hm ((F 0).page.open_source.mem_nhds hx)))] with q ⟨hq, h2, h3, h4⟩
    have h5 := (F m).isProductAt_page q.2 (by rwa [h.isThinning.page_eq]) h3
    rw [← h.field_eq, h.isThinning.page_eq] at h5
    refine h5.mfderiv_apply.trans ?_
    simp only [ExactField.vector, (h2 m hmN).1, (h2 m hmN).2.1, (h2 q.1 hq).1, (h2 q.1 hq).2.1]

/-- **The lines outside the plug.** -/
theorem isLineChart_back (h : IsPlugSequence F A D P) : P.IsLineChart D (F 0).back where
  isSmoothChart := (F 0).isSmoothChart_back
  isSteadyAt x hx := h.isSteadyAt (.inl (.inr ((F 0).back.map_source hx)))
  eventually_eq x hx := by
    filter_upwards [tendsto_snd.eventually ((F 0).back.open_source.mem_nhds hx)] with q hq
    have h5 := (F q.1).isProductAt_back q.2 (by rwa [h.isThinning.back_eq])
    rw [← h.field_eq, h.isThinning.back_eq] at h5
    exact h5.mfderiv_apply

end IsPlugSequence

end SeibergWitten.HeegaardPlug
