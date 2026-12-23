/-
The limits of wide curves at rest in the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCurve

/-!
# The limits of curves at rest

The wide curve of a constant disc does not move. So it has limits at both ends of the time: they are
the constant disc, its frame, its lines behind the edges, its unit field and its normal section.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsRestingCurve.isDiscEnd`: **the limits**.
* `SeibergWitten.HeegaardPlug.convergesAtEnd_frameInChart_const`: the limit of the frame.
* `SeibergWitten.HeegaardPlug.AlignedField.IsRestingCurve.contDiffOn_and_bijective`: the frame is
  smooth and invertible.
-/

open FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A chart has the derivative one at its point. -/
private theorem mfderiv_extChartAt_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X] {x y : X} (h : y = x) (w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y w = w := by
  subst h
  rw [mfderiv_extChartAt_self]
  rfl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o}
  {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {X : WideCurve M g}
  {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

/-- The frame of a constant disc does not move. -/
private theorem frameInChart_comp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : S}
    (R : RegularDisc p a b z x x (.const _ x) 0) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G q v) = Λ₀ q.1 v)
    {q : ℝ × ℝ} (hq : q ∈ strip) :
    ((Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)).frameInChart x q).comp
      (G q) = Λ₀ q.1 :=
  ContinuousLinearMap.ext fun v => (mfderiv_extChartAt_eq
    ((R.isSectionOf.2 q hq).symm.trans (stripForm_const x q)) _).trans (hG q hq v)

/-- The frame of a constant disc tends to itself. -/
theorem convergesAtEnd_frameInChart_const {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : S}
    (R : RegularDisc p a b z x x (.const _ x) 0) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G q v) = Λ₀ q.1 v)
    (ς : ℤˣ) : ConvergesAtEnd (fun q => ((Transverse.chartRep R.chart (complexStructurePath _)
      (CR.rep R.curve)).frameInChart x q).comp (G q)) Λ₀ ς := by
  refine fun n => ⟨1, one_pos, 0, 0, fun p hp _ => ?_⟩
  rw [zero_mul, norm_le_zero_iff]
  exact (iteratedFDerivWithin_congr (f := 0) (fun q hq => sub_eq_zero.2
    (frameInChart_comp_eq R hG hq)) hp n).trans (by simp)

/-- The frame of a curve at rest is smooth and invertible. -/
theorem AlignedField.IsRestingCurve.contDiffOn_and_bijective
    (h : N.IsRestingCurve s u G x x' W X) (hΛ₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Λ₀ s v = W s v) :
    ContDiffOn ℝ ∞ Λ₀ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective (Λ₀ s) := by
  obtain ⟨-, K, κ, ℓ, t, K₁, D, p, _, R, G', -, -, -, -, -, -, -, -, hG', hW, -⟩ := h
  let r := Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)
  have hr := R.isOver_chartRep
  have h0 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (s, (0 : ℝ)) ∈ HeegaardFloer.strip := ⟨hs, trivial⟩
  have h1 (q : ℝ × ℝ) (hq : q ∈ HeegaardFloer.strip) :
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin g → ℂ) x).source := by
    rw [show r.map q = x from (R.isSectionOf.2 q hq).symm.trans (stripForm_const x q)]
    exact mem_extChartAt_source x
  have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (r.frameInChart x (s, 0)).comp (G' (s, 0)) = Λ₀ s :=
    frameInChart_comp_eq R (fun q hq v => (hW q hq v).trans (hΛ₀ _ hq.1 v).symm) (h0 hs)
  constructor
  · have h3 : ContDiffOn ℝ ∞ (r.frameInChart x) HeegaardFloer.strip := fun q hq =>
      (Orientation.contDiffWithinAt_frameInChart hr hq (h1 q hq)).1
    have h4 : ContDiffOn ℝ ∞ (fun s : ℝ => (s, (0 : ℝ))) (Icc 0 1) := by fun_prop
    exact ((h3.comp h4 fun s hs => h0 hs).clm_comp
      (hG'.contDiffOn.comp h4 fun s hs => h0 hs)).congr fun s hs => (h2 s hs).symm
  · intro s hs
    rw [← h2 s hs]
    exact (ContinuousLinearMap.isUnit_iff_bijective.1 (Orientation.frameInChart_inverse
      (hr.2.1 _ (h0 hs)) (h1 _ (h0 hs)))).comp (hG'.bijective (h0 hs))

/-- **The limits of a curve at rest** are the curve itself. -/
theorem AlignedField.IsRestingCurve.isDiscEnd [CompactSpace M] (h : N.IsRestingCurve s u G x x' W X)
    (hX : IsCurveSetting N.isFrame u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hΛ₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Λ₀ s v = W s v) (ς : ℤˣ) :
    N.IsDiscEnd (s.axis o ι a b c T L) (ε * δ / 10) (N.rayPlace s s.strip) u x Λ₀
      (fun j r => (N.guide j fun _ => x' j).curve (0, r)) ς (fun y => imQ (X.v 0 y)) (X.σ 0) X := by
  obtain ⟨hZ, K, κ, ℓ, t, K₁, D, p, _, R, G', hP, hμ, hεδ, hN, hD, rfl, -, hcurve, -, hW, hX'⟩ := h
  obtain ⟨hv, hσ, -⟩ := hX'.setting_eq
  obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hN
  obtain rfl := eq_of_heq hN
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (X.v 0 y) :=
    (imQCLM.contDiff.contMDiff.comp hX.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) :=
    hX.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h3 {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
      HasEnd D.field.frame f fun _ => f :=
    hasEnd_of_eq D.field.isFrame (σ := fun _ => f) (hf.comp contMDiff_snd) (R := 0)
      fun _ _ _ _ _ => rfl
  refine .intro hP ⟨rfl, rfl, rfl, rfl, .rfl⟩ rfl hμ (by linarith [hP.edge_mem_Ioc.1]) hX' hX
    (by simp [hZ]) {
      tuple := by rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
      frame := convergesAtEnd_frameInChart_const R
        (fun q hq v => (hW q hq v).trans (hΛ₀ _ hq.1 v).symm) ς
      line := fun j r _ => by simp only [hD.curve_eq j, hcurve j, tendsto_const_nhds]
      continuous := h1.continuous
      unit := ?_
      contMDiff := h2
      normal := ?_ }
  · simpa only [hD.field_eq, hv] using h3 h1
  · simpa only [hD.section_eq, hσ] using h3 h2

end SeibergWitten.HeegaardPlug
