/-
The surface of a holomorphic disc at the ends of the time, on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingAtlas

/-!
# The ends of the surface of a disc

The surface of a holomorphic disc lies over a wide strip. At the ends of the time it comes to rest,
and the functions on the strip have limits. They are given by the limit of the disc and by those of
the sheets behind the edges.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.exists_areRestingSheets`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **The surface of a disc has resting sheets.** -/
theorem DiscSetting.exists_areRestingSheets (hD : IsPlugDiagram a b c T) {s : S}
    (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {Ω : Set (ℝ × M)} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hR' : IsCurveSetting D.field.isFrame D.u D.v Ω D.σ D.form D.spinor D.radius D.foot R')
    -- the pages
    {r : ℝ} (hr : 0 < r) {E Z : Set ℂ} (hE : D.IsOverPages (8 * D.μ) r E) {π₀ : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap R.chart R.curve E π₀ N N')
    (hZE : ∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z → discPlace ε D.μ z ∈ E) (hZ : IsClosed Z)
    -- the end
    {ς : ℤˣ} {z : SymmetricProductSpace S g} (hz : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x) {T₀ : ℝ}
    (hZT : ∀ z ∈ Z, ((ς : ℤ) : ℝ) * z.im < T₀) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ConvergesAtEnd (fun q => ((Transverse.chartRep R.chart (complexStructurePath _)
      (CR.rep R.curve)).frameInChart z q).comp (G q)) Λ₀ ς) (hΛ₀ : ContinuousOn Λ₀ (Ioo 0 1))
    {σ₀ : M → ℍ[ℝ]} (hσ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₀)
    (hσ : HasEnd D.field.frame σ₀ fun t => D.σ (((ς : ℤ) : ℝ) * t))
    {φ : Fin g → OpenPartialHomeomorph S ℂ} {m : Fin g → ℂ} {ρ : Fin g → ℝ}
    (hφ : ArePointCharts φ m ρ z)
    -- the sheets
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
    {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {B : Fin g ⊕ Fin g → Set ℝ} {m' c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (hS : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j) (S₀ j) (B j)
      (m' j) (c' j)) (hx₁ : ∀ j, x₁ j ≤ 0) {K' ℓ' : ℝ} (hℓ' : ℓ' ≤ ℓ / 8) {q : Fin g → Bool → ℝ}
    {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {W W' : Fin g → ℝ × ℝ →ᵇ ℝ} {π : ℝ × M → ℂ}
    {L₁ L₁' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} :
    let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    let π₁ (p : ℝ × M) : ℂ := (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π₀ p
    let L₀ (p : ℝ × M) := (N p).comp ((G ((π₀ p).re, (π₀ p).im)).comp e)
    let L₀' (p : ℝ × M) := (N' p).comp ((G ((π₀ p).re, (π₀ p).im)).comp ((k₀ * I : ℂ) • e))
    (D.edgeSheets F₁ E' k n₂ S₀).IsAtlas D.field.isFrame D.u D.v Ω D.σ D.form D.spinor D.radius
      D.foot K' (4 * D.μ) ℓ' Z q (edgePlaces x₁) π₁ L₀ L₀' S₁ W W' →
    (D.edgeSheets F₁ E' k n₂ S₀).IsJoined (4 * D.μ) ℓ' (edgePlaces x₁) π₁ L₀ L₀' π L₁ L₁' →
    ∀ {δ' : ℝ}, δ' ∈ Ioc 0 ℓ' →
    -- the limits of the sheets
    ∀ {Q₁ : Fin g × Bool → ℝ → M} {l₁ l₁' : Fin g × Bool → ℝ → ℂ →L[ℝ] ℍ[ℝ]},
    (∀ κ, ∀ x ∈ edgeInterval (4 * D.μ) δ' (edgePlaces x₁) κ,
      let l₀ := comap re (𝓝 x) ⊓ comap (fun z => ((ς : ℤ) : ℝ) * z.im) atTop
      let j := edgeHandle κ.1 κ.2
      Tendsto (fun z => (F₁ j z).2) l₀ (𝓝 (Q₁ κ x)) ∧
        Tendsto (fun z => (derivMap D.field.frame D.σ (F₁ j z)).comp (E' j z)) l₀ (𝓝 (l₁ κ x)) ∧
          Tendsto (k j) l₀ (𝓝 (l₁' κ x))) →
    -- the limits of the pages
    let w (i : Fin g) : ℂ := m i + coordinate (φ i) (m i) (ρ i) z
    let Q (i : Fin g) (ζ v : ℂ) : ℝ × M := F.pagePoint ε ζ ((φ i).symm v)
    let Λ (i : Fin g) (x : ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ] :=
      (fderiv ℝ (fun v => σ₀ (Q i x v).2) (w i)).comp ((fderiv ℝ (fun v =>
        coordinate (φ i) (m i) (ρ i) ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
          (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)).comp ((Λ₀ (discPlace ε D.μ x).re).comp e))
    ∀ {h : Fin g → ℝ → ℍ[ℝ]}, (∀ i, ∀ x ∈ Ioo (0 : ℝ) 1,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => Q i ζ (w i)) x (1 : ℂ) =
        tangentVector D.field.frame (Q i x (w i)) (h i x)) →
    let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
      (EuclideanSpace.proj i).restrictScalars ℝ
    let q := edgePlaces x₁
    ∃ T₁ F', AreRestingSheets D.field.isFrame D.u (1 - 2 * ε) ((ς : ℤ) : ℝ) T₁
      (fun i => Icc (q i false - 4 * D.μ / 2) (q i true + 4 * D.μ / 2)) D.v Ω D.σ π L₁ L₁'
      (Sum.elim (fun _ : Fin g => Ioo 0 1) (edgeInterval (4 * D.μ) δ' q))
      (Sum.elim (fun _ => Icc (δ' / 4) (1 - δ' / 4)) fun κ => if κ.2
        then Icc (1 - δ' / 2) (q κ.1 true + 4 * D.μ / 2)
        else Icc (q κ.1 false - 4 * D.μ / 2) (δ' / 2))
      (Sum.elim (fun i x => (Q i x (w i)).2) Q₁) (Sum.elim Λ fun κ x => (l₁ κ x).comp (pr κ.1))
      (Sum.elim (fun i x => (ContinuousLinearMap.mul ℝ ℍ[ℝ] (h i x)⁻¹).comp ((Λ i x).comp
        (I • .id ℝ (EuclideanSpace ℂ (Fin g))))) fun κ x => (l₁' κ x).comp (pr κ.1)) F' := by
  intro k₀ e π₁ L₀ L₀' hA hj δ' hδ' Q₁ l₁ l₁' h₁ w Q Λ h hh pr q
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · exact ⟨0, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      ⟨0, fun _ h => isEmptyElim h.2.choose⟩, fun _ h => isEmptyElim h.2.choose⟩
  have hε := hP.mem_Ioc
  have hμ := D.pos
  have hℓ := hP.edge_mem_Ioc
  obtain ⟨T₁, h2⟩ := hm.exists_areRestingSheets hD R hP hr hE (T₀ := T₀)
    (fun z hz hT => hZE z hz fun h => ((hZT z (interior_subset h)).trans_le hT).false) hz hG hΛ₀ hσ₀
    hσ hφ hh (δ' := δ' / 4) (by linarith [hδ'.1])
  refine ⟨max T₁ T₀, _, hA.areRestingSheets hR' hj ⟨by linarith [hδ'.1, hδ'.2], by linarith [hℓ.2]⟩
    (by linarith) (fun i => ⟨hx₁ _, ?_⟩) hZ (le_max_left _ _)
    (fun z hz => (hZT z hz).trans_le (le_max_right _ _)) (fun i s z hz => ?_) hδ' h2 h₁⟩
  · simp only [edgePlaces, if_true]
    linarith [hx₁ (.inl i)]
  · obtain ⟨h3, h4⟩ := mem_sheetPart_edgePlaces.1 hz
    rcases le_or_gt (edgeCoord (zeroSign (edgeHandle i s)) z).re
      (-D.field.delay (edgeHandle i s) / (1 - 2 * ε)) with h5 | h5
    · exact congrArg Prod.fst ((hS _).axis z ⟨by linarith, h5⟩).1
    · exact congrArg Prod.fst ((hS _).line z ⟨h5, by linarith [hℓ.1]⟩).1

end SeibergWitten.HeegaardPlug
