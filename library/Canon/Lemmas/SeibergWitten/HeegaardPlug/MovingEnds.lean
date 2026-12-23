/-
The ends of the surface of a moving disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuided
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection

/-!
# The limits of a rigid surface

The surface of a holomorphic disc comes to rest at the ends of the time. Its lines behind the edges
tend to those of a generator. So the wide curve of the disc has the limits of a constant disc.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.tendsto_curve`: the lines behind the edges.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting.isDiscEnd`: **the limits of the
  wide curve.**
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- An edge has its limit also in the page. -/
private theorem IsEdge.tendsto {σ κ ℓ ς y r : ℝ} {C : ℕ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hf : IsEdge σ κ ℓ C ν f) (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1) (hr : r ∈ Ioo 0 ℓ)
    (hy : Tendsto (fun t => f (ς * t, 0)) atTop (𝓝 (y : ℂ))) :
    Tendsto (fun t => f (ς * t, r)) atTop (𝓝 (y : ℂ)) := by
  have h1 := hf.tendsto_edgeCurve (d := 0) (D := 1) (ν' := 0) hκ hς continuousOn_const hr.1 hr.2
    ⟨le_rfl, one_pos⟩ hy
  have h2 : 0 ≤ r / 16 := by linarith [hr.1]
  simpa only [edgeCurve_eq_of_le hr.1 h2, sub_zero] using h1

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B K K' κ ℓ ℓ' η δ₁ η₁ : ℝ}
  {N : AlignedField F A H' P ν ε δ μ B} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
  {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}

/-- **The lines of a surface** behind the edges of its disc tend to those of the ends. -/
theorem AlignedField.RigidSurface.tendsto_curve {q : ℂ → SymmetricProductSpace S g}
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (hμ : μ ∈ Ioc 0 ℓ) (hκ : 0 < κ)
    (hδ : 0 < δ) {j : Fin g ⊕ Fin g} (hν : IsSqueeze w δ (P j) (ν j)) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {x' : ℝ}
    (hx' : Tendsto (fun t => R.edge j (ς * t, 0)) atTop (𝓝 (x' : ℂ))) {r : ℝ}
    (hr : r ∈ Ioo (-ℓ) (N.delay j)) :
    Tendsto (fun t => R.curve j (ς * t, r)) atTop (𝓝 ((N.guide j fun _ => x').curve (0, r))) := by
  have hμℓ : μ < 2 * ℓ := by linarith [hμ.1, hμ.2]
  rw [R.curve_eq]
  obtain hr0 | hr0 := lt_or_ge r 0
  · have h1 : r ≤ μ / 16 := by linarith [hμ.1]
    simp only [N.curve_guide hμ.1 _ _ _ h1]
    exact (R.isEdge j).tendsto hκ hς ⟨by linarith [hμ.1], by linarith [hr.1, hμ.2]⟩ hx'
  rcases hς with rfl | rfl
  · simp only [one_mul] at hx' ⊢
    exact N.tendsto_guide hμ.1 hμℓ hκ hδ hδ hν (R.isEdge j) (.inr rfl) hx' ⟨hr0, hr.2⟩
  · simp only [neg_one_mul] at hx' ⊢
    refine (N.tendsto_guide hμ.1 hμℓ hκ hδ hδ hν (R.isEdge j) (.inl rfl) ?_ ⟨hr0, hr.2⟩).comp
      tendsto_neg_atTop_atBot
    simpa only [Function.comp_def, neg_neg] using hx'.comp tendsto_neg_atBot_atTop

variable [RiemannSurface S] [Nonempty S] {l a₀ a₁ b₁ t : ℝ} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- **The wide curve of a moving disc** has limits at the ends: the tuple and the lines of the end,
and the limits of the frame, the unit field and the normal section. -/
theorem AlignedField.RigidSurface.IsSetting.isDiscEnd
    {R : N.RigidSurface K' κ ℓ' C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀}
    {Ω Z : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X₀ t}
    (h : R.IsSetting Ω Z σ P' B' d' foot R' D)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X₀)
    (hμ : 8 * μ ≤ ℓ) (hℓ : ℓ ≤ ℓ')
    -- the wide curve
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {y z : SymmetricProductSpace S g} {n₁ : ℕ}
    {D₀ : RegularDisc p a b s y z f n₁} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {Γ : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ₁ : ℝ} (hℓ₁ : ℓ₁ ≤ ℓ / 8) {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
    {X : WideCurve M g} (hX : D.IsWideCurve D₀ G Γ K₁ ℓ₁ x₀ x₁ X)
    (hXS : IsCurveSetting N.isFrame u X.v X.Ω X.σ X.P X.B X.d X.foot X.R) (hXZ : IsCompact X.Z)
    -- the limits
    {ς : ℤˣ} {x₂ : SymmetricProductSpace S g} (hx₂ : ς = 1 ∧ x₂ = z ∨ ς = -1 ∧ x₂ = y)
    {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, Tendsto (fun t => R.edge j (((ς : ℤ) : ℝ) * t, 0)) atTop (𝓝 (x' j : ℂ)))
    {Λ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ConvergesAtEnd (fun q => ((Transverse.chartRep D₀.chart (complexStructurePath _)
      (CR.rep D₀.curve)).frameInChart x₂ q).comp (G q)) Λ ς) {v₀ s₀ : M → ℍ[ℝ]}
    (hv₀ : Continuous v₀) (hv : HasEnd N.frame v₀ fun t y => imQ (R.unit (((ς : ℤ) : ℝ) * t) y))
    (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀)
    (hs : HasEnd N.frame s₀ fun t => σ (((ς : ℤ) : ℝ) * t)) :
    N.IsDiscEnd Γ ℓ₁ x₁ u x₂ Λ (fun j r => (N.guide j fun _ => x' j).curve (0, r)) ς v₀ s₀ X := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, rfl⟩ := h
  have hℓ₀ := hP.edge_mem_Ioc
  refine .intro hP ⟨rfl, rfl, rfl, rfl, .rfl⟩ rfl hμ hℓ₁ hX hXS hXZ
    ⟨hx₂, hG, fun j r hr => ?_, hv₀, hv, hs₀, hs⟩
  exact R.tendsto_curve ⟨h₃, by linarith⟩ hP.exponent_pos (hℓ₀.1.trans_le hP.edge_le)
    (hP.isSqueeze j) (by rcases Int.units_eq_one_or ς with rfl | rfl <;> simp) (hx' j)
      ⟨by linarith [hr.1], hr.2⟩

end SeibergWitten.HeegaardPlug
