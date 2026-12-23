/-
The wide curves of the lines near holomorphic discs, over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ComplexPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearMotions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRays

/-!
# The lines near a disc over the rays

A line near the surface of a holomorphic disc in a plug has a wide curve. Over the rays of the
handles this curve is explicit, so the line can be exchanged with others.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting.isRayCurve`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Metric
open SeibergWitten.VortexSurface Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {s : FineScale w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ K' κ' ℓ' η l a₀ t δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ} {σ₀ : Option ℂ}

/-- **The wide curve of a line near a disc** has the section of the line, and over the rays of the
handles it is explicit. -/
theorem RigidSurface.IsSetting.isRayCurve
    {R : N.RigidSurface K' κ' ℓ' C η (fun ζ => stripForm q (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀}
    {Ω Z' : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right
      (fun ζ => stripForm q (ζ.re, ζ.im)) X₀ t} (hD : R.IsSetting Ω Z' σ P' B' d' foot R' D)
    (hP : IsDiscPlan F s.handle P ν ε δ K κ ℓ l a₀ s.strip s.right
      (fun ζ => stripForm q (ζ.re, ζ.im)) X₀) (hs : 156 ≤ s.room) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s₀ : S}
    {x₁ x₂ : SymmetricProductSpace S g} {n₀ : ℕ} {D' : RegularDisc p a b s₀ x₁ x₂ q n₀}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {r : ℝ} (hG : IsWideFrame D' P ν X₀ r G)
    {Z : StripSize g} (hZ : N.IsStripSize s Z) (hℓ : 32 * Z.ℓ ≤ ℓ) (hK : 4 * Z.K ≤ Z.exchange)
    {X : WideCurve M g} (hX : D.IsWideCurve D' G (s.axis o ι a b c T L) Z.K (4 * Z.ℓ)
      (N.rayPlace s s.right) (N.rayPlace s s.strip) X) (hS : ∀ q ∈ HeegaardFloer.strip, X.S q =
        widePotential (Transverse.chartRep D'.chart (complexStructurePath _) (CR.rep D'.curve)) G
          (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I))
    (hX' : X.IsWide N.isFrame u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
    (X.v = R.unit ∧ X.σ = σ ∧ X.P = P' ∧ X.B = B' ∧ X.d = d' ∧ X.foot = foot) ∧
      N.IsRayCurve s Z N.isFrame u X := by
  obtain ⟨_, _, hμ, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hD
  have hε := hP.mem_Ioc
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h0 : 0 < Z.ℓ := by
    rw [hZ.ℓ_eq]
    exact div_pos (mul_pos hε.1 (hP.edge_mem_Ioc.1.trans_le hP.edge_le)) (by norm_num)
  have h1 := hP.edge_mem_Ioc.2
  exact ⟨hX.setting_eq, hX.isRayCurve hs hP ⟨by positivity, by linarith⟩
    (fun x hx t b => hG.isDiscFrame.bounded_smul_I (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hc.le) (by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hc]; linarith) hS ⟨hx, mem_univ _⟩ b)
    (fun t y i _ _ b => hX.apply_smul_I hP hG.isDiscFrame (by linarith) (t, y) b)
    (fun i x hx t => hX.wall_le hX' hZ hK hs hP.circumference_pos hP.two_lt (by linarith)
      hP.edge_mem_Ioc.1 hx t)
    fun i e x hx t => hX.wall_eq_rate hs hP.circumference_pos hP.two_lt (by linarith) i e hx t⟩

end SeibergWitten.HeegaardPlug.AlignedField
