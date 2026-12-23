/-
The flow category of a diagram on the cube has a framed realisation.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.CoverFraming
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization

/-!
# The flow category of a diagram on the cube has a framed realisation

The immersion of the flow category of a diagram that comes from the cube flow category is perturbed
by the numbers of the sheets, as further coordinates.

## Main results

* `StatementNotions.exists_isCoverRealization_toCube`: the flow category of a diagram on the cube has
  a framed realisation in the sense of Lipshitz and Sarkar.
-/

universe u

open CategoryTheory Filter Burnside
open scoped ContDiff Topology

namespace StatementNotions

open FlowCategory KhovanovFlow

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- A family of immersions with frames is a smooth framing over the cube, if the points and the
vectors are smooth functions of the parameter and of the point of the permutohedron. -/
theorem isSmoothFraming_of_isImmersed
    {ι : ℝ → ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
    {φ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
      FlowSpace d} (hN : b + n ≤ N) (hι : ∀ t, IsImmersed b (ι t)) (hφ : ∀ t, IsFrame b (ι t) φ)
    (h : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y), ∀ᶠ p in 𝓝 (f.2 : Fin n → ℝ), ∀ t,
      ContDiffAt ℝ ∞ (fun q : ℝ × (Fin n → ℝ) => ι q.1 f.1 q.2) (t, p)) :
    IsSmoothFraming (toCube F) b fun t : unitInterval =>
      ((hφ t).isFramedFamily (hι t)).framing hN 0 := by
  intro t x y f
  let U : Set (Fin n → ℝ) := {p | ∀ᶠ q in 𝓝 p,
    (∀ t, ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => ι z.1 f.1 z.2) (t, q)) ∧
      ∀ k, ContDiffAt ℝ ∞ (fun q => φ f.1 q k) q}
  have hc : Continuous fun q : unitInterval × (x ⟶ y) => q.2.1 :=
    (continuous_fst (X := x.Sheet y)).comp continuous_snd
  have hs : ∀ᶠ q : unitInterval × (x ⟶ y) in 𝓝 (t, f), q.2.1 = f.1 :=
    hc.continuousAt.eventually ((isOpen_discrete ({f.1} : Set (x.Sheet y))).mem_nhds
      (Set.mem_singleton f.1))
  refine ⟨Prod.snd ⁻¹' U, fun q => ι q.1 f.1 q.2, fun k q => φ f.1 q.2 k,
    isOpen_setOfPred_eventually_nhds.preimage continuous_snd,
    (h f).and (eventually_all.2 ((hφ 0).eventually_contDiffAt f)),
    fun q hq => (hq.self_of_nhds.1 q.1).contDiffWithinAt,
    fun k q hq => ((hq.self_of_nhds.2 k).comp q contDiffAt_snd).contDiffWithinAt,
    hs.mono ?_, (hφ t).isNeatAt (hι t) f⟩
  rintro ⟨r, ⟨γ, p⟩⟩ (rfl : γ = f.1)
  exact ⟨rfl, fun _ => rfl⟩

/-- The graphs of the multiples of flat numbers depend smoothly on the multiple. -/
theorem eventually_contDiffAt_graphPoint {e : Fin N → ℕ}
    {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
    {κ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e i)) → ℝ}
    (hι : IsImmersed b ι) (hκ : IsFlat b ι κ) {x y : FlowCategory F} (f : x ⟶ y) :
    ∀ᶠ p in 𝓝 (f.2 : Fin n → ℝ), ∀ t,
      ContDiffAt ℝ ∞ (fun q : ℝ × (Fin n → ℝ) => graphPoint ι κ q.1 f.1 q.2) (t, p) := by
  filter_upwards [hι.eventually_contDiffAt f, hκ.eventually_contDiffAt f] with p h₁ h₂ t
  exact joinL.contDiff.contDiffAt.comp (t, p) ((h₁.comp (t, p) contDiffAt_snd).prodMk
    (contDiffAt_fst.smul (h₂.comp (t, p) contDiffAt_snd)))

/-- **The flow category of a diagram on the cube has a framed realisation** in the sense of Lipshitz
and Sarkar. -/
theorem exists_isCoverRealization_toCube (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) : ∃ X, IsCoverRealization (toCube F) X := by
  have hN : 0 + n ≤ n := (zero_add n).le
  have hJ := isImmersed_cubeEmbedding.{u} hN
  have hψ := isFrame_cubeEmbeddingFrame.{u} hN
  have hκ := isFlat_edgeNumber_pull (F := F) hN
  have h0 : IsFlat 0 (cubeEmbedding n n 0) (e := edgeCount F n 0) fun _ _ _ _ => 0 := isFlat_zero
  have h (t : ℝ) := (hψ.pull.graph hJ.pull hκ t).isFramedFamily (hJ.pull.graph hκ t)
  have h' := (hψ.graph hJ h0 0).isFramedFamily (hJ.graph h0 0)
  obtain ⟨ε, R, hR⟩ := (h 1).exists_isThickening hN (isEmbedding_graphPoint hN one_ne_zero)
  obtain ⟨T, -, -⟩ := ((h 1).isThickening_iff hN 0).1 hR
  obtain ⟨ε', R', hR'⟩ := h'.exists_isThickening hN fun x y x' y' f f' h₁ h₂ h₃ h =>
    isEmbedding_cubeEmbedding hN f f' h₁ h₂ h₃ (join_eq_join.1 h).1
  obtain ⟨T', -, -⟩ := (h'.isThickening_iff hN 0).1 hR'
  refine ⟨_, n, 0, _, h'.framing hN 0, fun t => (h t).framing hN 0, T, ⟨T'⟩, ?_, ?_, ?_, rfl⟩
  · exact isSmoothFraming_of_isImmersed (F := pointDiagram.{u} n) hN (fun _ => hJ.graph h0 0)
      (fun _ => hψ.graph hJ h0 0) fun x y f =>
        ((hJ.graph h0 0).eventually_contDiffAt f).mono fun p hp t =>
          hp.comp (f := Prod.snd) (t, p) contDiffAt_snd
  · exact isSmoothFraming_of_isImmersed hN (fun t => hJ.pull.graph hκ t)
      (fun t => hψ.pull.graph hJ.pull hκ t) fun x y f =>
        eventually_contDiffAt_graphPoint hJ.pull hκ f
  · exact fun x y f => ⟨congrArg₂ join rfl ((zero_smul ℝ _).trans (smul_zero _).symm), rfl⟩

end StatementNotions
