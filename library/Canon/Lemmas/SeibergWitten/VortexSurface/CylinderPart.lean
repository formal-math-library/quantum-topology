/-
The linearised equation on parts of a holomorphic curve that are graphs over a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.DualGraph
import Canon.Lemmas.SeibergWitten.VortexSurface.DualUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableGraph

/-!
# Parts of cylinders

A holomorphic curve is near some closed orbits a graph over the orbit. The linearised equation and
its adjoint can be solved on this part of the curve.

## Main result

* `SeibergWitten.VortexSurface.exists_isSolvablePart_of_graph`
-/

open Complex Filter SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

section

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Near a point of a graph over a closed orbit all zeros of the section are in the graph. -/
private theorem eventually_exists_graph (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {T : LinearTube e} {J : Set ℝ} (hJ : IsOpen J) {a : ℂ → ℂ} (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J))
    (h : ∀ z : ℂ, z.re ∈ J → ‖a z‖ < T.radius ∧ (z.re, T (z.im, a z)) ∈ interior Ω ∧
      σ z.re (T (z.im, a z)) = 0) {z : ℂ} (hz : z.re ∈ J) :
    ∀ᶠ x : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), σ x.1 x.2 = 0 → ∃ s, T (s, a ⟨x.1, s⟩) = x.2 := by
  set F : ℂ → ℝ × Y := fun z => (z.re, T (z.im, a z)) with hF
  have hU : IsOpen (re ⁻¹' J) := hJ.preimage continuous_re
  have ha' (z : ℂ) (hz : z.re ∈ J) : ContDiffAt ℝ ∞ (fun z => (z.im, a z)) z :=
    imCLM.contDiff.contDiffAt.prodMk (ha.contDiffAt (hU.mem_nhds hz))
  have hT (z : ℂ) (hz : z.re ∈ J) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => T (z.im, a z)) z :=
    ContMDiffAt.comp (g := T) (f := fun z => (z.im, a z)) z
      (LinearTube.contMDiffAt (h z hz).1) (ha' z hz).contMDiffAt
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F (re ⁻¹' J) := fun z hz =>
    (reCLM.contDiff.contMDiff.contMDiffAt.prodMk (hT z hz)).contMDiffWithinAt
  -- the graph is immersed
  have hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z) := by
    obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt a A z :=
      ⟨_, ((ha.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt⟩
    obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      L = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (z.im, a z) := ⟨_, rfl⟩
    have hLi : Function.Injective L :=
      hL ▸ (LinearTube.isInvertible_mfderiv (he := he) (h z hz).1).bijective.1
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z
        (reCLM.prod (L.comp (imCLM.prod A))) := by
      refine HasMFDerivAt.prodMk reCLM.hasFDerivAt.hasMFDerivAt ?_
      rw [hL]
      exact HasMFDerivAt.comp (g := T) (f := fun z => (z.im, a z)) z
        ((LinearTube.contMDiffAt (h z hz).1).mdifferentiableAt (by simp)).hasMFDerivAt
        (imCLM.hasFDerivAt.prodMk hA).hasMFDerivAt
    rw [h1.mfderiv]
    intro b b' hb
    have h2 : (b.re, L (b.im, A b)) = (b'.re, L (b'.im, A b')) := hb
    have h3 := hLi (congrArg Prod.snd h2)
    exact Complex.ext (congrArg Prod.fst h2) (congrArg Prod.fst h3)
  filter_upwards [hS.eventually_mem_image_of_injective hU hFs (fun z hz => (h z hz).2) hz hi
    univ_mem] with x hx h0
  obtain ⟨w, -, rfl⟩ := hx h0
  exact ⟨w.im, rfl⟩

/-- The part of a graph at a distance from the ends of an interval is open among the zeros of the
section. -/
private theorem eventually_mem_part (hS : IsCurveSetting he u v Ω σ P B d foot R) {T : LinearTube e}
    {J J' : Set ℝ} (hJ : IsOpen J) (hJ' : IsOpen J') (hJJ' : J' ⊆ J) {a : ℂ → ℂ}
    (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J)) (h : ∀ z : ℂ, z.re ∈ J → ‖a z‖ < T.radius ∧
      (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0) {L : ℝ} (hL : 0 < L)
    {p : ℝ × Y} (hp : Icc (p.1 - L) (p.1 + L) ⊆ J' ∧ ∃ s, T (s, a ⟨p.1, s⟩) = p.2) :
    ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 →
      Icc (x.1 - L) (x.1 + L) ⊆ J' ∧ ∃ s, T (s, a ⟨x.1, s⟩) = x.2 := by
  obtain ⟨hpJ, s, hs⟩ := hp
  obtain ⟨t, y⟩ := p
  obtain rfl : T (s, a ⟨t, s⟩) = y := hs
  have h5 : ∀ᶠ x : ℝ × Y in 𝓝 (t, T (s, a ⟨t, s⟩)), Icc (x.1 - L) (x.1 + L) ⊆ J' := by
    obtain ⟨ε, hε, h6⟩ := isCompact_Icc.exists_thickening_subset_open hJ' hpJ
    filter_upwards [continuous_fst.continuousAt (Metric.ball_mem_nhds t hε)] with ⟨r, y⟩ hr w hw
    refine h6 (Metric.mem_thickening_iff.2 ⟨w + (t - r), ⟨?_, ?_⟩, ?_⟩)
    · linarith [hw.1]
    · linarith [hw.2]
    · rwa [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_sub_comm]
  filter_upwards [h5, eventually_exists_graph hS hJ ha h (z := ⟨t, s⟩)
    (hJJ' (hpJ ⟨by linarith, by linarith⟩))] with x hx hx' h0
  exact ⟨hx, hx' h0⟩

end

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Parts of cylinders**: the linearised equation and its adjoint can be solved along a graph over
the core of a nondegenerate tube, at a distance from the ends of the region. -/
theorem exists_isSolvablePart_of_graph {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {e₀ : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    {T₀ : LinearTube e₀} (hT₀ : T₀.IsNondegenerate) : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 < L ∧
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z' : Set (ℝ × Y)}
        {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {T : LinearTube e} {J J' : Set ℝ} {a : ℂ → ℂ},
        IsCurveSetting he u v Ω σ P B d foot R → T.period = T₀.period → T.radius = T₀.radius →
        T.rotation = T₀.rotation → T.shear = T₀.shear →
        IsOpen J → IsOpen J' → J'.OrdConnected → J' ⊆ J → ContDiffOn ℝ ∞ a (re ⁻¹' J) →
        (∀ z, a (z + T.period * I) = a z) →
        (∀ z : ℂ, z.re ∈ J → ‖a z‖ < T.radius ∧ ‖fderiv ℝ a z‖ ≤ 1 ∧
          (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0 ∧
          ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0]) →
        IsClosed Z' → Z' ⊆ interior Ω → (∀ z : ℂ, z.re ∈ J' → (z.re, T (z.im, a z)) ∈ Z') →
        let E := {p | Icc (p.1 - L) (p.1 + L) ⊆ J' ∧ ∃ s, T (s, a ⟨p.1, s⟩) = p.2}
        IsSolvablePart he u v σ P B d foot E Z' K δ ∧
          ∀ {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]}, (∀ i, Continuous fun p : ℝ × Y => q i p.1 p.2) →
            IsDualSolvablePart he u v σ P B d foot q E Z' K δ := by
  obtain ⟨K₁, h₁⟩ := exists_isSolvable_of_graph (Y := Y) hT₀
  obtain ⟨K₂, hK₂, h₂⟩ := exists_isNearlyDualSolvable_of_graph (Y := Y) hT₀
  refine ⟨max |K₁| K₂, fun δ hδ => ?_⟩
  obtain ⟨L₁, hL₁, h₁⟩ := h₁ δ hδ
  obtain ⟨L₂, hL₂, h₂⟩ := h₂ δ hδ
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun {e he u v Ω Z' σ P B d foot R T J J' a} hS e1 e2 e3
    e4 hJ hJ' hJ'c hJJ' ha hap haJ hZ' hZΩ haZ => ?_⟩
  have hE (p : ℝ × Y) (hp : p ∈ {p : ℝ × Y | Icc (p.1 - max L₁ L₂) (p.1 + max L₁ L₂) ⊆ J' ∧
      ∃ s, T (s, a ⟨p.1, s⟩) = p.2}) := eventually_mem_part hS hJ hJ' hJJ' ha (fun z hz =>
    ⟨(haJ z hz).1, (haJ z hz).2.2.1, (haJ z hz).2.2.2.1⟩) (lt_max_of_lt_left hL₁) hp
  have hL {L : ℝ} (hL : L ≤ max L₁ L₂) {p : ℝ × Y}
      (hp : Icc (p.1 - max L₁ L₂) (p.1 + max L₁ L₂) ⊆ J' ∧ ∃ s, T (s, a ⟨p.1, s⟩) = p.2) :
      Icc (p.1 - L) (p.1 + L) ⊆ J' ∧ ∃ s, p.2 = T (s, a ⟨p.1, s⟩) :=
    ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans hp.1, hp.2.imp fun s hs => hs.symm⟩
  intro E
  refine ⟨IsSolvablePart.mono (K := |K₁|) hS hZΩ ⟨hE, fun Z hZ hZZ' hZE => ?_⟩ (abs_nonneg K₁)
    (le_max_left _ _) hδ.le le_rfl, fun {m q} hq => IsDualSolvablePart.mono hS hZ' hZΩ
      ⟨hE, fun Z hZ hZZ' hZE => ?_⟩ hK₂ (le_max_right _ _) hδ.le le_rfl⟩
  · have h3 := h₁ hS e1 e2 e3 e4 hJ hJ'c hJJ' ha hap haJ
      (fun p hp h0 => hL (le_max_left _ _) (hZE p hp h0)) haZ
    simpa only [IsSolvable, sq_abs] using h3
  · exact (h₂ hS e1 e2 e3 e4 hJ hJ'c hJJ' ha hap haJ ⟨hZ', hZΩ.trans interior_subset⟩
      (fun p hp h0 => hL (le_max_right _ _) (hZE p hp h0)) haZ).isDualSolvable_of_eq_zero hS
        ⟨hZ', hZΩ⟩ ⟨hZ, hZZ'.trans hZΩ⟩ ⟨hZ', hZΩ⟩ ⟨hK₂, hδ.le⟩ hq fun s hs => hs

end SeibergWitten.VortexSurface
