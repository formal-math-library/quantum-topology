/-
The value of a relative band germ does not change along a family which moves in one fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.LocalOver
import Canon.Lemmas.Skein.RelFibred.Closing
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Skein.RelFibred.ShadowUnique

/-!
# A family of relative band germs which moves in one fibre chart

Let `p : W → F` be a smoothly fibred map from an oriented three-manifold to a surface with
boundary, with a section.  This file treats a smooth family of relative band germs which moves
only over a closed disc `K` of the base chart of a fibre chart.  Outside the disc nothing of
what the value is made of changes: the germs along the transverse lines, the shadows, the
half-twist number and the shadow diagram.  Over a larger disc the family has the germs of a
family of closed band germs which moves in the same chart
(`Skein.RelFibred.exists_closed_family_of_local`), along which the class of the shadow diagram
changes by the power of `-A³` counted by the half-twist numbers
(`Skein.Fibred.IsGermFamily.mk_eq_zpow_smul_mk_of_local`).  Hence the two ends of the family
have the same value.

## Main results

* `Skein.RelFibred.IsRelGermFamily.eventually_eventually_eq_of_notMem`: near a parameter whose
  point does not lie over the disc, the germs of the family along the transverse lines do not
  depend on the time.
* `Skein.RelFibred.IsRelGermFamily.isHalfTwistNumberOnOver_compl`: the half-twist number over
  the complement of the disc is the same at the times `0` and `1`.
* `Skein.RelFibred.IsRelGermFamily.agreeOn_compl`: shadow diagrams of the times `0` and `1`
  agree outside the disc.
* `Skein.RelFibred.IsRelGermFamily.isValueOn_eq_of_local`: the two ends of a family which moves
  only over the unit disc of a fibre chart, if they are regular, have the same value.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Stationary parameters -/

variable {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {r : ℝ} {n m : ℕ}

omit [IsManifold I ∞ W] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Near a parameter whose point does not lie over the disc, a local family of relative band
germs is stationary.**  Let a smooth family of relative band germs move only over a closed disc
of a chart of the base, and let the point of a parameter of a centre line, which is not an end
of an arc, not lie over the disc at some time.  Then for all parameters nearby the germ of the
family along the transverse line is at all times that of the time `0`. -/
theorem IsRelGermFamily.eventually_eventually_eq_of_notMem
    (hpc : Continuous p) {B : ℝ → Fin n → ℝ × ℝ → W} {Ar : ℝ → Fin m → ℝ × ℝ → W}
    (hG : IsRelGermFamily I s χ δ B Ar)
    (hloc : IsLocalFamilyOn p e r (fun u => relGerm (B u) (Ar u)) (relPer n m))
    (hK : IsClosed (e.symm '' Metric.closedBall 0 r)) {x : Fin (n + m)} {σ : ℝ}
    (hσ : window (relPer n m) x ∈ 𝓝 σ) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hx : p (relGerm (B u₀) (Ar u₀) x (σ, 0)) ∉ e.symm '' Metric.closedBall 0 r) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ σ' in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ),
      relGerm (B u) (Ar u) x (σ', t) = relGerm (B 0) (Ar 0) x (σ', t) := by
  have hc : ContinuousAt (fun σ' : ℝ => p (relGerm (B u₀) (Ar u₀) x (σ', 0))) σ :=
    hpc.continuousAt.comp
      ((((hG.2.2 u₀ hu₀).continuousOn_core x).continuousWithinAt
        (mem_of_mem_nhds hσ)).continuousAt hσ)
  filter_upwards [hσ, hc.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hx)] with σ' h1 h2
  exact hloc.eventually_eq_of_notMem h1 hu₀ h2 hu

/-! ### The half-twist number outside the disc -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The half-twist number over the complement of the disc does not change.**  Let a smooth
family of relative band germs with ends in standard position move only over a closed disc of a
chart of the base.  Then a half-twist number of the germ of the time `0` over the complement of
the disc is a half-twist number of the germ of the time `1` over the complement of the disc. -/
theorem IsRelGermFamily.isHalfTwistNumberOnOver_compl (hps : IsSectioned I (𝓡∂ 2) p s)
    {ξ : Fin k → ℝ → W} (hst : IsStandardEnds s ξ χ) {B : ℝ → Fin n → ℝ × ℝ → W}
    {Ar : ℝ → Fin m → ℝ × ℝ → W} (hG : IsRelGermFamily I s χ δ B Ar)
    (hloc : IsLocalFamilyOn p e r (fun u => relGerm (B u) (Ar u)) (relPer n m))
    (hK : IsClosed (e.symm '' Metric.closedBall 0 r)) {c : ℤ}
    (hc : IsHalfTwistNumberOnOver o p (relGerm (B 0) (Ar 0)) (relPer n m)
      (e.symm '' Metric.closedBall 0 r)ᶜ c) :
    IsHalfTwistNumberOnOver o p (relGerm (B 1) (Ar 1)) (relPer n m)
      (e.symm '' Metric.closedBall 0 r)ᶜ c := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  obtain ⟨V, sg, hV, hsg, rfl⟩ := hc
  -- near a vertical point off the disc the germs of the two times are the same
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : Fin (n + m) × ℝ, x.2 ∈ countWindow (relPer n m) x.1 →
      IsVerticalAt o p (relGerm (B u) (Ar u)) x.1 x.2 →
      p (relGerm (B u) (Ar u) x.1 (x.2, 0)) ∈ (e.symm '' Metric.closedBall 0 r)ᶜ →
      ∀ᶠ σ' in 𝓝 x.2, ∀ᶠ t in 𝓝 (0 : ℝ),
        relGerm (B 1) (Ar 1) x.1 (σ', t) = relGerm (B 0) (Ar 0) x.1 (σ', t) := by
    rintro u hu x hcw ⟨e', ψ', hψ', hsrc, -⟩ hxK
    exact hG.eventually_eventually_eq_of_notMem hpc hloc hK
      ((hG.2.2 u hu).window_mem_nhds_of_mem_source hps hst hψ'
        ((countWindow_subset_Icc _ _).trans (Icc_subset_window _ _) hcw) hsrc) hu hxK h1
  refine ⟨V, sg, fun x => ?_, fun x hx e' ψ' hψ' hsrc => ?_, rfl⟩
  · rw [hV x]
    constructor
    · rintro ⟨hcw, hv, hxK⟩
      have hev := key 0 h0 x hcw hv hxK
      refine ⟨hcw, (isVerticalAt_iff_of_eventually_eventually_eq hev).2 hv, ?_⟩
      rw [hev.self_of_nhds.self_of_nhds]
      exact hxK
    · rintro ⟨hcw, hv, hxK⟩
      have hev := key 1 h1 x hcw hv hxK
      refine ⟨hcw, (isVerticalAt_iff_of_eventually_eventually_eq hev).1 hv, ?_⟩
      rw [← hev.self_of_nhds.self_of_nhds]
      exact hxK
  · obtain ⟨hcw, hv, hxK⟩ := (hV x).1 hx
    have hev := key 0 h0 x hcw hv hxK
    rw [twistSign_eq_of_eventually_eventually_eq hev]
    exact hsg x hx e' ψ' hψ' (hev.self_of_nhds.self_of_nhds ▸ hsrc)

/-! ### The shadow diagrams outside the disc -/

/-- **Outside the disc the shadow diagrams agree.**  Let a smooth family of relative band germs
with ends in standard position move only over a closed disc of a chart of the base, and let
the shadows of the centre lines of the time `0` be regular.  Then a shadow diagram of the
centre lines of the time `0` and a shadow diagram of the centre lines of the time `1` have the
same curves and the same marks outside the disc. -/
theorem IsRelGermFamily.agreeOn_compl [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) {ξ : Fin k → ℝ → W} (hst : IsStandardEnds s ξ χ)
    {B : ℝ → Fin n → ℝ × ℝ → W} {Ar : ℝ → Fin m → ℝ × ℝ → W}
    (hG : IsRelGermFamily I s χ δ B Ar)
    (hloc : IsLocalFamilyOn p e r (fun u => relGerm (B u) (Ar u)) (relPer n m))
    (hK : IsClosed (e.symm '' Metric.closedBall 0 r))
    (hreg : IsRegularOverOn o p (fun x σ => relGerm (B 0) (Ar 0) x (σ, 0)) (relPer n m) univ)
    {Bd : Set F} {E₀ E₁ : SurfaceDiagram Bd}
    (hE₀ : IsShadowDiagramOn o p (fun x σ => relGerm (B 0) (Ar 0) x (σ, 0)) (relPer n m) E₀)
    (hE₁ : IsShadowDiagramOn o p (fun x σ => relGerm (B 1) (Ar 1) x (σ, 0)) (relPer n m) E₁) :
    E₀.AgreeOn (e.symm '' Metric.closedBall 0 r)ᶜ E₁ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a point of a centre line whose shadow lies outside the disc at some time does not move
  exact IsShadowDiagramOn.agreeOn_of_forall_eq hp hps hst (hG.2.2 0 h0) hreg hK.isOpen_compl
    (fun x σ hσ hx => (hloc.eventually_eq_of_notMem hσ h0 hx h1).self_of_nhds)
    (fun x σ hσ hx => (hloc.eventually_eq_of_notMem hσ h1 hx h1).self_of_nhds) hE₀
    ((isShadowDiagramOnOver_univ.2 hE₁).mono (subset_univ _))

/-! ### Invariance in one fibre chart -/

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **Invariance of the value in one fibre chart.**  Let a smooth family of relative band germs
with ends in standard position move only over the closed unit disc of the base chart of a
fibre chart, and let its two ends be regular.  Then the two ends have the same value. -/
theorem IsRelGermFamily.isValueOn_eq_of_local [T2Space W] [T2Space F]
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) {ξ : Fin k → ℝ → W}
    (hst : IsStandardEnds s ξ χ) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {Bd : Set F}
    (hBd : Bd ⊆ (𝓡∂ 2).boundary F) {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsFibreChart o p e ψ) {B : ℝ → Fin n → ℝ × ℝ → W} {Ar : ℝ → Fin m → ℝ × ℝ → W}
    (hG : IsRelGermFamily I s χ δ B Ar)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (Ar u)) (relPer n m))
    (h0 : IsRegularGermOn o p (relGerm (B 0) (Ar 0)) (relPer n m))
    (h1 : IsRegularGermOn o p (relGerm (B 1) (Ar 1)) (relPer n m))
    {x₀ x₁ : LoopSkein T R A Bd}
    (hx₀ : IsValueOn R A T o p (relGerm (B 0) (Ar 0)) (relPer n m) x₀)
    (hx₁ : IsValueOn R A T o p (relGerm (B 1) (Ar 1)) (relPer n m) x₁) : x₀ = x₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  -- no fibre chart sees the ends of the rectangles
  have hend : ∀ j, p (Ar 0 j (0, 0)) ∉ e.source ∧ p (Ar 0 j (1, 0)) ∉ e.source := by
    intro j
    have hw : window (relPer n m) (Fin.natAdd n j) = Icc 0 1 := window_eq_Icc (relPer_natAdd j)
    have key : ∀ σ : ℝ, σ = 0 ∨ σ = 1 → p (Ar 0 j (σ, 0)) ∉ e.source := by
      intro σ hσ hsrc
      have h2 := (hG.2.2 0 h01).window_mem_nhds_of_mem_source hps hst hψ
        (x := Fin.natAdd n j) (σ := σ) (by rw [hw]; rcases hσ with rfl | rfl <;> simp)
        (by simpa using hsrc)
      rw [window_mem_nhds_iff] at h2
      rcases hσ with rfl | rfl <;> simp at h2
    exact ⟨key 0 (Or.inl rfl), key 1 (Or.inr rfl)⟩
  -- the closed family which shows the family over the disc of radius `2`
  obtain ⟨n', G, hGf, hGloc, hsame⟩ :=
    exists_closed_family_of_local hpc hψ hG hloc h0 hend (ρ := 2) one_lt_two
  have hKc : IsClosed (e.symm '' Metric.closedBall 0 1) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 1)).isClosed
  have hΩo : IsOpen (e.symm '' Metric.ball 0 2) := hψ.isOpen_symm_image Metric.isOpen_ball
  have hKΩ : e.symm '' Metric.closedBall 0 1 ⊆ e.symm '' Metric.ball 0 2 :=
    image_mono (Metric.closedBall_subset_ball one_lt_two)
  have hs0 := (hG.2.2 0 h01).isGermSystem
  have hs1 := (hG.2.2 1 h11).isGermSystem
  obtain ⟨E₀, a₀, hE₀, ha₀, rfl⟩ := hx₀
  obtain ⟨E₁, a₁, hE₁, ha₁, rfl⟩ := hx₁
  obtain ⟨k₀, c₀, hk₀, hc₀, rfl⟩ := ha₀.exists_add_compl (e.symm '' Metric.closedBall 0 1)
  obtain ⟨k₁, c₁, hk₁, hc₁, rfl⟩ := ha₁.exists_add_compl (e.symm '' Metric.closedBall 0 1)
  -- outside the disc nothing changes
  obtain rfl : c₀ = c₁ := (hG.isHalfTwistNumberOnOver_compl hps hst hloc hKc hc₀).unique hc₁
  have hoff := hG.agreeOn_compl hp hps hst hloc hKc h0.1 hE₀ hE₁
  -- over the disc the values are those of the closed family
  obtain ⟨μ, hμ, hmk⟩ := IsGermFamily.mk_eq_zpow_smul_mk_of_local (T := T) (R := R) (A := A) hp
    hT hBd hψ hGf hGloc hΩo hKΩ
    ((hsame 0 h01).isRegularGermOver hs0 (hGf.2 0 h01) h0)
    ((hsame 1 h11).isRegularGermOver hs1 (hGf.2 1 h11) h1)
    ((hsame 0 h01).isShadowDiagramOver hs0 (hGf.2 0 h01) hE₀)
    ((hsame 1 h11).isShadowDiagramOver hs1 (hGf.2 1 h11) hE₁) hoff
    ((hsame 0 h01).isHalfTwistNumberOver hs0 (hGf.2 0 h01) hKΩ hk₀)
    ((hsame 1 h11).isHalfTwistNumberOver hs1 (hGf.2 1 h11) hKΩ hk₁)
  have hdiv : (k₁ + c₀) / 2 = (k₀ + c₀) / 2 + μ := by omega
  rw [hmk, hdiv, zpow_add, Units.val_mul, mul_smul]

end Skein.RelFibred
