/-
Propagators given as a direction form plus a smooth correction.
-/
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus

/-!
# Split propagators

A split propagator is a propagator written as `S + β`: the form `S` is near the diagonal and the
lines at infinity the solid angle of a direction map `G`, the form `β` is smooth and vanishes on
the three.  Every framing standard at infinity of a rational homology sphere has one; subtracting
the derivative of an antisymmetric one-form which vanishes on the three gives another one.  Where
the first point is far from infinity and the second near it, `S` is pulled back from the second.

## Main definitions and results

* `Manifold.SplitPropagator`: the data, with `SplitPropagator.isPropagator`.
* `Manifold.IsStandardAtInfinity.exists_splitPropagator`: existence.
* `Manifold.SplitPropagator.sub_extDeriv`: the change by an exact form.
* `Manifold.SplitPropagator.singular_eq_snd`: the singular part towards infinity.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- A propagator written as a direction form plus a smooth correction. -/
structure SplitPropagator (o : Orientation (𝓡 3) M) (e : E₃ → M) (r : ℝ)
    (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (G : M × M → E₃)
    (N : Set (M × M)) : Prop where
  /-- The framing is standard at infinity. -/
  standard : IsStandardAtInfinity o e r τ
  /-- The decomposition near the diagonal and infinity. -/
  decomposition : IsDirectionDecomposition e r τ (S + β) G β N
  /-- The direction map changes sign with the exchange. -/
  apply_swap : ∀ p : M × M, G p.swap = -G p
  /-- The singular part is smooth at the pairs of distinct finite points. -/
  smoothOn_singular : IsSmoothFormOn I₂ (finitePairs e) S
  /-- The singular part changes sign with the exchange. -/
  swap_singular : pullback I₂ I₂ Prod.swap S = -S
  /-- The correction changes sign with the exchange. -/
  swap_smooth : pullback I₂ I₂ Prod.swap β = -β
  /-- The sum is closed. -/
  extDeriv_smooth : ∀ p ∈ finitePairs e, extDeriv I₂ β p = -extDeriv I₂ S p

namespace SplitPropagator

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}

/-- The correction is smooth. -/
theorem smooth (h : SplitPropagator o e r τ S β G N) : IsSmoothForm I₂ β :=
  h.decomposition.smooth

variable [T2Space M]

/-- A split propagator is a propagator. -/
theorem isPropagator (h : SplitPropagator o e r τ S β G N) :
    IsPropagator o e r τ (S + β) :=
  h.standard.isPropagator_add h.smoothOn_singular h.swap_singular h.smooth h.swap_smooth
    h.extDeriv_smooth
    ⟨fun x₀ => ⟨h.decomposition.hasDiagonalValue h.standard x₀,
      h.decomposition.hasFirstInfinityValue h.standard x₀⟩,
      h.decomposition.hasInfinityValue h.standard,
      h.decomposition.hasFasterInfinityValue h.standard⟩

omit [T2Space M] in
/-- On the neighbourhood the singular part is the solid angle of the direction map. -/
theorem singular_eq (h : SplitPropagator o e r τ S β G N) {p : M × M} (hN : p ∈ N)
    (hp : p ∈ finitePairs e) : S p = directionAngle I₂ G p := by
  have := h.decomposition.eq_add p hN hp
  exact add_right_cancel (b := β p) this

/-- Where the first point is far from infinity and the second near it, the singular part is
pulled back from the second. -/
theorem singular_eq_snd (h : SplitPropagator o e r τ S β G N) {x : M}
    (hx : x ∉ e '' closedBall 0 (r / 2)) :
    ∀ᶠ p in 𝓝 (x, e 0), p ∈ finitePairs e →
      S p = pullback I₂ (𝓡 3) Prod.snd (directionAngle (𝓡 3) (invertedEndField e r)) p := by
  have hr := h.standard.2.1
  have hr1 := h.standard.2.2.1
  have hA : IsOpen ((e '' closedBall 0 (r / 2))ᶜ) :=
    (h.standard.1.isClosed_image_closedBall (by linarith)).isOpen_compl
  have hB : IsOpen (e '' ball 0 (r / 16)) := h.standard.isOpen_image_ball (by linarith)
  set W := N ∩ ((e '' closedBall 0 (r / 2))ᶜ ×ˢ (e '' ball 0 (r / 16)))
  have hW : IsOpen W := h.decomposition.isOpen.inter (hA.prod hB)
  have hxW : (x, e 0) ∈ W :=
    ⟨h.decomposition.mem _ (Or.inr (Or.inr rfl)), hx,
      mem_image_of_mem e (mem_ball_self (by positivity))⟩
  filter_upwards [hW.mem_nhds hxW] with p hp hpF
  have hG : G =ᶠ[𝓝 p] invertedEndField e r ∘ Prod.snd := by
    filter_upwards [hW.mem_nhds hp] with q hq
    have h0 : invertedEndField e r q.1 = 0 := by
      rw [invertedEndField, endExtension]
      split_ifs with h1
      · obtain ⟨w, hw, e1⟩ := h1
        rw [← e1, h.standard.1.endCoord_apply hw]
        refine cutInversion_eq_zero hr fun hc => hq.2.1 ?_
        exact ⟨w, hc, e1⟩
      · rfl
    show G (q.1, q.2) = invertedEndField e r q.2
    rw [h.decomposition.apply_eq q.1 q.2 (Or.inr hq.2.2), h0, sub_zero]
  rw [h.singular_eq hp.1 hpF, directionAngle_congr hG, pullback_directionAngle_apply
    ((h.standard.contMDiffAt_invertedEndField hpF.2.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd]

omit [T2Space M] in
/-- **The change by an exact form**: subtracting the derivative of an antisymmetric one-form
which vanishes on the diagonal and the lines at infinity gives a split propagator. -/
theorem sub_extDeriv (h : SplitPropagator o e r τ S β G N)
    {Ξ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ} (hΞ : IsSmoothForm I₂ Ξ)
    (hs : pullback I₂ I₂ Prod.swap Ξ = -Ξ)
    (hl : pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) Ξ = 0)
    (hr : pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) Ξ = 0)
    (hd : pullback (𝓡 3) I₂ (fun x : M => (x, x)) Ξ = 0) :
    SplitPropagator o e r τ S (β - extDeriv I₂ Ξ) G N := by
  have hΞ' := hΞ.isSmoothFormOn (univ : Set (M × M))
  have hdΞ : IsSmoothForm I₂ (extDeriv I₂ Ξ) := hΞ.extDeriv
  have hβ' : IsSmoothForm I₂ (β - extDeriv I₂ Ξ) :=
    (((h.smooth.isSmoothFormOn univ).sub (hdΞ.isSmoothFormOn univ))).isSmoothForm
  have hnull : ∀ {g : M → M × M}, ContMDiff (𝓡 3) I₂ ∞ g → pullback (𝓡 3) I₂ g β = 0 →
      pullback (𝓡 3) I₂ g Ξ = 0 → pullback (𝓡 3) I₂ g (β - extDeriv I₂ Ξ) = 0 := by
    intro g hg h1 h2
    rw [Manifold.pullback_sub, h1]
    funext y
    rw [Pi.sub_apply, ← hΞ'.extDeriv_pullback isOpen_univ (fun z _ => hg z)
      (mapsTo_univ _ _) (mem_univ y), h2]
    rw [show extDeriv (𝓡 3) (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) y = 0 from ?_]
    · exact sub_zero _
    · rw [← zero_smul ℝ (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ),
        Manifold.extDeriv_smul, zero_smul]
      rfl
  refine ⟨h.standard, ?_, h.apply_swap, h.smoothOn_singular, h.swap_singular, ?_, fun p hp => ?_⟩
  · exact ⟨h.smoothOn_singular.add (hβ'.isSmoothFormOn _), h.decomposition.contMDiffAt,
      h.decomposition.apply_eq, h.decomposition.apply_self, h.decomposition.mfderiv_diag,
      h.decomposition.isOpen, h.decomposition.mem,
      fun p hN hp => by rw [Pi.add_apply, h.singular_eq hN hp], hβ',
      hnull (contMDiff_const.prodMk contMDiff_id) h.decomposition.pullback_left hl,
      hnull (contMDiff_id.prodMk contMDiff_const) h.decomposition.pullback_right hr,
      hnull (contMDiff_id.prodMk contMDiff_id) h.decomposition.pullback_diag hd⟩
  · rw [Manifold.pullback_sub, h.swap_smooth]
    funext p
    rw [Pi.sub_apply, ← hΞ'.extDeriv_pullback isOpen_univ (fun z _ => contMDiff_swap z)
      (mapsTo_univ _ _) (mem_univ p), hs, show -Ξ = (-1 : ℝ) • Ξ from (neg_one_smul ℝ Ξ).symm,
      Manifold.extDeriv_smul, Pi.smul_apply, neg_one_smul, Pi.neg_apply, Pi.neg_apply, Pi.sub_apply]
    abel
  · rw [(h.smooth.isSmoothFormOn univ).extDeriv_sub (hdΞ.isSmoothFormOn univ) (mem_univ p),
      extDeriv_extDeriv_apply isOpen_univ hΞ' (mem_univ p), sub_zero, h.extDeriv_smooth p hp]

end SplitPropagator

/-- **Existence**: a framing standard at infinity of a compact connected three-manifold on which
closed one-forms are exact has a split propagator. -/
theorem IsStandardAtInfinity.exists_splitPropagator [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (h : IsStandardAtInfinity o e r τ)
    (hH1 : ∀ ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) ν →
      extDeriv (𝓡 3) ν = 0 → ∃ g, IsSmoothForm (𝓡 3) g ∧ extDeriv (𝓡 3) g = ν) :
    ∃ (S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (G : M × M → E₃)
      (N : Set (M × M)), SplitPropagator o e r τ S β G N := by
  obtain ⟨S, G, N, hS, hSa, hNo, hDN, hSd, hanti, hdec⟩ := h.exists_directionForm_decomposition
  obtain ⟨β, hβ, hβa, hβd, hl, hr, hd⟩ := exists_antisymm_correction hH1 hS hSa hNo hDN hSd
  exact ⟨S, β, G, N, h, hdec β hβ hl hr hd, hanti, hS, hSa, hβa, hβd⟩

end Manifold
