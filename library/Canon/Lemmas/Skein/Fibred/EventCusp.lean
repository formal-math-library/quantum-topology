/-
A cusp of the shadows of a family of band germs is a first Reidemeister move.
-/
import Canon.Lemmas.Skein.Fibred.ReplaceArcMove
import Canon.Lemmas.Skein.Fibred.ReplaceArcKink
import Canon.Lemmas.Skein.Fibred.CuspWindow
import Canon.Lemmas.Skein.Fibred.CuspIsolated
import Canon.Lemmas.Skein.Fibred.GraphCorners
import Canon.Lemmas.Reidemeister.Smooth.CuspChain

/-!
# A cusp of the shadows is a first Reidemeister move

Let a smooth family of band germs over a fibred three-manifold move only over a disc of the base
chart of a fibre chart, and let the shadows of its cores be regular at all times of an interval
except one, at which they have one nondegenerate cusp.  Then the class of the shadow diagram
after the cusp is the class before it times `-A³` to the power the sign of the cusp.

## Main results

* `Skein.Fibred.localEq_of_isCuspChain`: a chain of curves at a cusp changes the class of the
  shadow diagram by the factor of a kink.
* `Skein.Fibred.localEq_of_isCuspEvent`: a cusp of the shadows is a first Reidemeister move; the
  relation between the two shadow diagrams is local in the domain of the chart.
* `Skein.Fibred.mk_eq_of_isCuspEvent`: the relation between the classes of the two diagrams.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The sign of a cusp through the slope of the kink: if `τ = ± 1` has the sign opposite to
that of `Bd`, and `S` has the sign of `Bd`, then `-τ` times the sign of `z` is the sign of
`z * S`. -/
theorem neg_mul_sign_eq_sign_mul {τ : ℤ} {z S Bd : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hτB : (τ : ℝ) * Bd < 0) (hSB : 0 < S * Bd) (hz : z ≠ 0) :
    -τ * (SignType.sign z : ℤ) = (SignType.sign (z * S) : ℤ) := by
  rcases hτ with rfl | rfl
  · have hB : Bd < 0 := by
      push_cast at hτB
      linarith
    have hS : S < 0 := by nlinarith
    rcases lt_or_gt_of_ne hz with h | h
    · rw [sign_neg h, sign_pos (mul_pos_of_neg_of_neg h hS)]
      simp
    · rw [sign_pos h, sign_neg (mul_neg_of_pos_of_neg h hS)]
      simp
  · have hB : 0 < Bd := by
      push_cast at hτB
      linarith
    have hS : 0 < S := by nlinarith
    rcases lt_or_gt_of_ne hz with h | h
    · rw [sign_neg h, sign_neg (mul_neg_of_neg_of_pos h hS)]
      simp
    · rw [sign_pos h, sign_pos (mul_pos h hS)]
      simp

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **A chain of curves at a cusp changes the class by the factor of a kink.**  Let a smooth
family `C u` of core systems move only over a disc of the base chart of a fibre chart, and for
the times `u` within `δ` of `c` let: the arc of the `i`-th core at the parameters within
`ρ < 1/2` of `s₀` lie over the domain of the chart, with shadow `γ u` in the chart, within `1`
of the point `x₀`, and with vertical velocity of the sign of `z'`; the cores have no other
points over the closed disc of radius `ε` about `x₀` than those of the window; and the shadows
be regular away from this disc.  If there is a chain of curves at a cusp from the time `u₀`, at
which the arc is embedded, to the time `u₁`, at which it has a kink, then the class of a shadow
diagram at the time `u₁` is the class of a shadow diagram at the time `u₀` times `-A³` to the
power `-τ` times the sign of `z'`, where `τ` is the slope of the chain; the two diagrams are
locally equal up to this factor in the domain of the chart, for the diagrams of every marked
surface `(F, B₀)`. -/
theorem localEq_of_isCuspChain [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {B₀ : Set F} (hB₀ : B₀ ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) (hloc : IsLocalCoreFamily p e r C)
    (i : Fin n) {s₀ ρ' ρ ε δ c z' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ (Function.uncurry γ))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hI : ∀ u, |u - c| < δ → u ∈ Icc (0 : ℝ) 1)
    (hwin : ∀ u s, |u - c| < δ → |s - s₀| < ρ → p (C u i s) ∈ e.source ∧
      γ u s = e (p (C u i s)) ∧ 0 < deriv (fun s => chartHeight ψ (C u i s)) s * z')
    (hbound : ∀ u s, |u - c| < δ → |s - s₀| < ρ → dist (γ u s) x₀ ≤ 1)
    (hiso : ∀ u, |u - c| < δ → ∀ j s, p (C u j s) ∈ e.symm '' Metric.closedBall x₀ ε →
      j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    (hreg : ∀ u, |u - c| < δ → IsRegularOver o p (C u) (e.symm '' Metric.closedBall x₀ ε)ᶜ)
    {u₀ u₁ : ℝ} (hu₀ : |u₀ - c| < δ) (hu₁ : |u₁ - c| < δ) {Bd : ℝ}
    {W : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {w₁ w₂ w₃ w₄ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2)} {a' b' : ℝ} {τ : ℤ}
    (hch : IsCuspChain γ x₀ Bd s₀ ρ ρ' ε u₀ u₁ W w₁ w₂ w₃ w₄ L q a' b' τ)
    {D₀ D₁ : SurfaceDiagram (∅ : Set F)} (hD₀ : IsShadowDiagram o p (C u₀) D₀)
    (hD₁ : IsShadowDiagram o p (C u₁) D₁) :
    LocalEq T R A B₀ e.source (-τ * SignType.sign z') D₁ D₀ := by
  classical
  have hBc : Convex ℝ (Metric.closedBall x₀ ε) := convex_closedBall x₀ ε
  -- the facts at the times near `c`
  have hcs : ∀ u, |u - c| < δ → IsCoreSystem I (C u) := fun u hu => hC.2 u (hI u hu)
  have hsrc : ∀ u, |u - c| < δ → ∀ s, |s - s₀| < ρ → p (C u i s) ∈ e.source :=
    fun u hu s hs => (hwin u s hu hs).1
  have hγe : ∀ u, |u - c| < δ → ∀ s, |s - s₀| < ρ → γ u s = e (p (C u i s)) :=
    fun u hu s hs => (hwin u s hu hs).2.1
  have hz : ∀ u, |u - c| < δ → ∀ s, |s - s₀| < ρ →
      deriv (fun s => chartHeight ψ (C u i s)) s ≠ 0 := fun u hu s hs h0 => by
    have h1 := (hwin u s hu hs).2.2
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hmid : ∀ u ∈ uIcc u₀ u₁, |u - c| < δ := by
    intro u hu
    rw [abs_lt] at hu₀ hu₁ ⊢
    rcases le_total u₀ u₁ with h | h
    · rw [uIcc_of_le h] at hu
      constructor <;> linarith [hu.1, hu.2]
    · rw [uIcc_of_ge h] at hu
      constructor <;> linarith [hu.1, hu.2]
  have hε : 0 ≤ ε :=
    dist_nonneg.trans (hch.cap_inner u₀ left_mem_uIcc s₀ (by simpa using hρ'.le))
  -- arcs which agree with the shadow near the ends and stay near `x₀` are bounded
  have hnorm : ∀ u, |u - c| < δ → ∀ v : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → v s = γ u s) →
      (∀ s, |s - s₀| ≤ ρ' → dist (v s) x₀ ≤ ε) →
      ∀ s, |s - s₀| < ρ → ‖v s‖ ≤ ‖x₀‖ + 1 + ε := by
    intro u hu v hvo hvi s hs
    have h1 : ‖v s‖ ≤ ‖x₀‖ + dist (v s) x₀ := by
      have h2 := norm_le_norm_add_norm_sub' (v s) x₀
      rwa [← dist_eq_norm] at h2
    rcases le_or_gt |s - s₀| ρ' with h | h
    · linarith [hvi s h]
    · have h2 := hbound u s hu hs
      rw [← hvo s h.le hs] at h2
      linarith
  -- the arcs at the time `u₁`
  have hstat : ∀ v : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ ∞ v (Metric.ball s₀ ρ) →
      (∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → v s = γ u₁ s) →
      (∀ s, |s - s₀| ≤ ρ' → dist (v s) x₀ ≤ ε) → IsRegularArc v (Metric.ball s₀ ρ) →
      IsCoreSystem I (replaceArc ψ (C u₁) i s₀ ρ v) ∧
        IsRegularOver o p (replaceArc ψ (C u₁) i s₀ ρ v) Set.univ :=
    fun v hv hvo hvi hvr =>
      ⟨isCoreSystem_replaceArc hψ (hcs u₁ hu₁) i hρ hρ2 (hsrc u₁ hu₁) (hz u₁ hu₁) hv
        (fun s h1 h2 => (hvo s h1 h2).trans (hγe u₁ hu₁ s h2)) (hiso u₁ hu₁)
        (fun s hs => Metric.mem_closedBall.2 (hvi s hs)),
      isRegularOver_replaceArc hp.1 hψ (hcs u₁ hu₁) i hρ' hρ hρ2 (hsrc u₁ hu₁) hv
        (fun s h1 h2 => (hvo s h1 h2).trans (hγe u₁ hu₁ s h2)) (hiso u₁ hu₁)
        (fun s hs => Metric.mem_closedBall.2 (hvi s hs)) (hreg u₁ hu₁) hvr⟩
  have hmove : ∀ v v' : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ ∞ v (Metric.ball s₀ ρ) →
      ContDiffOn ℝ ∞ v' (Metric.ball s₀ ρ) →
      (∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → v s = γ u₁ s) →
      (∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → v' s = γ u₁ s) →
      (∀ s, |s - s₀| ≤ ρ' → dist (v s) x₀ ≤ ε) → (∀ s, |s - s₀| ≤ ρ' → dist (v' s) x₀ ≤ ε) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsRegularArc (fun s => (1 - t) • v s + t • v' s) (Metric.ball s₀ ρ)) →
      ∀ D D' : SurfaceDiagram (∅ : Set F),
        IsShadowDiagram o p (replaceArc ψ (C u₁) i s₀ ρ v) D →
        IsShadowDiagram o p (replaceArc ψ (C u₁) i s₀ ρ v') D' →
        LocalEq T R A B₀ e.source 0 D D' :=
    fun v v' hv hv' hvo hvo' hvi hvi' hseg D D' hD hD' =>
      localEq_replaceArc_of_segment hp hB₀ hψ (hcs u₁ hu₁) i hρ' hρ hρ2 (hsrc u₁ hu₁)
        (hz u₁ hu₁)
        hv hv' (fun s h1 h2 => (hvo s h1 h2).trans (hγe u₁ hu₁ s h2))
        (fun s h1 h2 => (hvo' s h1 h2).trans (hγe u₁ hu₁ s h2)) hBc (hiso u₁ hu₁)
        (fun s hs => Metric.mem_closedBall.2 (hvi s hs))
        (fun s hs => Metric.mem_closedBall.2 (hvi' s hs)) (hnorm u₁ hu₁ v hvo hvi)
        (hnorm u₁ hu₁ v' hvo' hvi') (hreg u₁ hu₁) hseg hD hD'
  have hseg0 : ∀ {v v' : ℝ → EuclideanSpace ℝ (Fin 2)}, (∀ t ∈ Icc (0 : ℝ) 1,
      IsRegularArc (fun s => (1 - t) • v s + t • v' s) (Metric.ball s₀ ρ)) →
      IsRegularArc v (Metric.ball s₀ ρ) := fun {v v'} h => by
    have h1 := h 0 ⟨le_rfl, zero_le_one⟩
    simpa using h1
  have hseg1 : ∀ {v v' : ℝ → EuclideanSpace ℝ (Fin 2)}, (∀ t ∈ Icc (0 : ℝ) 1,
      IsRegularArc (fun s => (1 - t) • v s + t • v' s) (Metric.ball s₀ ρ)) →
      IsRegularArc v' (Metric.ball s₀ ρ) := fun {v v'} h => by
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    simpa using h1
  -- the six arcs
  have hv0 : ContDiffOn ℝ ∞ (γ u₁) (Metric.ball s₀ ρ) :=
    (hγ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hv5 : ContDiffOn ℝ ∞ (W u₁) (Metric.ball s₀ ρ) := by
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => Function.uncurry W (u₁, s)) (Metric.ball s₀ ρ) :=
      hch.contDiffOn_cap.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    exact h1
  have ho0 : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → γ u₁ s = γ u₁ s := fun _ _ _ => rfl
  have ho1 : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w₁ s = γ u₁ s :=
    fun s h1 h2 => (hch.arc_outer s h1 h2).1
  have ho2 : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w₂ s = γ u₁ s :=
    fun s h1 h2 => (hch.arc_outer s h1 h2).2.1
  have ho3 : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w₃ s = γ u₁ s :=
    fun s h1 h2 => (hch.arc_outer s h1 h2).2.2.1
  have ho4 : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w₄ s = γ u₁ s :=
    fun s h1 h2 => (hch.arc_outer s h1 h2).2.2.2
  have ho5 : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → W u₁ s = γ u₁ s :=
    fun s h1 h2 => hch.cap_outer u₁ right_mem_uIcc s h1 h2
  have hi0 : ∀ s, |s - s₀| ≤ ρ' → dist (γ u₁ s) x₀ ≤ ε := fun s hs => (hch.arc_inner s hs).1
  have hi1 : ∀ s, |s - s₀| ≤ ρ' → dist (w₁ s) x₀ ≤ ε := fun s hs => (hch.arc_inner s hs).2.1
  have hi2 : ∀ s, |s - s₀| ≤ ρ' → dist (w₂ s) x₀ ≤ ε :=
    fun s hs => (hch.arc_inner s hs).2.2.1
  have hi3 : ∀ s, |s - s₀| ≤ ρ' → dist (w₃ s) x₀ ≤ ε :=
    fun s hs => (hch.arc_inner s hs).2.2.2.1
  have hi4 : ∀ s, |s - s₀| ≤ ρ' → dist (w₄ s) x₀ ≤ ε :=
    fun s hs => (hch.arc_inner s hs).2.2.2.2
  have hi5 : ∀ s, |s - s₀| ≤ ρ' → dist (W u₁ s) x₀ ≤ ε :=
    fun s hs => hch.cap_inner u₁ right_mem_uIcc s hs
  obtain ⟨hc1, hr1⟩ := hstat w₁ hch.contDiffOn_arc.1 ho1 hi1 (hseg1 hch.regular₀₁)
  obtain ⟨hc2, hr2⟩ := hstat w₂ hch.contDiffOn_arc.2.1 ho2 hi2 (hseg1 hch.regular₁₂)
  obtain ⟨hc3, hr3⟩ := hstat w₃ hch.contDiffOn_arc.2.2.1 ho3 hi3 (hseg0 hch.regular₃₄)
  obtain ⟨hc4, hr4⟩ := hstat w₄ hch.contDiffOn_arc.2.2.2 ho4 hi4 (hseg1 hch.regular₃₄)
  obtain ⟨hc5, hr5⟩ := hstat (W u₁) hv5 ho5 hi5 (hch.cap_regular u₁ right_mem_uIcc)
  obtain ⟨E1, hE1⟩ := exists_isShadowDiagram hp hc1 hr1
  obtain ⟨E2, hE2⟩ := exists_isShadowDiagram hp hc2 hr2
  obtain ⟨E3, hE3⟩ := exists_isShadowDiagram hp hc3 hr3
  obtain ⟨E4, hE4⟩ := exists_isShadowDiagram hp hc4 hr4
  obtain ⟨E5, hE5⟩ := exists_isShadowDiagram hp hc5 hr5
  -- the arcs which are the shadows themselves
  have hself1 : replaceArc ψ (C u₁) i s₀ ρ (γ u₁) = C u₁ :=
    replaceArc_eq_self hψ (hcs u₁ hu₁) hρ2.le (hsrc u₁ hu₁) (hγe u₁ hu₁)
  have hself0 : replaceArc ψ (C u₀) i s₀ ρ (W u₀) = C u₀ :=
    replaceArc_eq_self hψ (hcs u₀ hu₀) hρ2.le (hsrc u₀ hu₀)
      fun s hs => (hch.cap_start s hs).trans (hγe u₀ hu₀ s hs)
  have hE0 : IsShadowDiagram o p (replaceArc ψ (C u₁) i s₀ ρ (γ u₁)) D₁ := by
    rw [hself1]
    exact hD₁
  have hF0 : IsShadowDiagram o p (replaceArc ψ (C u₀) i s₀ ρ (W u₀)) D₀ := by
    rw [hself0]
    exact hD₀
  -- the moves at the time `u₁`
  have e01 : LocalEq T R A B₀ e.source 0 D₁ E1 :=
    hmove (γ u₁) w₁ hv0 hch.contDiffOn_arc.1 ho0 ho1 hi0 hi1 hch.regular₀₁ D₁ E1 hE0 hE1
  have e12 : LocalEq T R A B₀ e.source 0 E1 E2 :=
    hmove w₁ w₂ hch.contDiffOn_arc.1 hch.contDiffOn_arc.2.1 ho1 ho2 hi1 hi2 hch.regular₁₂
      E1 E2 hE1 hE2
  have e34 : LocalEq T R A B₀ e.source 0 E3 E4 :=
    hmove w₃ w₄ hch.contDiffOn_arc.2.2.1 hch.contDiffOn_arc.2.2.2 ho3 ho4 hi3 hi4
      hch.regular₃₄ E3 E4 hE3 hE4
  have e45 : LocalEq T R A B₀ e.source 0 E4 E5 :=
    hmove w₄ (W u₁) hch.contDiffOn_arc.2.2.2 hv5 ho4 ho5 hi4 hi5 hch.regular₄₅ E4 E5 hE4 hE5
  -- the kink
  have e23 := localEq_replaceArc_of_kink (R := R) (A := A) (T := T) hp hT hB₀ hψ (hcs u₁ hu₁) i
    hρ2 (hsrc u₁ hu₁) (hz u₁ hu₁) (hiso u₁ hu₁) hc2 hr2 hc3 hr3 L hch.det_pos q
    (fun z hz => Metric.mem_closedBall.2 (hch.window_subset z hz)) hch.kink hch.finger
    hch.eq_of_lt hch.mem_box₂ hch.mem_box₃ hch.mem_window.1 hch.mem_window.2.1
    hch.mem_window.2.2 hch.crossing.1 hch.crossing.2 hch.slope.1 hch.line_fst hch.line_snd
    hE2 hE3
  rw [← sign_eq_of_mul_pos (hwin u₁ a' hu₁ hch.mem_window.1).2.2] at e23
  -- the family of capped arcs between the times `u₀` and `u₁`
  have e50 : LocalEq T R A B₀ e.source 0 E5 D₀ := by
    have hfam : ∀ ua ub : ℝ, ua ≤ ub → Icc ua ub ⊆ uIcc u₀ u₁ →
        ∀ Da Db : SurfaceDiagram (∅ : Set F),
          IsShadowDiagram o p (replaceArc ψ (C ua) i s₀ ρ (W ua)) Da →
          IsShadowDiagram o p (replaceArc ψ (C ub) i s₀ ρ (W ub)) Db →
          LocalEq T R A B₀ e.source 0 Da Db := by
      intro ua ub hab hsub Da Db hDa hDb
      have hin : ∀ u ∈ Icc ua ub, |u - c| < δ := fun u hu => hmid u (hsub hu)
      have hua := hI ua (hin ua ⟨le_rfl, hab⟩)
      have hub := hI ub (hin ub ⟨hab, le_rfl⟩)
      exact localEq_replaceArc_of_family hp hB₀ hψ hC hloc hua.1 hab hub.2 i hρ' hρ hρ2
        (fun u hu => hsrc u (hin u hu)) (fun u hu => hz u (hin u hu)) hch.contDiffOn_cap
        (fun u hu s h1 h2 => (hch.cap_outer u (hsub hu) s h1 h2).trans (hγe u (hin u hu) s h2))
        (fun u hu => hiso u (hin u hu))
        (fun u hu s hs => Metric.mem_closedBall.2 (hch.cap_inner u (hsub hu) s hs))
        (fun u hu => hnorm u (hin u hu) (W u) (hch.cap_outer u (hsub hu))
          (hch.cap_inner u (hsub hu)))
        (fun u hu => hreg u (hin u hu)) (fun u hu => hch.cap_regular u (hsub hu)) hDa hDb
    rcases le_total u₀ u₁ with h | h
    · exact (hfam u₀ u₁ h (by rw [uIcc_of_le h]) D₀ E5 hF0 hE5).symm.congr neg_zero
    · exact hfam u₁ u₀ h (by rw [uIcc_of_ge h]) E5 D₀ hE5 hF0
  have hΩ := e.open_source
  exact (((((e01.trans hΩ e12).trans hΩ e23).trans hΩ e34).trans hΩ e45).trans hΩ e50).congr
    (by ring)

/-- **A cusp of the shadows is a first Reidemeister move.**  Let a smooth family of band germs
move only over a disc of the base chart of a fibre chart, with regular shadows of the cores at
all times of `[a, b]` except one time `c` strictly in between, at which the shadows have one
nondegenerate cusp.  Then the class of a shadow diagram of the cores at the time `b` is the class
of a shadow diagram at the time `a` times `(-A³)` to the power the sign of the cusp; the two
diagrams are locally equal up to this factor in the domain of the chart, for the diagrams of
every marked surface `(F, B₀)`. -/
theorem localEq_of_isCuspEvent [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {B₀ : Set F} (hB₀ : B₀ ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀)
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (fun i s => G a i (s, 0)) Da)
    (hDb : IsShadowDiagram o p (fun i s => G b i (s, 0)) Db) :
    LocalEq T R A B₀ e.source (cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀) Db Da := by
  classical
  have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the window of the fibre chart, the chain of curves and the isolation of the cusp
  obtain ⟨γ, ρ₀, δ₀, hγ, hρ₀, hρ₀2, hδ₀, hwinG, hγ0, hγt, hγ2, hγ3⟩ :=
    hev.exists_window hψ hG hc01
  have hnd : planeDet (deriv (fun u => deriv (γ u) s₀) c) (iteratedDeriv 2 (γ c) s₀) ≠ 0 := by
    rw [hγt, hγ2]
    exact hev.planeDet_time
  have hcusp : planeDet (iteratedDeriv 2 (γ c) s₀) (iteratedDeriv 3 (γ c) s₀) ≠ 0 := by
    rw [hγ2, hγ3]
    exact hev.planeDet_cusp
  obtain ⟨ρ, hρ, hρle, hchains⟩ := Reidemeister.Smooth.exists_cusp_chain hγ hγ0 hnd hcusp ρ₀ hρ₀
  obtain ⟨ε, δ₂, hε, hδ₂, -, hisoG⟩ := hev.exists_isolated hp hψ hG hc01 ρ hρ
  obtain ⟨ρ', δ₃, hρ', hρ'ρ, hδ₃, hbound, hchain⟩ := hchains ε hε
  have hρ2 : ρ < 1 / 2 := lt_of_le_of_lt hρle hρ₀2
  -- the cores
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ → Fin n → ℝ → M, C = fun u i s => G u i (s, 0) := ⟨_, rfl⟩
  have hC : IsCoreFamily I C := hCdef ▸ hG.isCoreFamily
  have hlocC : IsLocalCoreFamily p e r C := hCdef ▸ hloc.isLocalCoreFamily
  have hregC : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (C u) univ := fun u hu huc => by
    rw [hCdef]
    exact hreg u hu huc
  have hevC : IsCuspEvent o p e C c i s₀ := by
    rw [hCdef]
    exact hev
  have hDaC : IsShadowDiagram o p (C a) Da := by
    rw [hCdef]
    exact hDa
  have hDbC : IsShadowDiagram o p (C b) Db := by
    rw [hCdef]
    exact hDb
  -- the data of the cusp
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ = e (p (G c i (s₀, 0))) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ, z' = deriv (fun s => chartHeight ψ (G c i (s, 0))) s₀ :=
    ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = planeDet (deriv (fun u => deriv (γ u) s₀) c)
    (iteratedDeriv 2 (γ c) s₀) := ⟨_, rfl⟩
  obtain ⟨Bd, hBdef⟩ : ∃ Bd : ℝ, Bd = planeDet (iteratedDeriv 2 (γ c) s₀)
    (iteratedDeriv 3 (γ c) s₀) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := hSdef ▸ hnd
  have hBd0 : Bd ≠ 0 := hBdef ▸ hcusp
  have hsign : cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ =
      (SignType.sign (z' * S) : ℤ) := by
    rw [hz', hSdef, hγt, hγ2]
    rfl
  have hγx : γ c s₀ = x₀ := by
    rw [hx₀]
    exact (hwinG c s₀ (by simpa using hδ₀) (by simpa using hρ₀)).2.1
  rw [← hSdef, ← hBdef, hγx] at hchain
  rw [hγx] at hbound
  have hz'0 : z' ≠ 0 := by
    intro h0
    have h1 := (hwinG c s₀ (by simpa using hδ₀) (by simpa using hρ₀)).2.2
    rw [← hz', h0, mul_zero] at h1
    exact lt_irrefl _ h1
  -- the times near the cusp
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δ₀ δ₂) (min δ₃ (min (c - a) (b - c))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min hδ₀ hδ₂) (lt_min hδ₃ (lt_min (by linarith) (by linarith)))
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₂ : δ ≤ δ₂ := by
    rw [hδdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδδ₃ : δ ≤ δ₃ := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ c - a := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ ≤ b - c := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hab' : ∀ u, |u - c| < δ → u ∈ Icc a b := fun u hu => by
    rw [abs_lt] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI : ∀ u, |u - c| < δ → u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨ha.trans (hab' u hu).1, (hab' u hu).2.trans hb⟩
  have hwin : ∀ u s, |u - c| < δ → |s - s₀| < ρ → p (C u i s) ∈ e.source ∧
      γ u s = e (p (C u i s)) ∧ 0 < deriv (fun s => chartHeight ψ (C u i s)) s * z' := by
    intro u s hu hs
    rw [hCdef, hz']
    exact hwinG u s (hu.trans_le hδδ₀) (hs.trans_le hρle)
  have hbound' : ∀ u s, |u - c| < δ → |s - s₀| < ρ → dist (γ u s) x₀ ≤ 1 :=
    fun u s hu hs => hbound u s (hu.trans_le hδδ₃) hs
  have hiso : ∀ u, |u - c| < δ → ∀ j s, p (C u j s) ∈ e.symm '' Metric.closedBall x₀ ε →
      j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ := by
    intro u hu j s hjs
    rw [hCdef, hx₀] at hjs
    exact hisoG u (hu.trans_le hδδ₂) j s hjs
  have hregB : ∀ u, |u - c| < δ →
      IsRegularOver o p (C u) (e.symm '' Metric.closedBall x₀ ε)ᶜ := by
    intro u hu
    by_cases huc : u = c
    · rw [huc]
      refine hevC.isRegularOver.mono fun y hy hy' => hy ⟨x₀, Metric.mem_closedBall_self hε.le, ?_⟩
      rw [mem_singleton_iff] at hy'
      rw [hy', hx₀, hCdef]
      exact e.left_inv hev.mem_source
    · exact (hregC u (hab' u hu) huc).mono (subset_univ _)
  -- the two times
  have hm : |c - δ / 2 - c| < δ := by
    rw [abs_lt]
    constructor <;> linarith
  have hpl : |c + δ / 2 - c| < δ := by
    rw [abs_lt]
    constructor <;> linarith
  have hregm : IsRegularOver o p (C (c - δ / 2)) univ :=
    hregC _ (hab' _ hm) (by linarith)
  have hregp : IsRegularOver o p (C (c + δ / 2)) univ :=
    hregC _ (hab' _ hpl) (by linarith)
  obtain ⟨Dm, hDm⟩ := exists_isShadowDiagram hp (hC.2 _ (hI _ hm)) hregm
  obtain ⟨Dp, hDp⟩ := exists_isShadowDiagram hp (hC.2 _ (hI _ hpl)) hregp
  -- before and after the two times the shadows are regular
  have e1 : LocalEq T R A B₀ e.source 0 Da Dm :=
    localEq_of_forall_isRegularOver hp hB₀ hψ hC hlocC ha (hab' _ hm).1 (hI _ hm).2
      (fun u hu => hregC u ⟨hu.1, hu.2.trans (hab' _ hm).2⟩ (by linarith [hu.2])) hDaC hDm
  have e2 : LocalEq T R A B₀ e.source 0 Dp Db :=
    localEq_of_forall_isRegularOver hp hB₀ hψ hC hlocC (hI _ hpl).1 (hab' _ hpl).2 hb
      (fun u hu => hregC u ⟨(hab' _ hpl).1.trans hu.1, hu.2⟩ (by linarith [hu.1])) hDp hDbC
  rw [hsign]
  rcases lt_or_gt_of_ne (mul_ne_zero hS0 hBd0) with hSB | hSB
  · -- the kink is there before the cusp
    obtain ⟨W, w₁, w₂, w₃, w₄, L, q, a', b', τ, hch⟩ := hchain (c + δ / 2) (c - δ / 2)
      (hpl.trans_le hδδ₃) (hm.trans_le hδδ₃) (by nlinarith) (by nlinarith)
    have h3 := localEq_of_isCuspChain (R := R) (A := A) (T := T) hp hT hB₀ hψ hC hlocC i hρ'
      hρ'ρ hρ2 hγ hI hwin hbound' hiso hregB hpl hm hch hDp hDm
    have h4 : -τ * (SignType.sign z' : ℤ) = -(SignType.sign (z' * S) : ℤ) := by
      have h5 := neg_mul_sign_eq_sign_mul (S := -S) hch.slope.1 hch.slope.2 (by linarith) hz'0
      rw [mul_neg, Left.sign_neg, SignType.coe_neg] at h5
      exact h5
    exact ((e2.symm.trans e.open_source h3.symm).trans e.open_source e1.symm).congr
      (by rw [h4]; ring)
  · -- the kink is there after the cusp
    obtain ⟨W, w₁, w₂, w₃, w₄, L, q, a', b', τ, hch⟩ := hchain (c - δ / 2) (c + δ / 2)
      (hm.trans_le hδδ₃) (hpl.trans_le hδδ₃) (by nlinarith) (by nlinarith)
    have h3 := localEq_of_isCuspChain (R := R) (A := A) (T := T) hp hT hB₀ hψ hC hlocC i hρ'
      hρ'ρ hρ2 hγ hI hwin hbound' hiso hregB hm hpl hch hDm hDp
    exact ((e2.symm.trans e.open_source h3).trans e.open_source e1.symm).congr
      (by rw [neg_mul_sign_eq_sign_mul hch.slope.1 hch.slope.2 hSB hz'0]; ring)

/-- **A cusp of the shadows is a first Reidemeister move.**  Let a smooth family of band germs
move only over a disc of the base chart of a fibre chart, with regular shadows of the cores at
all times of `[a, b]` except one time `c` strictly in between, at which the shadows have one
nondegenerate cusp.  Then the class of a shadow diagram of the cores at the time `b` is the class
of a shadow diagram at the time `a` times `(-A³)` to the power the sign of the cusp. -/
theorem mk_eq_of_isCuspEvent [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀)
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (fun i s => G a i (s, 0)) Da)
    (hDb : IsShadowDiagram o p (fun i s => G b i (s, 0)) Db) :
    LoopSkein.mk T R A Db =
      (((-(A ^ 3)) ^ cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ : Rˣ) : R) •
        LoopSkein.mk T R A Da :=
  (localEq_of_isCuspEvent (T := T) (R := R) (A := A) hp hT (empty_subset _) hψ hG hloc ha hac hcb
    hb hreg hev hDa hDb).mk_eq

end Skein.Fibred
