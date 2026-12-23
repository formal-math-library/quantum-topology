/-
Canonical neighbourhoods at the points of blow-up sequences.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Domain
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Extend
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitKappa
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Setting
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.SliceDistance
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LimitCanonical
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Structure

/-!
# Canonical neighbourhoods along blow-up sequences

The points of a blow-up sequence eventually have canonical neighbourhoods, with a constant that
does not depend on the one that the sequence comes with.  Otherwise pass to the points without
them.  A point made by a surgery, near one of these and with curvature bounded since at their
scale, would give them one, so there is none; the rescaled solutions then have a subsequence that
converges to a kappa solution, and the neighbourhoods of that pass back.

* `Riemannian.Surgery.BlowUpSequence.comp`: subsequences.
* `Riemannian.Surgery.BlowUpSequence.HasNoNewPoints`: no new points near the base points.
* `Riemannian.Surgery.exists_limit_of_base_bound`: the kappa limit of a sequence without new
  points, from bounded curvature at the last time.
* `Riemannian.Surgery.exists_eventually_isCanonicalAt_of_limit`: the conclusion from the two
  halves.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open KappaSolutions (IsKappaSolution)

universe u

namespace BlowUpSequence

variable {ε C κ : ℝ}

/-- A subsequence of a blow-up sequence. -/
def comp (B : BlowUpSequence.{u} ε C κ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    BlowUpSequence.{u} ε C κ where
  P k := B.P (φ k)
  S k := B.S (φ k)
  H k := B.H (φ k)
  x k := B.x (φ k)
  bubbling k := B.bubbling (φ k)
  δ_pos k := B.δ_pos (φ k)
  δ_tendsto := B.δ_tendsto.comp hφ
  h_pos k := B.h_pos (φ k)
  scal_mul_finish_tendsto := B.scal_mul_finish_tendsto.comp hφ
  young_caps := B.young_caps.imp fun _ h => h.imp_right fun ⟨Bd, hBd⟩ =>
    ⟨Bd, fun L => hφ.eventually (hBd L)⟩
  canonical₀ A hA := hφ.eventually (B.canonical₀ A hA)
  canonical A hA K hK := hφ.eventually (B.canonical A hA K hK)
  noncollapsed₀ A hA := hφ.eventually (B.noncollapsed₀ A hA)
  noncollapsed A hA K hK := hφ.eventually (B.noncollapsed A hA K hK)

/-- The scale is eventually positive. -/
theorem eventually_scale_pos (B : BlowUpSequence.{u} ε C κ) :
    ∀ᶠ k in atTop, 0 < B.scale k :=
  Surgery.eventually_scale_pos B.bubbling B.scal_mul_finish_tendsto

/-- In the end no point near the base points is new at a time since which, not too long on the
scale of the base points, the curvature along it has been bounded on that scale. -/
def HasNoNewPoints (B : BlowUpSequence.{u} ε C κ) : Prop :=
  ∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k)
      (A / √(B.scale k)), ∀ s ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish,
    (B.H k).IsNewAt s w → ¬ (B.H k).ScalLEBack s (fun _ => K * B.scale k) w

end BlowUpSequence

/-- **The limit of a sequence without new points.** If subsequences of subsequences of such a
sequence have bounded `R` at all bounded distances at the last time, then a subsequence converges
to a kappa solution. -/
theorem exists_limit_of_base_bound
    (hbase : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C ≥ (1 : ℝ),
      ∀ B : BlowUpSequence.{u} ε C κ, (∀ k, 0 < B.scale k) → B.HasNoNewPoints →
        ∀ φ : ℕ → ℕ, StrictMono φ →
          ∃ σ, StrictMono σ ∧ IsBoundedBack B.H B.x B.scale (φ ∘ σ) 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C ≥ (1 : ℝ),
      ∀ B : BlowUpSequence.{u} ε C κ, (∀ k, 0 < B.scale k) → B.HasNoNewPoints →
        ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
          (_ : IsManifold (𝓡 3) ∞ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
          (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
            (fun y : X => TangentSpace (𝓡 3) y))
          (p : X) (F : ∀ i, X → (B.S (φ i)).space.carrier),
          StrictMono φ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsKappaSolution κ g ∧
          (letI : RiemannianBundle (fun y : X => TangentSpace (𝓡 3) y) :=
              ⟨(g 0).toRiemannianMetric⟩
            ∀ a b : X, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
          IsPointedLimit atTop
            (fun i => scaleMetric ((B.S (φ i)).metric (B.S (φ i)).finish) (B.scale (φ i)))
            (fun i => B.x (φ i)) (g 0) p F ∧ Global.scal (g 0) p = 1 := by
  obtain ⟨e₁, he₁, hdist⟩ := exists_scal_le_on_slices.{u}
  obtain ⟨e₂, he₂, hbase⟩ := hbase
  obtain ⟨e₃, he₃, hkappa⟩ := exists_isKappaSolution_limit.{u}
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃),
    fun ε ⟨hε0, hε⟩ κ hκ C hC B hQ hnew => ?_⟩
  simp only [le_min_iff] at hε
  choose K hK using hdist ε C hε0 hε.1 hC hQ B.scal_mul_finish_tendsto B.canonical
    1 one_pos fun φ hφ T hT _ A K => (hφ.tendsto_atTop.eventually (hnew A K (T + 1))).mono
      fun k hk w hw u hu hg hn => hk w hw u
        ⟨hu.1.le, hu.2.trans (sub_le_self _ (div_nonneg hT (hQ _).le))⟩ hn hg
  have hself : ∀ A : ℝ, 0 < A → ∀ k, B.x k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish)
      (B.x k) (A / √(B.scale k)) := fun A hA k =>
    mem_ball_self _ _ (div_pos hA (Real.sqrt_pos.2 (hQ k)))
  exact hkappa ε hε.2.2 C B.bubbling hQ B.scal_mul_finish_tendsto hκ (fun _ => rfl)
    (fun A hA K hK => (B.noncollapsed A hA K hK).mono fun k hk => hk _ (hself A hA k))
    (fun A hA K hK => (B.canonical A hA K hK).mono fun k hk => hk _ (hself A hA k))
    (K := fun B' A => K A B') hK (hbase ε ⟨hε0, hε.2.1⟩ κ hκ C hC B hQ hnew)
    fun B' => exists_isBoundedBack_extend B.bubbling hQ B.scal_mul_finish_tendsto
      (by linarith) B.eventually_rate
      (fun A K T => (hnew A K T).mono fun k hk w hw u hu hg hn =>
        hk w hw u (Ioc_subset_Icc_self hu) hn hg) B'

/-- **Canonical neighbourhoods along blow-up sequences, from the two halves.**  If sequences
without new points near their base points subconverge to kappa solutions, and the base points have
canonical neighbourhoods infinitely often where there are new points, then they have them in the
end. -/
theorem exists_eventually_isCanonicalAt_of_limit
    (hlimit : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C ≥ (1 : ℝ),
      ∀ B : BlowUpSequence.{u} ε C κ, (∀ k, 0 < B.scale k) → B.HasNoNewPoints →
        ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
          (_ : IsManifold (𝓡 3) ∞ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
          (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
            (fun y : X => TangentSpace (𝓡 3) y))
          (p : X) (F : ∀ i, X → (B.S (φ i)).space.carrier),
          StrictMono φ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsKappaSolution κ g ∧
          (letI : RiemannianBundle (fun y : X => TangentSpace (𝓡 3) y) :=
              ⟨(g 0).toRiemannianMetric⟩
            ∀ a b : X, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
          IsPointedLimit atTop
            (fun i => scaleMetric ((B.S (φ i)).metric (B.S (φ i)).finish) (B.scale (φ i)))
            (fun i => B.x (φ i)) (g 0) p F ∧ Global.scal (g 0) p = 1)
    (hcap : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C₁ : ℝ, ∀ C > C₁,
      ∀ B : BlowUpSequence.{u} ε C κ, ∀ A K T : ℝ,
        (∃ᶠ k in atTop, ∃ w ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k)
            (A / √(B.scale k)), ∃ s ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish,
          (B.H k).IsNewAt s w ∧ (B.H k).ScalLEBack s (fun _ => K * B.scale k) w) →
        ∃ᶠ k in atTop, IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε / 2) C₁ (B.x k)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ B : BlowUpSequence.{u} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε / 2) C' (B.x k) := by
  obtain ⟨e₁, he₁, hlimit⟩ := hlimit
  obtain ⟨e₂, he₂, hcap⟩ := hcap
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ε ⟨hε0, hε⟩ κ hκ => ?_⟩
  simp only [le_min_iff] at hε
  have hlimit := hlimit ε ⟨hε0, hε.1⟩ κ hκ
  obtain ⟨C₁, hcap⟩ := hcap ε ⟨hε0, hε.2⟩ κ hκ
  obtain ⟨C₀, hC₀, hcan⟩ := KappaSolutions.exists_eventually_isCanonicalAt.{u, 0}
    (KappaSolutions.hasPrecompactness κ) (KappaSolutions.hasCylinderRigidity κ) (half_pos hε0)
  refine ⟨max (max C₀ C₁) 1, by positivity, fun C hC B => by_contra fun hnot => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hC
  -- pass to the points without a neighbourhood
  obtain ⟨φ, hφ, hbad⟩ :=
    extraction_of_frequently_atTop ((not_eventually.1 hnot).and_eventually B.eventually_scale_pos)
  set B' := B.comp φ hφ.tendsto_atTop
  have hnone : ∀ k C'', C'' ≤ max (max C₀ C₁) 1 →
      ¬ IsCanonicalAt ((B'.S k).metric (B'.S k).finish) (ε / 2) C'' (B'.x k) := fun k C'' hle h =>
    (hbad k).1 (h.mono (hbad k).2 le_rfl hle)
  have hnew : B'.HasNoNewPoints := fun A K T => by_contra fun hev => by
    refine hcap C hC.1.2 B' A K T ((not_eventually.1 hev).mono fun k hk => ?_)
      (Eventually.of_forall fun k => hnone k C₁ ((le_max_right _ _).trans (le_max_left _ _)))
    push Not at hk
    obtain ⟨w, hw, s, hs, h1, h2⟩ := hk
    exact ⟨w, hw, s, hs, h1, h2⟩
  -- the limit
  obtain ⟨σ, X, _, _, _, _, _, g, p, F, -, _, _, hg, hd, hF, hp⟩ :=
    hlimit C hC.2.le B' (fun k => (hbad k).2) hnew
  obtain ⟨i, hi⟩ := (hcan (fun i => (B'.S (σ i)).space.orientable) hg hd hF hp).exists
  exact hnone (σ i) C₀ ((le_max_left _ _).trans (le_max_left _ _))
    (hi.of_scaleMetric (hbad (σ i)).2)

end Riemannian.Surgery

end
