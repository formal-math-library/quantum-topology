/-
A Ricci flow run until the scalar curvature reaches a threshold.
-/
import Canon.Lemmas.RicciFlow.MaximalFlow
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Riemannian.CurvatureNorm

/-!
# Running a Ricci flow up to a threshold

Between two surgeries a bubbling-off solution is a smooth Ricci flow that stops at the first time
at which the scalar curvature reaches a threshold `Θ`. Such a time exists before any horizon `T`,
or the flow lives up to `T`, provided an upper bound on the scalar curvature bounds the whole
curvature (as pinching does in dimension three).

* `Riemannian.Surgery.exists_first_time`: the first time at which a continuous function on
  `[a, b] × M` reaches a value, for compact `M`.
* `Riemannian.Surgery.exists_isRicciFlowOn_until_threshold`: the flow up to that time.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function

namespace Riemannian.Surgery

/-- A continuous function on `[a, b] × X`, `X` compact, that is below `Θ` at time `a` and not at
all times stays below `Θ` up to a first time, at which it is at most `Θ` everywhere and equal to
`Θ` somewhere. -/
theorem exists_first_time {X : Type*} [TopologicalSpace X] [CompactSpace X] {F : ℝ → X → ℝ}
    {a b Θ : ℝ} (hF : ContinuousOn (uncurry F) (Icc a b ×ˢ (univ : Set X)))
    (ha : ∀ x, F a x < Θ) (hb : ∃ t ∈ Icc a b, ∃ x, Θ ≤ F t x) :
    ∃ c ∈ Ioc a b, (∀ t ∈ Ico a c, ∀ x, F t x < Θ) ∧ (∀ x, F c x ≤ Θ) ∧ ∃ x, F c x = Θ := by
  obtain ⟨s₀, hs₀, y₀, hy₀⟩ := hb
  set A : Set (ℝ × X) := {p | p ∈ Icc a b ×ˢ (univ : Set X) ∧ Θ ≤ uncurry F p} with hA
  have hAc : IsCompact A := by
    obtain ⟨u, hu, hAu⟩ :=
      (continuousOn_iff_isClosed.1 hF) (Ici Θ) isClosed_Ici
    have : A = u ∩ Icc a b ×ˢ (univ : Set X) := by
      rw [← hAu]
      ext p
      exact and_comm
    rw [this]
    exact (isCompact_Icc.prod isCompact_univ).inter_left hu
  obtain ⟨c, ⟨⟨c, x₀⟩, ⟨⟨hc, -⟩, hcx⟩, rfl⟩, hmin⟩ :=
    (hAc.image continuous_fst).exists_isLeast ⟨s₀, ⟨(s₀, y₀), ⟨⟨hs₀, mem_univ _⟩, hy₀⟩, rfl⟩⟩
  have hbelow : ∀ t ∈ Ico a c, ∀ x, F t x < Θ := fun t ht x => lt_of_not_ge fun hle =>
    ht.2.not_ge (hmin ⟨(t, x), ⟨⟨⟨ht.1, ht.2.le.trans hc.2⟩, mem_univ _⟩, hle⟩, rfl⟩)
  have hac : a < c := lt_of_le_of_ne hc.1 fun h => (ha x₀).not_ge (h ▸ hcx)
  have hle : ∀ x, F c x ≤ Θ := fun x => by
    have hcont : ContinuousWithinAt (fun t => F t x) (Icc a b) c :=
      (hF (c, x) ⟨hc, mem_univ _⟩).comp (f := fun t => (t, x))
        (continuousWithinAt_id.prodMk continuousWithinAt_const) fun t ht => ⟨ht, mem_univ _⟩
    have hnb : (𝓝[Ico a c] c).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hac.ne]; exact right_mem_Icc.2 hc.1)
    exact le_of_tendsto (hcont.tendsto.mono_left
      (nhdsWithin_mono c fun t ht => ⟨ht.1, ht.2.le.trans hc.2⟩))
      (eventually_nhdsWithin_of_forall fun t ht => (hbelow t ht x).le)
  exact ⟨c, ⟨hac, hc.2⟩, hbelow, hle, x₀, le_antisymm (hle x₀) hcx⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M]

/-- **The flow up to a threshold.** Let Ricci flows exist for short times, be unique, and have
unbounded curvature at a finite maximal time. If `R < Θ` at the start and `R ≤ Θ` bounds the
curvature by `K` along flows from `g₀`, then from `g₀` there is a flow on some `[0, T₁]`,
`T₁ ≤ T`, with `R < Θ` before `T₁`, and at `T₁` either the maximum of `R` is `Θ`, or `T₁ = T` and
`R < Θ`. -/
theorem exists_isRicciFlowOn_until_threshold
    (hex : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      ∃ T > 0, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀)
    (huniq : ∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
          (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t)
    (hblow : ∀ (T : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x)),
      IsMaximalRicciFlow g T → ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : M, C < curvatureNorm (g t) x)
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {Θ K T : ℝ} (hT : 0 < T)
    (h0 : ∀ x, Global.scal g₀ x < Θ)
    (hK : ∀ (T' : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)), IsRicciFlowOn g (Ico 0 T') → g 0 = g₀ →
      ∀ t ∈ Ico 0 T', (∀ x, Global.scal (g t) x ≤ Θ) → ∀ x, curvatureNorm (g t) x ≤ K) :
    ∃ T₁ ∈ Ioc 0 T, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      IsRicciFlowOn g (Icc 0 T₁) ∧ g 0 = g₀ ∧
      (∀ t ∈ Ico 0 T₁, ∀ x, Global.scal (g t) x < Θ) ∧
      ((∀ x, Global.scal (g T₁) x ≤ Θ) ∧ (∃ x, Global.scal (g T₁) x = Θ) ∨
        T₁ = T ∧ ∀ x, Global.scal (g T₁) x < Θ) := by
  suffices main : ∀ (J : Set ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g J → g 0 = g₀ →
      (Icc 0 T ⊆ J ∨ ∃ s ∈ Icc 0 T, Icc 0 s ⊆ J ∧ ∃ x, Θ ≤ Global.scal (g s) x) →
      ∃ T₁ ∈ Ioc 0 T, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn g (Icc 0 T₁) ∧ g 0 = g₀ ∧
        (∀ t ∈ Ico 0 T₁, ∀ x, Global.scal (g t) x < Θ) ∧
        ((∀ x, Global.scal (g T₁) x ≤ Θ) ∧ (∃ x, Global.scal (g T₁) x = Θ) ∨
          T₁ = T ∧ ∀ x, Global.scal (g T₁) x < Θ) by
    rcases exists_isRicciFlowOn_Ici_or_isMaximalRicciFlow hex huniq g₀ with
      ⟨g, hg, hg0⟩ | ⟨T₀, hT₀, g, hg, hg0⟩
    · exact main (Ici 0) g hg hg0 (Or.inl Icc_subset_Ici_self)
    rcases lt_or_ge T T₀ with h | h
    · exact main (Ico 0 T₀) g hg.1 hg0 (Or.inl fun s hs => ⟨hs.1, hs.2.trans_lt h⟩)
    · obtain ⟨s, ⟨x, hx⟩, hs⟩ := ((hblow T₀ g hg K).and (Ioo_mem_nhdsLT hT₀)).exists
      refine main (Ico 0 T₀) g hg.1 hg0 (Or.inr ⟨s, ⟨hs.1.le, hs.2.le.trans h⟩,
        fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩, ?_⟩)
      by_contra hne
      push Not at hne
      exact (hK T₀ g hg.1 hg0 s ⟨hs.1.le, hs.2⟩ (fun y => (hne y).le) x).not_gt hx
  intro J g hg hg0 hJ
  have hscal0 : ∀ x, Global.scal (g 0) x < Θ := by
    rw [hg0]
    exact h0
  have hnt : ∀ {c : ℝ}, 0 < c → (Icc 0 c).Nontrivial := fun {c} hc =>
    ⟨0, left_mem_Icc.2 hc.le, c, right_mem_Icc.2 hc.le, hc.ne⟩
  by_cases hhit : ∃ s ∈ Icc 0 T, Icc 0 s ⊆ J ∧ ∃ x, Θ ≤ Global.scal (g s) x
  · obtain ⟨s, hs, hsJ, x, hx⟩ := hhit
    obtain ⟨c, hc, hlt, hle, hex'⟩ := exists_first_time (F := fun s => Global.scal (g s))
      (hg.continuousOn_scal.mono (prod_mono hsJ subset_rfl)) hscal0
      ⟨s, right_mem_Icc.2 hs.1, x, hx⟩
    exact ⟨c, ⟨hc.1, hc.2.trans hs.2⟩, g,
      hg.mono ((Icc_subset_Icc_right hc.2).trans hsJ) ordConnected_Icc (hnt hc.1), hg0, hlt,
      Or.inl ⟨hle, hex'⟩⟩
  · have hTJ : Icc 0 T ⊆ J := hJ.resolve_right hhit
    have hlt : ∀ t ∈ Icc 0 T, ∀ x, Global.scal (g t) x < Θ := fun t ht x => lt_of_not_ge fun h =>
      hhit ⟨t, ht, (Icc_subset_Icc_right ht.2).trans hTJ, x, h⟩
    exact ⟨T, right_mem_Ioc.2 hT, g, hg.mono hTJ ordConnected_Icc (hnt hT), hg0,
      fun t ht => hlt t (Ico_subset_Icc_self ht), Or.inr ⟨rfl, hlt T (right_mem_Icc.2 hT.le)⟩⟩

end Riemannian.Surgery
