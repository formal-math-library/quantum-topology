/-
The maximal Ricci flow that starts at a given metric.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.RicciFlow.Setting

/-!
# Maximal Ricci flows

If Ricci flows exist for short times and are unique, then the union of the flows from a metric
`g₀` is a Ricci flow for all non-negative times or a maximal one.

* `Riemannian.IsRicciFlowOn.congr`: being a Ricci flow depends on the values on the interval.
* `Riemannian.isRicciFlowOn_of_forall_exists`: a family is a Ricci flow on an interval of
  non-negative times if each time lies in some `[0, T₁)` on which the family is one.
* `Riemannian.exists_isRicciFlowOn_of_forall_exists`: glueing of the flows from `g₀`.
* `Riemannian.exists_isRicciFlowOn_Ici_or_isMaximalRicciFlow`: the alternative.
* `Riemannian.exists_isMaximalRicciFlow`: the maximal flow when the times of existence are bounded.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Being a Ricci flow on an interval depends only on the metrics at the times of the interval. -/
theorem IsRicciFlowOn.congr
    {g g' : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ}
    (hg : IsRicciFlowOn g I) (h : ∀ t ∈ I, g' t = g t) : IsRicciFlowOn g' I where
  ordConnected := hg.ordConnected
  nontrivial := hg.nontrivial
  contDiffOn_chartMetric e he := by
    refine (hg.contDiffOn_chartMetric e he).congr ?_
    rintro ⟨t, y⟩ ⟨ht, -⟩
    simp only [h t ht]
  derivWithin_inner t ht x v w := by
    rw [h t ht]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_of_ordConnected hg.ordConnected hg.nontrivial ht)
    exact (hg.hasDerivWithinAt_inner t ht x v w).congr (fun s hs => by rw [h s hs]) (by rw [h t ht])

/-- A family of metrics is a Ricci flow on an interval of non-negative times if it is one on
intervals `[0, T₁)` that cover the interval. -/
theorem isRicciFlowOn_of_forall_exists
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {J : Set ℝ} (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hJ0 : J ⊆ Ici 0) (h : ∀ t ∈ J, ∃ T₁, t < T₁ ∧ IsRicciFlowOn g (Ico 0 T₁)) :
    IsRicciFlowOn g J where
  ordConnected := hJ
  nontrivial := hJn
  contDiffOn_chartMetric e he := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨T₁, htT₁, hflow⟩ := h t ht
    refine ((hflow.contDiffOn_chartMetric e he) (t, y)
      ⟨⟨hJ0 ht, htT₁⟩, hy⟩).mono_of_mem_nhdsWithin ?_
    have hmem : Ico 0 T₁ ∈ 𝓝[J] t :=
      mem_nhdsWithin.2 ⟨Iio T₁, isOpen_Iio, htT₁, fun s hs => ⟨hJ0 hs.2, hs.1⟩⟩
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod hmem self_mem_nhdsWithin
  derivWithin_inner t ht x v w := by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_of_ordConnected hJ hJn ht)
    obtain ⟨T₁, htT₁, hflow⟩ := h t ht
    exact (hflow.hasDerivWithinAt_inner t ⟨hJ0 ht, htT₁⟩ x v w).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio T₁, isOpen_Iio, htT₁, fun s hs => ⟨hJ0 hs.2, hs.1⟩⟩)

/-- If Ricci flows with the same initial metric agree and flows from `g₀` live beyond every time
of the interval `J` of non-negative times, then there is a Ricci flow on `J` from `g₀`. -/
theorem exists_isRicciFlowOn_of_forall_exists
    (huniq : ∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
          (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t)
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {J : Set ℝ} (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hJ0 : J ⊆ Ici 0)
    (h : ∀ t ∈ J, ∃ T, t < T ∧ ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x),
      IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      IsRicciFlowOn g J ∧ g 0 = g₀ := by
  classical
  have hchoice : ∀ t : ℝ, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x),
      g 0 = g₀ ∧ ∀ (T : ℝ) (g' : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
        t ∈ Ico 0 T → IsRicciFlowOn g' (Ico 0 T) → g' 0 = g₀ → g t = g' t := by
    intro t
    by_cases ht : ∃ T, t ∈ Ico 0 T ∧ ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀
    · obtain ⟨T, htT, g, hg, hg0⟩ := ht
      exact ⟨g, hg0, fun T' g' htT' hg' hg'0 =>
        huniq T T' g g' hg hg' (hg0.trans hg'0.symm) t ⟨htT, htT'⟩⟩
    · exact ⟨fun _ => g₀, rfl, fun T g' h1 h2 h3 => absurd ⟨T, h1, g', h2, h3⟩ ht⟩
  choose G hG0 hG using hchoice
  refine ⟨fun t => G t t, isRicciFlowOn_of_forall_exists hJ hJn hJ0 fun t ht => ?_, hG0 0⟩
  obtain ⟨T, hlt, g, hg, hg0⟩ := h t ht
  exact ⟨T, hlt, hg.congr fun s hs => hG s T g hs hg hg0⟩

/-- **The Ricci flow from a metric, continued as far as possible.** If every metric starts a
Ricci flow and flows with the same initial metric agree, then from `g₀` there is a flow for all
non-negative times, or a maximal flow on some `[0, T)`. -/
theorem exists_isRicciFlowOn_Ici_or_isMaximalRicciFlow
    (hex : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      ∃ T > 0, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀)
    (huniq : ∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
          (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t)
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    (∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      IsRicciFlowOn g (Ici 0) ∧ g 0 = g₀) ∨
    ∃ T, 0 < T ∧ ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      IsMaximalRicciFlow g T ∧ g 0 = g₀ := by
  set S : Set ℝ := {T | 0 < T ∧ ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x),
      IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀} with hS
  obtain ⟨T₀, hT₀, g', hg', hg'0⟩ := hex g₀
  have hT₀S : T₀ ∈ S := ⟨hT₀, g', hg', hg'0⟩
  by_cases hbdd : BddAbove S
  · refine Or.inr ⟨sSup S, hT₀.trans_le (le_csSup hbdd hT₀S), ?_⟩
    have hpos : 0 < sSup S := hT₀.trans_le (le_csSup hbdd hT₀S)
    obtain ⟨g, hg, hg0⟩ := exists_isRicciFlowOn_of_forall_exists huniq g₀
      (J := Ico 0 (sSup S)) ordConnected_Ico
      ⟨0, ⟨le_rfl, hpos⟩, sSup S / 2, ⟨by linarith, by linarith⟩, fun h0 => by linarith⟩
      Ico_subset_Ici_self fun t ht => by
        obtain ⟨T, ⟨-, h⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨T₀, hT₀S⟩ ht.2
        exact ⟨T, hlt, h⟩
    refine ⟨g, ⟨hg, fun T' hT' g₁ hg₁ => ?_⟩, hg0⟩
    by_contra hne
    push Not at hne
    have hg₁0 : g₁ 0 = g₀ := (hne 0 ⟨le_rfl, hpos⟩).trans hg0
    exact hT'.not_ge (le_csSup hbdd ⟨hpos.trans hT', g₁, hg₁, hg₁0⟩)
  · refine Or.inl (exists_isRicciFlowOn_of_forall_exists huniq g₀ ordConnected_Ici
      ⟨0, (le_rfl : (0 : ℝ) ≤ 0), 1, (zero_le_one : (0 : ℝ) ≤ 1), zero_ne_one⟩ subset_rfl fun t _ => ?_)
    obtain ⟨T, ⟨-, h⟩, hlt⟩ := not_bddAbove_iff.1 hbdd t
    exact ⟨T, hlt, h⟩

/-- **The maximal Ricci flow.** If every metric starts a Ricci flow, flows with the same initial
metric agree, and the flows from `g₀` live for times at most `B`, then `g₀` starts a maximal
Ricci flow on some `[0, T)`, and `T ≤ B`. -/
theorem exists_isMaximalRicciFlow
    (hex : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      ∃ T > 0, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀)
    (huniq : ∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
          (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t)
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {B : ℝ}
    (hB : ∀ (T : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g (Ico 0 T) → g 0 = g₀ → T ≤ B) :
    ∃ T, 0 < T ∧ T ≤ B ∧ ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      IsMaximalRicciFlow g T ∧ g 0 = g₀ := by
  rcases exists_isRicciFlowOn_Ici_or_isMaximalRicciFlow hex huniq g₀ with
    ⟨g, hg, hg0⟩ | ⟨T, hT, g, hg, hg0⟩
  · obtain ⟨T, hT⟩ := exists_gt (max B 0)
    have hT0 : 0 < T := (le_max_right B 0).trans_lt hT
    have h : IsRicciFlowOn g (Ico 0 T) := hg.mono Ico_subset_Ici_self ordConnected_Ico
      ⟨0, ⟨le_rfl, hT0⟩, T / 2, ⟨by linarith, by linarith⟩, fun h0 => by linarith⟩
    exact absurd (hB T g h hg0) (lt_of_le_of_lt (le_max_left B 0) hT).not_ge
  · exact ⟨T, hT, hB T g hg.1 hg0, g, hg, hg0⟩

end Riemannian
