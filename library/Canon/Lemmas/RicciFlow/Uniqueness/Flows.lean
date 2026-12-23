/-
Uniqueness of Ricci flow on closed manifolds.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.RicciFlow.Uniqueness.Closed
import Canon.Lemmas.Riemannian.Coordinate.CurvatureEvolution

/-!
# Uniqueness of Ricci flow

On a closed manifold two Ricci flows with the same initial metric agree as long as both exist.
The proof is by an energy of the differences of the metrics, their first derivatives and their
curvatures, localised in finitely many charts.

* `Riemannian.RicciFlowUniqueness.exists_hasDivergenceEvolution`: the evolution of the curvature
  in the form that the energy inequality uses.
* `Riemannian.IsRicciFlowOn.eq_of_eq_zero`: flows on `[0, T)` with the same initial metric agree.
* `Riemannian.IsRicciFlowOn.eq_of_eq_zero_inter`: the same for two end times.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Riemannian

namespace RicciFlowUniqueness

open Coord

variable {n : ℕ}

/-- The jet of `Riemannian.Coord.jet0` in a state. -/
def stateJet0 (z : JetState n) : Jet0 n :=
  (fun i j => z.1 (.inl (i, j)), fun a i j => z.1 (.inr (a, i, j)),
    fun i j k l => z.2 (i, j, k, l))

/-- The jet of `Riemannian.Coord.jet1` in a state. -/
def stateJet1 (w : GradState n) : Jet1 n :=
  (stateJet0 w.1, fun q i j k l => w.2 q (i, j, k, l))

/-- The jet in a state is linear, hence smooth. -/
theorem contDiff_stateJet0 {m : WithTop ℕ∞} : ContDiff ℝ m (stateJet0 (n := n)) := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_) <;>
    simp only [contDiff_pi] <;> intros
  exacts [(contDiff_apply ℝ ℝ _).comp contDiff_fst, (contDiff_apply ℝ ℝ _).comp contDiff_fst,
    (contDiff_apply ℝ ℝ _).comp contDiff_snd]

/-- The larger jet in a state is linear, hence smooth. -/
theorem contDiff_stateJet1 {m : WithTop ℕ∞} : ContDiff ℝ m (stateJet1 (n := n)) := by
  refine (contDiff_stateJet0.comp contDiff_fst).prodMk ?_
  simp only [contDiff_pi]
  intros
  exact (contDiff_apply_apply ℝ ℝ _ _).comp contDiff_snd

/-- The curvature evolves in divergence form with smooth coefficients. -/
theorem exists_hasDivergenceEvolution (n : ℕ) :
    ∃ (Φ : CurvIndex n → Fin n → JetState n → ℝ) (Ψ : CurvIndex n → GradState n → ℝ),
      HasDivergenceEvolution Φ Ψ ∧ (∀ x p, ContDiffOn ℝ 1 (Φ x p) (stateDomain n)) ∧
        ∀ x, ContDiffOn ℝ 1 (Ψ x) (stateDomain n ×ˢ univ) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := exists_riem_divergence_form n
  refine ⟨fun x p z => Φ p x.1 x.2.1 x.2.2.1 x.2.2.2 (stateJet0 z),
    fun x w => Ψ x.1 x.2.1 x.2.2.1 x.2.2.2 (stateJet1 w), ?_, fun x p => ?_, fun x => ?_⟩
  · exact fun G I U hI hI' hG t ht y hy x =>
      h G I U hG hI hI' t ht y hy x.1 x.2.1 x.2.2.1 x.2.2.2
  · exact ((hΦ p _ _ _ _).of_le (WithTop.coe_le_coe.2 le_top)).comp
      contDiff_stateJet0.contDiffOn fun _ hz => hz
  · exact ((hΨ _ _ _ _).of_le (WithTop.coe_le_coe.2 le_top)).comp
      contDiff_stateJet1.contDiffOn fun _ hw => hw.1

end RicciFlowUniqueness

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
  {g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Uniqueness of Ricci flow on a closed manifold.** -/
theorem IsRicciFlowOn.eq_of_eq_zero {T : ℝ} (h₁ : IsRicciFlowOn g₁ (Ico 0 T))
    (h₂ : IsRicciFlowOn g₂ (Ico 0 T)) (h0 : g₁ 0 = g₂ 0) : ∀ t ∈ Ico 0 T, g₁ t = g₂ t := by
  obtain ⟨Φ, Ψ, hev, hΦ, hΨ⟩ := RicciFlowUniqueness.exists_hasDivergenceEvolution n
  exact RicciFlowUniqueness.eq_of_hasDivergenceEvolution hev hΦ hΨ h₁ h₂ h0

/-- Two Ricci flows with the same initial metric agree at all common times. -/
theorem IsRicciFlowOn.eq_of_eq_zero_inter {T₁ T₂ : ℝ} (h₁ : IsRicciFlowOn g₁ (Ico 0 T₁))
    (h₂ : IsRicciFlowOn g₂ (Ico 0 T₂)) (h0 : g₁ 0 = g₂ 0) :
    ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1.1 with rfl | hpos
  · exact h0
  have hmin : t < min T₁ T₂ := lt_min ht.1.2 ht.2.2
  have hne : (Ico (0 : ℝ) (min T₁ T₂)).Nontrivial :=
    ⟨0, ⟨le_rfl, hpos.trans hmin⟩, t, ⟨hpos.le, hmin⟩, hpos.ne⟩
  exact (h₁.mono (Ico_subset_Ico_right (min_le_left _ _)) ordConnected_Ico hne).eq_of_eq_zero
    (h₂.mono (Ico_subset_Ico_right (min_le_right _ _)) ordConnected_Ico hne) h0 t ⟨hpos.le, hmin⟩

end Riemannian
