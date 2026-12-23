/-
Components of spinors do not vanish away from the zeros of the part `α`.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurvature
import Canon.Lemmas.SeibergWitten.SpinorFlow.InnerNorm
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePairing

/-!
# Components of spinors

We consider solutions for larger and larger multiples of a field.  Away from their zeros the parts
`β` of their spinors are small.  So a component of these spinors does not vanish there if its
direction has a part `α`.

## Main results

* `SeibergWitten.HeegaardPlug.spinorInner_ne_zero`: spinors with a small part `β`.
* `SeibergWitten.HeegaardPlug.PathSequence.eventually_norm_betaPart_lt`: sequences of solutions.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.SpinorFlow
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Algebra

variable {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
include hv hn

/-- The product of a spinor with another one whose part `β` is small. -/
theorem norm_spinorInner_sub_alphaPart_le (φ ψ : ℍ[ℝ]) :
    ‖spinorInner n φ ψ - spinorInner n (alphaPart v n φ) (alphaPart v n ψ)‖ ≤
      2 * ‖betaPart v n φ‖ * ‖ψ‖ := by
  have h1 := (spinorInner_eq_zero hv hn (imQ_mul_alphaPart (φ := φ) hv hn)
    (imQ_mul_betaPart (φ := ψ) hv hn)).1
  have h2 := (spinorInner_eq_zero hv hn (imQ_mul_alphaPart (φ := ψ) hv hn)
    (imQ_mul_betaPart (φ := φ) hv hn)).2
  have h3 : spinorInner n φ ψ - spinorInner n (alphaPart v n φ) (alphaPart v n ψ) =
      spinorInner n (betaPart v n φ) (betaPart v n ψ) := by
    have h4 : spinorInner n φ ψ = spinorInner n (alphaPart v n φ) (alphaPart v n ψ) +
        spinorInner n (alphaPart v n φ) (betaPart v n ψ) +
        (spinorInner n (betaPart v n φ) (alphaPart v n ψ) +
        spinorInner n (betaPart v n φ) (betaPart v n ψ)) := by
      conv_lhs => rw [← alphaPart_add_betaPart v n φ, ← alphaPart_add_betaPart v n ψ]
      simp only [LargeField.spinorInner_eq, add_mul, inner_add_left, inner_add_right]
      apply Complex.ext <;> simp <;> ring
    rw [h4, h1, h2]
    ring
  have h4 : ‖betaPart v n ψ‖ ≤ ‖ψ‖ := by
    have h5 := norm_sq_eq (φ := ψ) hv hn
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg ‖alphaPart v n ψ‖])
  have h5 := abs_real_inner_le_norm (betaPart v n φ) (betaPart v n ψ)
  have h6 := abs_real_inner_le_norm (betaPart v n φ * imQ n) (betaPart v n ψ)
  rw [norm_mul, LargeField.norm_imQ hn, mul_one] at h6
  rw [h3, LargeField.spinorInner_eq]
  refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add h5 h6).trans ?_)
  nlinarith [norm_nonneg (betaPart v n φ)]

/-- A component is not zero where the part `β` is small. -/
theorem spinorInner_ne_zero {φ ψ : ℍ[ℝ]} (h : 2 * ‖betaPart v n φ‖ * ‖ψ‖ <
    ‖alphaPart v n φ‖ * ‖alphaPart v n ψ‖) : spinorInner n φ ψ ≠ 0 := fun h0 => by
  have h1 := norm_spinorInner_sub_alphaPart_le hv hn φ ψ
  rw [h0, zero_sub, norm_neg, norm_spinorInner_eq hn (imQ_mul_alphaPart hv hn)
    (imQ_mul_alphaPart hv hn)] at h1
  exact h.not_ge h1

end Algebra

/-- Parts of spinors depend continuously on the lines. -/
theorem continuous_alphaPart {X : Type*} [TopologicalSpace X] {v n : X → Fin 3 → ℝ}
    {φ : X → ℍ[ℝ]} (hv : Continuous v) (hn : Continuous n) (hφ : Continuous φ) :
    Continuous fun x => alphaPart (v x) (n x) (φ x) :=
  (hφ.sub (((continuous_imQ.comp hv).mul hφ).mul (continuous_imQ.comp hn))).const_smul (1 / 2 : ℝ)

private theorem mul_lt_mul_of_sq_le {κ r β x p a m : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hβ : 0 ≤ β)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hm : 0 < m) (h1 : 3 / 4 ≤ x ^ 2)
    (h2 : r * β ^ 2 ≤ κ * (1 - x ^ 2 + κ / r))
    (h3 : κ * (1 / 4 + κ / r) / r < (m / (4 * (p + 1))) ^ 2) (ha : m ≤ a) : 2 * β * p < x * a := by
  have h4 : β ^ 2 ≤ κ * (1 / 4 + κ / r) / r := by
    rw [le_div_iff₀ hr, mul_comm]
    exact h2.trans (by gcongr; linarith)
  have h5 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (h4.trans_lt h3)
  rw [lt_div_iff₀ (by positivity)] at h5
  have h6 : 1 / 2 ≤ x := (sq_le_sq₀ (by norm_num) hx).1 (by linarith)
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {D : ℝ} {Q : PathSequence o}

/-- **Away from their zeros** the spinors of solutions have small parts `β`. -/
theorem PathSequence.eventually_norm_betaPart_lt (hG : ∀ i, Q.field i = G) {K : Set M}
    (hK : IsCompact K) (hKs : ∀ y ∈ K, Q.IsSteadyAt D y) {ψ : ℍ[ℝ]}
    (hψ : ∀ y ∈ K, alphaPart (G.field y) (Q.direction y) ψ ≠ 0) (s : ℝ) :
    ∀ᶠ i in atTop, ∀ y ∈ K, (s, y) ∉ Q.smallSet i →
      2 * ‖betaPart (G.field y) (Q.direction y) ((Q.path i s).2 y)‖ * ‖ψ‖ <
        ‖alphaPart (G.field y) (Q.direction y) ((Q.path i s).2 y)‖ *
          ‖alphaPart (G.field y) (Q.direction y) ψ‖ := by
  obtain ⟨κ, hκ, h1⟩ := PathSequence.exists_isTame hK hKs (S := |s| + 1) (by positivity)
  obtain ⟨m, hm, h2⟩ : ∃ m > 0, ∀ y ∈ K, m ≤ ‖alphaPart (G.field y) (Q.direction y) ψ‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun y hy => hy.elim⟩
    obtain ⟨y₀, hy₀, h3⟩ := hK.exists_isMinOn hne (continuous_alphaPart G.contMDiff.continuous
      Q.contMDiff_direction.continuous (continuous_const (y := ψ))).norm.continuousOn
    exact ⟨_, norm_pos_iff.2 (hψ y₀ hy₀), h3⟩
  have h3 : ∀ᶠ i in atTop, κ * (1 / 4 + κ / Q.strength i) / Q.strength i <
      (m / (4 * (‖ψ‖ + 1))) ^ 2 :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Q.tendsto_strength)).const_mul
      κ).div_atTop Q.tendsto_strength).eventually_lt_const (by positivity)
  filter_upwards [h1, h3, Q.tendsto_strength.eventually_gt_atTop 0] with i h1 h3 hi y hy hys
  have h4 := h1 s (lt_add_one _) y hy
  have h5 : alphaPath (Q.field i).isFrame (fun x => (Q.field i).vector (Q.direction x) x)
      (Q.field i).field (Q.path i) s y = alphaPart (G.field y) (Q.direction y)
        ((Q.path i s).2 y) := by
    rw [alphaPath, Q.direction_eq, hG]
  rw [betaPath, Q.direction_eq, h5, hG] at h4
  refine mul_lt_mul_of_sq_le hκ hi (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hm ?_ h4 h3
    (h2 y hy)
  rw [← h5]
  exact not_lt.1 hys

end SeibergWitten.HeegaardPlug
