/-
Spherical space forms pass back over a surgery with standard caps.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.CollapseMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.PostCollapse
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.CapMetric

/-!
# The topological effect of a surgery

The metric after a surgery on necks is the old one outside the caps and the surgered neck on each
cap, so the collapse of the necks onto the caps does not increase lengths.

* `Riemannian.Surgery.exists_isSphericalSpaceForm_of_capMetric`: for necks of good quality the
  field `Riemannian.Extinct.SurgeryEffect.isSphericalSpaceForm` holds once the discarded
  components with finite fundamental groups are spherical space forms.
-/

open Set Metric TopologicalSpace Bundle
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

/-- **Space forms pass back over a surgery on necks.**  For radii `0 < a < b < 1` there is a
quality below which this holds. -/
theorem exists_isSphericalSpaceForm_of_capMetric {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) :
    ∃ δ > 0, ∀ {A B C : ClosedThree.{0}} {ι : Type} [Finite ι] {ε : ℝ} {Q : ι → ℝ}
      {φ : ι → Space 3 → A.carrier} {K D : Set A.carrier} {jB : B.carrier → A.carrier}
      {ψ : ι → Space 3 → B.carrier} {jC : C.carrier → A.carrier}
      {ψ' : ι → Space 3 → C.carrier} {gA : A.Metric} {gB : B.Metric}, 0 < ε → ε ≤ δ →
      (∀ i, IsNeck gA ε (Q i) (φ i)) →
      InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ shell 3 ε⁻¹) → Disjoint K D →
      K ∪ D = (⋃ i, φ i '' sphere 0 1)ᶜ → IsCapped (Real.exp ε⁻¹) φ K jB ψ →
      IsCapped (Real.exp ε⁻¹) (fun i x => φ i (EuclideanGeometry.inversion 0 1 x)) D jC ψ' →
      (∀ W : Opens C.carrier, IsClosed (W : Set C.carrier) → IsConnected (W : Set C.carrier) →
        ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W) →
      (∀ x ∉ ⋃ i, ψ i '' closedBall 0 1, ∀ v w, gA.inner (jB x) (mfderiv (𝓡 3) (𝓡 3) jB x v)
        (mfderiv (𝓡 3) (𝓡 3) jB x w) = gB.inner x v w) →
      (∀ i, ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp ε⁻¹),
        pullback gB (ψ i) z = surgeredNeck gA a b (Q i) (φ i) z) →
      ∀ U : Opens A.carrier, IsClosed (U : Set A.carrier) → IsConnected (U : Set A.carrier) →
        ∀ q : U, Finite (FundamentalGroup U q) →
        (∀ V : Opens B.carrier, IsClosed (V : Set B.carrier) → IsConnected (V : Set B.carrier) →
          (∃ c, ∃ y ∈ U, Extinct.IsCollapse gA gB c y ∧ c y ∈ V) →
          ∀ p : V, Finite (FundamentalGroup V p) → IsSphericalSpaceForm 3 V) →
        IsSphericalSpaceForm 3 U := by
  obtain ⟨k, σ, δ, hδ, hδσ, -, hks, hk1, hk0, hkle, hcol⟩ :=
    exists_collapse_profile (n := 3) ha hab hb
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro A B C ι _ ε Q φ K D jB ψ jC ψ' gA gB hε0 hε hneck hinj hKD hu hB hC hgC hiso hcap
    U hU hU' q hq hnext
  have hR : 1 < Real.exp ε⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hε0)
  have hsh : shell 3 ε⁻¹ =
      {x : Space 3 | (Real.exp ε⁻¹)⁻¹ < ‖x‖ ∧ ‖x‖ < Real.exp ε⁻¹} := by
    simp only [shell, Real.exp_neg]
  have hε2 : ε < 2 := by linarith [min_le_right δ 1]
  refine isSphericalSpaceForm_of_collapse (k := k) (σ := σ) hR
    (fun i => hsh ▸ (hneck i).isLocalDiffeomorphOn hε2) (hsh ▸ hinj) hKD hu hB hC hgC hks hk1
    ?_ hk0 hkle (fun b hb v => (hiso b hb v v).ge) (fun i x hx hx' u => ?_) U hU hU' q hq hnext
  · refine lt_of_le_of_lt ?_ hδσ
    gcongr
    exact hε.trans (min_le_left _ _)
  · refine hcol gA gB (φ i) (ψ i) ε (Q i) (hε.trans (min_le_left _ _)) (hneck i)
      (hB.isLocalDiffeomorphOn_cap i).contMDiffOn (fun y hy v => le_of_eq ?_) x hx hx' u
    rw [hcap i y hy, surgeredNeck, smul_apply, smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (hneck i).scale_pos.ne', one_mul]

end Riemannian.Surgery

end
