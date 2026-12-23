/-
The sign of an entry of the action on monopole Floer homology near a rigid trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FrameSign
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageEntry
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedNumber

/-!
# The sign of an entry of the action

A rigid trajectory for an exact one-form leads from the label `(x, k + 1)` to the label `(x, k)` and
passes a point.  For late data the entry of the action is the number of trajectories for which two
means of the curvature are those of the rigid one.  There is one such trajectory, so the entry is
the sign of the linearised equations with these means, times the signs of the two generators.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.exists_eventually_integralCut_eq`
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set SeibergWitten
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.PassageLine

open InstantonKnot

variable {D : SliceDatum} {J : Type*} {A : J → ℝ}
  {lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field D.Slice)} {E : ℝ}
  {p : D.Slice} {ψ : ℍ[ℝ]} {x : J} {k : ℕ} {ξ : D.Slice → Fin 3 → ℝ}

/-- Pairs of numbers as complex numbers. -/
private abbrev plane : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

/-- **An entry of the action, with its sign.** For late data it is the sign of the linearised
equations at the rigid trajectory with its two clocks, times the signs of its ends. -/
theorem exists_eventually_integralCut_eq {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ)
    (S : D.PassageLine lab E p ψ ξ x k) {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η : ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hξ : w t = exactForm D.isLocalFrameOn ξ) {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) (hk : A x + (k + 1) ≤ a) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {s₀ s₁ : D.Limit}
    (h₀ : D.IsLimitAt (exactForm D.isLocalFrameOn ξ) S.left s₀)
    (h₁ : D.IsLimitAt (exactForm D.isLocalFrameOn ξ) S.right s₁) {n₀ : ℤ}
    (hn : D.HasClockSign ρ (fun i : Fin 2 => (S.weight i.castSucc).1) (fun i => S.test i.castSucc)
      s₀ s₁ S.path n₀) : ∃ r₀ > 0, ∀ {q}, D.TendsToForm q (w t) → ∀ {δ : ℕ → ℝ},
    Tendsto δ atTop (𝓝 0) →
    ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      ∀ τ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p τ},
        (∀ c, IsConfiguration D.frame c → ‖τ.1 c -
          spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ δ n) →
        ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) → ∀ {e E₀ E₁},
          X.toChange.IsLimitSign X.isRegular.hasRegularLines ρ X.counted.normalSigns.line e →
          X.toChange.HasEndSign X.isRegular.hasRegularLines σ e r₀ s₀ g E₀ →
          X.toChange.HasEndSign X.isRegular.hasRegularLines σ e r₀ s₁ g' E₁ →
            integralCut X.orientation τ g g' =
              frameSign (Pi.basisFun ℝ (Fin 2)) * (E₀ * E₁) * n₀ := by
  obtain ⟨r₀, hr₀, hN⟩ := S.isRigidLine.exists_eventually_clockEntries_eq hρ hσ hc hn h₀ h₁ plane
  refine ⟨r₀, hr₀, fun {q} hq {δ} hδ => ?_⟩
  by_contra hnot
  obtain ⟨φ, hφ, hφn⟩ := extraction_of_frequently_atTop ((not_eventually.1 hnot).and_eventually
    (S.eventually_eq_clockEntries h ht hξ hc hk hq hκ hη hE hδ))
  have hφ' := hφ.tendsto_atTop
  have hun n := (hφn n).1
  push Not at hun
  choose X hX τ hτ g g' hg hg' e E₀ E₁ he hE₀ hE₁ hun using hun
  obtain ⟨_, _, _, _, R, ε, hε, hqR⟩ := id hq
  obtain ⟨n, hn⟩ := (hN R (hε.comp hφ') (c := fun n => (X n).toChange)
    (hr := fun n => (X n).isRegular) (d := fun n => (X n).orientation)
    (fun n y => by rw [hX n, hqR, hξ]; rfl)
    (fun ρ hρ => (hφ'.eventually (S.eventually_isNearPair h ht hξ hc hk hq hρ)).mono
      fun n hn => (hn (X n) (hX n) _ _ (hg n) (hg' n)).2.2) S.isCondition_region
    S.isPathCondition_region (by
      simpa only [region_pathEquiv] using S.isOnlyIn h ht hξ hc hk hκ hη hE R)
    ((S.region_pathEquiv _).trans_lt (sub_neg.2 S.level_lt))).exists
  have h1 := hn (he n) (hE₀ n) (hE₁ n)
  have h2 := ((hφn n).2 (X n) (hX n) (τ n) (hτ n) _ _ (hg n) (hg' n)).2
  have h3 := frameSign_eq_basisSign_mul (b := Pi.basisFun ℝ (Fin 2)) (c := Complex.basisOneI)
    (f := plane) fun i => by fin_cases i <;> simp [plane, Complex.ext_iff]
  have h4 := basisSign_mul_self plane
  have h5 := frameSign_mul_self (Pi.basisFun ℝ (Fin 2))
  refine hun n ?_
  rw [h1, h3] at h2
  generalize basisSign plane = u at *
  generalize frameSign (Pi.basisFun ℝ (Fin 2)) = v at *
  generalize integralCut (X n).orientation (τ n) (g n) (g' n) = i at *
  linear_combination (-(u * v)) * h2 + (v * (E₀ n * E₁ n) * n₀ - v ^ 2 * i) * h4 - i * h5

end FurtherProofs.MonopoleKnot.SliceDatum.PassageLine
