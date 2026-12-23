/-
The official signs of solutions of the monopole equations near explicit pairs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OppositeLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeSign

/-!
# From an official line to an explicit pair

A solution of the monopole equations is read backwards, because the official signs belong to the
opposite orientation. If it is near an explicit pair, then the linearised equations at the solution
are joined with those at the pair by invertible operators on paths. The official sign of the
solution is that of the operator at the beginning.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsExplicitPath`: such operators.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsExplicitEnd`: their static limits.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.exists_isExplicitPath`: **solutions near
  explicit pairs** have such operators.
-/

open Complex Filter Manifold MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot SeibergWitten SeibergWitten.VortexSurface
open MeasureTheory (Lp)
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}

section

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : D.Slice) → TangentSpace (𝓡 3) y)

/-- The operators `1 + b z R` on paths lead from the linearised equations at the solution `path`,
read backwards, to those at the pair `(A, φ)`. They are invertible together with the products with
the forms `w i η i`, and so are their static limits `1 + p z R` and `1 + q z R`. The first operator
has the official sign of the solution. -/
structure IsExplicitPath (ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)) (β : D.ZeroTerm)
    (σ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))) {n : ℕ} (w : Fin n → ℝ → ℝ)
    (η : Fin n → D.Slice → Fin 3 → ℝ) (A φ : ℝ → D.Slice → ℍ[ℝ])
    (path : ℝ → MonopoleFloer.Field D.Slice) (s t : D.Limit) (g : D.Slice → ℂ)
    (b : unitInterval → ℝ →ᵇ D.ZeroTerm) (p q : unitInterval → D.ZeroTerm) : Prop where
  continuous : Continuous b ∧ Continuous p ∧ Continuous q
  start_eq : p 0 = β - t.term ∧ q 0 = β - s.term
  isPairOperator : IsPairOperator he u (D.oppositePath g) (oppositeOperator (D.green β)) (b 1) A φ
  tendsto (z : unitInterval) : Tendsto (b z) atBot (𝓝 (p z)) ∧ Tendsto (b z) atTop (𝓝 (q z))
  isInvertible (z : unitInterval) :
    (greenOperator (oppositeOperator (D.green β)) (.const ℝ (p z))).IsInvertible ∧
      (greenOperator (oppositeOperator (D.green β)) (.const ℝ (q z))).IsInvertible ∧
      (clockPath (oppositeOperator (D.green β))
        (fun i => D.oppositePath g (clockField he (w i) (η i))) (b z)).IsInvertible
  hasClockSign : D.HasClockSign ρ (fun i t => w i (-t)) η s t path
    (frameSign (Pi.basisFun ℝ (Fin n)) * (-1) ^ n * oppositeSigns σ t s
      (clockPath (oppositeOperator (D.green β))
        (fun i => D.oppositePath g (clockField he (w i) (η i))) (b 0)))

/-- The operators `1 + p z R` lead from the linearised equations at an exact static solution near
the pair `(A, φ)` to those at this pair. First the solution is turned by a gauge transformation, and
then its distance to the pair shrinks. -/
def IsExplicitEnd (v m : D.Slice → Fin 3 → ℝ) (τ r : ℝ) (χ : D.Slice → ℝ)
    (R : PathOperator (Completion (SmoothSection D.pairs))) (g : D.Slice → ℂ) (A φ : D.Slice → ℍ[ℝ])
    (p : unitInterval → D.ZeroTerm) : Prop :=
  ∃ (V : D.Slice → SpinorPair) (θ : D.Slice → ℝ) (x : MonopoleFloer.Field D.Slice),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ IsNearbyEnd e τ r A φ V x ∧
      IsSlowlySmall he u (fun _ => v) (fun _ => m) τ r (fun _ => χ) (fun _ => V) ∧
      IsStaticPath he u R (fun z => max (1 - 2 * z) 0) (fun z => min (2 - 2 * z) 1) g A φ V θ p

end

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : D.Slice) → TangentSpace (𝓡 3) y} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {β : D.ZeroTerm}
  {σ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

/-- **Solutions near explicit pairs** have official signs which belong to operators at these pairs.
The gauge may be turned by any phase `h`. -/
theorem IsLimitLine.exists_isExplicitPath (hρ : D.IsLimitLine ρ)
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hσ : IsPathLine β ρ σ)
    {c : MonopoleFloer.Field D.Slice} (hD : D.perturbation = fun _ => c)
    (ho : AreOpposite e D.frame u' D.field 0 0) (hu' : direction he u' = direction he u)
    {v m w : ℝ → D.Slice → Fin 3 → ℝ} {K τ₀ τ r : ℝ} {χ : ℝ → D.Slice → ℝ} {n : ℕ}
    {b : Fin n → ℝ → ℝ} {η : Fin n → D.Slice → Fin 3 → ℝ} {A φ : ℝ → D.Slice → ℍ[ℝ]}
    {V : ℝ → D.Slice → SpinorPair} {z : ℝ → MonopoleFloer.Field D.Slice}
    (h : IsMovingStart he u w v m K τ₀ r χ (fun i => clockField he (b i) (η i)) A φ)
    (hV : IsNearbyLine he u v m τ r χ w A φ V z)
    (hE : IsRigidSegment he u (fun i => clockField he (b i) (η i)) A φ V) (hz : IsSmoothFamily z)
    {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) {w' : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
    {left right : MonopoleFloer.Field D.Slice}
    (hL : D.IsRigidLine w' S (fun i t => b i (-t)) η left right
      fun t => gaugeField D.isLocalFrameOn D.field γ (reverseField z t))
    {s t : D.Limit} (hs : D.IsLimitAt (w' (-S)) left s) (ht : D.IsLimitAt (w' S) right t) :
    ∃ g ∈ gaugeGroup D.Slice, ∀ h : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      let g' (y : D.Slice) : ℂ := exp (h y * I) * g y
      let T := r ^ τ₀
      ∃ b' p q, IsExplicitPath he u ρ β σ b η A φ
          (fun t => gaugeField D.isLocalFrameOn D.field γ (reverseField z t)) s t g' b' p q ∧
        IsExplicitEnd he u (v (-T)) (m (-T)) τ r (χ (-T)) (oppositeOperator (D.green β)) g' (A (-T))
          (φ (-T)) p ∧
        IsExplicitEnd he u (v T) (m T) τ r (χ T) (oppositeOperator (D.green β)) g' (A T) (φ T)
          q := by
  have hb (i : Fin n) : ContDiff ℝ ∞ (b i) := by
    have h1 := (hL.contDiff_weight i).comp contDiff_neg
    simpa only [Function.comp_def, neg_neg] using h1
  have hbc (i : Fin n) : HasCompactSupport (b i) := by
    have h1 := (hL.hasCompactSupport_weight i).comp_homeomorph (Homeomorph.neg ℝ)
    simpa [Function.comp_def] using h1
  obtain ⟨b₀, h0, h1, h2, h3, h4⟩ := hL.exists_hasClockSign (he := he) hD ho hγ hz hρ hβ hσ hs ht
  have hG := hσ.opposite
  obtain ⟨g, θ, θ', V₀, V₁, x₀, x₁, hg, hθ', h5, h6, h7, h8, h9⟩ := exists_explicitPath hγ ho hu'
    hG.isGreen h hV hE (fun i => isTestField_clockField (hb i) (hbc i) (hL.contMDiff_test i))
    (fun _ _ _ => rfl) h0 h1 (hG.isInvertible t) (hG.isInvertible s) (h2.of_direction_eq hu') h3
    (f := fun z => max (1 - 2 * z) 0) (r := fun z => min (2 - 2 * z) 1) (by fun_prop) (by fun_prop)
    (by simp) (by simp) fun z => ⟨by simp [z.2.2], min_le_right _ _⟩
  refine ⟨g, hg, fun h hh => ?_⟩
  obtain ⟨b', p, q, h10, rfl, hp, hq, h11, h12⟩ := h9 h hh
  have h13 : (fun i => D.oppositePath (fun y => exp (h y * I) * g y) (clockField he (b i) (η i))) =
      fun i => D.oppositePath γ (clockField he (b i) (η i)) :=
    funext fun i => oppositePath_eq (fun _ _ => rfl) _ _
  have h14 := h10.isPairOperator 1
  norm_num [turnedForm_zero, turnedSpinor_zero] at h14
  exact ⟨b', p, q, {
    continuous := h10.continuous
    start_eq := ⟨hp, hq⟩
    isPairOperator := h14
    tendsto := h10.tendsto
    isInvertible := h10.isInvertible
    hasClockSign := h13 ▸ h4 },
    ⟨V₀, _, x₀, hh.neg, h5, h7, h11⟩, ⟨V₁, _, x₁, hθ'.sub hh, h6, h8, h12⟩⟩

end FurtherProofs.MonopoleKnot.SliceDatum
