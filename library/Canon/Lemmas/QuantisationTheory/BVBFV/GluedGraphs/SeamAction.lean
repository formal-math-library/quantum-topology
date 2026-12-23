/-
The form of the seam is the action of the differential of the joined representatives.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamValue
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# The seam as a residual action

A space of residual fields on the glued manifold with the coordinates of the two pieces and the
differential of the joined representatives has as bilinear coefficient of its action the form of
the seam.

## Main results

* `QuantisationTheory.BVBFV.seamProduct_eq_classSeamPairing`
* `QuantisationTheory.BVBFV.actionCoefficient_eq_seamMatrix`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **The integral over the seam of two representatives pairs their classes.** -/
theorem seamProduct_eq_classSeamPairing (k : c₂.gaugeData.Res) (r : c₁.gaugeData.Res) :
    seamProduct G c₁ c₂ k r =
      G.classSeamPairing r.1 (n + 1 - k.1) (c₂.basisB k.1 k.2) (c₁.basisA r.1 r.2) := by
  obtain ⟨p₂, k₂⟩ := k
  obtain ⟨p₁, k₁⟩ := r
  unfold seamProduct
  erw [seamFibre_zero_eq_integral G.seamOrientation
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (gf₂.repB _ (c₂.basisB p₂ k₂)).1.1)
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (gf₁.repA _ (c₁.basisA p₁ k₁)).1.1)
    (fun s => rfl)
    (continuousOn_seamReading_representatives G 0 (gf₂.repB _ (c₂.basisB p₂ k₂)).1.2.1
      (gf₁.repA _ (c₁.basisA p₁ k₁)).1.2.1)]
  conv_rhs => rw [← gf₂.classB_repB (n + 1 - (p₂ : ℕ)) (c₂.basisB p₂ k₂),
    ← gf₁.classA_repA (p₁ : ℕ) (c₁.basisA p₁ k₁), G.classSeamPairing_apply]
  rfl

/-- One order of the form of the seam between two basis vectors is a sign times the coefficient
of the differential. -/
theorem seamLinear_pairVector (k : c₂.gaugeData.Res) (r : c₁.gaugeData.Res) :
    G.seamLinear (pairVector c₁ c₂ (false, Sum.inr k)).1 (pairVector c₁ c₂ (true, Sum.inl r)).1
        (pairVector c₁ c₂ (false, Sum.inr k)).2 (pairVector c₁ c₂ (true, Sum.inl r)).2 =
      (((1 - (c₁.gaugeData.deg r : ℤ)) * ((n : ℤ) + 1 - c₁.gaugeData.deg r)).negOnePow : ℤ) *
        chiDifferential G c₁ c₂ (Sum.inl r) (Sum.inr k) := by
  obtain ⟨p₂, k₂⟩ := k
  obtain ⟨p₁, k₁⟩ := r
  simp only [pairVector, ResidualBases.coordinateVector]
  erw [G.seamLinear_apply (q := n + 1 - (p₂ : ℕ)) (p := (p₁ : ℕ)) (by ring) (by ring)]
  have hB : (residualB P₂ (n + 1 - (p₂ : ℕ)) (c₂.basisB p₂ k₂)).2
      ⟨n + 1 - (p₂ : ℕ), by ring⟩ = c₂.basisB p₂ k₂ := Pi.single_eq_same _ _
  have hA : (residualA P₁ p₁ (c₁.basisA p₁ k₁)).1 ⟨(p₁ : ℕ), by ring⟩ = c₁.basisA p₁ k₁ :=
    Pi.single_eq_same _ _
  erw [hB, hA, ← seamProduct_eq_classSeamPairing G c₁ c₂ ⟨p₂, k₂⟩ ⟨p₁, k₁⟩]
  have hp₂ := p₂.isLt
  show _ = _ * (if (p₂ : ℕ) = (p₁ : ℕ) + 1 then _ else _)
  split_ifs with hd
  · rw [← mul_assoc]
    refine congrArg (· * seamProduct G c₁ c₂ _ _) ?_
    show seamSign n (n + 1 - (p₂ : ℕ)) (p₁ : ℕ) = _ * (-1 : ℝ) ^ (n + (p₁ : ℕ) + 1)
    have hsign : ∀ k : ℕ, (-1 : ℝ) ^ k = (((k : ℤ).negOnePow : ℤ) : ℝ) := fun k => by
      rw [Int.negOnePow_def]; simp
    rw [seamSign, hsign, hsign, hsign, ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul,
      ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    refine congrArg (fun u : ℤˣ => (((u : ℤ)) : ℝ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
    have hq : ((n + 1 - (p₂ : ℕ) : ℕ) : ℤ) = (n : ℤ) - (p₁ : ℕ) := by omega
    push_cast
    rw [hq]
    dsimp only [ResidualBases.gaugeData]
    rw [show (n : ℤ) + ((n : ℤ) - (p₁ : ℕ)) * (1 + (p₁ : ℕ)) -
      ((1 - ((p₁ : ℕ) : ℤ)) * ((n : ℤ) + 1 - (p₁ : ℕ)) + ((n : ℤ) + (p₁ : ℕ) + 1)) =
        2 * ((n : ℤ) * (p₁ : ℕ) - (p₁ : ℕ) ^ 2 - 1) by ring]
    exact even_two_mul _
  · erw [seamProduct_eq_classSeamPairing, G.classSeamPairing_eq_zero (by
      show n + 1 - (p₂ : ℕ) + (p₁ : ℕ) ≠ n
      omega)]
    simp

open Classical in
/-- **The bilinear coefficient of the action is the form of the seam** for coordinates of the two
pieces with the differential of the joined representatives. -/
theorem actionCoefficient_eq_seamMatrix {ι : Type} [DecidableEq ι] (W : ResidualSpace P)
    (σ : W.Res → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (hdeg : ∀ r, Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg (σ r) = W.deg r)
    (hD : ∀ r s, W.differential r s = chiDifferential G c₁ c₂ (σ r) (σ s))
    (y y' : Bool × ι × W.Res) :
    W.actionCoefficient y y' =
      seamMatrix G c₁ c₂ (y.1, y.2.1, σ y.2.2) (y'.1, y'.2.1, σ y'.2.2) := by
  obtain ⟨b, i, r⟩ := y
  obtain ⟨b', j, s⟩ := y'
  simp only [seamMatrix, BoundaryGluing.seamBilin_apply]
  by_cases hij : i = j
  swap
  · rw [if_neg hij]
    cases b <;> cases b' <;> simp [ResidualSpace.actionCoefficient, hij, Ne.symm hij]
  subst hij
  rw [if_pos rfl]
  cases b <;> cases b' <;>
    simp only [ResidualSpace.actionCoefficient, if_true, ← hdeg, hD] <;>
    rcases σ r with a | a <;> rcases σ s with a' | a'
  case false.true.inr.inl =>
    rw [seamLinear_pairVector_eq_zero G c₁ c₂ (true, Sum.inl a') _ fun _ _ h => by simp at h,
      seamLinear_pairVector G c₁ c₂ a a', mul_zero, add_zero]
    rfl
  case true.false.inl.inr =>
    rw [seamLinear_pairVector_eq_zero G c₁ c₂ (true, Sum.inl a) _ fun _ _ h => by simp at h,
      seamLinear_pairVector G c₁ c₂ a' a, zero_add, ← pairVector_degree c₁ c₂ i (true, Sum.inl a),
      ← pairVector_degree c₁ c₂ i (false, Sum.inr a')]
    rfl
  all_goals
    rw [seamLinear_pairVector_eq_zero G c₁ c₂ _ _ fun _ _ h => by simp at h,
      seamLinear_pairVector_eq_zero G c₁ c₂ _ _ fun _ _ h => by simp at h]
    simp [chiDifferential]

end QuantisationTheory.BVBFV
