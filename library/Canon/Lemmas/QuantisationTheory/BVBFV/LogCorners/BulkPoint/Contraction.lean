/-
The integrand over the new point in units of a level.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Split

/-!
# The integrand over the new point in units of a level

The integrand over the new point times the Jacobian of its parameters is the contraction of the
form read in the parameters.  In the cone coordinates about a child of the level the contraction
is the inverse of the distance times a contraction smooth in the two scales.

## Main definitions

* `QuantisationTheory.BVBFV.contractParameters`: the contraction along a linear map of parameters.
* `QuantisationTheory.BVBFV.ModelTree.levelIntegrand`: the integrand in units of a level.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.det_smul_levelIntegrand`: the integrand as a contraction.
* `QuantisationTheory.BVBFV.ModelTree.pow_smul_levelIntegrand_coneMap`: the integrand in a cone.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open _root_.BVBFV (frameContraction)
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}

section Contraction

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The form contracted with the images of the frame of the parameters of the new point. -/
def contractParameters (Θ : Z [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (L : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] Z) :
    TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ :=
  (frameContraction (parameterFrame P n) (Θ.compContinuousLinearMap L)).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ (TreeCoords P n) (EuclideanSpace ℝ (Fin (n + 1))))

omit [DecidableEq P] in
theorem contractParameters_apply (Θ : Z [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (L : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] Z) (v : Fin q → TreeCoords P n) :
    contractParameters Θ L v =
      Θ (Fin.append (fun i => L (v i, 0)) fun l => L (0, EuclideanSpace.single l 1)) := by
  simp only [contractParameters, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.BVBFV.frameContraction_apply]
  congr 1
  funext a
  refine Fin.addCases (fun i => ?_) (fun l => ?_) a <;> simp [parameterFrame]

omit [DecidableEq P] in
/-- Contractions of forms smooth up to logarithms are so. -/
theorem IsLogSmoothOn.contractParameters {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {κ : Type*} [Fintype κ] {ℓ : κ → X → ℝ} {s s₀ : Set X}
    {F : X → Z [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ} (hF : IsLogSmoothOn ℓ s s₀ F)
    {L : X → TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] Z}
    (hL : ContDiffOn ℝ ∞ L s) :
    IsLogSmoothOn ℓ s s₀ fun x => QuantisationTheory.BVBFV.contractParameters (F x) (L x) := by
  obtain ⟨J, p, G, hG, he⟩ := hF
  refine ⟨J, p, fun j x => QuantisationTheory.BVBFV.contractParameters (G j x) (L x), fun j =>
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((frameContraction (parameterFrame P n)).contDiff.comp_contDiffOn
        (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
          ((hG j).prodMk hL))).prodMk contDiffOn_const), fun x hx => ?_⟩
  ext v
  simp [contractParameters_apply, he x hx]

end Contraction

namespace ModelTree

variable (𝒯 : ModelTree P wall)
  {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ}
  {E : WithTop (PointCluster P)}

/-- The integrand over the new point in units of a level. -/
def levelIntegrand (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
      (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (E : WithTop (PointCluster P)) (c : TreeCoords P n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ :=
  𝒯.levelScale E c ^ (n + 1) • 𝒯.pulledIntegrand ρ Ω c (𝒯.levelPoint E c v)

/-- **The integrand as a contraction.** -/
theorem det_smul_levelIntegrand (hE : 𝒯.IsTreeLevel E)
    {f : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiff ℝ ∞ f) {z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))} :
    (fderiv ℝ (fun y => f (z.1, y)) z.2).det • 𝒯.levelIntegrand ρ Ω E z.1 (f z) =
      ρ (𝒯.levelPoint E z.1 (f z)) • contractParameters
        (configurationPullback Ω (fun z' => 𝒯.levelConfiguration E (z'.1, f z')) z)
        (ContinuousLinearMap.id ℝ _) := by
  have hp : ContDiff ℝ ∞ fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) => (z.1, f z) :=
    contDiff_fst.prodMk hf
  have hΦ := (contDiff_childCoords (wall := wall)).comp hp
  have hu : ContDiff ℝ ∞ fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝒯.levelPoint E z.1 (f z) := (𝒯.contDiff_levelPoint E).comp hp
  have key := 𝒯.det_smul_pulledIntegrand (ρ := ρ) (Ω := Ω) (𝒯.insertChild E hE)
    (hΦ.differentiable (by simp) z) (hu.differentiable (by simp) z)
    (Eventually.of_forall fun z' => 𝒯.position_childCoords hE (z'.1, f z'))
  have hdet : ((fderiv ℝ (fun z => 𝒯.levelPoint E z.1 (f z)) z).comp
      (ContinuousLinearMap.inr ℝ (TreeCoords P n) _)).det =
        𝒯.levelScale E z.1 ^ (n + 1) * (fderiv ℝ (fun y => f (z.1, y)) z.2).det := by
    have h0 : HasFDerivAt (fun z => 𝒯.levelPoint E z.1 (f z))
        (fderiv ℝ (fun z => 𝒯.levelPoint E z.1 (f z)) z) (z.1, z.2) :=
      (hu.differentiable (by simp) z).hasFDerivAt
    have h1 : HasFDerivAt (fun y => 𝒯.levelPoint E z.1 (f (z.1, y)))
        ((fderiv ℝ (fun z => 𝒯.levelPoint E z.1 (f z)) z).comp
          (ContinuousLinearMap.inr ℝ (TreeCoords P n) _)) z.2 :=
      h0.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    have h2 : HasFDerivAt (fun y => 𝒯.levelPoint E z.1 (f (z.1, y)))
        (𝒯.levelScale E z.1 • fderiv ℝ (fun y => f (z.1, y)) z.2) z.2 := by
      exact (((hf.comp (contDiff_prodMk_right z.1)).differentiable (by simp)
        z.2).hasFDerivAt.const_smul (𝒯.levelScale E z.1)).const_add (𝒯.levelCentre E z.1)
    rw [h1.unique h2, ContinuousLinearMap.det, ContinuousLinearMap.det]
    simp [LinearMap.det_smul]
  have hpull : configurationPullback Ω (fun z' => 𝒯.levelConfiguration E (z'.1, f z')) z =
      ((𝒯.insertChild E hE).pullbackForm Ω (childCoords wall (z.1, f z))).compContinuousLinearMap
        (fderiv ℝ (fun z' => childCoords wall (z'.1, f z')) z) := by
    rw [show (fun z' => 𝒯.levelConfiguration E (z'.1, f z')) =
      (𝒯.insertChild E hE).position ∘ (childCoords wall ∘ fun z' => (z'.1, f z')) from
        funext fun z' => (𝒯.position_childCoords hE (z'.1, f z')).symm,
      configurationPullback_comp ((contDiff_pi.2 (𝒯.insertChild E hE).contDiff_position
        ).differentiable (by simp) _) (hΦ.differentiable (by simp) z)]
    rfl
  rw [levelIntegrand, smul_smul, mul_comm, ← hdet]
  refine key.trans ?_
  rw [hpull]
  congr 1

/-- The directions of the parameters in a cone, with coefficients for the two scales. -/
def coneFrame (M : PointCluster P) (k : Fin (n + 1)) (α β γ : ℝ) :
    TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) :=
  ((ContinuousLinearMap.fst ℝ _ _).prod
    ((α • (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (β • ((ContinuousLinearMap.proj M).comp
          ((ContinuousLinearMap.fst ℝ (PointCluster P → ℝ) _).comp
            (ContinuousLinearMap.fst ℝ (TreeCoords P n) _))) +
        γ • (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
    ((removeCoord k).comp (ContinuousLinearMap.snd ℝ _ _))

omit [DecidableEq P] [Fintype P] in
@[simp] theorem coneFrame_apply (M : PointCluster P) (k : Fin (n + 1)) (α β γ : ℝ)
    (z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))) :
    coneFrame M k α β γ z =
      ((z.1, α * z.2 k, β * z.1.1 M + γ * z.2 k), removeCoord k z.2) :=
  rfl

omit [DecidableEq P] in
/-- **The contraction at a quotient of scales** in a cone. -/
theorem contractParameters_coneFrame (M : PointCluster P) (k : Fin (n + 1)) {a b : ℝ}
    (ha : a ≠ 0)
    (Θ : ((TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n))
      [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ) :
    contractParameters Θ (coneFrame M k 1 a⁻¹ (-(b / a))) =
      a⁻¹ • (contractParameters Θ (coneFrame M k a 0 (-b)) +
        contractParameters Θ (coneFrame M k 1 1 0) -
          contractParameters Θ (coneFrame M k 1 0 0)) := by
  classical
  ext v
  simp only [contractParameters_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  let e : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) := ((0, 1, 0), 0)
  let ez : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) := ((0, 0, 1), 0)
  let f : Fin (n + 1) → (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) :=
    fun l => ((0, 0, 0), removeCoord k (EuclideanSpace.single l 1))
  have hrem : removeCoord k (EuclideanSpace.single k (1 : ℝ)) = 0 := by
    ext j
    simp [Fin.succAbove_ne]
  have h1 : ∀ β γ : ℝ, ∀ i, coneFrame M k 1 β γ (v i, 0) =
      ((v i, 0, 0), 0) + (β * (v i).1 M) • ez := fun β γ i => by simp [ez]
  have h2 : ∀ α β γ : ℝ, (fun l => coneFrame M k α β γ (0, EuclideanSpace.single l 1)) =
      update f k (α • e + γ • ez) := fun α β γ => by
    funext l
    rcases eq_or_ne l k with rfl | hl
    · simp [e, ez, hrem]
    · simp [f, hl, Ne.symm hl]
  have h0 : (fun i => coneFrame M k a 0 (-b) (v i, 0)) = fun i => ((v i, 0, 0), 0) := by
    funext i; simp
  simp only [h1, h2, h0, one_smul, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, zero_mul,
    inv_mul_eq_div, one_mul]
  exact (apply_append_quotient_scale Θ (fun i => ((v i, 0, 0), 0)) f k e ez (b := b)
    (fun i => (v i).1 M) ha).trans (inv_mul_eq_div _ _)

variable {M : PointCluster P} {k : Fin (n + 1)} {σ : Bool}

/-- The new point in a cone about `M`. -/
def coneChild (M : PointCluster P) (k : Fin (n + 1)) (σ : Bool)
    (z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  placedPosition z.1 M + coneMap k σ z.2

omit [DecidableEq P] in
theorem contDiff_coneChild : ContDiff ℝ ∞ (coneChild (P := P) M k σ) :=
  ((contDiff_placedPosition M).comp contDiff_fst).add ((contDiff_coneMap k σ).comp contDiff_snd)

/-- **The integrand in a cone**, as a contraction. -/
theorem pow_smul_levelIntegrand_coneMap (hE : 𝒯.IsTreeLevel E)
    {z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))} (hz : z.2 k ≠ 0) :
    (coneSign σ * z.2 k ^ n) • 𝒯.levelIntegrand ρ Ω E z.1 (coneChild M k σ z) =
      ρ (𝒯.levelPoint E z.1 (coneChild M k σ z)) • contractParameters
        (configurationPullback Ω (fun z' => 𝒯.levelConfiguration E (z'.1, coneChild M k σ z')) z)
        (ContinuousLinearMap.id ℝ _) := by
  have hd : fderiv ℝ (fun y => coneChild M k σ (z.1, y)) z.2 = fderiv ℝ (coneMap k σ) z.2 :=
    fderiv_const_add (f := coneMap k σ) (placedPosition z.1 M)
  rw [← det_fderiv_coneMap k σ hz, ← hd, ← 𝒯.det_smul_levelIntegrand hE contDiff_coneChild]

end ModelTree

end QuantisationTheory.BVBFV

end
