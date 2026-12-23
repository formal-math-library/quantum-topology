/-
The flat cross propagator through homogeneous forms of the relative positions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ScaledPair

/-!
# The flat cross propagator as a universal form

At radius zero a kernel at the seam is a homogeneous form of the difference `θ` from the seam
point, on motions of a parameter space and velocities sheared by a bilinear map `Γ` with horizontal
values.  The flat cross propagator is then, up to the cut-off at the seam point, the integral over
the seam of two such forms at the two points themselves: neither the scaling velocity nor the
choice of the seam point under the pair is seen.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.IsFlatKernel`: homogeneous and radial forms.
* `QuantisationTheory.BVBFV.CrossPropagator.HasFlatPart`: the kernel at radius zero.
* `QuantisationTheory.BVBFV.CrossPropagator.flatValue`: the composite of two forms.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.flatCross_eq_flatValue`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Manifold Manifold.WedgeAlgebra Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A homogeneous form of a difference, blind to radial velocities. -/
structure IsFlatKernel
    (F : EuclideanSpace ℝ (Fin (n + 1)) → (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ) :
    Prop where
  homogeneous : ∀ (c : ℝ) (θ : EuclideanSpace ℝ (Fin (n + 1))), 0 < c → 0 < θ 0 →
    ∀ ξ : Fin n → X × EuclideanSpace ℝ (Fin (n + 1)),
      F (c • θ) (fun i => ((ξ i).1, c • (ξ i).2)) = F θ ξ
  radial : ∀ θ : EuclideanSpace ℝ (Fin (n + 1)), 0 < θ 0 →
    ∀ (ξ : Fin n → X × EuclideanSpace ℝ (Fin (n + 1))) (c : Fin n → ℝ),
      F θ (fun i => ((ξ i).1, (ξ i).2 + c i • θ)) = F θ ξ

/-- **The kernel at radius zero over the seam point `w`** is the form `F` of the direction, on the
motion `π` of the parameters and the velocity sheared by `Γ`. -/
def HasFlatPart (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ)
    (F : EuclideanSpace ℝ (Fin (n + 1)) → (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] X)
    (Γ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin (n + 1)), ‖θ‖ = 1 → 0 < θ 0 →
    ∀ ξ : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)),
      Φ (0, (w, θ)) (fun i => (0, ξ i)) = F θ fun i => (π (ξ i).1, (ξ i).2 + Γ θ (ξ i).1)

/-- The first point and the seam point. -/
def firstSlot : (X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) ×
    EuclideanSpace ℝ (Fin n) →L[ℝ] X × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearMap.fst ℝ X _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ X _).comp
      (ContinuousLinearMap.fst ℝ _ _)) - seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _))

/-- The second point and the seam point. -/
def secondPointSlot : (X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) ×
    EuclideanSpace ℝ (Fin n) →L[ℝ] X × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearMap.fst ℝ X _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ X _).comp
      (ContinuousLinearMap.fst ℝ _ _)) - seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _))

variable
  (F F' : EuclideanSpace ℝ (Fin (n + 1)) → (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)

/-- The two forms over the seam point `α`, contracted with the frame of the seam. -/
def flatProduct (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    (α : EuclideanSpace ℝ (Fin n)) :
    (X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) [⋀^Fin n]→L[ℝ] ℝ :=
  secondSlot (wedgeAt ((F (seamDifference v.1 α)).compContinuousLinearMap firstSlot)
    ((F' (seamDifference v.2 α)).compContinuousLinearMap secondPointSlot)) seamFrame

/-- **The composite of two forms** over the seam. -/
def flatValue (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  ∫ α, flatProduct F F' v α ξ

variable {F F'}

/-- Every vector of the seam is spanned by the frame next to zero. -/
theorem mem_span_frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : EuclideanSpace ℝ (Fin n)) :
    ((0 : E), z) ∈ Submodule.span ℝ (Set.range fun j => ((0 : E), seamFrame (n := n) j)) := by
  have h : ((0 : E), z) = ∑ j, z j • ((0 : E), seamFrame j) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    ext i
    simp [seamFrame, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The contraction with the frame is blind to motions of the seam point. -/
theorem secondSlot_seamFrame_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (n + n)]→L[ℝ] ℝ) (ξ : Fin n → E)
    (s : Fin n → EuclideanSpace ℝ (Fin n)) :
    secondSlot ω seamFrame ξ =
      ω (Fin.append (fun i => (ξ i, s i)) fun j => ((0 : E), seamFrame j)) := by
  rw [secondSlot_apply, pairFrame]
  refine ((map_add_span ω (fun i => (ξ i, (0 : EuclideanSpace ℝ (Fin n))))
    (fun j => ((0 : E), seamFrame j)) (fun i => ((0 : E), s i))
    fun i => mem_span_frame E (s i)).symm.trans (congrArg ω (congrArg (Fin.append · _) ?_)))
  funext i
  simp

/-- The product on velocities with a motion of the seam point, as a sum over permutations. -/
theorem flatProduct_shift_apply
    (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    (α : EuclideanSpace ℝ (Fin n))
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))
    (s : Fin n → EuclideanSpace ℝ (Fin n)) :
    flatProduct F F' v α ξ = ((n.factorial : ℝ) * n.factorial)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (n + n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (F (seamDifference v.1 α) (fun i => firstSlot
            ((Fin.append (fun k => (ξ k, s k)) fun j => (0, seamFrame j)) (σ (Fin.castAdd n i)))) *
          F' (seamDifference v.2 α) fun i => secondPointSlot
            ((Fin.append (fun k => (ξ k, s k)) fun j => (0, seamFrame j))
              (σ (Fin.natAdd n i)))) := by
  rw [flatProduct, secondSlot_seamFrame_shift _ ξ s, wedgeAt_apply, smul_eq_mul]
  rfl

variable {v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}

/-- The height of a difference from the seam. -/
theorem seamDifference_zero (y : EuclideanSpace ℝ (Fin (n + 1))) (α : EuclideanSpace ℝ (Fin n)) :
    seamDifference y α 0 = y 0 := by
  simp [seamDifference]

/-- A common motion of the points and the seam point is not seen by the product. -/
theorem flatProduct_translate (a α : EuclideanSpace ℝ (Fin n))
    (c : Fin n → EuclideanSpace ℝ (Fin n))
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :
    flatProduct F F' (v.1 + seamInclusion a, v.2 + seamInclusion a) (α + a) (fun i =>
        ((ξ i).1, ((ξ i).2.1 + seamInclusion (c i), (ξ i).2.2 + seamInclusion (c i)))) =
      flatProduct F F' v α ξ := by
  have hd : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      seamDifference (y + seamInclusion a) (α + a) = seamDifference y α := fun y => by
    simp only [seamDifference, map_add]; abel
  simp only [flatProduct_shift_apply _ (α + a) _ c, flatProduct_shift_apply v α ξ 0, hd]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg₂ (· * ·)
    (congrArg _ (funext fun i => ?_)) (congrArg _ (funext fun i => ?_))))
  · generalize σ (Fin.castAdd n i) = k
    induction k using Fin.addCases with
    | left l => simp only [Fin.append_left]; simp [firstSlot]
    | right l => simp only [Fin.append_right]
  · generalize σ (Fin.natAdd n i) = k
    induction k using Fin.addCases with
    | left l => simp only [Fin.append_left]; simp [secondPointSlot]
    | right l => simp only [Fin.append_right]

/-- A common motion along the seam is not seen. -/
theorem flatValue_translate (a : EuclideanSpace ℝ (Fin n)) (c : Fin n → EuclideanSpace ℝ (Fin n))
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :
    flatValue F F' (v.1 + seamInclusion a, v.2 + seamInclusion a) (fun i =>
        ((ξ i).1, ((ξ i).2.1 + seamInclusion (c i), (ξ i).2.2 + seamInclusion (c i)))) =
      flatValue F F' v ξ :=
  (integral_add_right_eq_self (fun α => flatProduct F F'
    (v.1 + seamInclusion a, v.2 + seamInclusion a) α _) a).symm.trans
      (integral_congr_ae (ae_of_all _ fun α => flatProduct_translate a α c ξ))

/-- The product scales by the volume of the seam. -/
theorem flatProduct_smul (hF : IsFlatKernel F) (hF' : IsFlatKernel F') (hv : 0 < v.1 0)
    (hw : 0 < v.2 0) {c : ℝ} (hc : 0 < c) (α : EuclideanSpace ℝ (Fin n))
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :
    c ^ n * flatProduct F F' (c • v) (c • α) (fun i => ((ξ i).1, c • (ξ i).2)) =
      flatProduct F F' v α ξ := by
  classical
  have hd : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      seamDifference (c • y) (c • α) = c • seamDifference y α := fun y => by
    simp only [seamDifference, map_smul, smul_sub]
  set ω := wedgeAt ((F (c • seamDifference v.1 α)).compContinuousLinearMap firstSlot)
    ((F' (c • seamDifference v.2 α)).compContinuousLinearMap secondPointSlot)
  set ξc := fun i => ((ξ i).1, c • (ξ i).2)
  show c ^ n * flatProduct F F' (c • v) (c • α) ξc = _
  have hl : flatProduct F F' (c • v) (c • α) ξc =
      ω (pairFrame ξc seamFrame) := by
    simp only [flatProduct, secondSlot_apply, Prod.smul_fst, Prod.smul_snd, hd, ω]
  have hscale : c ^ n * ω (pairFrame ξc seamFrame) =
      ω (pairFrame ξc fun j => c • seamFrame j) := by
    set d : Fin (n + n) → ℝ := Fin.append (fun _ : Fin n => (1 : ℝ)) fun _ : Fin n => c
    have h1 : pairFrame ξc (fun j => c • seamFrame j) =
        fun a => d a • pairFrame ξc seamFrame a := funext fun a => by
      induction a using Fin.addCases with
      | left i => simp only [d, pairFrame, Fin.append_left, one_smul]
      | right j => simp only [d, pairFrame, Fin.append_right, Prod.smul_mk, smul_zero]
    rw [h1]
    erw [ω.toMultilinearMap.map_smul_univ]
    rw [Fin.prod_univ_add]
    simp only [d, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_pow, one_mul, smul_eq_mul]
    rfl
  rw [hl, hscale]
  simp only [flatProduct, secondSlot_apply, ω, wedgeAt_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      (hF.homogeneous c (seamDifference v.1 α) hc (by rwa [seamDifference_zero])
        fun i => firstSlot (pairFrame ξ seamFrame (σ (Fin.castAdd n i))))
    simp only [comp_apply]
    generalize σ (Fin.castAdd n i) = k
    induction k using Fin.addCases with
    | left l => simp only [pairFrame, Fin.append_left]; simp [firstSlot, ξc]
    | right l => simp only [pairFrame, Fin.append_right]; simp [firstSlot]
  · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      (hF'.homogeneous c (seamDifference v.2 α) hc (by rwa [seamDifference_zero])
        fun i => secondPointSlot (pairFrame ξ seamFrame (σ (Fin.natAdd n i))))
    simp only [comp_apply]
    generalize σ (Fin.natAdd n i) = k
    induction k using Fin.addCases with
    | left l => simp only [pairFrame, Fin.append_left]; simp [secondPointSlot, ξc]
    | right l => simp only [pairFrame, Fin.append_right]; simp [secondPointSlot]

/-- **The composite is homogeneous.** -/
theorem flatValue_smul (hF : IsFlatKernel F) (hF' : IsFlatKernel F') (hv : 0 < v.1 0)
    (hw : 0 < v.2 0) {c : ℝ} (hc : 0 < c)
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :
    flatValue F F' (c • v) (fun i => ((ξ i).1, c • (ξ i).2)) = flatValue F F' v ξ := by
  rw [flatValue, flatValue,
    ← integral_congr_ae (ae_of_all _ fun α => flatProduct_smul hF hF' hv hw hc α ξ),
    integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun α => flatProduct F F' (c • v) α fun i => ((ξ i).1, c • (ξ i).2)) c (hR := hc.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]

/-- **The scaling velocity is not seen.** -/
theorem flatValue_radial (hF : IsFlatKernel F) (hF' : IsFlatKernel F') (hv : 0 < v.1 0)
    (hw : 0 < v.2 0) (c : Fin n → ℝ)
    (ξ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :
    flatValue F F' v (fun i => ((ξ i).1, (ξ i).2 + c i • v)) = flatValue F F' v ξ := by
  refine integral_congr_ae (ae_of_all _ fun α => ?_)
  show flatProduct F F' v α _ = flatProduct F F' v α ξ
  rw [flatProduct_shift_apply v α _ (fun i => c i • α), flatProduct_shift_apply v α ξ 0]
  set d : Fin (n + n) → ℝ := Fin.append c 0
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · rw [← hF.radial (seamDifference v.1 α) (by rwa [seamDifference_zero]) (fun i => firstSlot
      ((Fin.append (fun k => (ξ k, (0 : Fin n → EuclideanSpace ℝ (Fin n)) k))
        fun j => (0, seamFrame j)) (σ (Fin.castAdd n i)))) fun i => d (σ (Fin.castAdd n i))]
    refine congrArg _ (funext fun i => ?_)
    generalize σ (Fin.castAdd n i) = k
    induction k using Fin.addCases with
    | left l =>
      simp only [d, Fin.append_left]
      simp [firstSlot, seamDifference, smul_sub, add_sub_assoc]
    | right l =>
      simp only [d, Fin.append_right]
      simp [firstSlot]
  · rw [← hF'.radial (seamDifference v.2 α) (by rwa [seamDifference_zero]) (fun i =>
      secondPointSlot ((Fin.append (fun k => (ξ k, (0 : Fin n → EuclideanSpace ℝ (Fin n)) k))
        fun j => (0, seamFrame j)) (σ (Fin.natAdd n i)))) fun i => d (σ (Fin.natAdd n i))]
    refine congrArg _ (funext fun i => ?_)
    generalize σ (Fin.natAdd n i) = k
    induction k using Fin.addCases with
    | left l =>
      simp only [d, Fin.append_left]
      simp [secondPointSlot, seamDifference, smul_sub, add_sub_assoc]
    | right l =>
      simp only [d, Fin.append_right]
      simp [secondPointSlot]

variable {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ}
  {π : EuclideanSpace ℝ (Fin n) →L[ℝ] X}
  {Γ Γ' : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {w : EuclideanSpace ℝ (Fin n)}

/-- A kernel at radius zero over a seam point `α`, by its form. -/
theorem kernelValue_zero_eq (hF : IsFlatKernel F) (hΦ : HasFlatPart Φ F π Γ w)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : 0 < y 0) (α : EuclideanSpace ℝ (Fin n))
    (q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)) (hq : ∀ i, (q i).1.1 = 0) :
    kernelValue Φ 0 w y α q = F (seamDifference y α) fun i =>
      (π (q i).1.2.1, relativeVelocity (q i) + Γ (seamDifference y α) (q i).1.2.1) := by
  set u := seamDifference y α
  have hu : 0 < u 0 := by rwa [seamDifference_zero]
  have hN : 0 < ‖u‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hu
  have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hθ0 : 0 < (‖u‖⁻¹ • u) 0 := by simpa using mul_pos (inv_pos.2 hN) hu
  have hX : (fun i => kernelVelocity 0 y α (q i)) =
      fun i => ((0 : ℝ), ((q i).1.2.1, ‖u‖⁻¹ • relativeVelocity (q i))) := funext fun i => by
    simp [kernelVelocity, hq i, u]
  show Φ (kernelPoint 0 w y α) (fun i => kernelVelocity 0 y α (q i)) = _
  rw [hX, show kernelPoint 0 w y α = (0, (w, ‖u‖⁻¹ • u)) by simp [kernelPoint, u]]
  refine (hΦ _ hθ hθ0 fun i => ((q i).1.2.1, ‖u‖⁻¹ • relativeVelocity (q i))).trans ?_
  rw [← hF.homogeneous ‖u‖ _ hN hθ0, smul_inv_smul₀ hN.ne']
  refine congrArg _ (funext fun i => Prod.ext rfl ?_)
  simp [smul_add, smul_inv_smul₀ hN.ne']

/-- **The product of two kernels at radius zero** is that of their forms, on the motions and
the sheared velocities. -/
theorem crossProduct_zero_eq_flatProduct (hF : IsFlatKernel F) (hF' : IsFlatKernel F')
    (hΦ : HasFlatPart Φ F π Γ w) (hΨ : HasFlatPart Ψ F' π Γ' w)
    (hΓ0 : ∀ θ b, Γ θ b 0 = 0)
    (hΓΓ' : ∀ a b, Γ (seamInclusion a) b = Γ' (seamInclusion a) b)
    {V : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} (hV1 : 0 < V.1 0)
    (hV2 : 0 < V.2 0) (α : EuclideanSpace ℝ (Fin n)) (b : Fin n → EuclideanSpace ℝ (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossProduct Φ Ψ (0, (w, V)) α (fun i => (0, (b i, W i))) =
      flatProduct F F' V α fun i =>
        (π (b i), ((W i).1 + Γ V.1 (b i), (W i).2 + Γ' V.2 (b i))) := by
  rw [crossProduct_apply,
    flatProduct_shift_apply V α _ fun i => horizontal (Γ (seamInclusion α) (b i))]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (congrArg₂ (· * ·) ?_ ?_))
  · refine (kernelValue_zero_eq hF hΦ hV1 α _ fun i => ?_).trans
      (congrArg _ (funext fun i => ?_))
    · simp only [termMotion, comp_apply]
      generalize σ (Fin.castAdd n i) = k
      induction k using Fin.addCases with
      | left l => simp only [pairFrame, Fin.append_left]; simp
      | right l => simp only [pairFrame, Fin.append_right]; simp
    · simp only [termMotion, comp_apply]
      generalize σ (Fin.castAdd n i) = k
      induction k using Fin.addCases with
      | left l =>
        simp only [pairFrame, Fin.append_left]
        refine Prod.ext (by simp [firstSlot,]) ?_
        have h := eq_height_add_horizontal (Γ (seamInclusion α) (b l))
        rw [hΓ0, zero_smul, zero_add] at h
        simp only [firstSlot, relativeVelocity, seamDifference, firstPoint_apply,
          ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_sub, map_zero, ← h]
        abel
      | right l =>
        simp only [pairFrame, Fin.append_right]
        simp [firstSlot, relativeVelocity]
  · refine (kernelValue_zero_eq hF' hΨ hV2 α _ fun i => ?_).trans
      (congrArg _ (funext fun i => ?_))
    · simp only [termMotion, comp_apply]
      generalize σ (Fin.natAdd n i) = k
      induction k using Fin.addCases with
      | left l => simp only [pairFrame, Fin.append_left]; simp
      | right l => simp only [pairFrame, Fin.append_right]; simp
    · simp only [termMotion, comp_apply]
      generalize σ (Fin.natAdd n i) = k
      induction k using Fin.addCases with
      | left l =>
        simp only [pairFrame, Fin.append_left]
        refine Prod.ext (by simp [secondPointSlot,]) ?_
        have h := eq_height_add_horizontal (Γ (seamInclusion α) (b l))
        rw [hΓ0, zero_smul, zero_add, hΓΓ'] at h
        simp only [secondPointSlot, relativeVelocity, seamDifference, secondPoint_apply,
          ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_sub, map_zero, hΓΓ',
          ← h]
        abel
      | right l =>
        simp only [pairFrame, Fin.append_right]
        simp [secondPointSlot, relativeVelocity]

/-- **The flat cross propagator is the composite of the forms at the two points**, times the
cut-off at the seam point: on the motions of the parameters and the velocities sheared by `Γ`. -/
theorem flatCross_eq_flatValue (hF : IsFlatKernel F) (hF' : IsFlatKernel F')
    (hΦ : HasFlatPart Φ F π Γ w) (hΨ : HasFlatPart Ψ F' π Γ' w)
    (hΓ0 : ∀ θ b, Γ θ b 0 = 0)
    (hΓΓ' : ∀ a b, Γ (seamInclusion a) b = Γ' (seamInclusion a) b)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) {yA yB : EuclideanSpace ℝ (Fin (n + 1))} (hA : 0 < yA 0)
    (hB : 0 < yB 0) (lam : Fin n → ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) :
    flatCross χ Φ Ψ w yA yB lam u = χ w * flatValue F F' (yA, yB) fun i =>
      (π (u i).1, ((u i).2.1 + Γ yA (u i).1, (u i).2.2 + Γ' yB (u i).1)) := by
  set m := pairSize yA yB
  have hm : 0 < m := (add_pos hA hB).trans_le (le_max_right _ _)
  set V := unitPair yA yB
  have hV1 : 0 < V.1 0 := by simpa [V, unitPair, m] using mul_pos (inv_pos.2 hm) hA
  have hV2 : 0 < V.2 0 := by simpa [V, unitPair, m] using mul_pos (inv_pos.2 hm) hB
  set ζ : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun i => (π (u i).1, ((unitMotion yA yB (lam i) (u i)).1 + Γ V.1 (u i).1,
      (unitMotion yA yB (lam i) (u i)).2 + Γ' V.2 (u i).1))
  have hpt : ∀ α, crossDensity χ Φ Ψ (0, (w, V))
      (fun i => (0, ((u i).1, unitMotion yA yB (lam i) (u i)))) α =
        χ w * flatProduct F F' V α ζ := fun α => by
    rw [crossDensity, crossProduct_zero_eq_flatProduct hF hF' hΦ hΨ hΓ0 hΓΓ' hV1 hV2 α
      (fun i => (u i).1), show w + (0 : ℝ) • α = w by simp]
  rw [flatCross, integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  refine congrArg _ ?_
  set h₀ := horizontal yB
  set η : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun i => (π (u i).1, ((u i).2.1 + Γ yA (u i).1, (u i).2.2 + Γ' yB (u i).1))
  set c : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    -(horizontal (u i).2.2 + horizontal (Γ (seamInclusion h₀) (u i).1))
  set η' : Fin n → X × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun i => ((η i).1, ((η i).2.1 + seamInclusion (c i), (η i).2.2 + seamInclusion (c i)))
  have hζ : ζ = fun i => ((η' i).1, m⁻¹ • (η' i).2 + (-lam i) • V) := funext fun i => by
    have h := eq_height_add_horizontal (Γ (seamInclusion h₀) (u i).1)
    rw [hΓ0, zero_smul, zero_add] at h
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [ζ, η', η, c, V, h₀, unitPair, unitMotion, Prod.smul_mk, Prod.mk_add_mk, map_neg,
        map_add, map_smul, map_sub, smul_apply, sub_apply, ← h]
      rw [show pairSize yA yB = m from rfl]
      module
    · simp only [ζ, η', η, c, V, h₀, unitPair, unitMotion, Prod.smul_mk, Prod.mk_add_mk, map_neg,
        map_add, map_smul, map_sub, smul_apply, sub_apply, ← hΓΓ', ← h]
      rw [show pairSize yA yB = m from rfl]
      module
  have hVy : V = m⁻¹ • (yA + seamInclusion (-h₀), yB + seamInclusion (-h₀)) := by
    simp [V, unitPair, m, h₀, sub_eq_add_neg]
  show flatValue F F' V ζ = flatValue F F' (yA, yB) η
  rw [hζ, flatValue_radial hF hF' hV1 hV2 (fun i => -lam i)
    fun i => ((η' i).1, m⁻¹ • (η' i).2), hVy,
    flatValue_smul hF hF' (by simpa using hA) (by simpa using hB) (inv_pos.2 hm) η']
  exact flatValue_translate (v := (yA, yB)) (-h₀) c η

end QuantisationTheory.BVBFV.CrossPropagator

end
