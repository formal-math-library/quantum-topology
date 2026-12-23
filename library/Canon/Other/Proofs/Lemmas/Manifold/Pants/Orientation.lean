import Canon.Other.Proofs.Lemmas.Manifold.Pants.Domain
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation

/-!
# Orientations of the three collars of the band

Seen from the band, the counter-clockwise outer curve followed by the inward normal agrees with
the orientation of the plane, and the two counter-clockwise ovals give the opposite orientation.
-/

open scoped Manifold Topology ContDiff ComplexConjugate
open Function Set Topology Complex

noncomputable section

namespace Canon.Manifold.PantsDomain

open TQFT

theorem hasDerivAt_collarProfile_zero : HasDerivAt collarProfile 1 0 := by
  refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)] with s hs
  exact collarProfile_of_le hs.le

/-- The derivative at `(0, 0)` of `(θ, t) ↦ F (r t exp (i θ))`, for complex differentiable `F`. -/
theorem hasFDerivAt_polar {F : ℂ → ℂ} {r : ℝ → ℝ} {c : ℂ} {r' : ℝ} (hr : HasDerivAt r r' 0)
    (hF : HasDerivAt F c (r 0 : ℂ)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ F ((r q.2 : ℂ) * Circle.exp q.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c * ((r 0 : ℂ) * I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c * r')) ((0 : ℝ), (0 : ℝ)) := by
  have he : HasDerivAt (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) I 0 := by
    have := ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp
    simpa [Circle.coe_exp] using this
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ (r q.2 : ℂ))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (r' : ℂ)) ((0 : ℝ), (0 : ℝ)) := by
    have h := (hr.ofReal_comp.hasFDerivAt (𝕜 := ℝ)).comp ((0 : ℝ), (0 : ℝ))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact h.congr_fderiv (by ext <;> simp)
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ (Circle.exp q.1 : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight I) ((0 : ℝ), (0 : ℝ)) := by
    have h := (he.hasFDerivAt (𝕜 := ℝ)).comp ((0 : ℝ), (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact h.congr_fderiv (by ext <;> simp)
  refine (HasFDerivAt.comp (g := F) ((0 : ℝ), (0 : ℝ))
    (by simpa using hF.hasFDerivAt.restrictScalars ℝ) (h₁.mul h₂)).congr_fderiv ?_
  ext <;> simp <;> ring

theorem planeJacobian_polar (c : ℂ) (a b : ℝ) :
    planeJacobian ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c * ((a : ℂ) * I)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c * b)) = -(normSq c * a * b) := by
  simp [planeJacobian, normSq_apply]
  ring

/-- The collar of an oval around `±1`. -/
theorem isOrientationReversing_oval {g : Circle × ℝ → ℂ} {σ : ℂ} (hσ : σ ≠ 0)
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ g)
    (hgσ : ∀ p, g p = σ * rootOneAdd ((innerRadius p.2 : ℂ) * p.1)) :
    IsOrientationReversing (circleOrientation.prod ManifoldOrientation.real) planeOrientation g := by
  have hr : HasDerivAt innerRadius (innerRadius 0) 0 := by
    exact ((hasDerivAt_collarProfile_zero.sub_const 1).exp).congr_deriv (mul_one _)
  have hs : 1 + (innerRadius 0 : ℂ) ∈ slitPlane := by
    simpa using mem_slitPlane_inner (1, 0)
  have hF : HasDerivAt (fun w ↦ σ * rootOneAdd w)
      (σ * (rootOneAdd (innerRadius 0 : ℂ) * ((1 + (innerRadius 0 : ℂ))⁻¹ / 2)))
      (innerRadius 0 : ℂ) := by
    refine HasDerivAt.const_mul σ ?_
    exact ((((hasDerivAt_id (innerRadius 0 : ℂ)).const_add 1).clog hs).div_const 2).cexp.congr_deriv
      (by simp [rootOneAdd])
  refine isOrientationReversing_of_planeJacobian_neg hg
    ((hasFDerivAt_polar hr hF).congr_of_eventuallyEq (.of_forall fun q ↦ hgσ _)) ?_
  rw [planeJacobian_polar, neg_lt_zero]
  refine mul_pos (mul_pos (normSq_pos.2 ?_) (innerRadius_pos _)) (innerRadius_pos _)
  exact mul_ne_zero hσ (mul_ne_zero (rootOneAdd_ne_zero _)
    (div_ne_zero (inv_ne_zero (slitPlane_ne_zero hs)) two_ne_zero))

theorem isOrientationReversing_rightCollar :
    IsOrientationReversing (circleOrientation.prod ManifoldOrientation.real) planeOrientation
      rightCollar :=
  isOrientationReversing_oval one_ne_zero isLocalDiffeomorph_rightCollar fun p ↦ by
    rw [rightCollar, one_mul]

theorem isOrientationReversing_leftCollar :
    IsOrientationReversing (circleOrientation.prod ManifoldOrientation.real) planeOrientation
      leftCollar :=
  isOrientationReversing_oval (neg_ne_zero.2 one_ne_zero) isLocalDiffeomorph_leftCollar fun p ↦ by
    rw [leftCollar, rightCollar, neg_one_mul]

theorem isOrientationPreserving_outerCollar :
    IsOrientationPreserving (circleOrientation.prod ManifoldOrientation.real) planeOrientation
      outerCollar := by
  have hr : HasDerivAt outerRadius (-outerRadius 0 / 2) 0 := by
    refine (((hasDerivAt_collarProfile_zero.const_sub 1).div_const 2).exp).congr_deriv ?_
    simp [outerRadius]
    ring
  have hs : 1 + ((outerRadius 0 : ℂ) ^ 2)⁻¹ ∈ slitPlane := by
    simpa using mem_slitPlane_outer (1, 0)
  have h0 : (outerRadius 0 : ℂ) ≠ 0 := by exact_mod_cast (outerRadius_pos 0).ne'
  have hroot : HasDerivAt rootOneAdd
      (rootOneAdd ((outerRadius 0 : ℂ) ^ 2)⁻¹ * ((1 + ((outerRadius 0 : ℂ) ^ 2)⁻¹)⁻¹ / 2))
      ((outerRadius 0 : ℂ) ^ 2)⁻¹ :=
    (((((hasDerivAt_id ((outerRadius 0 : ℂ) ^ 2)⁻¹).const_add 1).clog hs).div_const 2).cexp).congr_deriv
      (by simp [rootOneAdd])
  have hF : HasDerivAt (fun q : ℂ ↦ q * rootOneAdd (q ^ 2)⁻¹)
      (rootOneAdd ((outerRadius 0 : ℂ) ^ 2)⁻¹ * (1 + ((outerRadius 0 : ℂ) ^ 2)⁻¹)⁻¹)
      (outerRadius 0 : ℂ) := by
    have hi : HasDerivAt (fun q : ℂ ↦ (q ^ 2)⁻¹)
        (-(2 * (outerRadius 0 : ℂ)) / ((outerRadius 0 : ℂ) ^ 2) ^ 2) (outerRadius 0 : ℂ) :=
      (((hasDerivAt_id (outerRadius 0 : ℂ)).pow 2).inv (pow_ne_zero 2 h0)).congr_deriv (by simp)
    refine ((hasDerivAt_id (outerRadius 0 : ℂ)).mul
      (HasDerivAt.comp (outerRadius 0 : ℂ) hroot hi)).congr_deriv ?_
    have h2 := slitPlane_ne_zero hs
    simp only [id, Function.comp_apply]
    generalize rootOneAdd ((outerRadius 0 : ℂ) ^ 2)⁻¹ = r
    generalize (outerRadius 0 : ℂ) = a at h0 h2
    have h3 : a ^ 2 + 1 ≠ 0 := fun h ↦ h2 (by field_simp; linear_combination h)
    field_simp
    ring
  refine isOrientationPreserving_of_planeJacobian_pos isLocalDiffeomorph_outerCollar
    ((hasFDerivAt_polar hr hF).congr_of_eventuallyEq (.of_forall fun q ↦ rfl)) ?_
  rw [planeJacobian_polar]
  have hc := normSq_pos.2 (mul_ne_zero (rootOneAdd_ne_zero ((outerRadius 0 : ℂ) ^ 2)⁻¹)
    (inv_ne_zero (slitPlane_ne_zero hs)))
  have hR := outerRadius_pos 0
  nlinarith [mul_pos (mul_pos hc hR) hR]

/-- A map out of `(M ⊕ M') × P` preserves orientations if its restrictions to the parts do. -/
theorem isOrientationPreserving_sum_prod {f : (Circle ⊕ Circle) × EuclideanHalfSpace 1 →
    domain.Surface}
    {o : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) domain.Surface}
    (hf : MDifferentiable ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) f)
    (h₁ : IsOrientationPreserving (circleOrientation.prod (ManifoldOrientation.halfSpace 1)) o
      (f ∘ Prod.map Sum.inl id))
    (h₂ : IsOrientationPreserving (circleOrientation.prod (ManifoldOrientation.halfSpace 1)) o
      (f ∘ Prod.map Sum.inr id)) :
    IsOrientationPreserving
      ((circleOrientation.sum circleOrientation).prod (ManifoldOrientation.halfSpace 1)) o f := by
  rintro ⟨x | x, t⟩
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inl id) (x := (x, t))
      ((circleOrientation.isOrientationPreserving_inl circleOrientation).prodMap
        (isOrientationPreserving_id _) mdifferentiableAt_inl mdifferentiable_id (x, t))
      (h₁ (x, t)) (hf _) ((mdifferentiableAt_inl x).prodMap mdifferentiableAt_id)
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inr id) (x := (x, t))
      ((circleOrientation.isOrientationPreserving_inr circleOrientation).prodMap
        (isOrientationPreserving_id _) mdifferentiableAt_inr mdifferentiable_id (x, t))
      (h₂ (x, t)) (hf _) ((mdifferentiableAt_inr x).prodMap mdifferentiableAt_id)

/-- The collar of the two ovals. -/
def ovalCollar : (Circle ⊕ Circle) × EuclideanHalfSpace 1 → domain.Surface :=
  domain.collar ∘ Prod.map Sum.inl id

/-- The collar of the outer curve. -/
def outerBandCollar : Circle × EuclideanHalfSpace 1 → domain.Surface :=
  domain.collar ∘ Prod.map Sum.inr id

theorem isOpenEmbedding_ovalCollar : IsOpenEmbedding ovalCollar :=
  domain.isOpenEmbedding_collar.comp (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id)

theorem isOpenEmbedding_outerBandCollar : IsOpenEmbedding outerBandCollar :=
  domain.isOpenEmbedding_collar.comp (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id)

theorem isLocalDiffeomorph_ovalCollar :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ovalCollar := fun p ↦
  ((isLocalDiffeomorph_inl p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
    (domain.isLocalDiffeomorph_collar _)

theorem isLocalDiffeomorph_outerBandCollar :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ outerBandCollar := fun p ↦
  ((isLocalDiffeomorph_inr p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
    (domain.isLocalDiffeomorph_collar _)

theorem isOrientationReversing_ovalCollar :
    IsOrientationReversing
      ((circleOrientation.sum circleOrientation).prod (ManifoldOrientation.halfSpace 1))
      domain.orientation ovalCollar := by
  have hv : IsOrientationPreserving (-domain.orientation) (-planeOrientation) domain.val :=
    isOrientationPreserving_neg_neg_iff.2 domain.isOrientationPreserving_val
  refine isOrientationPreserving_sum_prod (isLocalDiffeomorph_ovalCollar.mdifferentiable (by simp))
    ?_ ?_
  · exact domain.isOrientationPreserving_collar_comp
      (ι := Sum.inl ∘ Sum.inl) (fun x ↦ (isLocalDiffeomorph_inl x).comp _ _
        (isLocalDiffeomorph_inl _)) hv isOrientationReversing_rightCollar
  · exact domain.isOrientationPreserving_collar_comp
      (ι := Sum.inl ∘ Sum.inr) (fun x ↦ (isLocalDiffeomorph_inr x).comp _ _
        (isLocalDiffeomorph_inl _)) hv isOrientationReversing_leftCollar

theorem isOrientationPreserving_outerBandCollar :
    IsOrientationPreserving (circleOrientation.prod (ManifoldOrientation.halfSpace 1))
      domain.orientation outerBandCollar :=
  domain.isOrientationPreserving_collar_comp (ι := Sum.inr) isLocalDiffeomorph_inr
    domain.isOrientationPreserving_val isOrientationPreserving_outerCollar

theorem disjoint_collarRanges : Disjoint (range ovalCollar) (range outerBandCollar) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Sum.inr_ne_inl (congrArg Prod.fst (domain.isOpenEmbedding_collar.injective hq))

theorem boundary_surface :
    ((𝓡 1).prod (𝓡∂ 1)).boundary domain.Surface =
      ovalCollar '' {p | p.2 = 0} ∪ outerBandCollar '' {p | p.2 = 0} := by
  rw [domain.boundary_eq]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨x | x, t⟩, ht, rfl⟩
    · exact .inl ⟨(x, t), ht, rfl⟩
    · exact .inr ⟨(x, t), ht, rfl⟩
  · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨(.inl x, t), ht, rfl⟩
  · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨(.inr x, t), ht, rfl⟩

end Canon.Manifold.PantsDomain
