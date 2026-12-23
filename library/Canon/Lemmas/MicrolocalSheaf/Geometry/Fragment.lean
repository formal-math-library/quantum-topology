/-
Homogeneous families of transformations of covectors and the fragments given by small profiles.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Transform

/-!
# Homogeneous families and fragments

A homogeneous family on `E` is a smooth family of transformations of non-zero covectors `(x, ξ)`
that commute with positive multiples and preserve the form `ξ dx` at fixed parameter; it has a
time covariable `-ζ · ∂ₚz`.  The fragment of a small profile is the transformation by its
hypersurfaces followed by the inverse of that of the unit distance hypersurface
`(z, ζ) ↦ (z - ζ / ‖ζ‖, ζ)`.

## Main statements

* `IsHomogeneousFamilyOn.comp`: composition, with addition of the covariables.
* `IsSmallProfile.isHomogeneousFamilyOn_fragment`: a fragment is a family on all covectors.
* `IsSmallProfile.covariable_fragment`: its covariable is that of the hypersurfaces.
-/

open Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The parameters and covectors with non-zero covector. -/
def nonzeroSet (P E : Type*) [Zero E] : Set (P × E × E) := {q | q.2.2 ≠ 0}

omit [NormedSpace ℝ P] [InnerProductSpace ℝ E] in
/-- The non-zero covectors form an open set. -/
theorem isOpen_nonzeroSet : IsOpen (nonzeroSet P E) :=
  isOpen_ne_fun (by fun_prop) continuous_const

/-- A homogeneous family of transformations of the covectors in an open conic set `U`: smooth,
positively homogeneous, never zero, and preserving `ξ dx` at fixed parameter. -/
structure IsHomogeneousFamilyOn (A : P × E × E → E × E) (U : Set (P × E × E)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The domain consists of non-zero covectors. -/
  subset : U ⊆ nonzeroSet P E
  /-- The domain is conic. -/
  conic : ∀ q ∈ U, ∀ c : ℝ, 0 < c → (q.1, q.2.1, c • q.2.2) ∈ U
  /-- The family is smooth. -/
  smooth : ContDiffOn ℝ ∞ A U
  /-- The values are non-zero covectors. -/
  ne_zero : ∀ q ∈ U, (A q).2 ≠ 0
  /-- The family is positively homogeneous. -/
  map_smul : ∀ q ∈ U, ∀ c : ℝ, 0 < c →
    A (q.1, q.2.1, c • q.2.2) = ((A q).1, c • (A q).2)
  /-- The form `ξ dx` is preserved at fixed parameter. -/
  inner_fderiv : ∀ q ∈ U, ∀ v : E × E, ⟪(A q).2, (fderiv ℝ A q (0, v)).1⟫ = ⟪q.2.2, v.1⟫

/-- The time covariable `-ζ · ∂ₚz` of a family. -/
def familyCovariable (A : P × E × E → E × E) (q : P × E × E) : P →L[ℝ] ℝ :=
  -((innerSL ℝ (A q).2).comp ((ContinuousLinearMap.fst ℝ E E).comp
    ((fderiv ℝ A q).comp (.inl ℝ P (E × E)))))

/-- The identity family. -/
theorem isHomogeneousFamilyOn_id :
    IsHomogeneousFamilyOn (Prod.snd : P × E × E → E × E) (nonzeroSet P E) where
  isOpen := isOpen_nonzeroSet
  subset := subset_rfl
  conic _ hq _ hc := smul_ne_zero hc.ne' hq
  smooth := contDiff_snd.contDiffOn
  ne_zero _ hq := hq
  map_smul _ _ _ _ := rfl
  inner_fderiv q _ v := by rw [fderiv_snd]; simp

namespace IsHomogeneousFamilyOn

variable {A B : P × E × E → E × E} {U V : Set (P × E × E)}

/-- The pairing of the value with the differential of the base point. -/
theorem inner_fderiv_eq (h : IsHomogeneousFamilyOn A U) {q : P × E × E} (hq : q ∈ U)
    (v : P × E × E) :
    ⟪(A q).2, (fderiv ℝ A q v).1⟫ = ⟪q.2.2, v.2.1⟫ - familyCovariable A q v.1 := by
  have hv : v = (v.1, 0) + ((0 : P), v.2) := by simp
  conv_lhs => rw [hv, map_add, Prod.fst_add, inner_add_right, h.inner_fderiv q hq v.2]
  simp [familyCovariable]
  ring

/-- The family is differentiable on its domain. -/
theorem differentiableAt (h : IsHomogeneousFamilyOn A U) {q : P × E × E} (hq : q ∈ U) :
    DifferentiableAt ℝ A q :=
  (h.smooth.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)

/-- A family restricted to an open conic subset. -/
theorem mono (h : IsHomogeneousFamilyOn A U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hc : ∀ q ∈ V, ∀ c : ℝ, 0 < c → (q.1, q.2.1, c • q.2.2) ∈ V) :
    IsHomogeneousFamilyOn A V where
  isOpen := hV
  subset := hVU.trans h.subset
  conic := hc
  smooth := h.smooth.mono hVU
  ne_zero q hq := h.ne_zero q (hVU hq)
  map_smul q hq := h.map_smul q (hVU hq)
  inner_fderiv q hq := h.inner_fderiv q (hVU hq)

/-- The differential of a composition of families. -/
theorem fderiv_comp (hA : IsHomogeneousFamilyOn A U) (hB : IsHomogeneousFamilyOn B V)
    {q : P × E × E} (hq : q ∈ V) (hq' : (q.1, B q) ∈ U) (v : P × E × E) :
    fderiv ℝ (fun q => A (q.1, B q)) q v =
      fderiv ℝ A (q.1, B q) (v.1, fderiv ℝ B q v) := by
  have h1 : HasFDerivAt (fun q : P × E × E => (q.1, B q))
      ((ContinuousLinearMap.fst ℝ P (E × E)).prod (fderiv ℝ B q)) q :=
    hasFDerivAt_fst.prodMk (hB.differentiableAt hq).hasFDerivAt
  have h2 : fderiv ℝ (fun q => A (q.1, B q)) q = (fderiv ℝ A (q.1, B q)).comp
      ((ContinuousLinearMap.fst ℝ P (E × E)).prod (fderiv ℝ B q)) :=
    ((hA.differentiableAt hq').hasFDerivAt.comp q h1).fderiv
  rw [h2]
  simp

/-- The composition of two families is a family. -/
theorem comp (hA : IsHomogeneousFamilyOn A U) (hB : IsHomogeneousFamilyOn B V) :
    IsHomogeneousFamilyOn (fun q => A (q.1, B q)) (V ∩ (fun q => (q.1, B q)) ⁻¹' U) where
  isOpen := (contDiff_fst.contDiffOn.prodMk hB.smooth).continuousOn.isOpen_inter_preimage
    hB.isOpen hA.isOpen
  subset := Set.inter_subset_left.trans hB.subset
  conic q hq c hc := by
    refine ⟨hB.conic q hq.1 c hc, ?_⟩
    change ((q.1, B (q.1, q.2.1, c • q.2.2)) : P × E × E) ∈ U
    rw [hB.map_smul q hq.1 c hc]
    exact hA.conic _ hq.2 c hc
  smooth := hA.smooth.comp
    ((contDiff_fst.contDiffOn.prodMk hB.smooth).mono Set.inter_subset_left) fun q hq => hq.2
  ne_zero q hq := hA.ne_zero _ hq.2
  map_smul q hq c hc := by
    change A (q.1, B (q.1, q.2.1, c • q.2.2)) = _
    rw [hB.map_smul q hq.1 c hc]
    exact hA.map_smul _ hq.2 c hc
  inner_fderiv q hq v := by
    rw [fderiv_comp hA hB hq.1 hq.2]
    exact (hA.inner_fderiv _ hq.2 _).trans (hB.inner_fderiv q hq.1 v)

/-- The covariable of a composition is the sum of the covariables. -/
theorem covariable_comp (hA : IsHomogeneousFamilyOn A U) (hB : IsHomogeneousFamilyOn B V)
    {q : P × E × E} (hq : q ∈ V) (hq' : (q.1, B q) ∈ U) :
    familyCovariable (fun q => A (q.1, B q)) q =
      familyCovariable A (q.1, B q) + familyCovariable B q := by
  ext dp
  have h1 := (hA.comp hB).inner_fderiv_eq ⟨hq, hq'⟩ (dp, 0)
  rw [fderiv_comp hA hB hq hq'] at h1
  have h2 := hA.inner_fderiv_eq hq' (dp, fderiv ℝ B q (dp, 0))
  have h3 := hB.inner_fderiv_eq hq (dp, 0)
  simp only [Prod.fst_zero, inner_zero_right] at h1 h2 h3
  change familyCovariable (fun q => A (q.1, B q)) q dp =
    familyCovariable A (q.1, B q) dp + familyCovariable B q dp
  linarith

end IsHomogeneousFamilyOn

/-- The covariable of the identity family vanishes. -/
theorem familyCovariable_id (q : P × E × E) :
    familyCovariable (Prod.snd : P × E × E → E × E) q = 0 := by
  ext dp
  simp [familyCovariable, fderiv_snd]

section Fragment

variable [CompleteSpace E]

/-- The fragment of a profile: the transformation by its hypersurfaces followed by the inverse
of the transformation by the unit distance hypersurface. -/
def fragment (χ : P × E × E → ℝ) (q : P × E × E) : E × E :=
  ((forward χ q).1 - direction (forward χ q).2, (forward χ q).2)

/-- The inverse of a fragment. -/
def fragmentInv (χ : P × E × E → ℝ) (q : P × E × E) : E × E :=
  backward χ (q.1, q.2.1 + direction q.2.2, q.2.2)

namespace IsSmallProfile

variable {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
include h

/-- The inverse of a fragment inverts it. -/
theorem fragmentInv_fragment {q : P × E × E} (hq : q.2.2 ≠ 0) :
    fragmentInv χ (q.1, fragment χ q) = q.2 := by
  simp only [fragmentInv, fragment, sub_add_cancel]
  exact h.backward_forward hq

/-- A fragment inverts its inverse. -/
theorem fragment_fragmentInv {q : P × E × E} (hq : q.2.2 ≠ 0) :
    fragment χ (q.1, fragmentInv χ q) = q.2 := by
  simp only [fragmentInv, fragment]
  rw [h.forward_backward (q := (q.1, q.2.1 + direction q.2.2, q.2.2)) hq]
  simp

/-- A fragment takes the value given by the relation. -/
theorem fragment_eq_of_transforms {p : P} {x ξ y η : E} (hξ : ξ ≠ 0)
    (ht : Transforms χ p (x, ξ) (y + direction η, η)) : fragment χ (p, x, ξ) = (y, η) := by
  rw [fragment, ← (h.transforms_iff_forward hξ).1 ht]
  simp

/-- A fragment fixes a covector at whose point and direction the profile and its gradients
vanish. -/
theorem fragment_eq_self {p : P} {x ξ : E} (hξ : ξ ≠ 0) (h0 : χ (p, x, direction ξ) = 0)
    (hB : gradBase χ (p, x, direction ξ) = 0) (hF : gradFib χ (p, x, direction ξ) = 0) :
    fragment χ (p, x, ξ) = (x, ξ) := by
  refine h.fragment_eq_of_transforms hξ
    ⟨‖ξ‖ / 2, div_pos (norm_pos_iff.2 hξ) two_pos, ?_, ?_, ?_⟩
  all_goals simp only [add_sub_cancel_left]
  · rw [h0, norm_direction hξ]; norm_num
  · rw [hB, hF, add_zero, sub_zero, smul_smul, div_mul_cancel₀ _ two_ne_zero,
      norm_smul_direction]
  · rw [hF, sub_zero, smul_smul, div_mul_cancel₀ _ two_ne_zero, norm_smul_direction]

variable [CompleteSpace P]

/-- A fragment is a homogeneous family on all non-zero covectors. -/
theorem isHomogeneousFamilyOn_fragment :
    IsHomogeneousFamilyOn (fragment χ) (nonzeroSet P E) where
  isOpen := isOpen_nonzeroSet
  subset := subset_rfl
  conic _ hq _ hc := smul_ne_zero hc.ne' hq
  smooth := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hF : ContDiffAt ℝ ∞ (forward χ) q :=
      h.contDiffOn_forward.contDiffAt (isOpen_nonzeroSet.mem_nhds hq)
    exact ((contDiffAt_fst.comp q hF).sub ((contDiffAt_direction (h.forward_ne_zero hq)).comp q
      (contDiffAt_snd.comp q hF))).prodMk (contDiffAt_snd.comp q hF)
  ne_zero q hq := h.forward_ne_zero hq
  map_smul q hq c hc := by
    simp only [fragment, h.forward_smul (p := q.1) (x := q.2.1) hq hc, direction_smul hc]
  inner_fderiv q hq v := by
    have h1 := h.inner_fderiv_forward hq (0, v)
    have hF : DifferentiableAt ℝ (forward χ) q :=
      (h.contDiffOn_forward.contDiffAt (isOpen_nonzeroSet.mem_nhds hq)).differentiableAt (by simp)
    have hne := h.forward_ne_zero hq
    have hdir : HasFDerivAt (direction : E → E) (fderiv ℝ direction (forward χ q).2)
        (forward χ q).2 :=
      ((contDiffAt_direction hne).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt (fragment χ)
        (((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (forward χ) q) -
          (fderiv ℝ direction (forward χ q).2).comp
            ((ContinuousLinearMap.snd ℝ E E).comp (fderiv ℝ (forward χ) q))).prod
          ((ContinuousLinearMap.snd ℝ E E).comp (fderiv ℝ (forward χ) q))) q :=
      ((hasFDerivAt_fst.comp q hF.hasFDerivAt).sub
        (hdir.comp q
          (hasFDerivAt_snd.comp q hF.hasFDerivAt))).prodMk
        (hasFDerivAt_snd.comp q hF.hasFDerivAt)
    rw [hd.fderiv]
    simp [fragment, inner_sub_right, inner_fderiv_direction hne, h1]

/-- The covariable of a fragment is that of its hypersurfaces. -/
theorem covariable_fragment {q : P × E × E} (hq : q.2.2 ≠ 0) :
    familyCovariable (fragment χ) q = covariable χ q := by
  ext dp
  have h1 := h.isHomogeneousFamilyOn_fragment.inner_fderiv_eq hq (dp, 0)
  have h2 := h.inner_fderiv_forward hq (dp, 0)
  have hF : DifferentiableAt ℝ (forward χ) q :=
    (h.contDiffOn_forward.contDiffAt (isOpen_nonzeroSet.mem_nhds hq)).differentiableAt (by simp)
  have hne := h.forward_ne_zero hq
  have hdir : HasFDerivAt (direction : E → E) (fderiv ℝ direction (forward χ q).2)
      (forward χ q).2 :=
    ((contDiffAt_direction hne).differentiableAt (by simp)).hasFDerivAt
  have hc := hdir.comp q hF.hasFDerivAt.snd
  have hd : HasFDerivAt (fun q => (fragment χ q).1)
      ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (forward χ) q) -
        (fderiv ℝ direction (forward χ q).2).comp
          ((ContinuousLinearMap.snd ℝ E E).comp (fderiv ℝ (forward χ) q))) q :=
    hF.hasFDerivAt.fst.sub hc
  have h3 := (h.isHomogeneousFamilyOn_fragment.differentiableAt hq).hasFDerivAt.fst.unique hd
  have h4 := congrArg (fun L : P × E × E →L[ℝ] E => L (dp, 0)) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    FunLike.coe_sub, Pi.sub_apply] at h4
  rw [h4] at h1
  simp [fragment, inner_sub_right, inner_fderiv_direction hne, h2] at h1
  linarith

/-- The inverse of a fragment is a homogeneous family on all non-zero covectors. -/
theorem isHomogeneousFamilyOn_fragmentInv :
    IsHomogeneousFamilyOn (fragmentInv χ) (nonzeroSet P E) where
  isOpen := isOpen_nonzeroSet
  subset := subset_rfl
  conic _ hq _ hc := smul_ne_zero hc.ne' hq
  smooth := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hg : ContDiffAt ℝ ∞
        (fun q : P × E × E => (q.1, q.2.1 + direction q.2.2, q.2.2)) q :=
      contDiffAt_fst.prodMk (((contDiffAt_fst.comp q contDiffAt_snd).add
        ((contDiffAt_direction hq).comp q (contDiffAt_snd.comp q contDiffAt_snd))).prodMk
          (contDiffAt_snd.comp q contDiffAt_snd))
    exact (h.contDiffOn_backward.contDiffAt (x := (q.1, q.2.1 + direction q.2.2, q.2.2))
      (isOpen_nonzeroSet.mem_nhds hq)).comp q hg
  ne_zero q hq := h.backward_ne_zero hq
  map_smul q hq c hc := by
    have h0 : fragmentInv χ q = (((fragmentInv χ q).1, (fragmentInv χ q).2) : E × E) := rfl
    have hne : (fragmentInv χ q).2 ≠ 0 := h.backward_ne_zero hq
    have h1 := h.fragment_fragmentInv hq
    have h2 := h.isHomogeneousFamilyOn_fragment.map_smul
      (q.1, (fragmentInv χ q).1, (fragmentInv χ q).2) hne c hc
    rw [← h0, h1] at h2
    have h3 := h.fragmentInv_fragment
      (q := (q.1, (fragmentInv χ q).1, c • (fragmentInv χ q).2)) (smul_ne_zero hc.ne' hne)
    simpa [h2] using h3
  inner_fderiv q hq v := by
    have hne : ∀ r : P × E × E, r.2.2 ≠ 0 → (fragmentInv χ r).2 ≠ 0 := fun r hr =>
      h.backward_ne_zero hr
    have hB : DifferentiableAt ℝ (fragmentInv χ) q := by
      have hg : DifferentiableAt ℝ
          (fun q : P × E × E => (q.1, q.2.1 + direction q.2.2, q.2.2)) q :=
        differentiableAt_fst.prodMk ((((differentiableAt_fst (p := q.2)).comp q differentiableAt_snd).add
          (((contDiffAt_direction hq).differentiableAt (by simp)).comp q
            ((differentiableAt_snd (p := q.2)).comp q differentiableAt_snd))).prodMk
          ((differentiableAt_snd (p := q.2)).comp q differentiableAt_snd))
      exact ((h.contDiffOn_backward.contDiffAt (x := (q.1, q.2.1 + direction q.2.2, q.2.2))
        (isOpen_nonzeroSet.mem_nhds hq)).differentiableAt (by simp)).comp q hg
    have hAd := h.isHomogeneousFamilyOn_fragment.differentiableAt
      (q := (q.1, fragmentInv χ q)) (hne q hq)
    have hid : (fun r => fragment χ (r.1, fragmentInv χ r)) =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [isOpen_nonzeroSet.mem_nhds hq] with r hr
      exact h.fragment_fragmentInv hr
    have hc : HasFDerivAt (fun r => fragment χ (r.1, fragmentInv χ r))
        ((fderiv ℝ (fragment χ) (q.1, fragmentInv χ q)).comp
          ((ContinuousLinearMap.fst ℝ P (E × E)).prod (fderiv ℝ (fragmentInv χ) q))) q := by
      have hA2 : HasFDerivAt (fragment χ) (fderiv ℝ (fragment χ) (q.1, fragmentInv χ q))
          (q.1, fragmentInv χ q) := hAd.hasFDerivAt
      exact hA2.comp q ((hasFDerivAt_fst (p := q) (𝕜 := ℝ)).prodMk hB.hasFDerivAt)
    have h4 := congrArg (fun L : P × E × E →L[ℝ] E × E => L (0, v))
      ((hc.congr_of_eventuallyEq hid.symm).unique hasFDerivAt_snd)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h4
    have h5 := h.isHomogeneousFamilyOn_fragment.inner_fderiv (q.1, fragmentInv χ q) (hne q hq)
      (fderiv ℝ (fragmentInv χ) q (0, v))
    rw [h4, h.fragment_fragmentInv hq] at h5
    exact h5.symm

/-- The covariable of the inverse of a fragment is minus that of the fragment. -/
theorem covariable_fragmentInv {q : P × E × E} (hq : q.2.2 ≠ 0) :
    familyCovariable (fragmentInv χ) q = -covariable χ (q.1, fragmentInv χ q) := by
  have hne : (fragmentInv χ q).2 ≠ 0 := h.backward_ne_zero hq
  have h1 := h.isHomogeneousFamilyOn_fragment.covariable_comp
    h.isHomogeneousFamilyOn_fragmentInv hq (show (q.1, fragmentInv χ q) ∈ nonzeroSet P E from hne)
  have hid : (fun r => fragment χ (r.1, fragmentInv χ r)) =ᶠ[𝓝 q] Prod.snd := by
    filter_upwards [isOpen_nonzeroSet.mem_nhds hq] with r hr
    exact h.fragment_fragmentInv hr
  have h2 : familyCovariable (fun r => fragment χ (r.1, fragmentInv χ r)) q = 0 := by
    rw [← familyCovariable_id q]
    simp only [familyCovariable, hid.fderiv_eq, h.fragment_fragmentInv hq]
  rw [h2, h.covariable_fragment (q := (q.1, fragmentInv χ q)) hne] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

end IsSmallProfile

end Fragment

end MicrolocalSheaf
