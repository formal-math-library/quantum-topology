/-
Forms on a square-root double carried from the region to the upper sheet.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Forms on the upper sheet of a square-root double

A form on `M` which vanishes outside a compact subset of the region `0 < f` gives a form on the
double: its pull-back by the projection on the sheet `0 < t`, zero elsewhere.

## Main results

* `Manifold.RegularZero.upperPullback`: this form.
* `Manifold.RegularZero.isSmoothForm_upperPullback`, `Manifold.RegularZero.extDeriv_upperPullback`:
  it is smooth, and its formation commutes with the exterior derivative.
* `Manifold.RegularZero.wedgeForms_upperPullback_right`: its products.
* `Manifold.RegularZero.integral_upperPullback`: its integral is that of the form on `M`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter

noncomputable section

namespace Manifold.RegularZero

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} (h : RegularZero n f)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

open Classical in
/-- The form on the double which is the pull-back of `β` by the projection on the sheet `0 < t`
and zero elsewhere. -/
def upperPullback (β : (p : M) → TangentSpace (𝓡 n) p [⋀^Fin k]→L[ℝ] V) :
    (y : h.Double) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] V := fun y =>
  if 0 < h.height y then pullback (𝓡 n) (𝓡 n) h.proj β y else 0

variable {h} {β : (p : M) → TangentSpace (𝓡 n) p [⋀^Fin k]→L[ℝ] V}

/-- On the upper sheet the form is the pull-back. -/
theorem upperPullback_of_pos {y : h.Double} (hy : 0 < h.height y) :
    h.upperPullback β y = pullback (𝓡 n) (𝓡 n) h.proj β y :=
  if_pos hy

/-- Off the upper sheet the form is zero. -/
theorem upperPullback_of_not_pos {y : h.Double} (hy : ¬ 0 < h.height y) :
    h.upperPullback β y = 0 :=
  if_neg hy

/-- The part of the upper sheet over a compact subset of the region is compact. -/
theorem isCompact_image_sheet {C : Set M} (hC : IsCompact C) (hCf : C ⊆ {p | 0 < f p}) :
    IsCompact (h.sheet '' (Subtype.val ⁻¹' C)) :=
  ((Topology.IsInducing.subtypeVal.isCompact_iff).2 (by
    show IsCompact (Subtype.val '' (Subtype.val ⁻¹' C : Set h.posRegion))
    erw [Subtype.image_preimage_coe, inter_eq_right.2 (show C ⊆ (h.posRegion : Set M) from hCf)]
    exact hC)).image
    h.contMDiff_sheet.continuous

/-- If `β` vanishes outside `C`, the form on the double vanishes outside the part of the upper
sheet over `C`. -/
theorem upperPullback_eq_zero {C : Set M} (hβ : ∀ p ∉ C, β p = 0) {y : h.Double}
    (hy : y ∉ h.sheet '' (Subtype.val ⁻¹' C)) : h.upperPullback β y = 0 := by
  by_cases hy' : 0 < h.height y
  · have hp : h.proj y ∉ C := fun hp => hy ⟨_, hp, h.sheet_proj hy'⟩
    rw [upperPullback_of_pos hy', pullback, hβ _ hp]
    ext v
    rfl
  · exact upperPullback_of_not_pos hy'

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {p q : ℕ}

/-- The wedge product with zero is zero. -/
theorem wedgeAt_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin p]→L[ℝ] A) : wedgeAt a (0 : E [⋀^Fin q]→L[ℝ] A) = 0 := by
  have h := WedgeAlgebra.wedgeAt_add_right a (0 : E [⋀^Fin q]→L[ℝ] A) 0
  rwa [add_zero, left_eq_add] at h

/-- If `c` is the pull-back of `a'` on the upper sheet, its product with the form of `b` is the
form of `a' ∧ b`. -/
theorem wedgeForms_upperPullback_right
    {c : (y : h.Double) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] A}
    (b : (p : M) → TangentSpace (𝓡 n) p [⋀^Fin q]→L[ℝ] A)
    {a' : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] A}
    (hc : ∀ y, 0 < h.height y → c y = pullback (𝓡 n) (𝓡 n) h.proj a' y) :
    wedgeForms c (h.upperPullback b) = h.upperPullback (wedgeForms a' b) := by
  funext y
  by_cases hy : 0 < h.height y
  · rw [upperPullback_of_pos hy, WedgeAlgebra.pullback_wedgeForms]
    show wedgeAt (E := EuclideanSpace ℝ (Fin n)) (c y) (h.upperPullback b y) = _
    rw [hc y hy, upperPullback_of_pos hy]
    rfl
  · rw [upperPullback_of_not_pos hy]
    show wedgeAt (E := EuclideanSpace ℝ (Fin n)) (c y) (h.upperPullback b y) = _
    rw [upperPullback_of_not_pos hy]
    exact wedgeAt_zero_right _

/-- The product of two forms of the upper sheet is that of their product. -/
theorem wedgeForms_upperPullback (a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] A)
    (b : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] A) :
    wedgeForms (h.upperPullback a) (h.upperPullback b) = h.upperPullback (wedgeForms a b) :=
  wedgeForms_upperPullback_right b fun _ hy => upperPullback_of_pos hy

variable [T2Space M] {C : Set M}

/-- A smooth form with compact support in the region gives a smooth form on the double. -/
theorem isSmoothForm_upperPullback (hC : IsCompact C) (hCf : C ⊆ {p | 0 < f p})
    (hβ : IsSmoothForm (𝓡 n) β) (h0 : ∀ p ∉ C, β p = 0) :
    IsSmoothForm (𝓡 n) (h.upperPullback β) :=
  isSmoothForm_of_pullback_on_open h.upperSheet.isOpen (isCompact_image_sheet hC hCf).isClosed
    (by rintro _ ⟨p, -, rfl⟩; exact Real.sqrt_pos.2 p.2) h.contMDiff_proj.contMDiffOn hβ
    (fun _ hy => upperPullback_of_pos hy) fun _ hy => upperPullback_eq_zero h0 hy

/-- Carrying a smooth form with compact support in the region to the upper sheet commutes with the
exterior derivative. -/
theorem extDeriv_upperPullback (hC : IsCompact C) (hCf : C ⊆ {p | 0 < f p})
    (hβ : IsSmoothForm (𝓡 n) β) (h0 : ∀ p ∉ C, β p = 0) :
    extDeriv (𝓡 n) (h.upperPullback β) = h.upperPullback (extDeriv (𝓡 n) β) := by
  funext y
  by_cases hy : 0 < h.height y
  · rw [upperPullback_of_pos hy, ← congrFun (extDeriv_pullback hβ h.contMDiff_proj) y]
    exact extDeriv_congr_of_eqOn h.upperSheet.isOpen (fun _ hz => upperPullback_of_pos hz) hy
  · have hyK : y ∉ h.sheet '' (Subtype.val ⁻¹' C) := by
      rintro ⟨p, -, rfl⟩
      exact hy (Real.sqrt_pos.2 p.2)
    have hev : ∀ᶠ z in 𝓝 y, h.upperPullback β z =
        ((0 : ℝ) • h.upperPullback β) z := by
      filter_upwards [(isCompact_image_sheet hC hCf).isClosed.isOpen_compl.mem_nhds hyK] with z hz
      rw [upperPullback_eq_zero h0 hz, zero_smul]
      rfl
    rw [upperPullback_of_not_pos hy, extDeriv_congr_of_eventuallyEq hev]
    rw [extDeriv_smul, zero_smul]
    rfl

variable [CompactSpace M] [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
  [BorelSpace (EuclideanSpace ℝ (Fin n))]

/-- **The integral of the form of the upper sheet is that of the form on `M`.** -/
theorem integral_upperPullback (o : Orientation (𝓡 n) M) (R : Orientation (𝓡 n) h.Double)
    (hR : ∀ y, 0 < h.height y → R.PreservesAt o h.proj y) (hC : IsCompact C)
    (hCf : C ⊆ {p | 0 < f p}) (hβ : IsSmoothForm (𝓡 n) β) (h0 : ∀ p ∉ C, β p = 0) :
    integral (𝓡 n) R (h.upperPullback β) = integral (𝓡 n) o β :=
  integral_eq_integral_of_injOn R o h.upperSheet.isOpen (isCompact_image_sheet hC hCf)
    (by rintro _ ⟨p, -, rfl⟩; exact Real.sqrt_pos.2 p.2)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) h.contMDiff_proj.contMDiffOn
    h.injOn_proj_upperSheet hR hβ (fun _ hy => upperPullback_of_pos hy)
    (fun _ hy => upperPullback_eq_zero h0 hy)
    fun p hp => h0 p fun hpC => hp ⟨h.sheet ⟨p, hCf hpC⟩, ⟨⟨p, hCf hpC⟩, hpC, rfl⟩, rfl⟩

end Manifold.RegularZero
