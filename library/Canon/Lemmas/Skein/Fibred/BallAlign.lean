/-
A coordinate ball of a fibred three-manifold is moved into a fibre chart by an ambient isotopy.
-/
import Canon.Lemmas.Skein.Fibred.CompactIsotopy
import Canon.Lemmas.Skein.Fibred.CompactLinearise
import Canon.Lemmas.Skein.Fibred.CompactShear
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Fibred.AffineChart
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Moving a coordinate ball into a fibre chart

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface
(`Skein.Fibred.IsFibred`) and `φ : ℝ³ → M` an oriented coordinate ball (`Skein.IsOrientedBall`).
This file shows that an ambient isotopy of `M` carries `φ`, on the standard ball, to a fibre
chart: there is a smooth family of diffeomorphisms `Ξ s` of `M`, starting at the identity, and
a fibre chart `ψ` with `Ξ 1 (φ x) = ψ x` for all `x` of the standard ball.  The diffeomorphisms
are the identity outside a compact set of interior points of `M`, so the boundary of `M` stays
fixed.

The family is the composition of three families, each implanted in `M` from a compactly
supported isotopy of `ℝ³`.  The first shrinks the ball radially towards its centre, until it
lies in a fibre chart `ψ₀` round the centre and is nearly affine there.  The second makes the
shrunk ball affine in the chart: it becomes `x ↦ ψ₀ (q₀ + r • A x)`, where `A` is the
differential at the centre of the ball read in the chart, of positive determinant since both
maps preserve the orientation.  The third is a shear `N` of the ball, chosen such that `A ∘ N`
maps the vertical direction to itself; then `x ↦ ψ₀ (q₀ + r • A (N x))` is a fibre chart.

## Main definitions

* `Skein.Fibred.shearEquiv`: the shear `x ↦ x + ℓ x • u` of `ℝ³`, for `ℓ u = 0`.
* `Skein.Fibred.affineDiffeomorph`: the affine map `y ↦ q₀ + r • A y` as a diffeomorphism.

## Main results

* `Skein.Fibred.det_shearEquiv_pos`: a shear has positive determinant.
* `Skein.Fibred.exists_shear_vertical`: every linear automorphism of `ℝ³` composed with a
  suitable shear maps the vertical direction to itself.
* `Skein.Fibred.exists_diffeomorph_family_comp_eq_fibreChart`: a coordinate ball is moved into
  a fibre chart by a smooth family of diffeomorphisms starting at the identity, all of them the
  identity outside one compact set of interior points.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Shears of `ℝ³` -/

/-- The shear `x ↦ x + ℓ x • u` of `ℝ³`, for a linear form `ℓ` and a vector `u` with `ℓ u = 0`,
as a continuous linear equivalence; its inverse is `x ↦ x - ℓ x • u`. -/
def shearEquiv (ℓ : E3 →L[ℝ] ℝ) (u : E3) (hu : ℓ u = 0) : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℝ E3 + ℓ.smulRight u)
    (ContinuousLinearMap.id ℝ E3 - ℓ.smulRight u)
    (fun x => by
      change x + ℓ x • u - ℓ (x + ℓ x • u) • u = x
      rw [map_add, map_smul, hu, smul_zero, add_zero]
      abel)
    (fun x => by
      change x - ℓ x • u + ℓ (x - ℓ x • u) • u = x
      rw [map_sub, map_smul, hu, smul_zero, sub_zero]
      abel)

/-- The value of a shear. -/
theorem shearEquiv_apply (ℓ : E3 →L[ℝ] ℝ) (u : E3) (hu : ℓ u = 0) (x : E3) :
    shearEquiv ℓ u hu x = x + ℓ x • u :=
  rfl

/-- A shear has positive determinant: it is the square of the shear by half the vector. -/
theorem det_shearEquiv_pos (ℓ : E3 →L[ℝ] ℝ) (u : E3) (hu : ℓ u = 0) :
    0 < LinearMap.det ((shearEquiv ℓ u hu : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
  have hu2 : ℓ ((1 / 2 : ℝ) • u) = 0 := by rw [map_smul, hu, smul_zero]
  have hsq : ((shearEquiv ℓ u hu : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
      ((shearEquiv ℓ ((1 / 2 : ℝ) • u) hu2 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘ₗ
        ((shearEquiv ℓ ((1 / 2 : ℝ) • u) hu2 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
    ext1 x
    change shearEquiv ℓ u hu x =
      shearEquiv ℓ ((1 / 2 : ℝ) • u) hu2 (shearEquiv ℓ ((1 / 2 : ℝ) • u) hu2 x)
    rw [shearEquiv_apply, shearEquiv_apply, shearEquiv_apply, map_add, map_smul, hu2, smul_zero,
      add_zero, add_assoc, ← add_smul, smul_smul]
    congr 2
    ring
  have hne : LinearMap.det
      ((shearEquiv ℓ ((1 / 2 : ℝ) • u) hu2 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ≠ 0 :=
    (LinearEquiv.isUnit_det' (shearEquiv ℓ ((1 / 2 : ℝ) • u) hu2).toLinearEquiv).ne_zero
  rw [hsq, LinearMap.det_comp]
  exact mul_self_pos.2 hne

/-- For every linear automorphism `A` of `ℝ³` some shear `N` makes `A ∘ N` map the vertical
direction to itself. -/
theorem exists_shear_vertical (A : E3 ≃L[ℝ] E3) :
    ∃ (ℓ : E3 →L[ℝ] ℝ) (u : E3) (hu : ℓ u = 0),
      Reidemeister.shadowL (A (shearEquiv ℓ u hu (EuclideanSpace.single 2 1))) = 0 := by
  by_cases h : Reidemeister.shadowL (A (EuclideanSpace.single 2 1)) = 0
  · refine ⟨0, 0, by simp, ?_⟩
    rw [shearEquiv_apply, smul_zero, add_zero]
    exact h
  · obtain ⟨w, hw⟩ : ∃ w : E3, w = A.symm (EuclideanSpace.single 2 1) := ⟨_, rfl⟩
    have hAw : A w = EuclideanSpace.single 2 1 := by rw [hw, A.apply_symm_apply]
    have hne : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
      intro h0
      have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have hw2 : w = w 2 • (EuclideanSpace.single 2 1 : E3) := by
        ext k
        fin_cases k <;> simp [hw0, hw1]
      have h1 : (EuclideanSpace.single 2 1 : E3) = w 2 • A (EuclideanSpace.single 2 1) := by
        rw [← map_smul, ← hw2, hAw]
      have h2 : Reidemeister.shadowL (EuclideanSpace.single 2 1 : E3) =
          w 2 • Reidemeister.shadowL (A (EuclideanSpace.single 2 1)) := by
        rw [← map_smul, ← h1]
      have h3 : Reidemeister.shadowL (EuclideanSpace.single 2 1 : E3) = 0 := by
        ext k
        fin_cases k <;> simp
      rw [h3] at h2
      rcases smul_eq_zero.1 h2.symm with h4 | h4
      · rw [h4, zero_smul] at h1
        have h5 := congrArg (fun x : E3 => x 2) h1
        simp at h5
      · exact h h4
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - w 2) / (w 0 ^ 2 + w 1 ^ 2) := ⟨_, rfl⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E3 →L[ℝ] ℝ, ℓ = EuclideanSpace.proj 2 +
        κ • (w 0 • EuclideanSpace.proj 0 + w 1 • EuclideanSpace.proj 1) := ⟨_, rfl⟩
    have hℓx : ∀ x : E3, ℓ x = x 2 + κ * (w 0 * x 0 + w 1 * x 1) := fun x => by
      rw [hℓ]
      simp [EuclideanSpace.proj]
      ring
    have hℓe : ℓ (EuclideanSpace.single 2 1) = 1 := by
      rw [hℓx]
      simp
    have hℓw : ℓ w = 1 := by
      rw [hℓx, hκ]
      field_simp
      ring
    have hu : ℓ (w - EuclideanSpace.single 2 1) = 0 := by rw [map_sub, hℓe, hℓw, sub_self]
    refine ⟨ℓ, w - EuclideanSpace.single 2 1, hu, ?_⟩
    rw [shearEquiv_apply, hℓe, one_smul, add_sub_cancel, hAw]
    ext k
    fin_cases k <;> simp

/-! ### Moving a coordinate ball into a fibre chart -/

/-- The affine map `y ↦ q₀ + r • A y` of `ℝ³`, for a linear automorphism `A` and `r ≠ 0`, as a
diffeomorphism. -/
def affineDiffeomorph (A : E3 ≃L[ℝ] E3) (q₀ : E3) {r : ℝ} (hr : r ≠ 0) :
    E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 where
  toFun y := q₀ + r • A y
  invFun z := A.symm (r⁻¹ • (z - q₀))
  left_inv y := by simp [smul_smul, inv_mul_cancel₀ hr]
  right_inv z := by simp [smul_smul, mul_inv_cancel₀ hr]
  contMDiff_toFun := (contDiff_const.add (A.contDiff.const_smul r)).contMDiff
  contMDiff_invFun :=
    (A.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).contMDiff

/-- **A coordinate ball can be moved into a fibre chart.**  For an oriented coordinate
ball `φ` of a fibred manifold some smooth family of diffeomorphisms of `M`, starting at the
identity, ends at a diffeomorphism which carries `φ` on the standard ball to a fibre chart.  All
the diffeomorphisms are the identity outside one compact set of interior points of `M`; in
particular they fix every boundary point. -/
theorem exists_diffeomorph_family_comp_eq_fibreChart [T2Space M]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {φ : E3 → M}
    (hφ : IsOrientedBall o φ) :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : E3 → M), ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧
      (∀ x, Ξ 0 x = x) ∧ IsFibreChart o p e ψ ∧ (∀ x ∈ standardBall, Ξ 1 (φ x) = ψ x) ∧
      ∃ K : Set M, IsCompact K ∧ (∀ x ∈ K, I.IsInteriorPoint x) ∧ ∀ s x, x ∉ K → Ξ s x = x := by
  -- an injective ball with the same values on the standard ball
  obtain ⟨φ', hφ', hinj', heq⟩ := hφ.exists_injective
  have hloc' : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ φ' :=
    isLocalDiffeomorph_of_preserves hφ'.1 hφ'.2.1
  have hint0 : I.IsInteriorPoint (φ' 0) :=
    isInteriorPoint_of_preserves hφ'.1 hφ'.2.1 BoundarylessManifold.isInteriorPoint
  -- a fibre chart round the centre of the ball
  obtain ⟨e₀, ψ₀, h₀, hsrc⟩ := hp _ hint0
  have hmem0 : φ' 0 ∈ range ψ₀ := h₀.mem_range _ hint0 hsrc
  obtain ⟨V, hVdef⟩ : ∃ V : Set E3, V = φ' ⁻¹' range ψ₀ := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hVdef]
    exact h₀.isOpen_range.preimage hφ'.1.continuous
  have h0V : (0 : E3) ∈ V := by
    rw [hVdef]
    exact hmem0
  obtain ⟨θ, hθdef⟩ : ∃ θ : E3 → E3, θ = fun x => fibreInv ψ₀ (φ' x) := ⟨_, rfl⟩
  have hθat : ∀ x ∈ V, ContDiffAt ℝ ∞ θ x := by
    intro x hx
    rw [hθdef]
    rw [hVdef] at hx
    exact contMDiffAt_iff_contDiffAt.1 ((h₀.contMDiffAt_fibreInv hx).comp x hφ'.1.contMDiffAt)
  have hψθ : ∀ x ∈ V, ψ₀ (θ x) = φ' x := by
    intro x hx
    rw [hθdef]
    rw [hVdef] at hx
    exact h₀.apply_fibreInv hx
  -- the differential of the ball read in the chart has positive determinant
  have hpres : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) θ 0 := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ₀) (o'' := o)
      (h₀.preserves (θ 0)) ?_ (h₀.contMDiff.mdifferentiable (by simp) (θ 0))
      ((hθat 0 h0V).differentiableAt (by simp)).mdifferentiableAt
    refine (hφ'.2.1 0).congr_of_eventuallyEq ?_
    filter_upwards [hVo.mem_nhds h0V] with x hx
    exact (hψθ x hx).symm
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hpres
  have hdetA : 0 < (fderiv ℝ θ 0).det := by
    have h1 : (fun j => fderiv ℝ θ 0 (EuclideanSpace.single j (1 : ℝ))) =
        ⇑((fderiv ℝ θ 0 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘
          ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j
      simp
    rw [h1, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at hpres
    exact hpres
  obtain ⟨A, hA⟩ : ∃ A : E3 ≃L[ℝ] E3, ∀ x, A x = fderiv ℝ θ 0 x :=
    ⟨(fderiv ℝ θ 0).toContinuousLinearEquivOfDetNeZero hdetA.ne', fun x =>
      ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ x⟩
  have hAcoe : (A : E3 →L[ℝ] E3) = fderiv ℝ θ 0 := ContinuousLinearMap.ext hA
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : E3, q₀ = θ 0 := ⟨_, rfl⟩
  -- the ball read in the chart, normalised to have the identity as differential at the centre
  obtain ⟨ϑ, hϑdef⟩ : ∃ ϑ : E3 → E3, ϑ = fun x => A.symm (θ x - q₀) := ⟨_, rfl⟩
  have hϑ : ContDiffOn ℝ ∞ ϑ V := by
    intro x hx
    rw [hϑdef]
    exact (A.symm.contDiff.contDiffAt.comp x
      ((hθat x hx).sub contDiffAt_const)).contDiffWithinAt
  have hϑ0 : ϑ 0 = 0 := by
    rw [hϑdef]
    simp [hq₀]
  have hϑd : HasFDerivAt ϑ (ContinuousLinearMap.id ℝ E3) 0 := by
    have h1 : HasFDerivAt θ (A : E3 →L[ℝ] E3) 0 := by
      rw [hAcoe]
      exact ((hθat 0 h0V).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun x => θ x - q₀) (A : E3 →L[ℝ] E3) 0 := h1.sub_const q₀
    have h3 := (A.symm : E3 →L[ℝ] E3).hasFDerivAt.comp (0 : E3) h2
    have h4 : (A.symm : E3 →L[ℝ] E3).comp (A : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 := by
      ext1 x
      simp
    rw [h4] at h3
    rw [hϑdef]
    exact h3
  obtain ⟨r₀, hr₀, hlin⟩ := exists_isCompactIsotopy_linearise hVo h0V hϑ hϑ0 hϑd
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min r₀ 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact min_le_right _ _
  obtain ⟨D₂, K₂, hD₂, hD₂1⟩ := hlin r hr0 (by rw [hrdef]; exact min_le_left _ _)
  -- the shrinking of the ball towards its centre
  obtain ⟨m, a, b, -, hab, hcube, -, hK⟩ :=
    exists_gauge_between (ρ := 3) (by norm_num) isOpen_univ (subset_univ _)
  have hD₁ := isCompactIsotopy_shrink (m := m) hab hr0 hr1 hK
  obtain ⟨Ξ₁, hΞ₁sm, hΞ₁0, hΞ₁, hΞ₁out⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy hinj' hloc' hD₁
  -- the chart composed with the affine map
  obtain ⟨χ, hχdef⟩ : ∃ χ : E3 → M, χ = fun y => ψ₀ (q₀ + r • A y) := ⟨_, rfl⟩
  have hχinj : Function.Injective χ := by
    intro y y' hyy
    rw [hχdef] at hyy
    have h1 : r • A y = r • A y' := add_left_cancel (h₀.injective hyy)
    exact A.injective (smul_right_injective E3 hr0.ne' h1)
  have hχloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ := by
    intro y
    have h1 := (affineDiffeomorph A q₀ hr0.ne').isLocalDiffeomorph y
    have h2 := h1.comp I M (h₀.isLocalDiffeomorph (affineDiffeomorph A q₀ hr0.ne' y))
    rw [hχdef]
    exact h2
  obtain ⟨Ξ₂, hΞ₂sm, hΞ₂0, hΞ₂, hΞ₂out⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy hχinj hχloc hD₂
  -- the shear which makes the vertical direction of the ball vertical in the chart
  obtain ⟨ℓ, u, hu, hvert⟩ := exists_shear_vertical A
  obtain ⟨D₃, K₃, hD₃, hD₃1⟩ := exists_isCompactIsotopy_shear ℓ u hu 6
  obtain ⟨Ξ₃, hΞ₃sm, hΞ₃0, hΞ₃, hΞ₃out⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy hχinj hχloc hD₃
  -- the fibre chart
  obtain ⟨B, hBdef⟩ : ∃ B : E3 ≃L[ℝ] E3, B = (shearEquiv ℓ u hu).trans A := ⟨_, rfl⟩
  have hBx : ∀ x, B x = A (x + ℓ x • u) := fun x => by
    rw [hBdef]
    rfl
  have hBvert : Reidemeister.shadowL (B (EuclideanSpace.single 2 1)) = 0 := by
    rw [hBdef]
    exact hvert
  have hBdet : 0 < (B : E3 →L[ℝ] E3).det := by
    have h1 : ((B : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘ₗ
        ((shearEquiv ℓ u hu : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
      rw [hBdef]
      rfl
    have h2 : LinearMap.det ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = (fderiv ℝ θ 0).det := by
      rw [hAcoe]
    change 0 < LinearMap.det ((B : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
    rw [h1, LinearMap.det_comp, h2]
    exact mul_pos hdetA (det_shearEquiv_pos ℓ u hu)
  obtain ⟨e', he'⟩ := h₀.exists_comp_affine B hBvert hBdet q₀ hr0
  -- the three families one after the other
  refine ⟨fun s => (Ξ₁ s).trans ((Ξ₂ s).trans (Ξ₃ s)), e', fun x => ψ₀ (q₀ + r • B x), ?_, ?_,
    he', ?_, φ' '' {x : E3 | gauge m x ≤ b} ∪ (χ '' K₂ ∪ χ '' K₃), ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × M => (z.1, Ξ₁ z.1 z.2)) := contMDiff_fst.prodMk hΞ₁sm
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × M => (z.1, Ξ₂ z.1 (Ξ₁ z.1 z.2))) := contMDiff_fst.prodMk (hΞ₂sm.comp h1)
    exact hΞ₃sm.comp h2
  · intro x
    change Ξ₃ 0 (Ξ₂ 0 (Ξ₁ 0 x)) = x
    rw [hΞ₁0, hΞ₂0, hΞ₃0]
  · intro x hx
    have hx6 : ‖x‖ ≤ 6 := norm_le_six_of_mem_standardBall hx
    obtain ⟨hrxV, hD₂x⟩ := hD₂1 x hx6
    have hs1 : Ξ₁ 1 (φ x) = φ' (r • x) := by
      rw [← heq x hx, hΞ₁, Real.smoothTransition.one_of_one_le le_rfl,
        shrink_of_gauge_le hab (hcube x hx)]
    have hs2 : Ξ₂ 1 (φ' (r • x)) = χ x := by
      have h1 : φ' (r • x) = χ (r⁻¹ • ϑ (r • x)) := by
        rw [hχdef, hϑdef]
        simp only
        rw [map_smul, A.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
          add_sub_cancel, hψθ _ hrxV]
      rw [h1, hΞ₂, hD₂x]
    have hs3 : Ξ₃ 1 (χ x) = ψ₀ (q₀ + r • B x) := by
      rw [hΞ₃, hD₃1 x hx6, hχdef, hBx]
    change Ξ₃ 1 (Ξ₂ 1 (Ξ₁ 1 (φ x))) = ψ₀ (q₀ + r • B x)
    rw [hs1, hs2, hs3]
  · -- the three supports are compact
    have hχc : Continuous χ := by
      rw [hχdef]
      exact h₀.contMDiff.continuous.comp (by fun_prop)
    exact (hD₁.2.2.2.2.1.image hφ'.1.continuous).union
      ((hD₂.2.2.2.2.1.image hχc).union (hD₃.2.2.2.2.1.image hχc))
  · -- and consist of interior points
    have hχint : ∀ y, I.IsInteriorPoint (χ y) := fun y => by
      rw [hχdef]
      exact h₀.isInteriorPoint _
    rintro _ (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
    · exact isInteriorPoint_of_preserves hφ'.1 hφ'.2.1 BoundarylessManifold.isInteriorPoint
    · exact hχint y
    · exact hχint y
  · intro s x hx
    have hx₁ : x ∉ φ' '' {x : E3 | gauge m x ≤ b} := fun h => hx (Or.inl h)
    have hx₂ : x ∉ χ '' K₂ := fun h => hx (Or.inr (Or.inl h))
    have hx₃ : x ∉ χ '' K₃ := fun h => hx (Or.inr (Or.inr h))
    change Ξ₃ s (Ξ₂ s (Ξ₁ s x)) = x
    rw [hΞ₁out s x hx₁, hΞ₂out s x hx₂, hΞ₃out s x hx₃]

end Skein.Fibred
