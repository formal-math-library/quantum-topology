/-
The half-twist number of a regular band germ over a surface depends only on the cores and on the
tangent planes of the bands along them.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwist

/-!
# The half-twist number and the framing

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface.  Two band germs in
`M` have the same framing (`Skein.Fibred.SameFraming`) if, up to a bijection of the components
and a change of the parameter of each core in either direction, they have the same cores and the
same tangent planes along them.  This file shows that regular band germs with the same framing
have the same half-twist number (`Skein.Fibred.SameFraming.isHalfTwistNumber_eq`); in particular
the half-twist number of a regular band germ is unique (`Skein.Fibred.IsHalfTwistNumber.unique`).

Read in a fibre chart, the two partial derivatives of the two bands at corresponding parameters
are two frames of one plane of space, and the velocities of the cores are proportional.  Hence
the twist function of the second band is the twist function of the first times the determinant
of the change of frame, which is a differentiable function of the parameter without zeros, and
at a vertical point the vertical component of the transverse derivative is multiplied by the
diagonal coefficient `μ` of the change of frame.  The sign of a vertical point involves the sign
of `μ` twice, so it is the same for both bands.

## Main results

* `Skein.Fibred.IsFibreChart.exists_twist_reparam`,
  `Skein.Fibred.IsFibreChart.exists_twist_reparam_nhds`: the twist data of two bands with the
  same core, up to a change of the parameter, and the same tangent planes.
* `Skein.Fibred.IsFibreChart.twistDet_reparam_eq_zero_iff`,
  `Skein.Fibred.IsFibreChart.twistSign_reparam`, `Skein.Fibred.isVerticalAt_reparam_iff`: the
  vertical points correspond and have the same signs.  These statements are local: the
  hypotheses are asked near one parameter only.
* `Skein.Fibred.twistDet_add_intCast`, `Skein.Fibred.twistSign_add_intCast`,
  `Skein.Fibred.isVerticalAt_add_intCast`: periodicity along the core.
* `Skein.Fibred.SameFraming.isHalfTwistNumber_eq`, `Skein.Fibred.SameFraming.isHalfTwistNumber`,
  `Skein.Fibred.IsHalfTwistNumber.unique`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Two frames of one plane -/

/-- The vertical component of a vector modulo a second vector, where their horizontal parts are
linearly dependent, after a change of the pair of vectors inside the plane which they span: the
second vector is rescaled and the first is replaced by a combination of the two; the vertical
component is multiplied by the coefficient of the first vector. -/
theorem lift_smul_add_smul {c n : EuclideanSpace ℝ (Fin 3)} (α β μ : ℝ) (hα : α ≠ 0)
    (hdet : planeDet (shadowL c) (shadowL n) = 0) (hc : shadowL c ≠ 0) :
    (β • c + μ • n) 2 - inner ℝ (shadowL (β • c + μ • n)) (shadowL (α • c)) /
        inner ℝ (shadowL (α • c)) (shadowL (α • c)) * (α • c) 2 =
      μ * (n 2 - inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c) * c 2) := by
  set l : ℝ := inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c) with hl
  have hn : shadowL n = l • shadowL c := shadowL_eq_smul_of_planeDet_eq_zero hdet hc
  have hpos : inner ℝ (shadowL c) (shadowL c) ≠ 0 := inner_self_ne_zero.2 hc
  have h1 : shadowL (β • c + μ • n) = (β + μ * l) • shadowL c := by
    rw [map_add, map_smul, map_smul, hn, smul_smul, ← add_smul]
  have h2 : inner ℝ (shadowL (β • c + μ • n)) (shadowL (α • c)) /
      inner ℝ (shadowL (α • c)) (shadowL (α • c)) = (β + μ * l) / α := by
    rw [h1, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
  rw [h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

section Chart

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The differential of a smooth map of the plane of parameters into `M` is the differential of
the fibre chart applied to the derivative of the map read in the chart. -/
theorem IsFibreChart.mfderiv_comp_apply (h : IsFibreChart o p e ψ) {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {x : ℝ × ℝ} (hx : b x ∈ range ψ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I b x v : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (b x))
        (fderiv ℝ (fun y => fibreInv ψ (b y)) x v) := by
  have hev : b =ᶠ[𝓝 x] ψ ∘ fun y => fibreInv ψ (b y) := by
    filter_upwards [hb.continuous.continuousAt.preimage_mem_nhds
      (h.isOpen_range.mem_nhds hx)] with y hy
    exact (h.apply_fibreInv hy).symm
  have hBd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => fibreInv ψ (b y)) x :=
    ((h.contDiffAt_fibreInv_comp hb hx).differentiableAt (by simp)).mdifferentiableAt
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (b x)) :=
    h.contMDiff.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp x hψd hBd
  have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
  rw [mfderiv_eq_fderiv] at hcomp
  exact DFunLike.congr_fun (h1.trans hcomp) v

/-- Where the differential of a smooth map of the plane of parameters into `M` is injective, so
is the derivative of the map read in a fibre chart. -/
theorem IsFibreChart.injective_fderiv_fibreInv_comp (h : IsFibreChart o p e ψ) {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {x : ℝ × ℝ} (hx : b x ∈ range ψ)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b x)) :
    Injective (fderiv ℝ (fun y => fibreInv ψ (b y)) x) := by
  intro v w hvw
  apply hinj
  have hv := h.mfderiv_comp_apply hb hx v
  have hw := h.mfderiv_comp_apply hb hx w
  rw [hvw] at hv
  exact hv.trans hw.symm

/-- If two smooth maps of the plane of parameters into `M` have the same value and the same
tangent plane at two parameters, then read in a fibre chart the image of the derivative of the
first is contained in the image of the derivative of the second. -/
theorem IsFibreChart.exists_fderiv_fibreInv_comp_eq (h : IsFibreChart o p e ψ)
    {b b' : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hb' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b') {x x' : ℝ × ℝ} (hx : b x ∈ range ψ)
    (hpt : b' x' = b x)
    (hplane : LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I b' x').toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I b x).toLinearMap) (w : ℝ × ℝ) :
    ∃ v : ℝ × ℝ, fderiv ℝ (fun y => fibreInv ψ (b y)) x v =
      fderiv ℝ (fun y => fibreInv ψ (b' y)) x' w := by
  have hx' : b' x' ∈ range ψ := hpt ▸ hx
  have hmem := (SetLike.ext_iff.mp hplane (mfderiv 𝓘(ℝ, ℝ × ℝ) I b' x' w)).mp ⟨w, rfl⟩
  obtain ⟨v, hv⟩ := hmem
  refine ⟨v, ?_⟩
  have h1 := h.mfderiv_comp_apply hb hx v
  have h2 := h.mfderiv_comp_apply hb' hx' w
  rw [hpt] at h2
  exact injective_mfderiv_of_preservesAt (h.preserves (fibreInv ψ (b x)))
    (h1.symm.trans (hv.trans h2))

end Chart

/-! ### The twist data of two band germs with the same cores and tangent planes -/

section Reparam

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}

/-- **Two frames of the tangent plane, read in a fibre chart.**  Let the `j`-th core of `g'` be
the `i`-th core of `g` with the parameter changed by `r` near a parameter `s` whose core point
lies in the fibre chart, and let the two band germs have the same tangent plane at `s`.  Then
there is
`μ ≠ 0` such that every determinant formed with two linear functionals from the two partial
derivatives of `g'` at `r s` is the one formed from those of `g` at `s` times `μ / r' s`, and
such that at a vertical point with nonzero horizontal velocity of the core the vertical
component of the transverse derivative of `g'` is `μ` times that of `g`. -/
theorem IsFibreChart.exists_twist_reparam (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (hg' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' j))
    (i : Fin n) (j : Fin n') {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s)
    (hr' : deriv r s ≠ 0) (hcore : ∀ᶠ s' in 𝓝 s, g' j (r s', 0) = g i (s', 0))
    (hs : g i (s, 0) ∈ range ψ)
    (hplane : LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0)).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap)
    (hinj' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0))) :
    ∃ μ : ℝ, μ ≠ 0 ∧
      (∀ φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ,
        φ₁ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (1, 0)) *
            φ₂ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (0, 1)) -
          φ₂ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (1, 0)) *
            φ₁ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (0, 1)) =
        μ / deriv r s *
          (φ₁ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0)) *
              φ₂ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1)) -
            φ₂ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0)) *
              φ₁ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1)))) ∧
      (twistDet p e g i s = 0 → deriv (fun s => e (p (g i (s, 0)))) s ≠ 0 →
        twistLift p e ψ g' j (r s) = μ * twistLift p e ψ g i s) := by
  have hcore0 : g' j (r s, 0) = g i (s, 0) := hcore.self_of_nhds
  have hs' : g' j (r s, 0) ∈ range ψ := hcore0.symm ▸ hs
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) with hA
  set A' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) with hA'
  have hAd : HasFDerivAt (fun y => fibreInv ψ (g i y)) A (s, 0) :=
    ((h.contDiffAt_fibreInv_comp (hg i) hs).differentiableAt (by simp)).hasFDerivAt
  have hAd' : HasFDerivAt (fun y => fibreInv ψ (g' j y)) A' (r s, 0) :=
    ((h.contDiffAt_fibreInv_comp (hg' j) hs').differentiableAt (by simp)).hasFDerivAt
  -- the velocities of the cores
  have hP1 : A (1, 0) = deriv r s • A' (1, 0) := by
    have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    have h2 : HasDerivAt (fun s' : ℝ => (r s', (0 : ℝ))) (deriv r s, (0 : ℝ)) s :=
      hr.hasDerivAt.prodMk (hasDerivAt_const s (0 : ℝ))
    have h3 := hAd.comp_hasDerivAt s h1
    have h4 := hAd'.comp_hasDerivAt s h2
    have h5 : ((fun y => fibreInv ψ (g' j y)) ∘ fun s' : ℝ => (r s', (0 : ℝ))) =ᶠ[𝓝 s]
        (fun y => fibreInv ψ (g i y)) ∘ fun s' : ℝ => (s', (0 : ℝ)) := by
      filter_upwards [hcore] with s' hs'
      simp only [Function.comp_apply, hs']
    have h6 := (h3.congr_of_eventuallyEq h5).unique h4
    rw [h6]
    have h7 : (deriv r s, (0 : ℝ)) = deriv r s • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [h7, map_smul]
  have hP1' : A' (1, 0) = (deriv r s)⁻¹ • A (1, 0) := by
    rw [hP1, smul_smul, inv_mul_cancel₀ hr', one_smul]
  -- the transverse derivatives
  obtain ⟨v, hv⟩ := h.exists_fderiv_fibreInv_comp_eq (hg i) (hg' j) hs hcore0 hplane (0, 1)
  have hP2 : A' (0, 1) = v.1 • A (1, 0) + v.2 • A (0, 1) := by
    rw [← hv, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hinjA' : Injective A' := h.injective_fderiv_fibreInv_comp (hg' j) hs' hinj'
  have hμ : v.2 ≠ 0 := by
    intro h0
    have h1 : A' (0, 1) = A' ((v.1 * deriv r s) • ((1 : ℝ), (0 : ℝ))) := by
      rw [map_smul, hP2, h0, zero_smul, add_zero, hP1, smul_smul]
    have h2 := congrArg Prod.snd (hinjA' h1)
    simp at h2
  refine ⟨v.2, hμ, fun φ₁ φ₂ => ?_, fun h0 hne => ?_⟩
  · rw [hP1', hP2]
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  · have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    rw [h.twistLift_eq hg' j hs', h.twistLift_eq hg i hs, ← hA, ← hA', hP1', hP2]
    refine lift_smul_add_smul _ _ _ (inv_ne_zero hr') ?_ ?_
    · rw [← h.twistDet_eq hg i hs]
      exact h0
    · rw [← (h.deriv_comp_curve (hg i) h1 hs).1]
      exact hne

end Reparam

section ReparamNhds

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}

/-- A determinant formed with two linear functionals from two fixed directional derivatives of a
smooth map into space, taken along a differentiable curve, is differentiable. -/
theorem differentiableAt_det_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → EuclideanSpace ℝ (Fin 3)} {γ : ℝ → X} {s₀ : ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (γ s₀))
    (hγ : DifferentiableAt ℝ γ s₀) (φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (w₁ w₂ : X) :
    DifferentiableAt ℝ (fun s => φ₁ (fderiv ℝ Φ (γ s) w₁) * φ₂ (fderiv ℝ Φ (γ s) w₂) -
      φ₂ (fderiv ℝ Φ (γ s) w₁) * φ₁ (fderiv ℝ Φ (γ s) w₂)) s₀ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) (γ s₀) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun s => fderiv ℝ Φ (γ s)) s₀ := h1.comp s₀ hγ
  have h3 : ∀ (φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (w : X),
      DifferentiableAt ℝ (fun s => φ (fderiv ℝ Φ (γ s) w)) s₀ := by
    intro φ w
    have h4 : DifferentiableAt ℝ (fun s => fderiv ℝ Φ (γ s) w) s₀ :=
      h2.clm_apply (differentiableAt_const w)
    have h5 := (LinearMap.toContinuousLinearMap φ).differentiableAt.comp s₀ h4
    exact h5
  exact ((h3 φ₁ w₁).mul (h3 φ₂ w₂)).sub ((h3 φ₂ w₁).mul (h3 φ₁ w₂))

/-- **The twist data of two band germs with the same cores and tangent planes.**  Near a
parameter `s₀` whose core point lies in a fibre chart, let the `j`-th core of `g'` be the `i`-th
core of `g` with the parameter changed by `r`, and let the two band germs have the same tangent
planes along this core.  Then near `s₀` the twist function of `g'` at `r s` is the twist
function of `g` at `s` times a function `a`, differentiable at `s₀`, and at a vertical point
`s₀` with nonzero horizontal velocity of the core the vertical component of the transverse
derivative of `g'` at `r s₀` is `μ` times that of `g` at `s₀`, where `μ ≠ 0` and
`a s₀ = μ / r' s₀`. -/
theorem IsFibreChart.exists_twist_reparam_nhds (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (hg' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' j))
    (i : Fin n) (j : Fin n') {r : ℝ → ℝ} {s₀ : ℝ} (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ r s)
    (hr' : ∀ᶠ s in 𝓝 s₀, deriv r s ≠ 0)
    (hcore : ∀ᶠ s in 𝓝 s₀, g' j (r s, 0) = g i (s, 0)) (hs : g i (s₀, 0) ∈ range ψ)
    (hplane : ∀ᶠ s in 𝓝 s₀,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s₀, 0)))
    (hinj' : ∀ᶠ s in 𝓝 s₀, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0))) :
    ∃ (a : ℝ → ℝ) (μ : ℝ), μ ≠ 0 ∧ DifferentiableAt ℝ a s₀ ∧ a s₀ = μ / deriv r s₀ ∧
      (∀ᶠ s in 𝓝 s₀, twistDet p e g' j (r s) = a s * twistDet p e g i s) ∧
      (twistDet p e g i s₀ = 0 → deriv (fun s => e (p (g i (s, 0)))) s₀ ≠ 0 →
        twistLift p e ψ g' j (r s₀) = μ * twistLift p e ψ g i s₀) := by
  have hs' : ∀ s, g' j (r s, 0) = g i (s, 0) → g i (s, 0) ∈ range ψ →
      g' j (r s, 0) ∈ range ψ := fun s hc hsψ => hc.symm ▸ hsψ
  -- two functionals adapted to the band at `s₀`
  have hinjA : Injective (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s₀, 0)) :=
    h.injective_fderiv_fibreInv_comp (hg i) hs hinj
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s₀, 0) : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (LinearMap.ker_eq_bot.2 hinjA)
  have hΛ' : ∀ v : ℝ × ℝ, Λ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s₀, 0) v) = v :=
    fun v => LinearMap.congr_fun hΛ v
  set φ₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ ∘ₗ Λ with hφ₁
  set φ₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ ∘ₗ Λ with hφ₂
  set c₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap with hc₁
  set c₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap with hc₂
  have hplaneDet : ∀ x y : EuclideanSpace ℝ (Fin 3),
      planeDet (shadowL x) (shadowL y) = c₁ x * c₂ y - c₂ x * c₁ y := by
    intro x y
    simp [planeDet, hc₁, hc₂]
  set N : ℝ → ℝ := fun s =>
    φ₁ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (1, 0)) *
        φ₂ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (0, 1)) -
      φ₂ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (1, 0)) *
        φ₁ (fderiv ℝ (fun y => fibreInv ψ (g' j y)) (r s, 0) (0, 1)) with hN
  set Dn : ℝ → ℝ := fun s =>
    φ₁ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0)) *
        φ₂ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1)) -
      φ₂ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0)) *
        φ₁ (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1)) with hDn
  have hDn0 : Dn s₀ = 1 := by
    simp only [hDn, hφ₁, hφ₂, LinearMap.comp_apply, hΛ']
    simp
  have hNd : DifferentiableAt ℝ N s₀ :=
    differentiableAt_det_fderiv (γ := fun s : ℝ => (r s, (0 : ℝ)))
      (h.contDiffAt_fibreInv_comp (hg' j) (hs' s₀ hcore.self_of_nhds hs))
      (hr.self_of_nhds.prodMk (differentiableAt_const _)) φ₁ φ₂ _ _
  have hDnd : DifferentiableAt ℝ Dn s₀ :=
    differentiableAt_det_fderiv (γ := fun s : ℝ => (s, (0 : ℝ)))
      (h.contDiffAt_fibreInv_comp (hg i) hs)
      (differentiableAt_id.prodMk (differentiableAt_const _)) φ₁ φ₂ _ _
  have hcont : ContinuousAt (fun s : ℝ => g i (s, 0)) s₀ :=
    (hg i).continuous.continuousAt.comp (by fun_prop)
  have hDnne : ∀ᶠ s in 𝓝 s₀, Dn s ≠ 0 :=
    hDnd.continuousAt.eventually_ne (by rw [hDn0]; exact one_ne_zero)
  obtain ⟨μ, hμ, hdet, hlift⟩ := h.exists_twist_reparam hg hg' i j hr.self_of_nhds
    hr'.self_of_nhds hcore hs hplane.self_of_nhds hinj'.self_of_nhds
  refine ⟨fun s => N s / Dn s, μ, hμ, hNd.div hDnd (by rw [hDn0]; exact one_ne_zero), ?_, ?_,
    hlift⟩
  · have h1 := hdet φ₁ φ₂
    change N s₀ = μ / deriv r s₀ * Dn s₀ at h1
    change N s₀ / Dn s₀ = μ / deriv r s₀
    rw [h1, hDn0, mul_one, div_one]
  · filter_upwards [hDnne, hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hs), hr, hr',
      hcore.eventually_nhds, hplane, hinj'] with s hne hsψ hrs hrs' hcores hplanes hinjs
    obtain ⟨μs, -, hdets, -⟩ := h.exists_twist_reparam hg hg' i j hrs hrs' hcores hsψ
      hplanes hinjs
    have h1 := hdets φ₁ φ₂
    change N s = μs / deriv r s * Dn s at h1
    have h2 := hdets c₁ c₂
    rw [← hplaneDet, ← hplaneDet, ← h.twistDet_eq hg' j (hs' s hcores.self_of_nhds hsψ),
      ← h.twistDet_eq hg i hsψ] at h2
    rw [h2, h1, mul_div_assoc, div_self hne, mul_one]

end ReparamNhds

section ReparamSign

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}

/-- Two band germs which near a parameter have the same core, up to a change of the parameter,
and the same tangent planes along it have the same vertical points there: the twist functions
vanish at corresponding parameters. -/
theorem IsFibreChart.twistDet_reparam_eq_zero_iff (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (hg' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' j))
    (i : Fin n) (j : Fin n') {r : ℝ → ℝ} {s₀ : ℝ} (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ r s)
    (hr' : ∀ᶠ s in 𝓝 s₀, deriv r s ≠ 0)
    (hcore : ∀ᶠ s in 𝓝 s₀, g' j (r s, 0) = g i (s, 0)) (hs : g i (s₀, 0) ∈ range ψ)
    (hplane : ∀ᶠ s in 𝓝 s₀,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s₀, 0)))
    (hinj' : ∀ᶠ s in 𝓝 s₀, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0))) :
    twistDet p e g' j (r s₀) = 0 ↔ twistDet p e g i s₀ = 0 := by
  obtain ⟨a, μ, hμ, -, ha0, hev, -⟩ :=
    h.exists_twist_reparam_nhds hg hg' i j hr hr' hcore hs hplane hinj hinj'
  have hev' : (fun s => twistDet p e g' j (r s)) =ᶠ[𝓝 s₀] fun s => a s * twistDet p e g i s :=
    hev
  have h1 : twistDet p e g' j (r s₀) = a s₀ * twistDet p e g i s₀ := hev'.self_of_nhds
  have ha : a s₀ ≠ 0 := by
    rw [ha0]
    exact div_ne_zero hμ hr'.self_of_nhds
  rw [h1]
  exact mul_eq_zero.trans (or_iff_right ha)

/-- Two band germs which near a parameter have the same core, up to a change of the parameter,
and the same tangent planes along it have the same signs at corresponding vertical points. -/
theorem IsFibreChart.twistSign_reparam (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (hg' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' j))
    (i : Fin n) (j : Fin n') {r : ℝ → ℝ} {s₀ : ℝ} (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ r s)
    (hr' : ∀ᶠ s in 𝓝 s₀, deriv r s ≠ 0)
    (hcore : ∀ᶠ s in 𝓝 s₀, g' j (r s, 0) = g i (s, 0)) (hs : g i (s₀, 0) ∈ range ψ)
    (hplane : ∀ᶠ s in 𝓝 s₀,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s₀, 0)))
    (hinj' : ∀ᶠ s in 𝓝 s₀, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0)))
    (h0 : twistDet p e g i s₀ = 0) (hne : deriv (fun s => e (p (g i (s, 0)))) s₀ ≠ 0) :
    twistSign p e ψ g' j (r s₀) = twistSign p e ψ g i s₀ := by
  obtain ⟨a, μ, hμ, had, ha0, hev, hlift⟩ :=
    h.exists_twist_reparam_nhds hg hg' i j hr hr' hcore hs hplane hinj hinj'
  have hev' : (fun s => twistDet p e g' j (r s)) =ᶠ[𝓝 s₀] fun s => a s * twistDet p e g i s :=
    hev
  have hs' : g' j (r s₀, 0) ∈ range ψ := hcore.self_of_nhds.symm ▸ hs
  have hT := h.differentiableAt_twistDet hg i hs
  have hT' := h.differentiableAt_twistDet hg' j hs'
  have h1 : deriv (fun s => twistDet p e g' j (r s)) s₀ =
      a s₀ * deriv (twistDet p e g i) s₀ := by
    rw [hev'.deriv_eq]
    have hmul : HasDerivAt (fun s => a s * twistDet p e g i s)
        (deriv a s₀ * twistDet p e g i s₀ + a s₀ * deriv (twistDet p e g i) s₀) s₀ :=
      had.hasDerivAt.mul hT.hasDerivAt
    rw [hmul.deriv, h0, mul_zero, zero_add]
  have h2 : deriv (fun s => twistDet p e g' j (r s)) s₀ =
      deriv (twistDet p e g' j) (r s₀) * deriv r s₀ :=
    (hT'.hasDerivAt.comp s₀ hr.self_of_nhds.hasDerivAt).deriv
  have h3 : deriv (twistDet p e g' j) (r s₀) =
      μ * ((deriv r s₀)⁻¹ * (deriv r s₀)⁻¹ * deriv (twistDet p e g i) s₀) := by
    have h4 := h1.symm.trans h2
    rw [ha0] at h4
    have hr0 : deriv r s₀ ≠ 0 := hr'.self_of_nhds
    field_simp
    field_simp at h4
    linear_combination -h4
  have hsq : SignType.sign ((deriv r s₀)⁻¹ * (deriv r s₀)⁻¹ * deriv (twistDet p e g i) s₀) =
      SignType.sign (deriv (twistDet p e g i) s₀) := by
    rw [sign_mul, sign_pos (mul_self_pos.2 (inv_ne_zero hr'.self_of_nhds)), one_mul]
  have hμ1 : ((SignType.sign μ : SignType) : ℤ) * ((SignType.sign μ : SignType) : ℤ) = 1 := by
    rcases lt_or_gt_of_ne hμ with hlt | hgt
    · rw [sign_neg hlt]
      rfl
    · rw [sign_pos hgt]
      rfl
  rw [twistSign, twistSign, hlift h0 hne, h3, sign_mul, sign_mul, hsq, SignType.coe_mul,
    SignType.coe_mul]
  linear_combination (-((SignType.sign (twistLift p e ψ g i s₀) : SignType) : ℤ) *
    ((SignType.sign (deriv (twistDet p e g i) s₀) : SignType) : ℤ)) * hμ1

/-- Two smooth families of maps of the strip which near a parameter have the same core, up to a
change of the parameter, and the same tangent planes along it are vertical at corresponding
parameters. -/
theorem isVerticalAt_reparam_iff (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i))
    (hg' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' j)) (i : Fin n) (j : Fin n') {r : ℝ → ℝ}
    {s₀ : ℝ} (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ r s) (hr' : ∀ᶠ s in 𝓝 s₀, deriv r s ≠ 0)
    (hcore : ∀ᶠ s in 𝓝 s₀, g' j (r s, 0) = g i (s, 0))
    (hint : I.IsInteriorPoint (g i (s₀, 0)))
    (hplane : ∀ᶠ s in 𝓝 s₀,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s₀, 0)))
    (hinj' : ∀ᶠ s in 𝓝 s₀, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r s, 0))) :
    IsVerticalAt o p g' j (r s₀) ↔ IsVerticalAt o p g i s₀ := by
  have hc0 : g' j (r s₀, 0) = g i (s₀, 0) := hcore.self_of_nhds
  constructor
  · rintro ⟨e, ψ, hch, hsrc, h0⟩
    rw [hc0] at hsrc
    exact ⟨e, ψ, hch, hsrc, (hch.twistDet_reparam_eq_zero_iff hg hg' i j hr hr' hcore
      (hch.mem_range _ hint hsrc) hplane hinj hinj').1 h0⟩
  · rintro ⟨e, ψ, hch, hsrc, h0⟩
    exact ⟨e, ψ, hch, hc0.symm ▸ hsrc, (hch.twistDet_reparam_eq_zero_iff hg hg' i j hr hr'
      hcore (hch.mem_range _ hint hsrc) hplane hinj hinj').2 h0⟩

end ReparamSign

/-! ### Periodicity -/

section Periodic

variable {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {g : Fin n → ℝ × ℝ → M}

omit [TopologicalSpace M] [TopologicalSpace F] in
/-- The derivative of a function of period an integer, at a parameter moved by the period. -/
private theorem deriv_add_intCast_of_periodic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} (k : ℤ) (hf : ∀ s, f (s + k) = f s) (s : ℝ) : deriv f (s + k) = deriv f s := by
  rw [← deriv_comp_add_const]
  congr 1
  funext x
  exact hf x

omit [TopologicalSpace M] in
/-- The twist function of a band of period `1` along the core has period `1`. -/
theorem twistDet_add_intCast (i : Fin n) (hper : ∀ s t, g i (s + 1, t) = g i (s, t)) (k : ℤ)
    (s : ℝ) : twistDet p e g i (s + k) = twistDet p e g i s := by
  have h1 : ∀ s t, g i (s + k, t) = g i (s, t) := fun s t =>
    apply_add_int_of_periodic hper k s t
  rw [twistDet, twistDet, deriv_add_intCast_of_periodic k (fun s => by rw [h1])]
  simp only [h1]

omit [TopologicalSpace M] in
/-- The vertical component of the transverse derivative of a band of period `1` along the core
has period `1`. -/
theorem twistLift_add_intCast (i : Fin n) (hper : ∀ s t, g i (s + 1, t) = g i (s, t)) (k : ℤ)
    (s : ℝ) : twistLift p e ψ g i (s + k) = twistLift p e ψ g i s := by
  have h1 : ∀ s t, g i (s + k, t) = g i (s, t) := fun s t =>
    apply_add_int_of_periodic hper k s t
  rw [twistLift, twistLift, deriv_add_intCast_of_periodic k (fun s => by rw [h1]),
    deriv_add_intCast_of_periodic (f := fun s => chartHeight ψ (g i (s, 0))) k
      (fun s => by rw [h1])]
  simp only [h1]

omit [TopologicalSpace M] in
/-- The sign of a vertical point of a band of period `1` along the core has period `1`. -/
theorem twistSign_add_intCast (i : Fin n) (hper : ∀ s t, g i (s + 1, t) = g i (s, t)) (k : ℤ)
    (s : ℝ) : twistSign p e ψ g i (s + k) = twistSign p e ψ g i s := by
  rw [twistSign, twistSign, twistLift_add_intCast i hper k s,
    deriv_add_intCast_of_periodic k (fun s => twistDet_add_intCast i hper k s)]

/-- Being vertical at a parameter has period `1` for a band of period `1` along the core. -/
theorem isVerticalAt_add_intCast {o : Manifold.Orientation I M} (i : Fin n)
    (hper : ∀ s t, g i (s + 1, t) = g i (s, t)) (k : ℤ) (s : ℝ) :
    IsVerticalAt o p g i (s + k) ↔ IsVerticalAt o p g i s := by
  have h1 : g i (s + k, 0) = g i (s, 0) := apply_add_int_of_periodic hper k s 0
  simp only [IsVerticalAt, h1, twistDet_add_intCast i hper k s]

end Periodic

/-! ### Changes of the parameter of a closed curve -/

/-- A function of the line which increases by `c` when the parameter increases by `1` increases
by `k * c` when the parameter increases by the integer `k`. -/
theorem apply_add_intCast_of_apply_add_one {r : ℝ → ℝ} {c : ℝ}
    (hr : ∀ s, r (s + 1) = r s + c) (s : ℝ) (k : ℤ) : r (s + k) = r s + k * c := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have h1 : s + (((m : ℤ) + 1 : ℤ) : ℝ) = s + ((m : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [h1, hr, ih]
    push_cast
    ring
  | pred m ih =>
    have h1 : s + ((-(m : ℤ) : ℤ) : ℝ) = s + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 := by
      push_cast
      ring
    rw [h1, hr] at ih
    push_cast at ih ⊢
    linarith

/-- A differentiable function of the line with nowhere vanishing derivative is injective. -/
theorem injective_of_deriv_ne_zero {r : ℝ → ℝ} (hr : ∀ s, DifferentiableAt ℝ r s)
    (hr' : ∀ s, deriv r s ≠ 0) : Injective r := by
  have hcont : Continuous r := continuous_iff_continuousAt.2 fun s => (hr s).continuousAt
  have key : ∀ a b : ℝ, a < b → r a ≠ r b := by
    intro a b hab heq
    obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hab hcont.continuousOn heq
    exact hr' c hc
  intro a b heq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd heq (key a b hlt)
  · rfl
  · exact absurd heq.symm (key b a hgt)

/-- A continuous function of the line which changes by `c ≠ 0` when the parameter increases by
`1` is surjective. -/
theorem surjective_of_apply_add_one {r : ℝ → ℝ} {c : ℝ} (hcont : Continuous r) (hc : c ≠ 0)
    (hr : ∀ s, r (s + 1) = r s + c) : Surjective r := by
  intro u
  set m : ℤ := ⌊(u - r 0) / c⌋ with hm
  have h1 : r (m : ℝ) = r 0 + m * c := by
    have := apply_add_intCast_of_apply_add_one hr 0 m
    simpa using this
  have h2 : r ((m : ℝ) + 1) = r 0 + (m + 1) * c := by
    rw [hr, h1]
    ring
  have hx1 : (m : ℝ) ≤ (u - r 0) / c := Int.floor_le _
  have hx2 : (u - r 0) / c < m + 1 := Int.lt_floor_add_one _
  have hu : u = r 0 + (u - r 0) / c * c := by
    field_simp
    ring
  have hmem : u ∈ Set.uIcc (r (m : ℝ)) (r ((m : ℝ) + 1)) := by
    rw [h1, h2, Set.mem_uIcc]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · right
      constructor
      · nlinarith
      · nlinarith
    · left
      constructor
      · nlinarith
      · nlinarith
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hcont.continuousOn) hmem
  exact ⟨s, hs⟩

/-! ### The half-twist number of band germs with the same framing -/

/-- (I-SYM, twist half) Regular band germs which frame the same unparametrised curves with the
same tangent planes have the same half-twist number: their vertical points correspond under the
changes of parameter, and corresponding vertical points have the same sign. -/
theorem SameFraming.isHalfTwistNumber_eq {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}
    (h : SameFraming I g g') (hg : IsRegularGerm o p g) (hg' : IsRegularGerm o p g')
    {k k' : ℤ} (hk : IsHalfTwistNumber o p g k) (hk' : IsHalfTwistNumber o p g' k') :
    k = k' := by
  obtain ⟨σ, ρ, hρ⟩ := h
  obtain ⟨V, τ, hV, hτ, rfl⟩ := hk
  obtain ⟨V', τ', hV', hτ', rfl⟩ := hk'
  have hsm := hg.1.1
  have hsm' := hg'.1.1
  have hper' := hg'.1.2.1
  have hint := hg.1.2.2.2.2
  have hinjg := hg.1.2.2.1
  have hinjg' := hg'.1.2.2.1
  have hrd : ∀ i s, DifferentiableAt ℝ (ρ i) s := fun i s =>
    ((hρ i).1.differentiable (by simp)) s
  have hr' : ∀ i s, deriv (ρ i) s ≠ 0 := fun i => (hρ i).2.1
  have hcore : ∀ i s, g' (σ i) (ρ i s, 0) = g i (s, 0) := fun i s => ((hρ i).2.2.2 s).1
  have hplane : ∀ i s,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' (σ i)) (ρ i s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap :=
    fun i s => ((hρ i).2.2.2 s).2
  have hshift : ∀ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ s, ρ i (s + 1) = ρ i s + c := by
    intro i
    rcases (hρ i).2.2.1 with h1 | h1
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [h1 s]; ring⟩
  -- the zeros of the twist functions correspond in every fibre chart
  have hzero : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (g i (s, 0)) ∈ e.source →
      (twistDet p e g' (σ i) (ρ i s) = 0 ↔ twistDet p e g i s = 0) := fun e ψ hch i s hsrc =>
    hch.twistDet_reparam_eq_zero_iff hsm hsm' i (σ i) (Eventually.of_forall (hrd i))
      (Eventually.of_forall (hr' i)) (Eventually.of_forall (hcore i))
      (hch.mem_range _ (hint i s) hsrc) (Eventually.of_forall (hplane i)) (hinjg i s)
      (Eventually.of_forall fun s => hinjg' (σ i) (ρ i s))
  have hvert : ∀ i s, IsVerticalAt o p g' (σ i) (ρ i s) ↔ IsVerticalAt o p g i s := by
    intro i s
    constructor
    · rintro ⟨e, ψ, hch, hsrc, h0⟩
      rw [hcore i s] at hsrc
      exact ⟨e, ψ, hch, hsrc, (hzero e ψ hch i s hsrc).1 h0⟩
    · rintro ⟨e, ψ, hch, hsrc, h0⟩
      exact ⟨e, ψ, hch, by rw [hcore i s]; exact hsrc, (hzero e ψ hch i s hsrc).2 h0⟩
  have hfract : ∀ u : ℝ, Int.fract u = u + ((-⌊u⌋ : ℤ) : ℝ) := fun u => by
    rw [Int.fract]
    push_cast
    ring
  have hvertf : ∀ i s,
      IsVerticalAt o p g' (σ i) (Int.fract (ρ i s)) ↔ IsVerticalAt o p g i s := by
    intro i s
    rw [hfract, isVerticalAt_add_intCast (σ i) (hper' (σ i))]
    exact hvert i s
  refine Finset.sum_bij (fun x _ => (σ x.1, Int.fract (ρ x.1 x.2))) ?_ ?_ ?_ ?_
  · -- the map goes into the vertical points of `g'`
    intro x hx
    have hx' := (hV x).1 hx
    exact (hV' _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hvertf x.1 x.2).2 hx'.2⟩
  · -- it is injective
    rintro ⟨i₁, s₁⟩ hx₁ ⟨i₂, s₂⟩ hx₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hσ, hf⟩ := heq
    have hi : i₁ = i₂ := σ.injective hσ
    subst hi
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hf
    obtain ⟨c, hc, hshiftc⟩ := hshift i₁
    have key : ∃ m : ℤ, ρ i₁ (s₂ + m) = ρ i₁ s₁ := by
      rcases hc with rfl | rfl
      · exact ⟨z, by rw [apply_add_intCast_of_apply_add_one hshiftc]; linarith⟩
      · exact ⟨-z, by rw [apply_add_intCast_of_apply_add_one hshiftc]; push_cast; linarith⟩
    obtain ⟨m, hm⟩ := key
    have h12 : s₂ + m = s₁ := injective_of_deriv_ne_zero (hrd i₁) (hr' i₁) hm
    have hs₁ := ((hV _).1 hx₁).1
    have hs₂ := ((hV _).1 hx₂).1
    have hm0 : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [hs₁.2, hs₂.1]
      have h4 : (-1 : ℝ) < m := by linarith [hs₁.1, hs₂.2]
      have h5 : m < 1 := by exact_mod_cast h3
      have h6 : -1 < m := by exact_mod_cast h4
      omega
    rw [hm0] at h12
    simp only [Int.cast_zero, add_zero] at h12
    rw [h12]
  · -- it is surjective
    rintro ⟨j, u⟩ hy
    have hy' := (hV' _).1 hy
    have hσi : σ (σ.symm j) = j := σ.apply_symm_apply j
    obtain ⟨c, hc, hshiftc⟩ := hshift (σ.symm j)
    have hcne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    obtain ⟨s₁, hs₁⟩ := surjective_of_apply_add_one (hρ (σ.symm j)).1.continuous hcne hshiftc u
    have hρs : ρ (σ.symm j) (Int.fract s₁) = u + ((-⌊s₁⌋ : ℤ) : ℝ) * c := by
      rw [hfract, apply_add_intCast_of_apply_add_one hshiftc, hs₁]
    have hz : ∃ z : ℤ, ρ (σ.symm j) (Int.fract s₁) = u + z := by
      rcases hc with rfl | rfl
      · exact ⟨-⌊s₁⌋, by rw [hρs]; ring⟩
      · exact ⟨⌊s₁⌋, by rw [hρs]; push_cast; ring⟩
    obtain ⟨z, hz⟩ := hz
    have hfr : Int.fract (ρ (σ.symm j) (Int.fract s₁)) = u := by
      rw [hz, Int.fract_add_intCast, Int.fract_eq_self.2 hy'.1]
    have hvs : IsVerticalAt o p g (σ.symm j) (Int.fract s₁) := by
      rw [← hvert, hz, isVerticalAt_add_intCast (σ (σ.symm j)) (hper' (σ (σ.symm j))), hσi]
      exact hy'.2
    refine ⟨(σ.symm j, Int.fract s₁),
      (hV _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hvs⟩, ?_⟩
    simp only [hσi, hfr]
  · -- corresponding vertical points have the same sign
    rintro ⟨i, s⟩ hx
    have hx' := (hV _).1 hx
    obtain ⟨e, ψ, hch, hsrc⟩ := hp (g i (s, 0)) (hint i s)
    have hr := hch.mem_range _ (hint i s) hsrc
    obtain ⟨e₁, ψ₁, h₁, hsrc₁, h0₁⟩ := hx'.2
    have h0 : twistDet p e g i s = 0 :=
      h₁.twistDet_eq_zero_of_twistDet_eq_zero hch hsm i (h₁.mem_range _ (hint i s) hsrc₁) hr h0₁
    have hne : deriv (fun s => e (p (g i (s, 0)))) s ≠ 0 :=
      hg.2.1.1 e ψ hch i s (Set.mem_univ _) hsrc
    have hmem' : (σ i, Int.fract (ρ i s)) ∈ V' :=
      (hV' _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hvertf i s).2 hx'.2⟩
    have hsrc' : p (g' (σ i) (Int.fract (ρ i s), 0)) ∈ e.source := by
      rw [hfract, apply_add_int_of_periodic (hper' (σ i)), hcore i s]
      exact hsrc
    rw [hτ (i, s) hx e ψ hch hsrc, hτ' _ hmem' e ψ hch hsrc']
    simp only
    rw [hfract, twistSign_add_intCast (σ i) (hper' (σ i))]
    exact (hch.twistSign_reparam hsm hsm' i (σ i) (Eventually.of_forall (hrd i))
      (Eventually.of_forall (hr' i)) (Eventually.of_forall (hcore i)) hr
      (Eventually.of_forall (hplane i)) (hinjg i s)
      (Eventually.of_forall fun s => hinjg' (σ i) (ρ i s)) h0 hne).symm

omit [IsManifold I ∞ M] in
/-- A family of maps of the strip has the same framing as itself. -/
theorem SameFraming.refl {n : ℕ} (g : Fin n → ℝ × ℝ → M) : SameFraming I g g :=
  ⟨Equiv.refl _, fun _ => id, fun _ => ⟨contDiff_id, fun s => by simp, Or.inl fun _ => rfl,
    fun _ => ⟨rfl, rfl⟩⟩⟩

/-- A regular band germ has at most one half-twist number. -/
theorem IsHalfTwistNumber.unique {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsRegularGerm o p g) {k k' : ℤ}
    (hk : IsHalfTwistNumber o p g k) (hk' : IsHalfTwistNumber o p g k') : k = k' :=
  (SameFraming.refl g).isHalfTwistNumber_eq hp hg hg hk hk'

/-- A half-twist number of a regular band germ is a half-twist number of every regular band germ
with the same framing. -/
theorem SameFraming.isHalfTwistNumber {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}
    (h : SameFraming I g g') (hg : IsRegularGerm o p g) (hg' : IsRegularGerm o p g') {k : ℤ}
    (hk : IsHalfTwistNumber o p g k) : IsHalfTwistNumber o p g' k := by
  obtain ⟨k', hk'⟩ := hg'.exists_isHalfTwistNumber_of_isFibred hp
  rwa [h.isHalfTwistNumber_eq hp hg hg' hk hk']

end Skein.Fibred
