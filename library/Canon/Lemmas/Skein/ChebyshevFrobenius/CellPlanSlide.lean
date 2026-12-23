/-
The slide lemmas for a strip of a triangular cell, in the coordinates of the cube.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.SlideLeft

/-!
# Sliding a strip of a triangular cell, in the coordinates of the cube

Let `S` be a strip of the cell of a triangular chart `Γ = (x, y, z) ↦ (R (x, y), G (x, y, z))`
and let `σ = Γ ∘ S` be the same strand in the coordinates of the cube.  On the core the
differential of the plan `R` of the chart sends the plan velocity and the plan of the transverse
derivative of `S` to those of `σ` (`Skein.KCF.triangularChart_plan_deriv_core`,
`Skein.KCF.triangularChart_plan_transverse`), and `Γ` keeps the order of the heights over a point
of the plan.  So the hypotheses of the slide lemmas for `S` are hypotheses on `σ`:

* `Skein.KCF.IsPlanStrand.stripIsotopic_flat`: the strip of a strand with a good plan is joined
  to the flat strip of the cell;
* `Skein.KCF.stripIsotopic_slide_of_plan`: the lift-and-slide lemma, for a strand whose plan has
  double points, with the heading of the core given through the differential of `R` and the
  heights at the double points compared in the cube.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery Skein.StripSlide

variable {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {σ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### Two vectors of the plane -/

/-- The differential of a map of the plane at a vector, from its values at the two vectors of
the basis. -/
theorem fderiv_plane_apply (R : ℝ × ℝ → ℝ × ℝ) (w : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ R w (a, b) = a • fderiv ℝ R w (1, 0) + b • fderiv ℝ R w (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- Two vectors of the plane with a nonzero determinant are linearly independent. -/
theorem eq_zero_of_plane_det_ne_zero {A B : ℝ × ℝ} (h : A.1 * B.2 - A.2 * B.1 ≠ 0) {a b : ℝ}
    (h0 : a • A + b • B = 0) : a = 0 ∧ b = 0 := by
  have h1 : a * A.1 + b * B.1 = 0 := by simpa using congrArg Prod.fst h0
  have h2 : a * A.2 + b * B.2 = 0 := by simpa using congrArg Prod.snd h0
  constructor
  · have : a * (A.1 * B.2 - A.2 * B.1) = 0 := by linear_combination B.2 * h1 - B.1 * h2
    exact (mul_eq_zero.1 this).resolve_right h
  · have : b * (A.1 * B.2 - A.2 * B.1) = 0 := by linear_combination A.1 * h2 - A.2 * h1
    exact (mul_eq_zero.1 this).resolve_right h

/-! ### The plan of a strip of the cell and of its image in the cube -/

/-- If the chart sends the strip `S` to the strand `σ` on the rectangle `[-3, 3] × [-1, 1]`, it
does so near every point `(t, 0)` of the core with `|t| < 3`. -/
theorem eventually_triangularChart_eq
    (hΓ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, triangularChart R G (S (t, s)) = σ (t, s))
    {t : ℝ} (ht : |t| < 3) : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q := by
  have hopen : IsOpen (Ioo (-3 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [hopen.mem_nhds
    (show (t, (0 : ℝ)) ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 1 from
      ⟨abs_lt.1 ht, by norm_num, by norm_num⟩)] with q hq
  exact hΓ q.1 (Ioo_subset_Icc_self hq.1) q.2 (Ioo_subset_Icc_self hq.2)

/-- The plan velocity of the core of the strand `σ = Γ ∘ S` is the image, under the differential
of the plan of the chart, of the plan velocity of the core of the strip `S` of the cell. -/
theorem triangularChart_plan_deriv_core (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) {t : ℝ}
    (hev : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q) :
    (deriv (fun τ => σ (τ, 0) 0) t, deriv (fun τ => σ (τ, 0) 1) t) =
      fderiv ℝ R (S (t, 0) 0, S (t, 0) 1)
        (deriv (fun τ => S (τ, 0) 0) t, deriv (fun τ => S (τ, 0) 1) t) := by
  have hd : ∀ k, HasDerivAt (fun τ => S (τ, 0) k) (deriv (fun τ => S (τ, 0) k) t) t := fun k =>
    ((contDiff_core_coord hS k).differentiable (by simp) t).hasDerivAt
  have hw := (hd 0).prodMk (hd 1)
  have hRw := (hR.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hw
  have hev' : ∀ᶠ τ in 𝓝 t, triangularChart R G (S (τ, 0)) = σ (τ, 0) :=
    (Continuous.tendsto (by fun_prop : Continuous fun τ : ℝ => (τ, (0 : ℝ))) t).eventually hev
  have h0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    hRw).congr_of_eventuallyEq (f₁ := fun τ => σ (τ, 0) 0)
      (hev'.mono fun τ hτ => (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hτ).symm)
  have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    hRw).congr_of_eventuallyEq (f₁ := fun τ => σ (τ, 0) 1)
      (hev'.mono fun τ hτ => (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hτ).symm)
  exact Prod.ext h0.deriv h1.deriv

/-- The plan of the transverse derivative of the strand `σ = Γ ∘ S` along its core is the image,
under the differential of the plan of the chart, of that of the strip `S` of the cell. -/
theorem triangularChart_plan_transverse (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (t, 0))
    (hev : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q) :
    (fderiv ℝ σ (t, 0) (0, 1) 0, fderiv ℝ σ (t, 0) (0, 1) 1) =
      fderiv ℝ R (S (t, 0) 0, S (t, 0) 1)
        (fderiv ℝ S (t, 0) (0, 1) 0, fderiv ℝ S (t, 0) (0, 1) 1) := by
  have hd := hasDerivAt_snd_coord (hS.differentiable (by simp) (t, 0))
  have hw := (hd 0).prodMk (hd 1)
  have hRw := (hR.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hw
  have hev' : ∀ᶠ y in 𝓝 (0 : ℝ), triangularChart R G (S (t, y)) = σ (t, y) :=
    (Continuous.tendsto (by fun_prop : Continuous fun y : ℝ => (t, y)) 0).eventually hev
  have hσd := hasDerivAt_snd_coord hσ
  have h0 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    hRw).congr_of_eventuallyEq (f₁ := fun y => σ (t, y) 0)
      (hev'.mono fun y hy =>
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hy).symm)).unique (hσd 0)
  have h1 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    hRw).congr_of_eventuallyEq (f₁ := fun y => σ (t, y) 1)
      (hev'.mono fun y hy =>
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hy).symm)).unique (hσd 1)
  exact Prod.ext h0.symm h1.symm

/-- If the transverse direction of the strand `σ = Γ ∘ S` is on the left of its core in the plan
of the cube, the transverse direction of the strip `S` is on the left of its core in the plan of
the cell. -/
theorem triangularChart_plan_left (hR : ContDiff ℝ ∞ R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1) (hS : ContDiff ℝ ∞ S) {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (t, 0))
    (hev : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q)
    (hleft : 0 < deriv (fun τ => σ (τ, 0) 0) t * fderiv ℝ σ (t, 0) (0, 1) 1 -
      deriv (fun τ => σ (τ, 0) 1) t * fderiv ℝ σ (t, 0) (0, 1) 0) :
    0 < deriv (fun τ => S (τ, 0) 0) t * fderiv ℝ S (t, 0) (0, 1) 1 -
      deriv (fun τ => S (τ, 0) 1) t * fderiv ℝ S (t, 0) (0, 1) 0 := by
  have hv := triangularChart_plan_deriv_core hR hS hev
  have hn := triangularChart_plan_transverse hR hS hσ hev
  rw [fderiv_plane_apply] at hv hn
  have hD := hRdet (S (t, 0) 0, S (t, 0) 1)
  have v0 := congrArg Prod.fst hv
  have v1 := congrArg Prod.snd hv
  have n0 := congrArg Prod.fst hn
  have n1 := congrArg Prod.snd hn
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at v0 v1 n0 n1
  rw [v0, v1, n0, n1] at hleft
  refine (mul_pos_iff_of_pos_left hD).1 ?_
  linarith [hleft, (show ∀ a b c d x y u w : ℝ, (x * a + y * c) * (u * b + w * d) -
      (x * b + y * d) * (u * a + w * c) = (a * d - b * c) * (x * w - y * u) from
        fun a b c d x y u w => by ring)
    (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).1 (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).2
    (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).1 (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).2
    (deriv (fun τ => S (τ, 0) 0) t) (deriv (fun τ => S (τ, 0) 1) t)
    (fderiv ℝ S (t, 0) (0, 1) 0) (fderiv ℝ S (t, 0) (0, 1) 1)]

/-- If the core of the strand `σ = Γ ∘ S` is never against the first axis of the cell in the
plan of the cube, the first coordinate of the core of the strip `S` increases or its second
coordinate has a nonzero derivative. -/
theorem triangularChart_plan_vel (hR : ContDiff ℝ ∞ R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1) (hS : ContDiff ℝ ∞ S) {t : ℝ}
    (hev : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q)
    (hvel : ∀ q : ℝ × ℝ, R q = (σ (t, 0) 0, σ (t, 0) 1) →
      0 < deriv (fun τ => σ (τ, 0) 0) t * (fderiv ℝ R q (0, 1)).2 -
          deriv (fun τ => σ (τ, 0) 1) t * (fderiv ℝ R q (0, 1)).1 ∨
        (fderiv ℝ R q (1, 0)).1 * deriv (fun τ => σ (τ, 0) 1) t -
          (fderiv ℝ R q (1, 0)).2 * deriv (fun τ => σ (τ, 0) 0) t ≠ 0) :
    0 < deriv (fun τ => S (τ, 0) 0) t ∨ deriv (fun τ => S (τ, 0) 1) t ≠ 0 := by
  have hv := triangularChart_plan_deriv_core hR hS hev
  rw [fderiv_plane_apply] at hv
  have hD := hRdet (S (t, 0) 0, S (t, 0) 1)
  have v0 := congrArg Prod.fst hv
  have v1 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at v0 v1
  have hplan : R (S (t, 0) 0, S (t, 0) 1) = (σ (t, 0) 0, σ (t, 0) 1) := by
    rw [← hev.self_of_nhds]
    rfl
  rcases hvel _ hplan with h | h
  · left
    rw [v0, v1] at h
    refine (mul_pos_iff_of_pos_left hD).1 ?_
    linarith [h]
  · right
    rw [v0, v1] at h
    intro h0
    apply h
    rw [h0]
    ring

/-! ### The flat ends of a strip -/

/-- Beyond `|t| = 2` the core of a strip runs along the first axis at unit speed. -/
theorem deriv_core_of_flat (hflat : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t : ℝ}
    (ht : 2 < |t|) :
    deriv (fun τ => S (τ, 0) 0) t = 1 ∧ deriv (fun τ => S (τ, 0) 1) t = 0 := by
  have h0 : (fun τ => S (τ, 0) 0) =ᶠ[𝓝 t] fun τ => τ := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with τ hτ
    rw [hflat τ 0 hτ.le]
    rfl
  have h1 : (fun τ => S (τ, 0) 1) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with τ hτ
    rw [hflat τ 0 hτ.le]
    simp
  exact ⟨by rw [h0.deriv_eq, deriv_id''], by rw [h1.deriv_eq, deriv_const]⟩

/-- Where a strip is flat, its transverse derivative along the core is a quarter of the second
vector of the basis, in the plan. -/
theorem plan_transverse_of_flat (hS : ContDiff ℝ ∞ S)
    (hflat : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t : ℝ} (ht : 2 ≤ |t|) :
    fderiv ℝ S (t, 0) (0, 1) 0 = 0 ∧ fderiv ℝ S (t, 0) (0, 1) 1 = 1 / 4 := by
  have hd := hasDerivAt_snd_coord (hS.differentiable (by simp) (t, 0))
  constructor
  · have hfun : (fun y => S (t, y) 0) = fun _ => t := funext fun y => by
      rw [hflat t y ht]
      rfl
    have h0 := hd 0
    rw [hfun] at h0
    exact h0.unique (hasDerivAt_const _ _)
  · have hfun : (fun y => S (t, y) 1) = fun y => y / 4 := funext fun y => by
      rw [hflat t y ht]
      rfl
    have h1 := hd 1
    rw [hfun] at h1
    exact h1.unique ((hasDerivAt_id _).div_const 4)

/-! ### The slide lemmas in the coordinates of the cube -/

/-- **The strip of a strand with a good plan is joined to the flat strip.**  Let `S` be a strip
of the cell of a triangular chart over an immersion `R` of the plane, which the chart sends to
the strand `σ` on the rectangle `[-3, 3] × [-1, 1]`.  If `σ` has a good plan, `S` is joined to
the flat strip of the cell. -/
theorem IsPlanStrand.stripIsotopic_flat (hR : ContDiff ℝ ∞ R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    {δ : ℝ} (hσ : IsPlanStrand R G σ δ) {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ)
    (hΓ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R G (S (t, s)) = σ (t, s)) :
    StripIsotopic S ℓ (fun q => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ := by
  have hev : ∀ t, |t| ≤ 2 → ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q :=
    fun t ht => eventually_triangularChart_eq hΓ (ht.trans_lt (by norm_num))
  refine stripIsotopic_flat_of_plan ℓ hS.contDiff hS.flat (fun t => ?_) (fun t => ?_)
    (fun t ht => hS.mem t ht 0 (by simp)) fun t₁ h₁ t₂ h₂ e0 e1 => ?_
  · rcases le_or_gt |t| 2 with h2 | h2
    · exact triangularChart_plan_vel hR hRdet hS.contDiff (hev t h2) (hσ.vel t (abs_le.1 h2))
    · left
      rw [(deriv_core_of_flat hS.flat h2).1]
      exact one_pos
  · rcases le_or_gt |t| 2 with h2 | h2
    · exact triangularChart_plan_left hR hRdet hS.contDiff
        (hσ.contDiff.differentiable (by simp) _) (hev t h2) (hσ.left t (abs_le.1 h2))
    · rw [(deriv_core_of_flat hS.flat h2).1, (deriv_core_of_flat hS.flat h2).2,
        (plan_transverse_of_flat hS.contDiff hS.flat h2.le).1,
        (plan_transverse_of_flat hS.contDiff hS.flat h2.le).2]
      norm_num
  · have hp : ∀ t ∈ Icc (-3 : ℝ) 3, (σ (t, 0) 0, σ (t, 0) 1) = R (S (t, 0) 0, S (t, 0) 1) :=
      fun t ht => by
        rw [← hΓ t ht 0 (by simp)]
        rfl
    have h12 : (σ (t₁, 0) 0, σ (t₁, 0) 1) = (σ (t₂, 0) 0, σ (t₂, 0) 1) := by
      rw [hp t₁ h₁, hp t₂ h₂, e0, e1]
    exact hσ.plan_inj t₁ h₁ t₂ h₂ (congrArg Prod.fst h12) (congrArg Prod.snd h12)

/-- **The lift-and-slide lemma in the coordinates of the cube.**  Let `S` be a strip of the cell
of a triangular chart over an immersion `R` of the plane, with a height `G` which increases
along the third axis, and let the chart send `S` to the smooth strand `σ` on the rectangle
`[-3, 3] × [-1, 1]`.  Suppose that for `|t| ≤ 2` the plan velocity of the core of `σ` is the
image, under the differential of `R` at the point of the plan of the cell over which the core
passes, of `v (cos (ψ t), sin (ψ t))` with `v > 0`, for a smooth angle `ψ` with `cos (ψ t) = 1`
for `2 < |t|`; that the plan of the transverse derivative of `σ` is on the left of its core; and
that at the double points of the plan of the core of `σ` the second passage differs in height
from the first, in the cube, by a quantity of the sign of `e = ±1`.  Then for every smooth angle
`θ` with `θ = e ψ` for `2 ≤ |t|`, the strip `S` is joined to the straight strip of the cell
twisted by `θ`. -/
theorem stripIsotopic_slide_of_plan (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1)) (hσ : ContDiff ℝ ∞ σ)
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hΓ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R G (S (t, s)) = σ (t, s))
    {ψ θ : ℝ → ℝ} {e : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) (he : e = 1 ∨ e = -1)
    (hθe : ∀ t, 2 ≤ |t| → θ t = e * ψ t) (hψ1 : ∀ t, 2 < |t| → Real.cos (ψ t) = 1)
    (hvel : ∀ t ∈ Icc (-2 : ℝ) 2, ∃ v, 0 < v ∧ ∀ q : ℝ × ℝ, R q = (σ (t, 0) 0, σ (t, 0) 1) →
      (deriv (fun τ => σ (τ, 0) 0) t, deriv (fun τ => σ (τ, 0) 1) t) =
        fderiv ℝ R q (v * Real.cos (ψ t), v * Real.sin (ψ t)))
    (hleft : ∀ t ∈ Icc (-2 : ℝ) 2,
      0 < deriv (fun τ => σ (τ, 0) 0) t * fderiv ℝ σ (t, 0) (0, 1) 1 -
        deriv (fun τ => σ (τ, 0) 1) t * fderiv ℝ σ (t, 0) (0, 1) 0)
    (hcross : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
      σ (t₁, 0) 0 = σ (t₂, 0) 0 → σ (t₁, 0) 1 = σ (t₂, 0) 1 →
      0 < e * (σ (t₂, 0) 2 - σ (t₁, 0) 2)) :
    StripIsotopic S ℓ
      (fun q => !₂[q.1, q.2 / 4 * Real.cos (θ q.1), q.2 / 4 * Real.sin (θ q.1)]) ℓ := by
  have hev : ∀ t, |t| ≤ 2 → ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q :=
    fun t ht => eventually_triangularChart_eq hΓ (ht.trans_lt (by norm_num))
  have hp : ∀ t ∈ Icc (-3 : ℝ) 3, (σ (t, 0) 0, σ (t, 0) 1) = R (S (t, 0) 0, S (t, 0) 1) :=
    fun t ht => by
      rw [← hΓ t ht 0 (by simp)]
      rfl
  -- the height of the strand in the cube, from the height of the strip in the cell
  have hz : ∀ t ∈ Icc (-3 : ℝ) 3, σ (t, 0) 2 = G !₂[S (t, 0) 0, S (t, 0) 1, S (t, 0) 2] :=
    fun t ht => by
      have e3 : (!₂[S (t, 0) 0, S (t, 0) 1, S (t, 0) 2] : EuclideanSpace ℝ (Fin 3)) = S (t, 0) := by
        ext i
        fin_cases i <;> rfl
      rw [e3, ← hΓ t ht 0 (by simp)]
      rfl
  refine stripIsotopic_slide' ℓ hS.contDiff hψ hθ he hS.flat hθe (fun t => ?_) (fun t => ?_)
    (fun t ht => hS.mem t ht 0 (by simp)) fun t₁ h₁ t₂ h₂ h12 e0 e1 => ?_
  · rcases le_or_gt |t| 2 with h2 | h2
    · obtain ⟨v, hv, h⟩ := hvel t (abs_le.1 h2)
      refine ⟨v, hv, ?_⟩
      have h1 := (triangularChart_plan_deriv_core hR hS.contDiff (hev t h2)).symm.trans
        (h _ (hp t ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩).symm)
      rw [fderiv_plane_apply R _ (deriv (fun τ => S (τ, 0) 0) t) (deriv (fun τ => S (τ, 0) 1) t),
        fderiv_plane_apply R _ (v * Real.cos (ψ t)) (v * Real.sin (ψ t)), ← sub_eq_zero,
        add_sub_add_comm, ← sub_smul, ← sub_smul] at h1
      obtain ⟨a0, a1⟩ := eq_zero_of_plane_det_ne_zero (hRdet (S (t, 0) 0, S (t, 0) 1)).ne' h1
      exact ⟨sub_eq_zero.1 a0, sub_eq_zero.1 a1⟩
    · have hc := hψ1 t h2
      have hs : Real.sin (ψ t) = 0 := by
        have := Real.sin_sq_add_cos_sq (ψ t)
        rw [hc] at this
        nlinarith
      exact ⟨1, one_pos, by rw [(deriv_core_of_flat hS.flat h2).1, hc, mul_one],
        by rw [(deriv_core_of_flat hS.flat h2).2, hs, mul_zero]⟩
  · rcases le_or_gt |t| 2 with h2 | h2
    · exact triangularChart_plan_left hR hRdet hS.contDiff (hσ.differentiable (by simp) _)
        (hev t h2) (hleft t (abs_le.1 h2))
    · rw [(deriv_core_of_flat hS.flat h2).1, (deriv_core_of_flat hS.flat h2).2,
        (plan_transverse_of_flat hS.contDiff hS.flat h2.le).1,
        (plan_transverse_of_flat hS.contDiff hS.flat h2.le).2]
      norm_num
  · have hplan : (σ (t₁, 0) 0, σ (t₁, 0) 1) = (σ (t₂, 0) 0, σ (t₂, 0) 1) := by
      rw [hp t₁ h₁, hp t₂ h₂, e0, e1]
    have hc := hcross t₁ h₁ t₂ h₂ h12 (congrArg Prod.fst hplan) (congrArg Prod.snd hplan)
    rw [hz t₁ h₁, hz t₂ h₂, e0, e1] at hc
    have hmono := strictMono_height hG hGz (S (t₂, 0) 0) (S (t₂, 0) 1)
    rcases he with rfl | rfl
    · rw [one_mul, sub_pos] at hc
      rw [one_mul, sub_pos]
      exact hmono.lt_iff_lt.1 hc
    · have hc' : G !₂[S (t₂, 0) 0, S (t₂, 0) 1, S (t₂, 0) 2] <
          G !₂[S (t₂, 0) 0, S (t₂, 0) 1, S (t₁, 0) 2] := by linarith
      have := hmono.lt_iff_lt.1 hc'
      linarith

end Skein.KCF
