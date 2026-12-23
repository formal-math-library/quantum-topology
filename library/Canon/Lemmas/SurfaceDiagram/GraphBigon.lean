/-
Link diagrams on a surface: the second Reidemeister move for two graphs in a window of a chart.
-/
import Canon.Lemmas.SurfaceDiagram.GraphIsotopy
import Canon.Lemmas.SurfaceDiagram.Bigon
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# The second Reidemeister move for two graphs

In a window of smooth plane coordinates of a surface let a link diagram be the union of the
graphs of two functions which cross exactly twice, transversally, the same strand being over at
both crossings.  Then the diagram has the same class as the diagram in which the two graphs are
replaced by two disjoint graphs with the same ends.

The proof first makes room: a product change of coordinates, the identity near the two graphs
between and around the crossings, stretches the window so far that the construction below fits
into it.  Then it changes the coordinates so that the two crossing graphs become the cross of the
model bigon: the first coordinate by an affine map, the second coordinate, on each vertical line,
by an affine map whose scale is the ratio of the difference of the two functions to the gap
function of the model, a smooth function by division of smooth functions.  The model gives the
diagram in which the cross is replaced by the pass; in the original coordinates the pass is a
pair of disjoint graphs, isotopic to any other pair of disjoint graphs with the same ends.

## Main definitions

* `Skein.SurfaceDiagram.fibreScale`: the change of coordinates
  `(x, y) ↦ (κ (x - c), (y - m x) / v x)` of the plane.
* `Skein.SurfaceDiagram.planeProd`: the change of coordinates `(x, y) ↦ (a x, b y)` of the plane.

## Main results

* `SmoothReparam.exists_homeomorph_eq_shift`: an increasing diffeomorphism of the line which is
  the identity on a segment and a shift outwards off a larger segment.
* `Skein.SurfaceDiagram.exists_bigon_ratio`: the ratio of the difference of two crossing graphs
  to the gap function of the model.
* `Skein.SurfaceDiagram.deriv_mul_deriv_neg_of_zeros`: the derivatives of a function at two
  consecutive simple zeros have opposite signs.
* `Skein.LoopSkein.mk_eq_of_graphs`: the second Reidemeister move for two graphs in a window.
* `Skein.LoopSkein.mk_eq_of_graphs_of_over`: the same with the marks of the two crossings given
  through the slopes of the two graphs and the choice of the upper graph.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SmoothReparam

/-- A smooth increasing reparametrisation of the line which is the identity on a segment
`[u₁, u₂]`, the shift by `-S` to the left of a point `p < u₁` and the shift by `S` to the right
of a point `p' > u₂`, for `0 ≤ S`: it stretches the segment `[p, p']` onto `[p - S, p' + S]`
without moving `[u₁, u₂]`.  Its inverse is smooth as well. -/
theorem exists_homeomorph_eq_shift {p u₁ u₂ p' S : ℝ} (h₁ : p < u₁) (h₂ : u₁ ≤ u₂)
    (h₃ : u₂ < p') (hS : 0 ≤ S) :
    ∃ θ : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧ StrictMono θ ∧
      (∀ t, u₁ ≤ t → t ≤ u₂ → θ t = t) ∧ (∀ t, t ≤ p → θ t = t - S) ∧
      ∀ t, p' ≤ t → θ t = t + S := by
  -- the shift by `-S` to the left of `p`, the identity to the right of `u₁`
  obtain ⟨φ, hφ, hφd, hφa, hφb⟩ := exists_contDiff_deriv_pos_eq_affine (a := p) (b := u₁)
    (α₀ := 1) (β₀ := -S) (α₁ := 1) (β₁ := 0) h₁ one_pos one_pos (by linarith)
  -- the identity to the left of `u₂`, the shift by `S` to the right of `p'`
  obtain ⟨ψ, hψ, hψd, hψa, hψb⟩ := exists_contDiff_deriv_pos_eq_affine (a := u₂) (b := p')
    (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := S) h₃ one_pos one_pos (by linarith)
  have hθ : ContDiff ℝ ∞ (ψ ∘ φ) := hψ.comp hφ
  have hd : ∀ t, 0 < deriv (ψ ∘ φ) t := fun t => by
    have h1 : DifferentiableAt ℝ ψ (φ t) := (hψ.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ φ t := (hφ.differentiable (by simp)).differentiableAt
    rw [deriv_comp t h1 h2]
    exact mul_pos (hψd _) (hφd t)
  have hmid : ∀ t, u₁ ≤ t → t ≤ u₂ → (ψ ∘ φ) t = t := fun t h1 h2 => by
    have h3 : φ t = t := by rw [hφb t h1]; ring
    rw [Function.comp_apply, h3, hψa t h2]
    ring
  have hlo : ∀ t, t ≤ p → (ψ ∘ φ) t = t - S := fun t h1 => by
    have h3 : φ t = t - S := by rw [hφa t h1]; ring
    rw [Function.comp_apply, h3, hψa _ (by linarith)]
    ring
  have hhi : ∀ t, p' ≤ t → (ψ ∘ φ) t = t + S := fun t h1 => by
    have h3 : φ t = t := by rw [hφb t (by linarith)]; ring
    rw [Function.comp_apply, h3, hψb t h1]
    ring
  have htop : Filter.Tendsto (ψ ∘ φ) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_eq_affine (α := 1) (β := S) (b := p') one_pos fun t ht => by
      rw [hhi t ht]
      ring
  have hbot : Filter.Tendsto (ψ ∘ φ) Filter.atBot Filter.atBot :=
    tendsto_atBot_of_eq_affine (α := 1) (β := -S) (a := p) one_pos fun t ht => by
      rw [hlo t ht]
      ring
  exact ⟨homeomorph (ψ ∘ φ) hθ hd htop hbot, hθ, contDiff_homeomorph_symm hθ hd htop hbot,
    strictMono_of_deriv_pos hd, hmid, hlo, hhi⟩

/-- A strictly increasing function which moves the two ends of the segment `[c - ρ, c + ρ]`
outwards by `S` carries exactly the points of this segment into `[c - ρ - S, c + ρ + S]`. -/
theorem abs_apply_sub_le_iff {θ : ℝ → ℝ} (hθ : StrictMono θ) {c ρ S : ℝ}
    (hlo : θ (c - ρ) = c - ρ - S) (hhi : θ (c + ρ) = c + ρ + S) (t : ℝ) :
    |θ t - c| ≤ ρ + S ↔ |t - c| ≤ ρ := by
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : θ (c - ρ) ≤ θ t := by rw [hlo]; linarith
    have h4 : θ t ≤ θ (c + ρ) := by rw [hhi]; linarith
    exact ⟨by linarith [hθ.le_iff_le.1 h3], by linarith [hθ.le_iff_le.1 h4]⟩
  · rintro ⟨h1, h2⟩
    have h3 : θ (c - ρ) ≤ θ t := hθ.monotone (by linarith)
    have h4 : θ t ≤ θ (c + ρ) := hθ.monotone (by linarith)
    rw [hlo] at h3
    rw [hhi] at h4
    exact ⟨by linarith, by linarith⟩

/-- A strictly increasing function which moves the two ends of the segment `[c - ρ, c + ρ]`
outwards by `S` carries exactly the points of the open interval `(c - ρ, c + ρ)` into
`(c - ρ - S, c + ρ + S)`. -/
theorem abs_apply_sub_lt_iff {θ : ℝ → ℝ} (hθ : StrictMono θ) {c ρ S : ℝ}
    (hlo : θ (c - ρ) = c - ρ - S) (hhi : θ (c + ρ) = c + ρ + S) (t : ℝ) :
    |θ t - c| < ρ + S ↔ |t - c| < ρ := by
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : θ (c - ρ) < θ t := by rw [hlo]; linarith
    have h4 : θ t < θ (c + ρ) := by rw [hhi]; linarith
    exact ⟨by linarith [hθ.lt_iff_lt.1 h3], by linarith [hθ.lt_iff_lt.1 h4]⟩
  · rintro ⟨h1, h2⟩
    have h3 : θ (c - ρ) < θ t := hθ (by linarith)
    have h4 : θ t < θ (c + ρ) := hθ (by linarith)
    rw [hlo] at h3
    rw [hhi] at h4
    exact ⟨by linarith, by linarith⟩

end SmoothReparam

namespace Skein

namespace SurfaceDiagram

/-! ### A fibrewise affine change of coordinates -/

section FibreScale

variable (c κ : ℝ) (m v : ℝ → ℝ)

/-- The fibrewise affine change of coordinates, as a map, is smooth. -/
theorem contDiff_fibreScale_toFun (hm : ContDiff ℝ ∞ m) (hv : ContDiff ℝ ∞ v)
    (hv0 : ∀ x, v x ≠ 0) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[κ * (z 0 - c), (z 1 - m (z 0)) / v (z 0)] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_const.mul ((contDiff_plane_apply 0).sub contDiff_const)
  · have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => (z 1 - m (z 0)) / v (z 0) :=
      ((contDiff_plane_apply 1).sub (hm.comp (contDiff_plane_apply 0))).div
        (hv.comp (contDiff_plane_apply 0)) fun z => hv0 _
    simpa using h1

/-- The inverse of the fibrewise affine change of coordinates, as a map, is smooth. -/
theorem contDiff_fibreScale_invFun (hm : ContDiff ℝ ∞ m) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[c + w 0 / κ, m (c + w 0 / κ) + w 1 * v (c + w 0 / κ)] :
        EuclideanSpace ℝ (Fin 2)) := by
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => c + w 0 / κ :=
    contDiff_const.add ((contDiff_plane_apply 0).div_const κ)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using h0
  · have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
        m (c + w 0 / κ) + w 1 * v (c + w 0 / κ) :=
      (hm.comp h0).add ((contDiff_plane_apply 1).mul (hv.comp h0))
    simpa using h1

/-- The change of coordinates `(x, y) ↦ (κ (x - c), (y - m x) / v x)` of the plane, for smooth
functions `m` and `v` of which the second does not vanish: affine in the first coordinate, and
affine in the second coordinate on each vertical line. -/
def fibreScale (hκ : κ ≠ 0) (hm : ContDiff ℝ ∞ m) (hv : ContDiff ℝ ∞ v) (hv0 : ∀ x, v x ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[κ * (z 0 - c), (z 1 - m (z 0)) / v (z 0)]
  invFun w := !₂[c + w 0 / κ, m (c + w 0 / κ) + w 1 * v (c + w 0 / κ)]
  left_inv z := by
    have h1 : c + κ * (z 0 - c) / κ = z 0 := by
      rw [mul_div_cancel_left₀ _ hκ]
      ring
    ext i
    fin_cases i
    · simpa using h1
    · simp [h1, div_mul_cancel₀ _ (hv0 (z 0))]
  right_inv w := by
    ext i
    fin_cases i
    · simp [mul_div_cancel₀ _ hκ]
    · simp [mul_div_cancel_right₀ _ (hv0 (c + w 0 / κ))]
  continuous_toFun := (contDiff_fibreScale_toFun c κ m v hm hv hv0).continuous
  continuous_invFun := (contDiff_fibreScale_invFun c κ m v hm hv).continuous

variable {c κ m v} (hκ : κ ≠ 0) (hm : ContDiff ℝ ∞ m) (hv : ContDiff ℝ ∞ v) (hv0 : ∀ x, v x ≠ 0)

/-- The fibrewise affine change of coordinates in coordinates. -/
theorem fibreScale_apply (z : EuclideanSpace ℝ (Fin 2)) :
    fibreScale c κ m v hκ hm hv hv0 z = !₂[κ * (z 0 - c), (z 1 - m (z 0)) / v (z 0)] :=
  rfl

/-- The inverse of the fibrewise affine change of coordinates in coordinates. -/
theorem fibreScale_symm_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (fibreScale c κ m v hκ hm hv hv0).symm w =
      !₂[c + w 0 / κ, m (c + w 0 / κ) + w 1 * v (c + w 0 / κ)] :=
  rfl

/-- The fibrewise affine change of coordinates is smooth. -/
theorem contDiff_fibreScale : ContDiff ℝ ∞ (fibreScale c κ m v hκ hm hv hv0) :=
  contDiff_fibreScale_toFun c κ m v hm hv hv0

/-- The inverse of the fibrewise affine change of coordinates is smooth. -/
theorem contDiff_fibreScale_symm : ContDiff ℝ ∞ (fibreScale c κ m v hκ hm hv hv0).symm :=
  contDiff_fibreScale_invFun c κ m v hm hv

end FibreScale

/-! ### A product change of coordinates -/

section PlaneProd

variable (a b : ℝ ≃ₜ ℝ)

/-- The product `(x, y) ↦ (a x, b y)` of two homeomorphisms of the line, as a homeomorphism of
the plane. -/
def planeProd : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[a (z 0), b (z 1)]
  invFun w := !₂[a.symm (w 0), b.symm (w 1)]
  left_inv z := by
    ext i
    fin_cases i <;> simp
  right_inv w := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

variable {a b}

/-- The product of two homeomorphisms of the line in coordinates. -/
theorem planeProd_apply (z : EuclideanSpace ℝ (Fin 2)) :
    planeProd a b z = !₂[a (z 0), b (z 1)] :=
  rfl

/-- The inverse of the product of two homeomorphisms of the line in coordinates. -/
theorem planeProd_symm_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (planeProd a b).symm w = !₂[a.symm (w 0), b.symm (w 1)] :=
  rfl

/-- The product of two smooth homeomorphisms of the line is smooth. -/
theorem contDiff_planeProd (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (planeProd a b) := by
  have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[a (z 0), b (z 1)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · have h0 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => a (z 0) :=
        ha.comp (contDiff_plane_apply 0)
      simpa using h0
    · have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => b (z 1) :=
        hb.comp (contDiff_plane_apply 1)
      simpa using h1
  exact h

/-- The inverse of the product of two homeomorphisms of the line with smooth inverses is
smooth. -/
theorem contDiff_planeProd_symm (ha : ContDiff ℝ ∞ a.symm) (hb : ContDiff ℝ ∞ b.symm) :
    ContDiff ℝ ∞ (planeProd a b).symm :=
  contDiff_planeProd (a := a.symm) (b := b.symm) ha hb

end PlaneProd


/-! ### The ratio of the difference of two crossing graphs to the gap function of the model -/

section Ratio

variable {x₁ x₂ c κ : ℝ}

/-- In an affine parameter that takes the values `-6` and `6` at `x₁` and `x₂`, the gap function
of the model vanishes exactly at `x₁` and at `x₂`. -/
theorem bigonGap_affine_eq_zero_iff (hκ : 0 < κ) (hk₁ : κ * (x₁ - c) = -6)
    (hk₂ : κ * (x₂ - c) = 6) {x : ℝ} :
    bigonGap (κ * (x - c)) = 0 ↔ x = x₁ ∨ x = x₂ := by
  rw [bigonGap_eq_zero_iff, abs_eq (by norm_num : (0 : ℝ) ≤ 6)]
  constructor
  · rintro (h | h)
    · right
      have h1 : κ * (x - x₂) = 0 := by linarith
      have h2 := (mul_eq_zero.1 h1).resolve_left hκ.ne'
      linarith
    · left
      have h1 : κ * (x - x₁) = 0 := by linarith
      have h2 := (mul_eq_zero.1 h1).resolve_left hκ.ne'
      linarith
  · rintro (rfl | rfl)
    · exact Or.inr hk₁
    · exact Or.inl hk₂

/-- The gap function of the model in an affine parameter is smooth. -/
theorem contDiff_bigonGap_affine (c κ : ℝ) : ContDiff ℝ ∞ fun x : ℝ => bigonGap (κ * (x - c)) :=
  contDiff_bigonGap.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The derivative of the gap function of the model in an affine parameter at the point of
parameter `6`. -/
theorem hasDerivAt_bigonGap_affine_right (hk₂ : κ * (x₂ - c) = 6) :
    HasDerivAt (fun x : ℝ => bigonGap (κ * (x - c))) κ x₂ := by
  have h1 : HasDerivAt (fun x : ℝ => κ * (x - c) - 6) κ x₂ := by
    simpa using (((hasDerivAt_id x₂).sub_const c).const_mul κ).sub_const 6
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun x : ℝ => κ * (x - c)) x₂ := by fun_prop
  have h3 : ∀ᶠ x in 𝓝 x₂, (2 : ℝ) < κ * (x - c) :=
    h2.eventually (lt_mem_nhds (by show (2 : ℝ) < κ * (x₂ - c); rw [hk₂]; norm_num))
  filter_upwards [h3] with x hx
  exact bigonGap_of_ge hx.le

/-- The derivative of the gap function of the model in an affine parameter at the point of
parameter `-6`. -/
theorem hasDerivAt_bigonGap_affine_left (hk₁ : κ * (x₁ - c) = -6) :
    HasDerivAt (fun x : ℝ => bigonGap (κ * (x - c))) (-κ) x₁ := by
  have h1 : HasDerivAt (fun x : ℝ => -(κ * (x - c)) - 6) (-κ) x₁ := by
    simpa using ((((hasDerivAt_id x₁).sub_const c).const_mul κ).neg).sub_const 6
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun x : ℝ => κ * (x - c)) x₁ := by fun_prop
  have h3 : ∀ᶠ x in 𝓝 x₁, κ * (x - c) < (-2 : ℝ) :=
    h2.eventually (gt_mem_nhds (by show κ * (x₁ - c) < (-2 : ℝ); rw [hk₁]; norm_num))
  filter_upwards [h3] with x hx
  exact bigonGap_of_le hx.le

/-- **The ratio of the difference of two crossing graphs to the gap function of the model.**
Let two smooth functions on an interval be equal exactly at `x₁` and at `x₂`, with different
derivatives there, the first being the larger at the right end of the interval; let `κ (x - c)`
be the affine parameter that is `-6` at `x₁` and `6` at `x₂`, and let the interval contain the
points of parameter at most `30` in absolute value.  Then the difference of the two functions is
the gap function of the model, in the affine parameter, times a smooth function `ρ` which is
positive on the interval, and `κ ρ ≤ 2 Λ` at the points of parameter at most `30` in absolute
value if `Λ` bounds the difference of the derivatives there. -/
theorem exists_bigon_ratio {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    {a r₁ : ℝ} (hκ : 0 < κ) (hk₁ : κ * (x₁ - c) = -6) (hk₂ : κ * (x₂ - c) = 6)
    (hJ : ∀ x, |κ * (x - c)| ≤ 30 → |x - a| ≤ r₁)
    (hzero : ∀ x, |x - a| ≤ r₁ → (f₁ x = f₂ x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv f₁ x₁ ≠ deriv f₂ x₁) (hd₂ : deriv f₁ x₂ ≠ deriv f₂ x₂)
    {Λ : ℝ} (hΛ : ∀ x, |κ * (x - c)| ≤ 30 → |deriv f₁ x - deriv f₂ x| ≤ Λ)
    (hpos : f₂ (a + r₁) < f₁ (a + r₁)) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, bigonGap (κ * (x - c)) * ρ x = f₁ x - f₂ x) ∧
      (∀ x, |x - a| ≤ r₁ → 0 < ρ x) ∧ ∀ x, |κ * (x - c)| ≤ 30 → κ * ρ x ≤ 2 * Λ := by
  set d : ℝ → ℝ := fun x => f₁ x - f₂ x with hd
  set G : ℝ → ℝ := fun x => bigonGap (κ * (x - c)) with hG
  have hds : ContDiff ℝ ∞ d := hf₁.sub hf₂
  have hGs : ContDiff ℝ ∞ G := contDiff_bigonGap_affine c κ
  have hG0 : ∀ {x}, G x = 0 ↔ x = x₁ ∨ x = x₂ := bigonGap_affine_eq_zero_iff hκ hk₁ hk₂
  have hdG₁ : deriv G x₁ = -κ := (hasDerivAt_bigonGap_affine_left hk₁).deriv
  have hdG₂ : deriv G x₂ = κ := (hasDerivAt_bigonGap_affine_right hk₂).deriv
  have hdd : ∀ x, deriv d x = deriv f₁ x - deriv f₂ x := fun x =>
    deriv_sub (hf₁.differentiable (by simp) x) (hf₂.differentiable (by simp) x)
  have hx₁J : |x₁ - a| ≤ r₁ := hJ x₁ (by rw [hk₁]; norm_num)
  have hx₂J : |x₂ - a| ≤ r₁ := hJ x₂ (by rw [hk₂]; norm_num [abs_of_pos])
  have hd₁0 : d x₁ = 0 := sub_eq_zero.2 ((hzero x₁ hx₁J).2 (Or.inl rfl))
  have hd₂0 : d x₂ = 0 := sub_eq_zero.2 ((hzero x₂ hx₂J).2 (Or.inr rfl))
  have hquot : ∀ s, G s = 0 → d s = 0 ∧ deriv G s ≠ 0 := by
    intro s hs
    rcases hG0.1 hs with rfl | rfl
    · exact ⟨hd₁0, by rw [hdG₁]; exact neg_ne_zero.2 hκ.ne'⟩
    · exact ⟨hd₂0, by rw [hdG₂]; exact hκ.ne'⟩
  set ρ : ℝ → ℝ := SmoothDivision.quotient d G with hρ
  have hρs : ContDiff ℝ ∞ ρ := SmoothDivision.contDiff_quotient hds hGs hquot
  have hmul : ∀ x, G x * ρ x = d x := SmoothDivision.mul_quotient fun s hs => (hquot s hs).1
  have hρ₁ : ρ x₁ = deriv d x₁ / -κ := by
    rw [hρ, SmoothDivision.quotient_of_eq (hG0.2 (Or.inl rfl)), hdG₁]
  have hρ₂ : ρ x₂ = deriv d x₂ / κ := by
    rw [hρ, SmoothDivision.quotient_of_eq (hG0.2 (Or.inr rfl)), hdG₂]
  -- `ρ` does not vanish on the interval
  have hne : ∀ x, |x - a| ≤ r₁ → ρ x ≠ 0 := by
    intro x hx
    by_cases h0 : G x = 0
    · rcases hG0.1 h0 with rfl | rfl
      · rw [hρ₁, hdd]
        exact div_ne_zero (sub_ne_zero.2 hd₁) (neg_ne_zero.2 hκ.ne')
      · rw [hρ₂, hdd]
        exact div_ne_zero (sub_ne_zero.2 hd₂) hκ.ne'
    · intro h1
      have h2 := hmul x
      rw [h1, mul_zero] at h2
      exact h0 (hG0.2 ((hzero x hx).1 (sub_eq_zero.1 h2.symm)))
  -- `ρ` is positive at the right end
  have hr₁ : 0 ≤ r₁ := (abs_nonneg _).trans (hJ c (by simp))
  have hend : |a + r₁ - a| ≤ r₁ := by
    rw [add_sub_cancel_left, abs_of_nonneg hr₁]
  have hk30 : 30 ≤ κ * (a + r₁ - c) := by
    have h1 : κ * (c + 30 / κ - c) = 30 := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hκ.ne']
    have h2 := hJ (c + 30 / κ) (by rw [h1]; norm_num [abs_of_pos])
    have h3 : c + 30 / κ - a ≤ r₁ := (le_abs_self _).trans h2
    have h4 : κ * (c + 30 / κ - c) ≤ κ * (a + r₁ - c) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ.le
    linarith
  have hρend : 0 < ρ (a + r₁) := by
    have h1 : G (a + r₁) = κ * (a + r₁ - c) - 6 := bigonGap_of_ge (by linarith)
    have h2 : 0 < G (a + r₁) := by rw [h1]; linarith
    have h3 := hmul (a + r₁)
    have h4 : 0 < d (a + r₁) := sub_pos.2 hpos
    rw [← h3] at h4
    exact (pos_iff_pos_of_mul_pos h4).1 h2
  -- hence `ρ` is positive on the interval
  have hρpos : ∀ x, |x - a| ≤ r₁ → 0 < ρ x := by
    intro x hx
    by_contra hcon
    have hx' := abs_le.1 hx
    have hle : x ≤ a + r₁ := by linarith
    have h1 : (0 : ℝ) ∈ Icc (ρ x) (ρ (a + r₁)) := ⟨not_lt.1 hcon, hρend.le⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hle hρs.continuous.continuousOn h1
    exact hne y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy0
  refine ⟨ρ, hρs, hmul, hρpos, fun x hx => ?_⟩
  -- the bound: the mean value inequality for `d` on the points of parameter at most `30`
  have hconv : Convex ℝ {y : ℝ | |κ * (y - c)| ≤ 30} := by
    have h1 : {y : ℝ | |κ * (y - c)| ≤ 30} = Icc (c - 30 / κ) (c + 30 / κ) := by
      ext y
      simp only [mem_ofPred_eq, mem_Icc, abs_le]
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨?_, ?_⟩
        · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hκ]
          linarith
        · rw [← sub_le_iff_le_add', le_div_iff₀ hκ]
          linarith
      · rintro ⟨h2, h3⟩
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hκ] at h2
        rw [← sub_le_iff_le_add', le_div_iff₀ hκ] at h3
        exact ⟨by linarith, by linarith⟩
    rw [h1]
    exact convex_Icc _ _
  have hmv : ∀ y, |κ * (y - c)| ≤ 30 → ∀ z, |κ * (z - c)| ≤ 30 → |d z - d y| ≤ Λ * |z - y| := by
    intro y hy z hz
    have h1 := hconv.norm_image_sub_le_of_norm_deriv_le (f := d) (C := Λ)
      (fun w _ => hds.differentiable (by simp) w)
      (fun w hw => by rw [Real.norm_eq_abs, hdd]; exact hΛ w hw) hy hz
    simpa [Real.norm_eq_abs] using h1
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ c (by simp))
  have hρx : 0 < ρ x := hρpos x (hJ x hx)
  have hm₁ := hmv x₁ (by rw [hk₁]; norm_num) x hx
  have hm₂ := hmv x₂ (by rw [hk₂]; norm_num [abs_of_pos]) x hx
  rw [hd₁0, sub_zero] at hm₁
  rw [hd₂0, sub_zero] at hm₂
  have hkx₁ : κ * (x - c) + 6 = κ * (x - x₁) := by linarith
  have hkx₂ : κ * (x - c) - 6 = κ * (x - x₂) := by linarith
  rcases le_or_gt 2 (κ * (x - c)) with h2 | h2
  · -- on the right `G = κ (x - x₂)`
    have hGx : G x = κ * (x - x₂) := by
      rw [← hkx₂]
      exact bigonGap_of_ge h2
    by_cases hxx : x = x₂
    · rw [hxx, hρ₂, mul_div_cancel₀ _ hκ.ne', hdd]
      have := hΛ x₂ (by rw [hk₂]; norm_num [abs_of_pos])
      linarith [le_abs_self (deriv f₁ x₂ - deriv f₂ x₂)]
    · have h3 := hmul x
      rw [hGx] at h3
      have h4 : |κ * (x - x₂) * ρ x| ≤ Λ * |x - x₂| := by rw [h3]; exact hm₂
      rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hρx] at h4
      have h5 : 0 < |x - x₂| := abs_pos.2 (sub_ne_zero.2 hxx)
      have h6 : κ * ρ x ≤ Λ := by
        by_contra h7
        exact (mul_lt_mul_of_pos_right (not_le.1 h7) h5).not_ge
          ((mul_right_comm κ (ρ x) |x - x₂|).le.trans h4)
      linarith
  · rcases le_or_gt (κ * (x - c)) (-2) with h3 | h3
    · -- on the left `G = -κ (x - x₁)`
      have hGx : G x = -(κ * (x - x₁)) := by
        rw [← hkx₁]
        have := bigonGap_of_le h3
        rw [hG]
        simp only
        linarith
      by_cases hxx : x = x₁
      · rw [hxx, hρ₁, mul_div_assoc', hdd]
        have := hΛ x₁ (by rw [hk₁]; norm_num)
        have h5 : κ * (deriv f₁ x₁ - deriv f₂ x₁) / -κ = -(deriv f₁ x₁ - deriv f₂ x₁) := by
          field_simp
        rw [h5]
        linarith [neg_abs_le (deriv f₁ x₁ - deriv f₂ x₁)]
      · have h4 := hmul x
        rw [hGx] at h4
        have h5 : |-(κ * (x - x₁)) * ρ x| ≤ Λ * |x - x₁| := by rw [h4]; exact hm₁
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hκ, abs_of_pos hρx] at h5
        have h6 : 0 < |x - x₁| := abs_pos.2 (sub_ne_zero.2 hxx)
        have h7 : κ * ρ x ≤ Λ := by
          by_contra h8
          exact (mul_lt_mul_of_pos_right (not_le.1 h8) h6).not_ge
            ((mul_right_comm κ (ρ x) |x - x₁|).le.trans h5)
        linarith
    · -- in the middle `G ≤ -4` and `κ |x - x₁| ≤ 8`
      have hGx : G x ≤ -4 := bigonGap_le_of_abs_le (abs_le.2 ⟨h3.le, h2.le⟩)
      have h4 := hmul x
      have h5 : |G x * ρ x| ≤ Λ * |x - x₁| := by rw [h4]; exact hm₁
      rw [abs_mul, abs_of_pos hρx, abs_of_neg (by linarith)] at h5
      have h6 : κ * |x - x₁| ≤ 8 := by
        have h61 : κ * |x - x₁| = |κ * (x - x₁)| := by rw [abs_mul, abs_of_pos hκ]
        rw [h61, ← hkx₁]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h7 : 4 * ρ x ≤ Λ * |x - x₁| :=
        (mul_le_mul_of_nonneg_right (by linarith) hρx.le).trans h5
      have h8 : κ * (Λ * |x - x₁|) ≤ Λ * 8 :=
        (mul_left_comm κ Λ |x - x₁|).le.trans (mul_le_mul_of_nonneg_left h6 hΛ0)
      have h9 := (mul_le_mul_of_nonneg_left h7 hκ.le).trans h8
      linarith

/-- A smooth function that is positive at the points of affine parameter less than `30` in
absolute value agrees, at the points of parameter at most `23` in absolute value, with a smooth
function that is positive everywhere. -/
theorem exists_pos_extension {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (c κ : ℝ)
    (hpos : ∀ x, |κ * (x - c)| < 30 → 0 < ρ x) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, 0 < v x) ∧ ∀ x, |κ * (x - c)| ≤ 23 → v x = ρ x := by
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((900 - (κ * (x - c)) ^ 2) / 371) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).pow 2)).div_const 371)
  refine ⟨fun x => χ x * ρ x + (1 - χ x), (hχs.mul hρ).add (contDiff_const.sub hχs),
    fun x => ?_, fun x hx => ?_⟩
  · have h0 : 0 ≤ χ x := Real.smoothTransition.nonneg _
    have h1 : χ x ≤ 1 := Real.smoothTransition.le_one _
    by_cases h : |κ * (x - c)| < 30
    · have h2 := hpos x h
      rcases h0.eq_or_lt with h3 | h3
      · simp only [← h3]
        norm_num
      · have h4 : 0 < χ x * ρ x := mul_pos h3 h2
        simp only
        linarith
    · have h2 : χ x = 0 := by
        refine Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
        have h3 : (30 : ℝ) ^ 2 ≤ |κ * (x - c)| ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 2
        rw [sq_abs] at h3
        linarith
      simp only [h2]
      norm_num
  · have h2 : χ x = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by norm_num)]
      have h3 : |κ * (x - c)| ^ 2 ≤ (23 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at h3
      linarith
    simp only [h2]
    ring

end Ratio


/-! ### Three identities for the fibrewise affine coordinate -/

/-- The rescaled distance from the mean of two numbers is the absolute value of `G` exactly at
the two numbers, if their difference is `G ρ`. -/
theorem abs_div_half_eq_abs_iff {G ρ p q y : ℝ} (hρ : 0 < ρ) (h : G * ρ = p - q) :
    |(y - (p + q) / 2) / (ρ / 2)| = |G| ↔ y = p ∨ y = q := by
  rw [abs_div, abs_of_pos (half_pos hρ), div_eq_iff (half_pos hρ).ne']
  have h1 : |G| * (ρ / 2) = |(p - q) / 2| := by
    rw [← h, mul_div_assoc, abs_mul, abs_of_pos (half_pos hρ)]
  rw [h1, abs_eq_abs]
  constructor
  · rintro (h2 | h2)
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl)
    · left
      ring
    · right
      ring

/-- The square of the rescaled distance from the mean of two numbers, minus the square of `G`, is
a positive multiple of the product of the distances from the two numbers, if their difference is
`G ρ`. -/
theorem div_half_sq_sub_sq {G ρ p q y : ℝ} (hρ : 0 < ρ) (h : G * ρ = p - q) :
    ((y - (p + q) / 2) / (ρ / 2)) ^ 2 - G ^ 2 = 4 / ρ ^ 2 * ((y - p) * (y - q)) := by
  have hp : p = q + G * ρ := by linarith
  subst hp
  field_simp
  ring

/-- The rescaled distance from a number `μ` is `t` exactly at `μ - ρ t / 2` and at
`μ + ρ t / 2`. -/
theorem abs_div_half_eq_iff {ρ t μ y : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    |(y - μ) / (ρ / 2)| = t ↔ y = μ - ρ * t / 2 ∨ y = μ + ρ * t / 2 := by
  rw [abs_div, abs_of_pos (half_pos hρ), div_eq_iff (half_pos hρ).ne',
    abs_eq (mul_nonneg ht (half_pos hρ).le)]
  constructor
  · rintro (h2 | h2)
    · right
      linarith
    · left
      linarith
  · rintro (h2 | h2)
    · right
      linarith
    · left
      linarith

/-- The gap function of the model is at most `17` in absolute value on `[-23, 23]`. -/
theorem abs_bigonGap_le {u : ℝ} (hu : |u| ≤ 23) : |bigonGap u| ≤ 17 := by
  have h0 := softAbs_nonneg u
  have h1 : softAbs u ≤ softAbs 23 :=
    softAbs_le_softAbs (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 23)])
  rw [softAbs_of_two_le_abs (x := 23) (by rw [abs_of_pos] <;> norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 23)] at h1
  unfold bigonGap
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The derivatives at two consecutive simple zeros -/

/-- A function with a positive derivative at a point where it vanishes is negative at points
arbitrarily close to the point on its left. -/
theorem exists_neg_left_of_deriv_pos {g : ℝ → ℝ} {x d : ℝ} (hg : HasDerivAt g d x) (h0 : g x = 0)
    (hd : 0 < d) {η : ℝ} (hη : 0 < η) : ∃ y, x - η < y ∧ y < x ∧ g y < 0 := by
  by_contra hcon
  have h1 : ∀ y, x - η < y → y < x → 0 ≤ g y := fun y hy1 hy2 => by
    by_contra h
    exact hcon ⟨y, hy1, hy2, not_le.1 h⟩
  have h2 : Tendsto (slope g x) (𝓝[<] x) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have h3 : ∀ᶠ y in 𝓝[<] x, slope g x y ≤ 0 := by
    have h4 : Ioo (x - η) x ∈ 𝓝[<] x := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [h4] with y hy
    rw [slope_def_field, h0, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (h1 y hy.1 hy.2) (by linarith [hy.2])
  exact absurd (le_of_tendsto h2 h3) (not_le.2 hd)

/-- A function with a positive derivative at a point where it vanishes is positive at points
arbitrarily close to the point on its right. -/
theorem exists_pos_right_of_deriv_pos {g : ℝ → ℝ} {x d : ℝ} (hg : HasDerivAt g d x)
    (h0 : g x = 0) (hd : 0 < d) {η : ℝ} (hη : 0 < η) : ∃ y, x < y ∧ y < x + η ∧ 0 < g y := by
  by_contra hcon
  have h1 : ∀ y, x < y → y < x + η → g y ≤ 0 := fun y hy1 hy2 => by
    by_contra h
    exact hcon ⟨y, hy1, hy2, not_le.1 h⟩
  have h2 : Tendsto (slope g x) (𝓝[>] x) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  have h3 : ∀ᶠ y in 𝓝[>] x, slope g x y ≤ 0 := by
    have h4 : Ioo x (x + η) ∈ 𝓝[>] x := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [h4] with y hy
    rw [slope_def_field, h0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (h1 y hy.1 hy.2) (by linarith [hy.1])
  exact absurd (le_of_tendsto h2 h3) (not_le.2 hd)

/-- The derivatives of a function at two consecutive simple zeros have opposite signs. -/
theorem deriv_mul_deriv_neg_of_zeros {g : ℝ → ℝ} (hg : Differentiable ℝ g) {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (h₁ : g x₁ = 0) (h₂ : g x₂ = 0) (hne : ∀ x ∈ Ioo x₁ x₂, g x ≠ 0)
    (hd₁ : deriv g x₁ ≠ 0) (hd₂ : deriv g x₂ ≠ 0) : deriv g x₁ * deriv g x₂ < 0 := by
  -- it is enough to treat a positive derivative at the first zero
  have key : ∀ k : ℝ → ℝ, Differentiable ℝ k → k x₁ = 0 → k x₂ = 0 →
      (∀ x ∈ Ioo x₁ x₂, k x ≠ 0) → 0 < deriv k x₁ → deriv k x₂ ≠ 0 → deriv k x₂ < 0 := by
    intro k hk hk₁ hk₂ hkne hpos hkd₂
    by_contra hcon
    have hpos₂ : 0 < deriv k x₂ := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hkd₂)
    obtain ⟨y, hy1, hy2, hy⟩ := exists_pos_right_of_deriv_pos (hk x₁).hasDerivAt hk₁ hpos
      (η := (x₂ - x₁) / 2) (by linarith)
    obtain ⟨z, hz1, hz2, hz⟩ := exists_neg_left_of_deriv_pos (hk x₂).hasDerivAt hk₂ hpos₂
      (η := (x₂ - x₁) / 2) (by linarith)
    have hyz : y ≤ z := by linarith
    have hmem : (0 : ℝ) ∈ Icc (k z) (k y) := ⟨hz.le, hy.le⟩
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hyz hk.continuous.continuousOn hmem
    exact hkne u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu0
  rcases lt_or_gt_of_ne hd₁ with hneg | hpos
  · have h3 := key (fun x => -g x) hg.neg (by simp [h₁]) (by simp [h₂])
      (fun x hx' => neg_ne_zero.2 (hne x hx')) (by
        have : deriv (fun x => -g x) x₁ = -deriv g x₁ := deriv.neg
        rw [this]
        linarith) (by
        have : deriv (fun x => -g x) x₂ = -deriv g x₂ := deriv.neg
        rw [this]
        exact neg_ne_zero.2 hd₂)
    have h4 : deriv (fun x => -g x) x₂ = -deriv g x₂ := deriv.neg
    rw [h4] at h3
    nlinarith
  · have h3 := key g hg h₁ h₂ hne hpos hd₂
    nlinarith

/-! ### Two graphs -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- **Two crossing-free pictures made of two ordered graphs in a window are isotopic.**  The case
of two graphs of `isotopic_of_graphs`, with the graphs named. -/
theorem isotopic_of_two_graphs [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {g₁ g₂ h₁ h₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂)
    (hgW : ∀ x, |x - z₀ 0| ≤ r₁ → |g₁ x - z₀ 1| < r₂ ∧ |g₂ x - z₀ 1| < r₂)
    (hhW : ∀ x, |x - z₀ 0| ≤ r₁ → |h₁ x - z₀ 1| < r₂ ∧ |h₂ x - z₀ 1| < r₂)
    (hgo : ∀ x, |x - z₀ 0| ≤ r₁ → g₁ x < g₂ x) (hho : ∀ x, |x - z₀ 0| ≤ r₁ → h₁ x < h₂ x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → g₁ x = h₁ x ∧ g₂ x = h₂ x)
    {D D' : SurfaceDiagram B}
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ e q 1 = g₁ (e q 0) ∨ e q 1 = g₂ (e q 0)))
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ e q 1 = h₁ (e q 0) ∨ e q 1 = h₂ (e q 0)))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    D.IsotopicB D' := by
  refine isotopic_of_graphs hB he hW (g := ![g₁, g₂]) (h := ![h₁, h₂]) (r := r) ?_ ?_ ?_ ?_ ?_ ?_
    hr ?_ ?_ ?_ hoff
  · intro i
    fin_cases i
    · exact hg₁
    · exact hg₂
  · intro i
    fin_cases i
    · exact hh₁
    · exact hh₂
  · intro i x hx
    fin_cases i
    · exact (hgW x hx).1
    · exact (hgW x hx).2
  · intro i x hx
    fin_cases i
    · exact (hhW x hx).1
    · exact (hhW x hx).2
  · intro i j hij x hx
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hgo x hx
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro i j hij x hx
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hho x hx
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro i x hx hx'
    fin_cases i
    · exact (hside x hx hx').1
    · exact (hside x hx hx').2
  · intro q hq h1 h2
    rw [hD q hq h1 h2, Fin.exists_fin_two]
    rfl
  · intro q hq h1 h2
    rw [hD' q hq h1 h2, Fin.exists_fin_two]
    rfl

end SurfaceDiagram

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {T : Set F → Prop} (R : Type*) [CommRing R] (A : Rˣ)

/-- The second Reidemeister move for two graphs in a window with room around the crossings:
the window reaches at least twice the distance `x₂ - x₁` of the two crossings beyond each of
them, there the difference of the slopes of the two graphs is at most `Λ` in absolute value and
the mean of the two graphs stays further than `25 Λ (x₂ - x₁)` from the two horizontal sides,
and the first graph is the upper one at the right side of the window.  Then the change of
coordinates which turns the two graphs into the cross of the model bigon has the window of the
model in its image, and the model applies. -/
theorem LoopSkein.mk_eq_of_graphs_aux [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hfW : ∀ x, |x - z₀ 0| ≤ r₁ → |f₁ x - z₀ 1| < r₂ ∧ |f₂ x - z₀ 1| < r₂)
    (hgW : ∀ x, |x - z₀ 0| ≤ r₁ → |g₁ x - z₀ 1| < r₂ ∧ |g₂ x - z₀ 1| < r₂)
    {D D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0)))
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ e q 1 = g₁ (e q 0) ∨ e q 1 = g₂ (e q 0)))
    {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hX₁ : z₀ 0 - r₁ ≤ x₁ - 2 * (x₂ - x₁)) (hX₂ : x₂ + 2 * (x₂ - x₁) ≤ z₀ 0 + r₁)
    (hzero : ∀ x, |x - z₀ 0| ≤ r₁ → (f₁ x = f₂ x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv f₁ x₁ ≠ deriv f₂ x₁) (hd₂ : deriv f₁ x₂ ≠ deriv f₂ x₂)
    (hg : ∀ x, |x - z₀ 0| ≤ r₁ → g₁ x ≠ g₂ x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f₁ x = g₁ x ∧ f₂ x = g₂ x)
    {Λ : ℝ} (hΛ : ∀ x ∈ Icc (x₁ - 2 * (x₂ - x₁)) (x₂ + 2 * (x₂ - x₁)),
      |deriv f₁ x - deriv f₂ x| ≤ Λ)
    (hmid : ∀ x ∈ Icc (x₁ - 2 * (x₂ - x₁)) (x₂ + 2 * (x₂ - x₁)),
      |(f₁ x + f₂ x) / 2 - z₀ 1| + 25 * Λ * (x₂ - x₁) < r₂)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[x₁, f₁ x₁]) =
      ((fun q => 0 < δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₁, f₁ x₁])) Prop))
    (hm₂ : D'.mark (e.symm !₂[x₂, f₁ x₂]) =
      ((fun q => δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₂, f₁ x₂])) Prop))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q)
    (hpos : f₂ (z₀ 0 + r₁) < f₁ (z₀ 0 + r₁)) :
    LoopSkein.mk T R A D' = LoopSkein.mk T R A D := by
  have hL : 0 < x₂ - x₁ := sub_pos.2 hx
  set L : ℝ := x₂ - x₁ with hLdef
  set κ : ℝ := 12 / L with hκdef
  set c : ℝ := (x₁ + x₂) / 2 with hcdef
  have hκ : 0 < κ := div_pos (by norm_num) hL
  have hκL : κ * L = 12 := div_mul_cancel₀ _ hL.ne'
  have hc₁ : x₁ - c = -(L / 2) := by rw [hcdef, hLdef]; ring
  have hc₂ : x₂ - c = L / 2 := by rw [hcdef, hLdef]; ring
  have hk₁ : κ * (x₁ - c) = -6 := by rw [hc₁]; linarith
  have hk₂ : κ * (x₂ - c) = 6 := by rw [hc₂]; linarith
  -- the affine parameter and the interval
  have hpar : ∀ x, 12 * (x - c) = L * (κ * (x - c)) := fun x => by
    rw [← mul_assoc, mul_comm L κ, hκL]
  have hIcc : ∀ x, |κ * (x - c)| ≤ 30 → x ∈ Icc (x₁ - 2 * L) (x₂ + 2 * L) := by
    intro x hx30
    have h1 := abs_le.1 hx30
    have h2 : L * (κ * (x - c)) ≤ L * 30 := mul_le_mul_of_nonneg_left h1.2 hL.le
    have h3 : L * (-30) ≤ L * (κ * (x - c)) := mul_le_mul_of_nonneg_left h1.1 hL.le
    have h4 := hpar x
    exact ⟨by linarith, by linarith⟩
  have hIoo : ∀ x, |κ * (x - c)| < 23 → |x - z₀ 0| < r₁ := by
    intro x hx23
    have h1 := abs_lt.1 hx23
    have h2 : L * (κ * (x - c)) < L * 23 := mul_lt_mul_of_pos_left h1.2 hL
    have h3 : L * (-23) < L * (κ * (x - c)) := mul_lt_mul_of_pos_left h1.1 hL
    have h4 := hpar x
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hJ : ∀ x, |κ * (x - c)| ≤ 30 → |x - z₀ 0| ≤ r₁ := fun x hx30 =>
    abs_le.2 ⟨by linarith [(hIcc x hx30).1], by linarith [(hIcc x hx30).2]⟩
  obtain ⟨ρ, hρs, hmul, hρpos, hρle⟩ := exists_bigon_ratio hf₁ hf₂ hκ hk₁ hk₂ hJ hzero hd₁ hd₂
    (fun x hx30 => hΛ x (hIcc x hx30)) hpos
  obtain ⟨v, hvs, hvpos, hvρ⟩ := exists_pos_extension hρs c κ
    (fun x hx30 => hρpos x (hJ x hx30.le))
  set m : ℝ → ℝ := fun x => (f₁ x + f₂ x) / 2 with hm
  have hms : ContDiff ℝ ∞ m := (hf₁.add hf₂).div_const 2
  have hv2s : ContDiff ℝ ∞ fun x => v x / 2 := hvs.div_const 2
  have hv20 : ∀ x, v x / 2 ≠ 0 := fun x => (half_pos (hvpos x)).ne'
  set Ψ := fibreScale c κ m (fun x => v x / 2) hκ.ne' hms hv2s hv20 with hΨ
  have he's : IsSmoothChart (𝓡 2) (e.transHomeomorph Ψ) :=
    he.transHomeomorph Ψ (contDiff_fibreScale hκ.ne' hms hv2s hv20)
      (contDiff_fibreScale_symm hκ.ne' hms hv2s hv20)
  have he'0 : ∀ q, e.transHomeomorph Ψ q 0 = κ * (e q 0 - c) := fun q =>
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (fibreScale_apply hκ.ne' hms hv2s hv20 (e q))
  have he'1 : ∀ q, e.transHomeomorph Ψ q 1 = (e q 1 - m (e q 0)) / (v (e q 0) / 2) := fun q =>
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (fibreScale_apply hκ.ne' hms hv2s hv20 (e q))
  -- the window of the model lies in the open window
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ x₁ ⟨by linarith, by linarith⟩)
  have hρL : ∀ x, |κ * (x - c)| ≤ 30 → 6 * ρ x ≤ Λ * L := by
    intro x hx30
    have h1 := mul_le_mul_of_nonneg_left (hρle x hx30) hL.le
    have h2 : L * (κ * ρ x) = 12 * ρ x := by rw [← mul_assoc, mul_comm L κ, hκL]
    linarith
  have hwin : ∀ z : EuclideanSpace ℝ (Fin 2), Ψ z ∈ bigonWindow →
      |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂ := by
    intro z hz
    have h1 : |κ * (z 0 - c)| < 23 := hz.1
    have h2 : |(z 1 - m (z 0)) / (v (z 0) / 2)| < 34 := hz.2
    have hx30 : |κ * (z 0 - c)| ≤ 30 := by linarith
    have hρz : 0 < ρ (z 0) := hρpos _ (hJ _ hx30)
    refine ⟨hIoo _ h1, ?_⟩
    rw [hvρ _ h1.le, abs_div, abs_of_pos (half_pos hρz), div_lt_iff₀ (half_pos hρz)] at h2
    have h3 := hmid _ (hIcc _ hx30)
    have h4 := hρL _ hx30
    have h5 : 0 ≤ Λ * L := mul_nonneg hΛ0 hL.le
    have h6 : |z 1 - z₀ 1| ≤ |z 1 - m (z 0)| + |m (z 0) - z₀ 1| := abs_sub_le _ _ _
    have h7 : 25 * Λ * L = 25 * (Λ * L) := by ring
    linarith
  have hW' : bigonWindow ⊆ (e.transHomeomorph Ψ).target := by
    intro Z hZ
    have h1 := hwin (Ψ.symm Z) (by rwa [Ψ.apply_symm_apply])
    exact hW ⟨h1.1.le, h1.2.le⟩
  -- in the new coordinates `D'` is the cross of the model
  have hD'c : ∀ q ∈ (e.transHomeomorph Ψ).source, e.transHomeomorph Ψ q ∈ bigonWindow →
      (q ∈ D'.carrier ↔ |e.transHomeomorph Ψ q 1| = |bigonGap (e.transHomeomorph Ψ q 0)|) := by
    intro q hq hqW
    have hq' : q ∈ e.source := hq
    have hw := hwin (e q) hqW
    have h1 : |κ * (e q 0 - c)| < 23 := hqW.1
    rw [hD' q hq' hw.1.le hw.2.le, he'0, he'1, hvρ _ h1.le]
    exact (abs_div_half_eq_abs_iff (hρpos _ (hJ _ (by linarith))) (hmul _)).symm
  -- the two crossings
  have hx₁W : |x₁ - z₀ 0| ≤ r₁ := hJ x₁ (by rw [hk₁]; norm_num)
  have hx₂W : |x₂ - z₀ 0| ≤ r₁ := hJ x₂ (by rw [hk₂]; norm_num [abs_of_pos])
  have hz₁ : (!₂[x₁, f₁ x₁] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
    hW ⟨by simpa using hx₁W, by simpa using (hfW x₁ hx₁W).1.le⟩
  have hz₂ : (!₂[x₂, f₁ x₂] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
    hW ⟨by simpa using hx₂W, by simpa using (hfW x₂ hx₂W).1.le⟩
  have hp₁ : (e.transHomeomorph Ψ).symm !₂[-6, 0] = e.symm !₂[x₁, f₁ x₁] := by
    show e.symm (Ψ.symm !₂[-6, 0]) = _
    congr 1
    rw [hΨ, fibreScale_symm_apply]
    have h1 : c + (-6) / κ = x₁ := by
      rw [← hk₁, mul_div_cancel_left₀ _ hκ.ne']
      ring
    have h2 : m x₁ = f₁ x₁ := by
      have h3 := (hzero x₁ hx₁W).2 (Or.inl rfl)
      rw [hm]
      simp only
      linarith
    ext i
    fin_cases i
    · simpa using h1
    · simp [h1, h2]
  have hp₂ : (e.transHomeomorph Ψ).symm !₂[6, 0] = e.symm !₂[x₂, f₁ x₂] := by
    show e.symm (Ψ.symm !₂[6, 0]) = _
    congr 1
    rw [hΨ, fibreScale_symm_apply]
    have h1 : c + 6 / κ = x₂ := by
      rw [← hk₂, mul_div_cancel_left₀ _ hκ.ne']
      ring
    have h2 : m x₂ = f₁ x₂ := by
      have h3 := (hzero x₂ hx₂W).2 (Or.inr rfl)
      rw [hm]
      simp only
      linarith
    ext i
    fin_cases i
    · simpa using h1
    · simp [h1, h2]
  have hmark : ∀ x₀ : ℝ, |κ * (x₀ - c)| < 23 →
      (!₂[x₀, f₁ x₀] : EuclideanSpace ℝ (Fin 2)) ∈ e.target →
      ∀ᶠ q in 𝓝 (e.symm !₂[x₀, f₁ x₀]),
        e.transHomeomorph Ψ q 1 ^ 2 - bigonGap (e.transHomeomorph Ψ q 0) ^ 2 =
          4 / ρ (e q 0) ^ 2 * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) ∧
        0 < 4 / ρ (e q 0) ^ 2 := by
    intro x₀ hx₀ hz
    have hsrc : e.symm !₂[x₀, f₁ x₀] ∈ e.source := e.map_target hz
    have hcont : ContinuousAt (fun q => |κ * (e q 0 - c)|) (e.symm !₂[x₀, f₁ x₀]) := by
      have h1 : ContinuousAt (fun q => e q 0) (e.symm !₂[x₀, f₁ x₀]) :=
        (continuous_plane_apply 0).continuousAt.comp (e.continuousAt hsrc)
      exact continuous_abs.continuousAt.comp (continuousAt_const.mul (h1.sub continuousAt_const))
    have hval : |κ * (e (e.symm !₂[x₀, f₁ x₀]) 0 - c)| < 23 := by
      rw [e.right_inv hz]
      simpa using hx₀
    filter_upwards [hcont.eventually (gt_mem_nhds hval)] with q hq
    have hρq := hρpos _ (hJ _ (by linarith))
    rw [he'0, he'1, hvρ _ hq.le]
    exact ⟨div_half_sq_sub_sq hρq (hmul _), by positivity⟩
  have hm₁' : D'.mark ((e.transHomeomorph Ψ).symm !₂[-6, 0]) =
      ((fun q => 0 < δ * (e.transHomeomorph Ψ q 1 ^ 2 -
        bigonGap (e.transHomeomorph Ψ q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 ((e.transHomeomorph Ψ).symm !₂[-6, 0])) Prop) := by
    rw [hp₁, hm₁, germ_eq_iff]
    filter_upwards [hmark x₁ (by rw [hk₁]; norm_num) hz₁] with q hq
    rw [hq.1, mul_left_comm δ (4 / ρ (e q 0) ^ 2), mul_pos_iff_of_pos_left hq.2]
  have hm₂' : D'.mark ((e.transHomeomorph Ψ).symm !₂[6, 0]) =
      ((fun q => δ * (e.transHomeomorph Ψ q 1 ^ 2 -
        bigonGap (e.transHomeomorph Ψ q 0) ^ 2) < 0 : F → Prop) :
        Filter.Germ (𝓝 ((e.transHomeomorph Ψ).symm !₂[6, 0])) Prop) := by
    rw [hp₂, hm₂, germ_eq_iff]
    filter_upwards [hmark x₂ (by rw [hk₂]; norm_num [abs_of_pos]) hz₂] with q hq
    rw [hq.1, mul_left_comm δ (4 / ρ (e q 0) ^ 2)]
    exact ⟨fun h => mul_neg_of_pos_of_neg hq.2 h, fun h => by
      by_contra h'
      exact absurd h (not_lt.2 (mul_nonneg hq.2.le (not_lt.1 h')))⟩
  obtain ⟨D₀, hsurg, hmk⟩ := LoopSkein.exists_isSurgery_bigonPass_window (T := T) R A hB hT
    he's hW' hD'c hδ hm₁' hm₂'
  have hD₀ : ∀ q ∈ e.source, e.transHomeomorph Ψ q ∈ bigonWindow →
      (q ∈ D₀.carrier ↔
        |e.transHomeomorph Ψ q 1| = roundedAbs (bigonGap (e.transHomeomorph Ψ q 0))) :=
    fun q hq hqW => (hsurg.1 q ((mem_restrPreimage_source _ isOpen_bigonWindow).2 ⟨hq, hqW⟩)).1
  have hoff₀ : ∀ q, (q ∈ e.source → e.transHomeomorph Ψ q ∉ bigonWindow) →
      (q ∈ D₀.carrier ↔ q ∈ D'.carrier) ∧ D₀.mark q = D'.mark q := fun q hq =>
    hsurg.2 q fun h => hq ((mem_restrPreimage_source _ isOpen_bigonWindow).1 h).1
      ((mem_restrPreimage_source _ isOpen_bigonWindow).1 h).2
  rw [hmk]
  -- in the old coordinates the pass of the model is the union of the graphs of `m - H`, `m + H`
  set H : ℝ → ℝ := fun x => ρ x * roundedAbs (bigonGap (κ * (x - c))) / 2 with hH
  have hHs : ContDiff ℝ ∞ H :=
    (hρs.mul (contDiff_roundedAbs.comp (contDiff_bigonGap_affine c κ))).div_const 2
  have hHpos : ∀ x, |x - z₀ 0| ≤ r₁ → 0 < H x := fun x hx' =>
    div_pos (mul_pos (hρpos x hx') (roundedAbs_pos _)) (by norm_num)
  have hHout : ∀ x, 8 ≤ |κ * (x - c)| → m x - H x = f₂ x ∧ m x + H x = f₁ x := by
    intro x hx8
    have h1 : bigonGap (κ * (x - c)) = |κ * (x - c)| - 6 :=
      bigonGap_of_two_le_abs (by linarith)
    have h2 : 2 ≤ bigonGap (κ * (x - c)) := by rw [h1]; linarith
    have h3 : roundedAbs (bigonGap (κ * (x - c))) = bigonGap (κ * (x - c)) := by
      rw [roundedAbs_eq_abs (by nlinarith), abs_of_pos (by linarith)]
    have h5 : H x = (f₁ x - f₂ x) / 2 := by
      rw [hH]
      simp only
      rw [h3, mul_comm, hmul x]
    rw [h5, hm]
    simp only
    constructor <;> ring
  have hHin : ∀ x, |κ * (x - c)| < 8 → H x ≤ Λ * L := by
    intro x hx8
    have hx30 : |κ * (x - c)| ≤ 30 := by linarith
    have h1 := hρL x hx30
    have hρx := hρpos x (hJ x hx30)
    have h2 : softAbs (κ * (x - c)) ≤ 8 := by
      have h := softAbs_le_softAbs (x := κ * (x - c)) (y := 8)
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]; exact hx8.le)
      rwa [softAbs_of_two_le_abs (x := 8) (by rw [abs_of_pos] <;> norm_num),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h
    have h3 := softAbs_nonneg (κ * (x - c))
    have h4 := roundedAbs_sq_le (bigonGap (κ * (x - c)))
    have h5 : roundedAbs (bigonGap (κ * (x - c))) ≤ 7 := by
      have h6 : bigonGap (κ * (x - c)) * bigonGap (κ * (x - c)) ≤ 36 := by
        unfold bigonGap
        nlinarith
      have h7 := roundedAbs_pos (bigonGap (κ * (x - c)))
      nlinarith
    have h8 : ρ x * roundedAbs (bigonGap (κ * (x - c))) ≤ ρ x * 7 :=
      mul_le_mul_of_nonneg_left h5 hρx.le
    rw [hH]
    simp only
    linarith
  have hHW : ∀ x, |x - z₀ 0| ≤ r₁ → |m x - H x - z₀ 1| < r₂ ∧ |m x + H x - z₀ 1| < r₂ := by
    intro x hxJ
    rcases lt_or_ge |κ * (x - c)| 8 with h8 | h8
    · have hx30 : |κ * (x - c)| ≤ 30 := by linarith
      have h1 := hHin x h8
      have h2 := hHpos x hxJ
      have h3 : |m x - z₀ 1| + 25 * Λ * L < r₂ := hmid x (hIcc x hx30)
      have h4 : 0 ≤ Λ * L := mul_nonneg hΛ0 hL.le
      have h5 : 25 * Λ * L = 25 * (Λ * L) := by ring
      have h6 := abs_lt.1 (show |m x - z₀ 1| < r₂ - H x by linarith)
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hHout x h8
      rw [h1, h2]
      exact ⟨(hfW x hxJ).2, (hfW x hxJ).1⟩
  -- the graph of `g₂` is below the graph of `g₁`
  have hr₁ : 0 ≤ r₁ := (abs_nonneg _).trans hx₁W
  have hgord : ∀ x, |x - z₀ 0| ≤ r₁ → g₂ x < g₁ x := by
    intro x hxJ
    have hend : |z₀ 0 + r₁ - z₀ 0| ≤ r₁ := by rw [add_sub_cancel_left, abs_of_nonneg hr₁]
    have hend' : r ≤ |z₀ 0 + r₁ - z₀ 0| := by
      rw [add_sub_cancel_left, abs_of_nonneg hr₁]
      exact hr.le
    obtain ⟨h1, h2⟩ := hside _ hend' hend
    have h3 : g₂ (z₀ 0 + r₁) < g₁ (z₀ 0 + r₁) := by
      rw [← h1, ← h2]
      exact hpos
    by_contra hcon
    have hx' := abs_le.1 hxJ
    have hle : x ≤ z₀ 0 + r₁ := by linarith
    have hcont : ContinuousOn (fun y => g₁ y - g₂ y) (Icc x (z₀ 0 + r₁)) :=
      (hg₁.continuous.sub hg₂.continuous).continuousOn
    have h4 : (0 : ℝ) ∈ Icc (g₁ x - g₂ x) (g₁ (z₀ 0 + r₁) - g₂ (z₀ 0 + r₁)) :=
      ⟨by linarith [not_lt.1 hcon], by linarith⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hle hcont h4
    exact hg y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (sub_eq_zero.1 hy0)
  -- near the sides the pass is `D`
  have hr'lt : max r (|c - z₀ 0| + 2 * L / 3) < r₁ := by
    refine max_lt hr ?_
    have h1 : |c - z₀ 0| ≤ r₁ - 5 * L / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hside' : ∀ x, max r (|c - z₀ 0| + 2 * L / 3) ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ →
      m x - H x = g₂ x ∧ m x + H x = g₁ x := by
    intro x hxr hxJ
    have h1 : r ≤ |x - z₀ 0| := (le_max_left _ _).trans hxr
    have h2 : |c - z₀ 0| + 2 * L / 3 ≤ |x - z₀ 0| := (le_max_right _ _).trans hxr
    have h3 : |x - z₀ 0| ≤ |x - c| + |c - z₀ 0| := abs_sub_le _ _ _
    have h4 : 8 ≤ |κ * (x - c)| := by
      rw [abs_mul, abs_of_pos hκ]
      have h5 : 2 * L / 3 ≤ |x - c| := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hκ.le
      have h7 : κ * (2 * L / 3) = 2 * (κ * L) / 3 := by ring
      rw [h7, hκL] at h6
      linarith
    obtain ⟨h5, h6⟩ := hHout x h4
    obtain ⟨h7, h8⟩ := hside x h1 hxJ
    exact ⟨h5.trans h8, h6.trans h7⟩
  -- the intermediate diagram in the window
  have hD₀g : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D₀.carrier ↔ e q 1 = m (e q 0) - H (e q 0) ∨ e q 1 = m (e q 0) + H (e q 0)) := by
    intro q hq hq1 hq2
    have hpass : |κ * (e q 0 - c)| < 23 →
        (|e.transHomeomorph Ψ q 1| = roundedAbs (bigonGap (e.transHomeomorph Ψ q 0)) ↔
          e q 1 = m (e q 0) - H (e q 0) ∨ e q 1 = m (e q 0) + H (e q 0)) := by
      intro h23
      rw [he'0, he'1, hvρ _ h23.le]
      exact abs_div_half_eq_iff (hρpos _ hq1) (roundedAbs_pos _).le
    have hcross : |κ * (e q 0 - c)| < 23 →
        (|e.transHomeomorph Ψ q 1| = |bigonGap (e.transHomeomorph Ψ q 0)| ↔
          e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0)) := by
      intro h23
      rw [he'0, he'1, hvρ _ h23.le]
      exact abs_div_half_eq_abs_iff (hρpos _ hq1) (hmul _)
    by_cases hqW : e.transHomeomorph Ψ q ∈ bigonWindow
    · rw [hD₀ q hq hqW]
      exact hpass hqW.1
    · rw [(hoff₀ q fun _ => hqW).1, hD' q hq hq1 hq2]
      by_cases h23 : |κ * (e q 0 - c)| < 23
      · have h34 : 34 ≤ |e.transHomeomorph Ψ q 1| := by
          by_contra h
          exact hqW ⟨h23, not_le.1 h⟩
        have hG := abs_bigonGap_le (u := e.transHomeomorph Ψ q 0) (by rw [he'0]; exact h23.le)
        have hR := roundedAbs_sq_le (bigonGap (e.transHomeomorph Ψ q 0))
        have hR0 := roundedAbs_pos (bigonGap (e.transHomeomorph Ψ q 0))
        refine iff_of_false (fun h => ?_) (fun h => ?_)
        · rw [← hcross h23] at h
          linarith
        · rw [← hpass h23] at h
          have h1 : bigonGap (e.transHomeomorph Ψ q 0) * bigonGap (e.transHomeomorph Ψ q 0) ≤
              289 := by
            have h2 := abs_le.1 hG
            nlinarith
          nlinarith
      · obtain ⟨h1, h2⟩ := hHout (e q 0) (by linarith [not_lt.1 h23])
        rw [h1, h2]
        exact or_comm
  refine LoopSkein.mk_eq_of_isotopic T R A (isotopic_of_two_graphs hB he hW (hms.sub hHs)
    (hms.add hHs) hg₂ hg₁ hHW (fun x hx' => ⟨(hgW x hx').2, (hgW x hx').1⟩)
    (fun x hx' => by linarith [hHpos x hx']) hgord hr'lt hside' hD₀g
    (fun q hq h1 h2 => (hD q hq h1 h2).trans or_comm) ?_)
  intro q hq
  have h1 := hoff₀ q fun hq' hqW => hq hq' (hwin (e q) hqW)
  have h2 := hoff q hq
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- The second Reidemeister move for two graphs in a window, when the first graph is the
upper one at the right side of the window. -/
theorem LoopSkein.mk_eq_of_graphs_of_lt [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hfW : ∀ x, |x - z₀ 0| ≤ r₁ → |f₁ x - z₀ 1| < r₂ ∧ |f₂ x - z₀ 1| < r₂)
    (hgW : ∀ x, |x - z₀ 0| ≤ r₁ → |g₁ x - z₀ 1| < r₂ ∧ |g₂ x - z₀ 1| < r₂)
    {D D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0)))
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ e q 1 = g₁ (e q 0) ∨ e q 1 = g₂ (e q 0)))
    {x₁ x₂ : ℝ} (hx₁ : z₀ 0 - r₁ < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < z₀ 0 + r₁)
    (hzero : ∀ x, |x - z₀ 0| ≤ r₁ → (f₁ x = f₂ x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv f₁ x₁ ≠ deriv f₂ x₁) (hd₂ : deriv f₁ x₂ ≠ deriv f₂ x₂)
    (hg : ∀ x, |x - z₀ 0| ≤ r₁ → g₁ x ≠ g₂ x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f₁ x = g₁ x ∧ f₂ x = g₂ x)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[x₁, f₁ x₁]) =
      ((fun q => 0 < δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₁, f₁ x₁])) Prop))
    (hm₂ : D'.mark (e.symm !₂[x₂, f₁ x₂]) =
      ((fun q => δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₂, f₁ x₂])) Prop))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q)
    (hpos : f₂ (z₀ 0 + r₁) < f₁ (z₀ 0 + r₁)) :
    LoopSkein.mk T R A D' = LoopSkein.mk T R A D := by
  have hL : 0 < x₂ - x₁ := sub_pos.2 hx
  have hx₁W : |x₁ - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₂W : |x₂ - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith⟩
  -- the change of the first coordinate: the identity near `[x₁, x₂]`, stretching the window
  obtain ⟨α, hαs, hαs', hαm, hαmid, hαlo, hαhi⟩ := SmoothReparam.exists_homeomorph_eq_shift
    (p := z₀ 0 - r₁) (u₁ := (z₀ 0 - r₁ + x₁) / 2) (u₂ := (x₂ + (z₀ 0 + r₁)) / 2)
    (p' := z₀ 0 + r₁) (S := 3 * (x₂ - x₁)) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hαl : α (z₀ 0 - r₁) = z₀ 0 - r₁ - 3 * (x₂ - x₁) := hαlo _ le_rfl
  have hαr : α (z₀ 0 + r₁) = z₀ 0 + r₁ + 3 * (x₂ - x₁) := hαhi _ le_rfl
  have hαle := SmoothReparam.abs_apply_sub_le_iff hαm hαl hαr
  have hαlt := SmoothReparam.abs_apply_sub_lt_iff hαm hαl hαr
  have hαx₁ : α x₁ = x₁ := hαmid x₁ (by linarith) (by linarith)
  have hαx₂ : α x₂ = x₂ := hαmid x₂ (by linarith) (by linarith)
  have hkey : ∀ X, |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) → |α.symm X - z₀ 0| ≤ r₁ := fun X hX =>
    (hαle _).1 (by rwa [α.apply_symm_apply])
  have hαid : ∀ X, (z₀ 0 - r₁ + x₁) / 2 < X → X < (x₂ + (z₀ 0 + r₁)) / 2 → α.symm X = X :=
    fun X h1 h2 => by rw [α.symm_apply_eq, hαmid X h1.le h2.le]
  -- a bound of the four functions on the window
  obtain ⟨M₀, hM₀lt, hM₀⟩ : ∃ M₀ < r₂, ∀ x, |x - z₀ 0| ≤ r₁ → |f₁ x - z₀ 1| ≤ M₀ ∧
      |f₂ x - z₀ 1| ≤ M₀ ∧ |g₁ x - z₀ 1| ≤ M₀ ∧ |g₂ x - z₀ 1| ≤ M₀ := by
    have c₁ := hf₁.continuous
    have c₂ := hf₂.continuous
    have c₃ := hg₁.continuous
    have c₄ := hg₂.continuous
    have hΦ : Continuous fun x => max (max |f₁ x - z₀ 1| |f₂ x - z₀ 1|)
        (max |g₁ x - z₀ 1| |g₂ x - z₀ 1|) := by fun_prop
    obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : z₀ 0 - r₁ ≤ z₀ 0 + r₁)) hΦ.continuousOn
    have hxm' : |xm - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    refine ⟨_, max_lt (max_lt (hfW xm hxm').1 (hfW xm hxm').2)
      (max_lt (hgW xm hxm').1 (hgW xm hxm').2), fun x hx' => ?_⟩
    have h1 := isMaxOn_iff.1 hmax x
      ⟨by linarith [(abs_le.1 hx').1], by linarith [(abs_le.1 hx').2]⟩
    simp only [max_le_iff] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ x₁ hx₁W).1
  -- a bound of the difference of the derivatives in the new first coordinate
  have hcd : Continuous fun X => deriv (fun X => f₁ (α.symm X)) X -
      deriv (fun X => f₂ (α.symm X)) X :=
    ((hf₁.comp hαs').continuous_deriv (by simp)).sub ((hf₂.comp hαs').continuous_deriv (by simp))
  obtain ⟨Λ', hΛ'⟩ := (isCompact_Icc (a := x₁ - 2 * (x₂ - x₁))
    (b := x₂ + 2 * (x₂ - x₁))).exists_bound_of_continuousOn hcd.continuousOn
  have hΛ'0 : 0 ≤ Λ' := (norm_nonneg _).trans (hΛ' x₁ ⟨by linarith, by linarith⟩)
  have hS : 0 ≤ 25 * Λ' * (x₂ - x₁) := mul_nonneg (mul_nonneg (by norm_num) hΛ'0) hL.le
  -- the change of the second coordinate: the identity on the values, stretching the window
  obtain ⟨β, hβs, hβs', hβm, hβmid, hβlo, hβhi⟩ := SmoothReparam.exists_homeomorph_eq_shift
    (p := z₀ 1 - r₂) (u₁ := z₀ 1 - (M₀ + r₂) / 2) (u₂ := z₀ 1 + (M₀ + r₂) / 2)
    (p' := z₀ 1 + r₂) (S := 25 * Λ' * (x₂ - x₁) + 1) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hβl : β (z₀ 1 - r₂) = z₀ 1 - r₂ - (25 * Λ' * (x₂ - x₁) + 1) := hβlo _ le_rfl
  have hβr : β (z₀ 1 + r₂) = z₀ 1 + r₂ + (25 * Λ' * (x₂ - x₁) + 1) := hβhi _ le_rfl
  have hβle := SmoothReparam.abs_apply_sub_le_iff hβm hβl hβr
  have hβlt := SmoothReparam.abs_apply_sub_lt_iff hβm hβl hβr
  have hβid' : ∀ y, |y - z₀ 1| < (M₀ + r₂) / 2 → β y = y := fun y hy =>
    hβmid y (by linarith [(abs_lt.1 hy).1]) (by linarith [(abs_lt.1 hy).2])
  have hβid : ∀ y, |y - z₀ 1| ≤ M₀ → β y = y := fun y hy =>
    hβid' y (lt_of_le_of_lt hy (by linarith))
  -- the new functions take the values of the old ones
  have hval : ∀ X, |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
      β (f₁ (α.symm X)) = f₁ (α.symm X) ∧ β (f₂ (α.symm X)) = f₂ (α.symm X) ∧
      β (g₁ (α.symm X)) = g₁ (α.symm X) ∧ β (g₂ (α.symm X)) = g₂ (α.symm X) := fun X hX => by
    obtain ⟨h1, h2, h3, h4⟩ := hM₀ _ (hkey X hX)
    exact ⟨hβid _ h1, hβid _ h2, hβid _ h3, hβid _ h4⟩
  have hmidW : ∀ X, (z₀ 0 - r₁ + x₁) / 2 < X → X < (x₂ + (z₀ 0 + r₁)) / 2 →
      |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) := fun X h1 h2 =>
    abs_le.2 ⟨by linarith, by linarith⟩
  have hFeq : ∀ X, (z₀ 0 - r₁ + x₁) / 2 < X → X < (x₂ + (z₀ 0 + r₁)) / 2 →
      β (f₁ (α.symm X)) = f₁ X ∧ β (f₂ (α.symm X)) = f₂ X := fun X h1 h2 => by
    have h3 := hval X (hmidW X h1 h2)
    rw [h3.1, h3.2.1, hαid X h1 h2]
    exact ⟨rfl, rfl⟩
  -- the new coordinates
  set P := planeProd α β with hP
  have he₁ : IsSmoothChart (𝓡 2) (e.transHomeomorph P) :=
    he.transHomeomorph P (contDiff_planeProd hαs hβs) (contDiff_planeProd_symm hαs' hβs')
  have he₁0 : ∀ q, e.transHomeomorph P q 0 = α (e q 0) := fun q => rfl
  have he₁1 : ∀ q, e.transHomeomorph P q 1 = β (e q 1) := fun q => rfl
  have hR₂ : r₂ ≤ r₂ + (25 * Λ' * (x₂ - x₁) + 1) := by linarith
  -- the window
  have hW₁ : {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) ∧
      |z 1 - z₀ 1| ≤ r₂ + (25 * Λ' * (x₂ - x₁) + 1)} ⊆ (e.transHomeomorph P).target := by
    intro Z hZ
    have h0 : |α.symm (Z 0) - z₀ 0| ≤ r₁ := (hαle _).1 (by rw [α.apply_symm_apply]; exact hZ.1)
    have h1 : |β.symm (Z 1) - z₀ 1| ≤ r₂ := (hβle _).1 (by rw [β.apply_symm_apply]; exact hZ.2)
    exact hW ⟨h0, h1⟩
  have hfW₁ : ∀ X, |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
      |β (f₁ (α.symm X)) - z₀ 1| < r₂ + (25 * Λ' * (x₂ - x₁) + 1) ∧
      |β (f₂ (α.symm X)) - z₀ 1| < r₂ + (25 * Λ' * (x₂ - x₁) + 1) := fun X hX => by
    have h1 := hfW _ (hkey X hX)
    have h2 := hval X hX
    rw [h2.1, h2.2.1]
    exact ⟨h1.1.trans_le hR₂, h1.2.trans_le hR₂⟩
  have hgW₁ : ∀ X, |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
      |β (g₁ (α.symm X)) - z₀ 1| < r₂ + (25 * Λ' * (x₂ - x₁) + 1) ∧
      |β (g₂ (α.symm X)) - z₀ 1| < r₂ + (25 * Λ' * (x₂ - x₁) + 1) := fun X hX => by
    have h1 := hgW _ (hkey X hX)
    have h2 := hval X hX
    rw [h2.2.2.1, h2.2.2.2]
    exact ⟨h1.1.trans_le hR₂, h1.2.trans_le hR₂⟩
  -- the two diagrams in the new coordinates
  have hcar : ∀ (C : SurfaceDiagram B) (h₁ h₂ : ℝ → ℝ),
      (∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
        (q ∈ C.carrier ↔ e q 1 = h₁ (e q 0) ∨ e q 1 = h₂ (e q 0))) →
      ∀ q ∈ (e.transHomeomorph P).source,
        |e.transHomeomorph P q 0 - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
        |e.transHomeomorph P q 1 - z₀ 1| ≤ r₂ + (25 * Λ' * (x₂ - x₁) + 1) →
        (q ∈ C.carrier ↔
          e.transHomeomorph P q 1 = β (h₁ (α.symm (e.transHomeomorph P q 0))) ∨
          e.transHomeomorph P q 1 = β (h₂ (α.symm (e.transHomeomorph P q 0)))) := by
    intro C h₁ h₂ hC q hq h1 h2
    have hq' : q ∈ e.source := hq
    rw [he₁0] at h1
    rw [he₁1] at h2
    rw [hC q hq' ((hαle _).1 h1) ((hβle _).1 h2), he₁0, he₁1, α.symm_apply_apply,
      β.injective.eq_iff, β.injective.eq_iff]
  -- the crossings
  have hzero₁ : ∀ X, |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
      (β (f₁ (α.symm X)) = β (f₂ (α.symm X)) ↔ X = x₁ ∨ X = x₂) := fun X hX => by
    rw [β.injective.eq_iff, hzero _ (hkey X hX), α.symm_apply_eq, α.symm_apply_eq, hαx₁, hαx₂]
  have hu₁ : ∀ x₀, x₀ = x₁ ∨ x₀ = x₂ →
      (z₀ 0 - r₁ + x₁) / 2 < x₀ ∧ x₀ < (x₂ + (z₀ 0 + r₁)) / 2 := by
    rintro x₀ (rfl | rfl) <;> exact ⟨by linarith, by linarith⟩
  have hderiv : ∀ x₀, x₀ = x₁ ∨ x₀ = x₂ →
      deriv (fun X => β (f₁ (α.symm X))) x₀ = deriv f₁ x₀ ∧
      deriv (fun X => β (f₂ (α.symm X))) x₀ = deriv f₂ x₀ := by
    intro x₀ hx₀
    have hmem : Ioo ((z₀ 0 - r₁ + x₁) / 2) ((x₂ + (z₀ 0 + r₁)) / 2) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (hu₁ x₀ hx₀).1 (hu₁ x₀ hx₀).2
    have h1 : (fun X => β (f₁ (α.symm X))) =ᶠ[𝓝 x₀] f₁ :=
      Filter.eventually_of_mem hmem fun X hX => (hFeq X hX.1 hX.2).1
    have h2 : (fun X => β (f₂ (α.symm X))) =ᶠ[𝓝 x₀] f₂ :=
      Filter.eventually_of_mem hmem fun X hX => (hFeq X hX.1 hX.2).2
    exact ⟨h1.deriv_eq, h2.deriv_eq⟩
  have hd₁' : deriv (fun X => β (f₁ (α.symm X))) x₁ ≠ deriv (fun X => β (f₂ (α.symm X))) x₁ := by
    rw [(hderiv x₁ (Or.inl rfl)).1, (hderiv x₁ (Or.inl rfl)).2]
    exact hd₁
  have hd₂' : deriv (fun X => β (f₁ (α.symm X))) x₂ ≠ deriv (fun X => β (f₂ (α.symm X))) x₂ := by
    rw [(hderiv x₂ (Or.inr rfl)).1, (hderiv x₂ (Or.inr rfl)).2]
    exact hd₂
  have hg' : ∀ X, |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
      β (g₁ (α.symm X)) ≠ β (g₂ (α.symm X)) := fun X hX h =>
    hg _ (hkey X hX) (β.injective h)
  -- the sides
  have hr' : max (α (z₀ 0 + r) - z₀ 0) (z₀ 0 - α (z₀ 0 - r)) < r₁ + 3 * (x₂ - x₁) :=
    max_lt (by linarith [hαm (show z₀ 0 + r < z₀ 0 + r₁ by linarith)])
      (by linarith [hαm (show z₀ 0 - r₁ < z₀ 0 - r by linarith)])
  have hside' : ∀ X, max (α (z₀ 0 + r) - z₀ 0) (z₀ 0 - α (z₀ 0 - r)) ≤ |X - z₀ 0| →
      |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) →
      β (f₁ (α.symm X)) = β (g₁ (α.symm X)) ∧ β (f₂ (α.symm X)) = β (g₂ (α.symm X)) := by
    intro X h1 h2
    have hrx : r ≤ |α.symm X - z₀ 0| := by
      rcases le_abs.1 h1 with h | h
      · have h3 : α (z₀ 0 + r) ≤ α (α.symm X) := by
          rw [α.apply_symm_apply]
          linarith [le_max_left (α (z₀ 0 + r) - z₀ 0) (z₀ 0 - α (z₀ 0 - r))]
        exact le_abs.2 (Or.inl (by linarith [hαm.le_iff_le.1 h3]))
      · have h3 : α (α.symm X) ≤ α (z₀ 0 - r) := by
          rw [α.apply_symm_apply]
          linarith [le_max_right (α (z₀ 0 + r) - z₀ 0) (z₀ 0 - α (z₀ 0 - r))]
        exact le_abs.2 (Or.inr (by linarith [hαm.le_iff_le.1 h3]))
    obtain ⟨h5, h6⟩ := hside _ hrx (hkey X h2)
    rw [h5, h6]
    exact ⟨rfl, rfl⟩
  -- the derivative bound and the room in the second coordinate
  have hIcc : ∀ X ∈ Icc (x₁ - 2 * (x₂ - x₁)) (x₂ + 2 * (x₂ - x₁)),
      z₀ 0 - (r₁ + 3 * (x₂ - x₁)) < X ∧ X < z₀ 0 + (r₁ + 3 * (x₂ - x₁)) := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hΛ₁ : ∀ X ∈ Icc (x₁ - 2 * (x₂ - x₁)) (x₂ + 2 * (x₂ - x₁)),
      |deriv (fun X => β (f₁ (α.symm X))) X - deriv (fun X => β (f₂ (α.symm X))) X| ≤ Λ' := by
    intro X hX
    have hmem : Ioo (z₀ 0 - (r₁ + 3 * (x₂ - x₁))) (z₀ 0 + (r₁ + 3 * (x₂ - x₁))) ∈ 𝓝 X :=
      Ioo_mem_nhds (hIcc X hX).1 (hIcc X hX).2
    have hin : ∀ Y ∈ Ioo (z₀ 0 - (r₁ + 3 * (x₂ - x₁))) (z₀ 0 + (r₁ + 3 * (x₂ - x₁))),
        |Y - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) := fun Y hY =>
      abs_le.2 ⟨by linarith [hY.1], by linarith [hY.2]⟩
    have h1 : (fun X => β (f₁ (α.symm X))) =ᶠ[𝓝 X] fun X => f₁ (α.symm X) :=
      Filter.eventually_of_mem hmem fun Y hY => (hval Y (hin Y hY)).1
    have h2 : (fun X => β (f₂ (α.symm X))) =ᶠ[𝓝 X] fun X => f₂ (α.symm X) :=
      Filter.eventually_of_mem hmem fun Y hY => (hval Y (hin Y hY)).2.1
    rw [h1.deriv_eq, h2.deriv_eq]
    exact hΛ' X hX
  have hmid₁ : ∀ X ∈ Icc (x₁ - 2 * (x₂ - x₁)) (x₂ + 2 * (x₂ - x₁)),
      |(β (f₁ (α.symm X)) + β (f₂ (α.symm X))) / 2 - z₀ 1| + 25 * Λ' * (x₂ - x₁) <
        r₂ + (25 * Λ' * (x₂ - x₁) + 1) := by
    intro X hX
    have hXW : |X - z₀ 0| ≤ r₁ + 3 * (x₂ - x₁) :=
      abs_le.2 ⟨by linarith [(hIcc X hX).1], by linarith [(hIcc X hX).2]⟩
    have h1 := hfW _ (hkey X hXW)
    have h2 := hval X hXW
    rw [h2.1, h2.2.1]
    have h3 := abs_lt.1 h1.1
    have h4 := abs_lt.1 h1.2
    have h5 : |(f₁ (α.symm X) + f₂ (α.symm X)) / 2 - z₀ 1| < r₂ :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  -- the marks
  have hnear : ∀ x₀, x₀ = x₁ ∨ x₀ = x₂ →
      (e.transHomeomorph P).symm !₂[x₀, β (f₁ (α.symm x₀))] = e.symm !₂[x₀, f₁ x₀] ∧
      ∀ᶠ q in 𝓝 (e.symm !₂[x₀, f₁ x₀]),
        e.transHomeomorph P q 0 = e q 0 ∧ e.transHomeomorph P q 1 = e q 1 ∧
        β (f₁ (α.symm (e q 0))) = f₁ (e q 0) ∧ β (f₂ (α.symm (e q 0))) = f₂ (e q 0) := by
    intro x₀ hx₀
    obtain ⟨hu, hu'⟩ := hu₁ x₀ hx₀
    have hx₀W : |x₀ - z₀ 0| ≤ r₁ := by
      rcases hx₀ with rfl | rfl
      · exact hx₁W
      · exact hx₂W
    have hy₀ : |f₁ x₀ - z₀ 1| < (M₀ + r₂) / 2 :=
      lt_of_le_of_lt (hM₀ x₀ hx₀W).1 (by linarith)
    have hz : (!₂[x₀, f₁ x₀] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
      hW ⟨by simpa using hx₀W, by simpa using (hfW x₀ hx₀W).1.le⟩
    have hsrc : e.symm !₂[x₀, f₁ x₀] ∈ e.source := e.map_target hz
    refine ⟨?_, ?_⟩
    · show e.symm (P.symm !₂[x₀, β (f₁ (α.symm x₀))]) = _
      congr 1
      rw [hP, planeProd_symm_apply]
      have h1 : α.symm x₀ = x₀ := hαid x₀ hu hu'
      have h2 : β.symm (β (f₁ (α.symm x₀))) = f₁ x₀ := by rw [β.symm_apply_apply, h1]
      ext i
      fin_cases i
      · simpa using h1
      · simpa using h2
    · have hc0 : ContinuousAt (fun q => e q 0) (e.symm !₂[x₀, f₁ x₀]) :=
        (continuous_plane_apply 0).continuousAt.comp (e.continuousAt hsrc)
      have hc1 : ContinuousAt (fun q => e q 1) (e.symm !₂[x₀, f₁ x₀]) :=
        (continuous_plane_apply 1).continuousAt.comp (e.continuousAt hsrc)
      have hv0 : e (e.symm !₂[x₀, f₁ x₀]) 0 = x₀ := by rw [e.right_inv hz]; simp
      have hv1 : e (e.symm !₂[x₀, f₁ x₀]) 1 = f₁ x₀ := by rw [e.right_inv hz]; simp
      have hm0 : Ioo ((z₀ 0 - r₁ + x₁) / 2) ((x₂ + (z₀ 0 + r₁)) / 2) ∈
          𝓝 (e (e.symm !₂[x₀, f₁ x₀]) 0) := by
        rw [hv0]
        exact Ioo_mem_nhds hu hu'
      have hm1 : Ioo (z₀ 1 - (M₀ + r₂) / 2) (z₀ 1 + (M₀ + r₂) / 2) ∈
          𝓝 (e (e.symm !₂[x₀, f₁ x₀]) 1) := by
        rw [hv1]
        exact Ioo_mem_nhds (by linarith [(abs_lt.1 hy₀).1]) (by linarith [(abs_lt.1 hy₀).2])
      filter_upwards [hc0.eventually_mem hm0, hc1.eventually_mem hm1] with q hq0 hq1
      have h3 := hFeq (e q 0) hq0.1 hq0.2
      exact ⟨by rw [he₁0, hαmid _ hq0.1.le hq0.2.le],
        by rw [he₁1, hβmid _ hq1.1.le hq1.2.le], h3.1, h3.2⟩
  have hm₁' : D'.mark ((e.transHomeomorph P).symm !₂[x₁, β (f₁ (α.symm x₁))]) =
      ((fun q => 0 < δ * ((e.transHomeomorph P q 1 -
          β (f₁ (α.symm (e.transHomeomorph P q 0)))) *
        (e.transHomeomorph P q 1 - β (f₂ (α.symm (e.transHomeomorph P q 0))))) : F → Prop) :
        Filter.Germ (𝓝 ((e.transHomeomorph P).symm !₂[x₁, β (f₁ (α.symm x₁))])) Prop) := by
    obtain ⟨hp, hev⟩ := hnear x₁ (Or.inl rfl)
    rw [hp, hm₁, germ_eq_iff]
    filter_upwards [hev] with q hq
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
  have hm₂' : D'.mark ((e.transHomeomorph P).symm !₂[x₂, β (f₁ (α.symm x₂))]) =
      ((fun q => δ * ((e.transHomeomorph P q 1 -
          β (f₁ (α.symm (e.transHomeomorph P q 0)))) *
        (e.transHomeomorph P q 1 - β (f₂ (α.symm (e.transHomeomorph P q 0))))) < 0 : F → Prop) :
        Filter.Germ (𝓝 ((e.transHomeomorph P).symm !₂[x₂, β (f₁ (α.symm x₂))])) Prop) := by
    obtain ⟨hp, hev⟩ := hnear x₂ (Or.inr rfl)
    rw [hp, hm₂, germ_eq_iff]
    filter_upwards [hev] with q hq
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
  -- outside the window, and the order at the right side
  have hoff₁ : ∀ q, (q ∈ (e.transHomeomorph P).source →
      ¬ (|e.transHomeomorph P q 0 - z₀ 0| < r₁ + 3 * (x₂ - x₁) ∧
        |e.transHomeomorph P q 1 - z₀ 1| < r₂ + (25 * Λ' * (x₂ - x₁) + 1))) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q := by
    intro q hq
    refine hoff q fun hq' hqW => hq hq' ⟨?_, ?_⟩
    · rw [he₁0]
      exact (hαlt _).2 hqW.1
    · rw [he₁1]
      exact (hβlt _).2 hqW.2
  have hpos₁ : β (f₂ (α.symm (z₀ 0 + (r₁ + 3 * (x₂ - x₁))))) <
      β (f₁ (α.symm (z₀ 0 + (r₁ + 3 * (x₂ - x₁))))) := by
    have h1 : α.symm (z₀ 0 + (r₁ + 3 * (x₂ - x₁))) = z₀ 0 + r₁ := by
      rw [α.symm_apply_eq, hαr]
      ring
    have h2 := hval (z₀ 0 + (r₁ + 3 * (x₂ - x₁)))
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [h2.1, h2.2.1, h1]
    exact hpos
  exact LoopSkein.mk_eq_of_graphs_aux R A hB hT he₁ hW₁ (hβs.comp (hf₁.comp hαs'))
    (hβs.comp (hf₂.comp hαs')) (hβs.comp (hg₁.comp hαs')) (hβs.comp (hg₂.comp hαs')) hfW₁ hgW₁
    (hcar D' f₁ f₂ hD') (hcar D g₁ g₂ hD) hx (by linarith) (by linarith) hzero₁ hd₁' hd₂' hg'
    hr' hside' hΛ₁ hmid₁ hδ hm₁' hm₂' hoff₁ hpos₁

/-- **The second Reidemeister move for two graphs in a window.**  Let `e` be smooth
plane coordinates whose image contains the closed window `|x - z₀ 0| ≤ r₁`, `|y - z₀ 1| ≤ r₂`.
In the window let `D'` be the union of the graphs of `f₁` and `f₂`, which cross exactly over
`x₁ < x₂`, transversally, with marks of opposite types at the two crossings (the same strand is
over at both); let `D` be, in the window, the union of the two disjoint graphs of `g₁` and `g₂`,
which agree with `f₁` and `f₂` near the two sides of the window; and let `D` and `D'` coincide
outside the open window.  Then `D'` and `D` have the same class. -/
theorem LoopSkein.mk_eq_of_graphs [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hfW : ∀ x, |x - z₀ 0| ≤ r₁ → |f₁ x - z₀ 1| < r₂ ∧ |f₂ x - z₀ 1| < r₂)
    (hgW : ∀ x, |x - z₀ 0| ≤ r₁ → |g₁ x - z₀ 1| < r₂ ∧ |g₂ x - z₀ 1| < r₂)
    {D D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0)))
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ e q 1 = g₁ (e q 0) ∨ e q 1 = g₂ (e q 0)))
    {x₁ x₂ : ℝ} (hx₁ : z₀ 0 - r₁ < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < z₀ 0 + r₁)
    (hzero : ∀ x, |x - z₀ 0| ≤ r₁ → (f₁ x = f₂ x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv f₁ x₁ ≠ deriv f₂ x₁) (hd₂ : deriv f₁ x₂ ≠ deriv f₂ x₂)
    (hg : ∀ x, |x - z₀ 0| ≤ r₁ → g₁ x ≠ g₂ x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f₁ x = g₁ x ∧ f₂ x = g₂ x)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[x₁, f₁ x₁]) =
      ((fun q => 0 < δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₁, f₁ x₁])) Prop))
    (hm₂ : D'.mark (e.symm !₂[x₂, f₁ x₂]) =
      ((fun q => δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₂, f₁ x₂])) Prop))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    LoopSkein.mk T R A D' = LoopSkein.mk T R A D := by
  have hr₁ : 0 ≤ r₁ := by
    have h1 : z₀ 0 - r₁ < z₀ 0 + r₁ := hx₁.trans (hx.trans hx₂)
    linarith
  have hend : |z₀ 0 + r₁ - z₀ 0| ≤ r₁ := by rw [add_sub_cancel_left, abs_of_nonneg hr₁]
  have hne : f₁ (z₀ 0 + r₁) ≠ f₂ (z₀ 0 + r₁) := fun h => by
    rcases (hzero _ hend).1 h with h1 | h1 <;> linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- the second graph is the upper one at the right side: exchange the two graphs
    have hf₁₂ : ∀ x, |x - z₀ 0| ≤ r₁ → f₁ x = f₂ x → x = x₁ ∨ x = x₂ := fun x hx' h =>
      (hzero x hx').1 h
    have e₁ : f₂ x₁ = f₁ x₁ :=
      ((hzero x₁ (abs_le.2 ⟨by linarith, by linarith⟩)).2 (Or.inl rfl)).symm
    have e₂ : f₂ x₂ = f₁ x₂ :=
      ((hzero x₂ (abs_le.2 ⟨by linarith, by linarith⟩)).2 (Or.inr rfl)).symm
    refine LoopSkein.mk_eq_of_graphs_of_lt R A hB hT he hW hf₂ hf₁ hg₂ hg₁
      (fun x hx' => ⟨(hfW x hx').2, (hfW x hx').1⟩) (fun x hx' => ⟨(hgW x hx').2, (hgW x hx').1⟩)
      (fun q hq h1 h2 => (hD' q hq h1 h2).trans or_comm)
      (fun q hq h1 h2 => (hD q hq h1 h2).trans or_comm) hx₁ hx hx₂
      (fun x hx' => eq_comm.trans (hzero x hx')) (Ne.symm hd₁) (Ne.symm hd₂)
      (fun x hx' => (hg x hx').symm) hr
      (fun x h1 h2 => ⟨(hside x h1 h2).2, (hside x h1 h2).1⟩) hδ ?_ ?_ hoff hlt
    · rw [e₁, hm₁]
      exact congrArg _ (funext fun q => by rw [mul_comm (e q 1 - f₁ (e q 0))])
    · rw [e₂, hm₂]
      exact congrArg _ (funext fun q => by rw [mul_comm (e q 1 - f₁ (e q 0))])
  · exact LoopSkein.mk_eq_of_graphs_of_lt R A hB hT he hW hf₁ hf₂ hg₁ hg₂ hfW hgW hD' hD hx₁ hx
      hx₂ hzero hd₁ hd₂ hg hr hside hδ hm₁ hm₂ hoff hlt

/-- **The second Reidemeister move for two graphs in a window**, with
the marks given through the slopes.  In the situation of `Skein.LoopSkein.mk_eq_of_graphs` let
the marked pair of corners of `D'` at each of the two crossings be the set on which
`(y - f₁ x) (y - f₂ x)` has the sign of `ζ (f₁' - f₂')`, the difference of the slopes at the
crossing, for one sign `ζ`: this is the mark of a crossing at which the graph of `f₁` is the
upper strand if `ζ = 1` and the lower strand if `ζ = -1`.  Then `D'` and `D` have the same
class. -/
theorem LoopSkein.mk_eq_of_graphs_of_over [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hfW : ∀ x, |x - z₀ 0| ≤ r₁ → |f₁ x - z₀ 1| < r₂ ∧ |f₂ x - z₀ 1| < r₂)
    (hgW : ∀ x, |x - z₀ 0| ≤ r₁ → |g₁ x - z₀ 1| < r₂ ∧ |g₂ x - z₀ 1| < r₂)
    {D D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0)))
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ e q 1 = g₁ (e q 0) ∨ e q 1 = g₂ (e q 0)))
    {x₁ x₂ : ℝ} (hx₁ : z₀ 0 - r₁ < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < z₀ 0 + r₁)
    (hzero : ∀ x, |x - z₀ 0| ≤ r₁ → (f₁ x = f₂ x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv f₁ x₁ ≠ deriv f₂ x₁) (hd₂ : deriv f₁ x₂ ≠ deriv f₂ x₂)
    (hg : ∀ x, |x - z₀ 0| ≤ r₁ → g₁ x ≠ g₂ x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f₁ x = g₁ x ∧ f₂ x = g₂ x)
    {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1)
    (hm₁ : D'.mark (e.symm !₂[x₁, f₁ x₁]) =
      ((fun q => 0 < ζ * (deriv f₁ x₁ - deriv f₂ x₁) *
        ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₁, f₁ x₁])) Prop))
    (hm₂ : D'.mark (e.symm !₂[x₂, f₁ x₂]) =
      ((fun q => 0 < ζ * (deriv f₁ x₂ - deriv f₂ x₂) *
        ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₂, f₁ x₂])) Prop))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    LoopSkein.mk T R A D' = LoopSkein.mk T R A D := by
  have hx₁W : |x₁ - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₂W : |x₂ - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith⟩
  -- the differences of the slopes at the two crossings have opposite signs
  have hdiff : Differentiable ℝ fun x => f₁ x - f₂ x :=
    (hf₁.differentiable (by simp)).sub (hf₂.differentiable (by simp))
  have hdd : ∀ x, deriv (fun x => f₁ x - f₂ x) x = deriv f₁ x - deriv f₂ x := fun x =>
    deriv_sub (hf₁.differentiable (by simp) x) (hf₂.differentiable (by simp) x)
  have hopp : (deriv f₁ x₁ - deriv f₂ x₁) * (deriv f₁ x₂ - deriv f₂ x₂) < 0 := by
    have h := deriv_mul_deriv_neg_of_zeros hdiff hx
      (sub_eq_zero.2 ((hzero x₁ hx₁W).2 (Or.inl rfl)))
      (sub_eq_zero.2 ((hzero x₂ hx₂W).2 (Or.inr rfl)))
      (fun x hx' h0 => by
        rcases (hzero x (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)).1
          (sub_eq_zero.1 h0) with h1 | h1
        · exact absurd h1 (ne_of_gt hx'.1)
        · exact absurd h1 (ne_of_lt hx'.2))
      (by rw [hdd]; exact sub_ne_zero.2 hd₁) (by rw [hdd]; exact sub_ne_zero.2 hd₂)
    rwa [hdd, hdd] at h
  have hζ2 : ζ * ζ = 1 := by rcases hζ with rfl | rfl <;> norm_num
  have hopp' : ζ * (deriv f₁ x₁ - deriv f₂ x₁) * (ζ * (deriv f₁ x₂ - deriv f₂ x₂)) < 0 := by
    have h1 : ζ * (deriv f₁ x₁ - deriv f₂ x₁) * (ζ * (deriv f₁ x₂ - deriv f₂ x₂)) =
        ζ * ζ * ((deriv f₁ x₁ - deriv f₂ x₁) * (deriv f₁ x₂ - deriv f₂ x₂)) := by ring
    rw [h1, hζ2, one_mul]
    exact hopp
  rcases lt_or_gt_of_ne (show ζ * (deriv f₁ x₁ - deriv f₂ x₁) ≠ 0 from fun h0 => by
    rw [h0, zero_mul] at hopp'
    exact lt_irrefl _ hopp') with hneg | hpos
  · -- the marked corners at the first crossing are those between the graphs
    have h2 : 0 < ζ * (deriv f₁ x₂ - deriv f₂ x₂) := pos_of_mul_neg_right hopp' hneg.le
    refine LoopSkein.mk_eq_of_graphs R A hB hT he hW hf₁ hf₂ hg₁ hg₂ hfW hgW hD' hD hx₁ hx hx₂
      hzero hd₁ hd₂ hg hr hside (δ := -1) (Or.inr rfl) ?_ ?_ hoff
    · rw [hm₁]
      exact congrArg _ (funext fun q => propext
        ⟨fun h => by linarith [neg_of_mul_pos_right h hneg.le],
          fun h => mul_pos_of_neg_of_neg hneg (by linarith)⟩)
    · rw [hm₂]
      exact congrArg _ (funext fun q => propext
        ⟨fun h => by linarith [(pos_iff_pos_of_mul_pos h).1 h2],
          fun h => mul_pos h2 (by linarith)⟩)
  · have h2 : ζ * (deriv f₁ x₂ - deriv f₂ x₂) < 0 := neg_of_mul_neg_right hopp' hpos.le
    refine LoopSkein.mk_eq_of_graphs R A hB hT he hW hf₁ hf₂ hg₁ hg₂ hfW hgW hD' hD hx₁ hx hx₂
      hzero hd₁ hd₂ hg hr hside (δ := 1) (Or.inl rfl) ?_ ?_ hoff
    · rw [hm₁]
      exact congrArg _ (funext fun q => propext
        ⟨fun h => by linarith [(pos_iff_pos_of_mul_pos h).1 hpos],
          fun h => mul_pos hpos (by linarith)⟩)
    · rw [hm₂]
      exact congrArg _ (funext fun q => propext
        ⟨fun h => by linarith [neg_of_mul_pos_right h h2.le],
          fun h => mul_pos_of_neg_of_neg h2 (by linarith)⟩)

end Skein
