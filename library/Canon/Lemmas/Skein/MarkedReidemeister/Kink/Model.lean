/-
The map of space which puts a kink on a sloped band.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Window

/-!
# The kink map

Let `d = (d₁, d₂)` be a smooth plane curve, the deviation of a curve `γ_u (t) = (t, 0) + u d (t)`
from the straight line, and `θ` a cut-off function.  The *kink map* at the time `u` is the map
of space

  `(x, y, z) ↦ (x, y, z) + θ (y) θ (z - x) (u d (x) + y J d' (x), 0)`,

where `J` is the rotation of the plane by a quarter turn.  It keeps the heights `z`.  It maps
the point `(t, r, t)` of the sloped band `z = x`, for `r` near `0`, to the point
`(γ_u (t) + r N (t), t)`, where `N = J γ_1'` is the normal field of the curve `γ_1`: the sloped
band becomes the band over the curve `γ_u` at the heights `t`, framed by the horizontal field
`N`.  At the time `1` this is the blackboard band over `γ_1`; at the time `0` it is the straight
sloped band with the framing turned as the normal of `γ_1` turns.

## Main definitions

* `Skein.FramedKink.kinkMap`: the kink map.
* `Skein.FramedKink.kinkStrip`: the band `(t, r) ↦ (γ_u (t) + r N (t), t)`.
* `Skein.FramedKink.kinkBox`: a compact box outside of which the kink map is the identity.
* `Skein.FramedKink.bumpKinkMap`: the kink map of sign `h` and size `u` for the kink of the bump,
  whose deviation is `d (t) = (-2 t β(t), h β(t))`.

## Main results

* `Skein.FramedKink.contDiff_kinkMap`: the kink map is smooth in the time and the point.
* `Skein.FramedKink.kinkMap_of_notMem_kinkBox`: the kink map is the identity outside the box.
* `Skein.FramedKink.kinkMap_band`: the kink map on the sloped band.
* `Skein.FramedKink.injective_fderiv_kinkStrip`: the band over `γ_u` is immersed along its core.
* `Skein.FramedKink.bumpKinkMap_band`: the kink map of the bump maps the sloped strip of a window
  to the band `Skein.FramedKink.kinkBand` with a kink.
* `Skein.FramedKink.injective_fderiv_kinkBand`: the band with a kink is immersed along its core.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.FramedKink

/-- The displacement of the kink map at the time `u`: at the point `(x, y, z)` it is the
horizontal vector `θ (y) θ (z - x) (u d (x) + y J d' (x))`, where `d = (d₁, d₂)` and `J` is the
rotation by a quarter turn. -/
def kinkShift (θ d₁ d₂ : ℝ → ℝ) (u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (θ (q 1) * θ (q 2 - q 0)) •
    !₂[u * d₁ (q 0) - q 1 * deriv d₂ (q 0), u * d₂ (q 0) + q 1 * deriv d₁ (q 0), 0]

/-- The kink map at the time `u`: the point `(x, y, z)` is moved by the horizontal vector
`θ (y) θ (z - x) (u d (x) + y J d' (x))`. -/
def kinkMap (θ d₁ d₂ : ℝ → ℝ) (u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  q + kinkShift θ d₁ d₂ u q

/-- The band over the curve `γ_u (t) = (t, 0) + u d (t)` at the heights `t`, framed by the
horizontal normal field `N = J γ_1'` of the curve `γ_1`: the map
`(t, r) ↦ (γ_u (t) + r N (t), t)`. -/
def kinkStrip (d₁ d₂ : ℝ → ℝ) (u : ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1 + u * d₁ x.1 - x.2 * deriv d₂ x.1, u * d₂ x.1 + x.2 * (1 + deriv d₁ x.1), x.1]

/-- The box `|x| ≤ 1`, `|y| ≤ ρ`, `|z - x| ≤ ρ` of space. -/
def kinkBox (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ ρ ∧ |q 2 - q 0| ≤ ρ}

variable {θ d₁ d₂ : ℝ → ℝ}

/-- The kink map fixes the points at which the first cut-off vanishes. -/
theorem kinkMap_of_cutoff_left {q : EuclideanSpace ℝ (Fin 3)} (h : θ (q 1) = 0) (u : ℝ) :
    kinkMap θ d₁ d₂ u q = q := by
  simp [kinkMap, kinkShift, h]

/-- The kink map fixes the points at which the second cut-off vanishes. -/
theorem kinkMap_of_cutoff_right {q : EuclideanSpace ℝ (Fin 3)} (h : θ (q 2 - q 0) = 0) (u : ℝ) :
    kinkMap θ d₁ d₂ u q = q := by
  simp [kinkMap, kinkShift, h]

/-- The kink map fixes the points over which the deviation and its velocity vanish. -/
theorem kinkMap_of_dev {q : EuclideanSpace ℝ (Fin 3)} (h1 : d₁ (q 0) = 0) (h2 : d₂ (q 0) = 0)
    (h1' : deriv d₁ (q 0) = 0) (h2' : deriv d₂ (q 0) = 0) (u : ℝ) :
    kinkMap θ d₁ d₂ u q = q := by
  have h0 : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp
  simp [kinkMap, kinkShift, h1, h2, h1', h2', h0]

/-- **The kink map is the identity outside a box**, if the cut-off vanishes outside
`(-ρ, ρ)` and the deviation vanishes with its velocity outside `(-1, 1)`. -/
theorem kinkMap_of_notMem_kinkBox {ρ : ℝ} (hθ : ∀ w, ρ ≤ |w| → θ w = 0)
    (hd : ∀ t, 1 ≤ |t| → d₁ t = 0 ∧ d₂ t = 0 ∧ deriv d₁ t = 0 ∧ deriv d₂ t = 0) (u : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∉ kinkBox ρ) : kinkMap θ d₁ d₂ u q = q := by
  by_cases h0 : |q 0| ≤ 1
  · by_cases h1 : |q 1| ≤ ρ
    · have h2 : ¬ |q 2 - q 0| ≤ ρ := fun h2 => hq ⟨h0, h1, h2⟩
      exact kinkMap_of_cutoff_right (hθ _ (not_le.1 h2).le) u
    · exact kinkMap_of_cutoff_left (hθ _ (not_le.1 h1).le) u
  · obtain ⟨e1, e2, e3, e4⟩ := hd (q 0) (not_le.1 h0).le
    exact kinkMap_of_dev e1 e2 e3 e4 u

/-- The box of the kink map is compact. -/
theorem isCompact_kinkBox (ρ : ℝ) : IsCompact (kinkBox ρ) := by
  have c0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have c1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have c2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hclosed : IsClosed (kinkBox ρ) :=
    (isClosed_le c0.abs continuous_const).inter
      ((isClosed_le c1.abs continuous_const).inter
        (isClosed_le (c2.sub c0).abs continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := 1 + |ρ| + (|ρ| + 1))).subset fun q hq => ?_
  obtain ⟨h0, h1, h2⟩ := hq
  rw [mem_closedBall_zero_iff]
  have hnorm : ‖q‖ ≤ |q 0| + |q 1| + |q 2| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2), sq_abs (q 0), sq_abs (q 1),
      sq_abs (q 2)]
  have h3 : |q 2| ≤ |ρ| + 1 := by
    have e : q 2 = (q 2 - q 0) + q 0 := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (h2.trans (le_abs_self ρ)) h0)
  linarith [h1.trans (le_abs_self ρ)]

/-- **The kink map is smooth** in the time and the point. -/
theorem contDiff_kinkMap (hθ : ContDiff ℝ ∞ θ) (hd₁ : ContDiff ℝ ∞ d₁) (hd₂ : ContDiff ℝ ∞ d₂) :
    ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => kinkMap θ d₁ d₂ z.1 z.2 := by
  have c0 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 0 :=
    contDiff_euclidean.1 contDiff_snd 0
  have c1 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 1 :=
    contDiff_euclidean.1 contDiff_snd 1
  have c2 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 2 :=
    contDiff_euclidean.1 contDiff_snd 2
  have hd₁' : ContDiff ℝ ∞ (deriv d₁) := (contDiff_infty_iff_deriv.1 hd₁).2
  have hd₂' : ContDiff ℝ ∞ (deriv d₂) := (contDiff_infty_iff_deriv.1 hd₂).2
  have hcut : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      θ (z.2 1) * θ (z.2 2 - z.2 0) := (hθ.comp c1).mul (hθ.comp (c2.sub c0))
  have hvec : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (!₂[z.1 * d₁ (z.2 0) - z.2 1 * deriv d₂ (z.2 0),
        z.1 * d₂ (z.2 0) + z.2 1 * deriv d₁ (z.2 0), 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using (contDiff_fst.mul (hd₁.comp c0)).sub (c1.mul (hd₂'.comp c0))
    · simpa using (contDiff_fst.mul (hd₂.comp c0)).add (c1.mul (hd₁'.comp c0))
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × EuclideanSpace ℝ (Fin 3) => (0 : ℝ))
  exact contDiff_snd.add (hcut.smul hvec)

/-- **The kink map on the sloped band**: the point `(t, r, t)`, with `r` where the cut-off is
`1`, is mapped to the point `(γ_u (t) + r N (t), t)`. -/
theorem kinkMap_band (hθ0 : θ 0 = 1) {r : ℝ} (hr : θ r = 1) (u t : ℝ) :
    kinkMap θ d₁ d₂ u !₂[t, r, t] = kinkStrip d₁ d₂ u (t, r) := by
  ext i
  fin_cases i <;> simp [kinkMap, kinkShift, kinkStrip, hθ0, hr] <;> ring

/-- The differential of the band over `γ_u` at a point of its core: the velocity
`(γ_u' (t), 1)` of the core in the direction of the core and the normal `(N (t), 0)` in the
transverse direction. -/
theorem hasFDerivAt_kinkStrip (hd₁ : ContDiff ℝ ∞ d₁) (hd₂ : ContDiff ℝ ∞ d₂) (u t : ℝ) :
    HasFDerivAt (kinkStrip d₁ d₂ u)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (!₂[1 + u * deriv d₁ t, u * deriv d₂ t, 1] : EuclideanSpace ℝ (Fin 3)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (!₂[-deriv d₂ t, 1 + deriv d₁ t, 0] : EuclideanSpace ℝ (Fin 3))) (t, 0) := by
  have hd₁' : ContDiff ℝ ∞ (deriv d₁) := (contDiff_infty_iff_deriv.1 hd₁).2
  have hd₂' : ContDiff ℝ ∞ (deriv d₂) := (contDiff_infty_iff_deriv.1 hd₂).2
  have k1 : HasDerivAt d₁ (deriv d₁ t) t := (hd₁.differentiable (by simp) t).hasDerivAt
  have k2 : HasDerivAt d₂ (deriv d₂ t) t := (hd₂.differentiable (by simp) t).hasDerivAt
  have k1' : HasDerivAt (deriv d₁) (deriv (deriv d₁) t) t :=
    (hd₁'.differentiable (by simp) t).hasDerivAt
  have k2' : HasDerivAt (deriv d₂) (deriv (deriv d₂) t) t :=
    (hd₂'.differentiable (by simp) t).hasDerivAt
  -- the core and the normal field
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[s + u * d₁ s, u * d₂ s, s] with hc
  set N : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[-deriv d₂ s, 1 + deriv d₁ s, 0] with hN
  have hcd : HasDerivAt c
      (!₂[1 + u * deriv d₁ t, u * deriv d₂ t, 1] : EuclideanSpace ℝ (Fin 3)) t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · show HasDerivAt (fun s => s + u * d₁ s) (1 + u * deriv d₁ t) t
      exact (hasDerivAt_id' t).add (k1.const_mul u)
    · show HasDerivAt (fun s => u * d₂ s) (u * deriv d₂ t) t
      exact k2.const_mul u
    · show HasDerivAt (fun s : ℝ => s) 1 t
      exact hasDerivAt_id' t
  have hNd : DifferentiableAt ℝ N t := by
    have h1 : HasDerivAt N
        (!₂[-deriv (deriv d₂) t, deriv (deriv d₁) t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
      rw [Knot.hasDerivAt_euclidean_iff]
      intro i
      fin_cases i
      · show HasDerivAt (fun s => -deriv d₂ s) (-deriv (deriv d₂) t) t
        exact k2'.neg
      · show HasDerivAt (fun s => 1 + deriv d₁ s) (deriv (deriv d₁) t) t
        exact k1'.const_add 1
      · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
        exact hasDerivAt_const t (0 : ℝ)
    exact h1.differentiableAt
  have hstrip : kinkStrip d₁ d₂ u = fun x : ℝ × ℝ => c x.1 + x.2 • N x.1 := by
    funext x
    ext i
    fin_cases i <;> simp [kinkStrip, hc, hN]
    ring
  rw [hstrip]
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => c x.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (!₂[1 + u * deriv d₁ t, u * deriv d₂ t, 1] : EuclideanSpace ℝ (Fin 3))) (t, 0) := by
    have hcd' : HasDerivAt c
        (!₂[1 + u * deriv d₁ t, u * deriv d₂ t, 1] : EuclideanSpace ℝ (Fin 3))
        ((t, (0 : ℝ)) : ℝ × ℝ).1 := hcd
    refine (hcd'.hasFDerivAt.comp (t, (0 : ℝ)) hasFDerivAt_fst).congr_fderiv ?_
    ext v <;> simp
  have hF : HasFDerivAt (fun x : ℝ × ℝ => N x.1)
      ((fderiv ℝ N t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t, 0) :=
    HasFDerivAt.comp (g := N) (t, (0 : ℝ)) hNd.hasFDerivAt hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2 • N x.1)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (N t)) (t, 0) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).smul hF).congr_fderiv ?_
    simp
  exact h1.add h2

/-- **The band over `γ_u` is immersed along its core**, at the parameters at which the velocity
of the curve `γ_1` does not vanish. -/
theorem injective_fderiv_kinkStrip (hd₁ : ContDiff ℝ ∞ d₁) (hd₂ : ContDiff ℝ ∞ d₂) (u : ℝ)
    {t : ℝ} (ht : 1 + deriv d₁ t ≠ 0 ∨ deriv d₂ t ≠ 0) :
    Function.Injective (fderiv ℝ (kinkStrip d₁ d₂ u) (t, 0)) := by
  rw [(hasFDerivAt_kinkStrip hd₁ hd₂ u t).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨α, β⟩ := v
  have e0 : α * (1 + u * deriv d₁ t) + β * -deriv d₂ t = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
    simpa using this
  have e1 : α * (u * deriv d₂ t) + β * (1 + deriv d₁ t) = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
    simpa using this
  have e2 : α = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
    simpa using this
  rw [e2] at e0 e1
  have hβ : β = 0 := by
    rcases ht with h1 | h1
    · exact (mul_eq_zero.1 (by linarith : β * (1 + deriv d₁ t) = 0)).resolve_right h1
    · exact (mul_eq_zero.1 (by linarith : β * deriv d₂ t = 0)).resolve_right h1
  rw [e2, hβ]
  rfl

/-! ### The kink maps of the bump -/

/-- The cut-off function of the kink maps of the bump: it is `1` on `[-1/2, 1/2]` and vanishes
outside `(-1, 1)`. -/
def cutoff (w : ℝ) : ℝ :=
  Real.smoothTransition ((1 - w ^ 2) * (4 / 3))

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)

/-- The cut-off function is `1` on `[-1/2, 1/2]`. -/
theorem cutoff_of_abs_le {w : ℝ} (h : |w| ≤ 1 / 2) : cutoff w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := sq_abs w
  nlinarith [abs_nonneg w]

/-- The cut-off function vanishes outside `(-1, 1)`. -/
theorem cutoff_of_one_le_abs {w : ℝ} (h : 1 ≤ |w|) : cutoff w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := sq_abs w
  nlinarith [abs_nonneg w]

/-- The kink map of sign `h` and size `u` for the kink of the bump: the kink map of the
deviation `t ↦ (-2 t β(t), h β(t))` of the kink from the first axis. -/
def bumpKinkMap (h u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  kinkMap cutoff (fun t => -(2 * t * bump t)) (fun t => h * bump t) u q

/-- The velocity of the first coordinate of the deviation of the kink. -/
theorem deriv_neg_two_mul_bump (t : ℝ) :
    deriv (fun t => -(2 * t * bump t)) t = -(2 * bump t + 2 * t * deriv bump t) := by
  have h : HasDerivAt (fun t => -(2 * t * bump t)) (-(2 * 1 * bump t + 2 * t * deriv bump t)) t :=
    ((((hasDerivAt_id t).const_mul 2)).mul (differentiable_bump t).hasDerivAt).neg
  rw [h.deriv]
  ring

/-- The velocity of the second coordinate of the deviation of the kink. -/
theorem deriv_const_mul_bump (h t : ℝ) : deriv (fun t => h * bump t) t = h * deriv bump t :=
  ((differentiable_bump t).hasDerivAt.const_mul h).deriv

/-- The band over the kink of size `u` framed by the normal of the full kink is the band
`kinkBand`, on the side `τ`. -/
theorem kinkStrip_bump (h u τ t r : ℝ) :
    kinkStrip (fun t => -(2 * t * bump t)) (fun t => h * bump t) u (t, τ * r) =
      kinkBand h u τ t r := by
  ext i
  fin_cases i <;>
    simp [kinkStrip, kinkBand, deriv_neg_two_mul_bump, deriv_const_mul_bump] <;> ring

/-- **The kink map of the bump on the sloped strip of a window**: the point `(t, τ r, t)` with
`|τ r| ≤ 1/2` is mapped to the point of the band with a kink of sign `h` and size `u`. -/
theorem bumpKinkMap_band (h u τ t : ℝ) {r : ℝ} (hr : |τ * r| ≤ 1 / 2) :
    bumpKinkMap h u !₂[t, τ * r, t] = kinkBand h u τ t r := by
  rw [bumpKinkMap, kinkMap_band (cutoff_of_abs_le (by norm_num)) (cutoff_of_abs_le hr),
    kinkStrip_bump]

/-- The kink map of the bump is the identity outside the box `|x| ≤ 1`, `|y| ≤ 1`,
`|z - x| ≤ 1`. -/
theorem bumpKinkMap_of_notMem_kinkBox (h u : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ kinkBox 1) : bumpKinkMap h u q = q := by
  refine kinkMap_of_notMem_kinkBox (fun w hw => cutoff_of_one_le_abs hw) (fun t ht => ?_) u hq
  have e1 := bump_of_one_le_abs ht
  have e2 := deriv_bump_of_one_le_abs ht
  refine ⟨by simp [e1], by simp [e1], ?_, ?_⟩
  · rw [deriv_neg_two_mul_bump, e1, e2]
    ring
  · rw [deriv_const_mul_bump, e2, mul_zero]

/-- The kink maps of the bump are smooth in the size and the point. -/
theorem contDiff_bumpKinkMap (h : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => bumpKinkMap h z.1 z.2 :=
  contDiff_kinkMap contDiff_cutoff ((contDiff_const.mul contDiff_id).mul contDiff_bump).neg
    (contDiff_const.mul contDiff_bump)

/-- The velocity `(1 - 2 β - 2 t β', β')` of the kink, up to the sign of its second coordinate,
does not vanish. -/
theorem deriv_kinkX_ne_zero_or (t : ℝ) :
    1 - 2 * bump t - 2 * t * deriv bump t ≠ 0 ∨ deriv bump t ≠ 0 := by
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · rcases lt_or_ge (-1) t with h1 | h1
    · exact Or.inr (deriv_bump_pos h1 h0).ne'
    · have ht : 1 ≤ |t| := le_abs.2 (Or.inr (by linarith))
      left
      rw [bump_of_one_le_abs ht, deriv_bump_of_one_le_abs ht]
      norm_num
  · left
    rw [bump_zero, deriv_bump_zero]
    norm_num
  · rcases lt_or_ge t 1 with h1 | h1
    · exact Or.inr (deriv_bump_neg h0 h1).ne
    · have ht : 1 ≤ |t| := le_abs.2 (Or.inl h1)
      left
      rw [bump_of_one_le_abs ht, deriv_bump_of_one_le_abs ht]
      norm_num

/-- The band with a kink keeps the heights of the sloped strip. -/
theorem kinkBand_apply_two (h u τ t r : ℝ) : kinkBand h u τ t r 2 = t := by
  simp [kinkBand]

/-- The band with a kink is smooth in its two parameters. -/
theorem contDiff_kinkBand (h u τ : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => kinkBand h u τ x.1 x.2 := by
  have hβ : ContDiff ℝ ∞ fun x : ℝ × ℝ => bump x.1 := contDiff_bump.comp contDiff_fst
  have hβ' : ContDiff ℝ ∞ fun x : ℝ × ℝ => deriv bump x.1 :=
    (contDiff_infty_iff_deriv.1 contDiff_bump).2.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 := contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [kinkBand] using (h1.sub (((contDiff_const (c := 2 * u)).mul h1).mul hβ)).sub
      ((((contDiff_const (c := τ)).mul h2).mul contDiff_const).mul hβ')
  · simpa [kinkBand] using (((contDiff_const (c := u * h))).mul hβ).add
      (((contDiff_const (c := τ)).mul h2).mul
        ((contDiff_const.sub ((contDiff_const (c := (2 : ℝ))).mul hβ)).sub
          (((contDiff_const (c := (2 : ℝ))).mul h1).mul hβ')))
  · simpa [kinkBand] using h1

/-- The core of the band with a kink of sign `±1` and size `u ∈ [0, 1]` stays over the square
`|x| ≤ 1`, `|y| ≤ 1` for the parameters `|t| ≤ 1`. -/
theorem abs_kinkBand_core_le {h u : ℝ} (hh : h = 1 ∨ h = -1) (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ)
    {t : ℝ} (ht : |t| ≤ 1) : |kinkBand h u τ t 0 0| ≤ 1 ∧ |kinkBand h u τ t 0 1| ≤ 1 := by
  have hb0 := bump_nonneg t
  have hb1 := bump_le_one t
  constructor
  · have e : kinkBand h u τ t 0 0 = t - u * (2 * t * bump t) := by
      simp [kinkBand]
      ring
    rw [e]
    exact abs_sub_mul_bump_le ht hu.1 hu.2
  · have e : kinkBand h u τ t 0 1 = u * h * bump t := by
      simp [kinkBand]
    rw [e, abs_le]
    have hub : 0 ≤ u * bump t := mul_nonneg hu.1 hb0
    have hub1 : u * bump t ≤ 1 := mul_le_one₀ hu.2 hb0 hb1
    rcases hh with rfl | rfl <;> constructor <;> nlinarith

/-- **The band with a kink is immersed along its core**, for a sign `h ≠ 0` and a side
`τ ≠ 0`. -/
theorem injective_fderiv_kinkBand {h τ : ℝ} (hh : h ≠ 0) (hτ : τ ≠ 0) (u t : ℝ) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ => kinkBand h u τ x.1 x.2) (t, 0)) := by
  set d₁ : ℝ → ℝ := fun t => -(2 * t * bump t) with hd₁
  set d₂ : ℝ → ℝ := fun t => h * bump t with hd₂
  have c₁ : ContDiff ℝ ∞ d₁ := ((contDiff_const.mul contDiff_id).mul contDiff_bump).neg
  have c₂ : ContDiff ℝ ∞ d₂ := contDiff_const.mul contDiff_bump
  set A : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, τ * x.2) with hA
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (τ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hAd : HasFDerivAt A L (t, 0) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul τ)
  have hA0 : A (t, 0) = (t, 0) := by simp [hA]
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    simp only [hL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk_eq_zero, mul_eq_zero] at hxy
    rcases hxy with ⟨hx, hy | hy⟩
    · exact absurd hy hτ
    · rw [hx, hy]
      rfl
  have hfun : (fun x : ℝ × ℝ => kinkBand h u τ x.1 x.2) = kinkStrip d₁ d₂ u ∘ A := by
    funext x
    exact (kinkStrip_bump h u τ x.1 x.2).symm
  have hvel : 1 + deriv d₁ t ≠ 0 ∨ deriv d₂ t ≠ 0 := by
    rcases deriv_kinkX_ne_zero_or t with h1 | h1
    · left
      rw [hd₁, deriv_neg_two_mul_bump]
      intro h0
      exact h1 (by linarith)
    · right
      rw [hd₂, deriv_const_mul_bump]
      exact mul_ne_zero hh h1
  have hS : HasFDerivAt (kinkStrip d₁ d₂ u) (fderiv ℝ (kinkStrip d₁ d₂ u) (t, 0)) (A (t, 0)) := by
    rw [hA0]
    exact (hasFDerivAt_kinkStrip c₁ c₂ u t).differentiableAt.hasFDerivAt
  rw [hfun, (hS.comp (t, 0) hAd).fderiv, ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_kinkStrip c₁ c₂ u hvel).comp hLinj

end Skein.FramedKink
