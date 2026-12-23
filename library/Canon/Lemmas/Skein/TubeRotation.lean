/-
Turning the content of a round tube of a chart about the centre line of the tube.
-/
import Canon.Lemmas.Skein.StripMoveChart
import Canon.Lemmas.Skein.ChartOfDet

/-!
# Turning the content of a tube of a chart

In the cylinder coordinates of `Canon.Lemmas.Skein.StripTube`, the map
`Skein.StripTube.tubeRot m φ` turns the cross-section at the height `y` about the point `m` by
the angle `φ y`.  Cut off between the radii `r₁ < r₂` about `m` it becomes the map
`Skein.StripTube.tubeRotMap r₁ r₂ m φ`, which is the identity outside the tube of radius `r₂`
about the constant centre line `m` and over the heights at which the angle vanishes.

Let a framed link of a manifold meet the image of a chart in the image of a set `X` inside the
tube of radius `r₁` over an interval of heights and of a set `Y` outside the tube of radius
`r₂`.  Turning `X` by angles which vanish outside the interval gives a framed link which is
joined to the given one by an isotopy of bands: the part of a framed link inside a tube may be
turned freely about the centre line of the tube, whatever it is.  This is used to turn pieces of
a link which lie in a tilted plane through the centre line into a fixed plane.

## Main definitions and results

* `Skein.StripTube.tubeRot`, `Skein.StripTube.tubeRotMap`.
* `Skein.StripTube.tubeRot_image_strip`: the image of a strip.
* `Skein.StripTube.bandIsotopic_tubeRot`: turning the content of a tube is an isotopy of bands.
* `Skein.StripTube.bandIsotopic_tubeRot_opens`: the same in an open subset of `ℝ³`.
-/

open Set Function Filter
open Complex (I exp)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripTube

/-- The map of `ℝ³` which turns the cross-section at the height `y` about the point `m` by the
angle `φ y`. -/
def tubeRot (m : ℂ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pt (p 0) (m + exp (φ (p 0) * I) * (cx p - m))

/-- The turn keeps the height. -/
@[simp]
theorem tubeRot_apply_zero (m : ℂ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tubeRot m φ p 0 = p 0 := rfl

/-- The cross-section coordinate of the turned point: the old one turned about `m` by the angle
at its height. -/
@[simp]
theorem cx_tubeRot (m : ℂ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cx (tubeRot m φ p) = m + exp (φ (p 0) * I) * (cx p - m) := rfl

/-- Where the angle vanishes the turn fixes the point. -/
theorem tubeRot_of_eq_zero {m : ℂ} {φ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : φ (p 0) = 0) : tubeRot m φ p = p := by
  rw [tubeRot, h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_sub_cancel,
    pt_cx]

/-- The turn keeps the distance of the cross-section coordinate to the centre. -/
@[simp]
theorem norm_cx_tubeRot_sub (m : ℂ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖cx (tubeRot m φ p) - m‖ = ‖cx p - m‖ := by
  rw [cx_tubeRot, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Turning by the sum of two angle functions. -/
theorem tubeRot_tubeRot (m : ℂ) (φ ψ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tubeRot m φ (tubeRot m ψ p) = tubeRot m (fun y => φ y + ψ y) p := by
  rw [ext_iff]
  refine ⟨rfl, ?_⟩
  simp only [cx_tubeRot, tubeRot_apply_zero, add_sub_cancel_left]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- The turn by the opposite angles undoes the turn. -/
theorem tubeRot_neg_tubeRot (m : ℂ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tubeRot m (fun y => -φ y) (tubeRot m φ p) = p := by
  rw [tubeRot_tubeRot]
  exact tubeRot_of_eq_zero (by simp)

/-- The turn undoes the turn by the opposite angles. -/
theorem tubeRot_tubeRot_neg (m : ℂ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tubeRot m φ (tubeRot m (fun y => -φ y) p) = p := by
  rw [tubeRot_tubeRot]
  exact tubeRot_of_eq_zero (by simp)

/-- The turn is injective. -/
theorem tubeRot_injective (m : ℂ) (φ : ℝ → ℝ) : Injective (tubeRot m φ) :=
  LeftInverse.injective (tubeRot_neg_tubeRot m φ)

/-- The turn is smooth when the angle function is. -/
theorem contDiff_tubeRot (m : ℂ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (tubeRot m φ) := by
  have hE : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => exp ((φ (p 0) : ℂ) * I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (hφ.comp contDiff_apply_zero)).mul contDiff_const)
  exact contDiff_pt.comp (contDiff_apply_zero.prodMk
    (contDiff_const.add (hE.mul (contDiff_cx.sub contDiff_const))))

/-- The image of a strip under the turn: the centre line is turned about `m` and the half-width
vector is turned. -/
theorem tubeRot_image_strip (m : ℂ) (φ : ℝ → ℝ) (q d : ℝ → ℂ) :
    tubeRot m φ '' strip q d =
      strip (fun y => m + exp (φ y * I) * (q y - m)) fun y => exp (φ y * I) * d y := by
  ext p
  constructor
  · rintro ⟨p', ⟨t, ht, htp⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [cx_tubeRot, tubeRot_apply_zero, htp]
    ring
  · rintro ⟨t, ht, htp⟩
    refine ⟨tubeRot m (fun y => -φ y) p, ⟨t, ht, ?_⟩, tubeRot_tubeRot_neg m φ p⟩
    simp only [cx_tubeRot, tubeRot_apply_zero, htp]
    have h1 : exp (((-φ (p 0) : ℝ) : ℂ) * I) * exp (φ (p 0) * I) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      rw [show -(φ (p 0) : ℂ) * I + φ (p 0) * I = 0 by ring, Complex.exp_zero]
    linear_combination (q (p 0) - m + t * d (p 0)) * h1

/-- The turn cut off between the radii `r₁ < r₂` about the constant centre line `m`: inside the
radius `r₁` it is the turn `tubeRot m φ`, outside the radius `r₂` the identity. -/
def tubeRotMap (r₁ r₂ : ℝ) (m : ℂ) (φ : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  stripMap ((2 * r₁ + r₂) / 3) ((r₁ + 2 * r₂) / 3) (fun _ : Fin 1 => fun _ => m)
    (fun _ _ => m) fun _ => φ

/-- The data of the cut-off turn are a strip move of the centre line of the tube. -/
theorem isStripMove_tubeRotMap {J : Set ℝ} {R r₁ r₂ : ℝ} {m : ℂ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hR : ‖m‖ + r₂ ≤ R) {φ : ℝ → ℝ} (hφ0 : ∀ y, y ∉ J → φ y = 0) :
    IsStripMove J R ((2 * r₁ + r₂) / 3) ((r₁ + 2 * r₂) / 3) (fun _ : Fin 1 => fun _ => m)
      (fun _ _ => 0) (fun _ _ => m) fun _ => φ where
  pos := by linarith
  lt := by linarith
  width := fun _ _ _ => by rw [norm_zero]; linarith
  sep₀ := fun i j hij => absurd (Subsingleton.elim i j) hij
  inside₀ := fun _ _ _ => by linarith
  ends := fun _ y hy => ⟨rfl, by rw [hφ0 y hy]; simp⟩
  inside := fun _ _ _ => by linarith
  sep := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- Within the radius `(2 r₁ + r₂) / 3` of the centre line the cut-off turn is the turn. -/
theorem tubeRotMap_of_norm_le {r₁ r₂ : ℝ} {m : ℂ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (φ : ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖cx p - m‖ ≤ (2 * r₁ + r₂) / 3) :
    tubeRotMap r₁ r₂ m φ p = tubeRot m φ p :=
  (isStripMove_tubeRotMap (J := univ) hr₁ hr le_rfl (φ := φ)
    fun y hy => absurd (mem_univ y) hy).stripMap_of_le (i := 0) hp

/-- Within the radius `r₁` of the centre line the cut-off turn is the turn. -/
theorem tubeRotMap_of_le {r₁ r₂ : ℝ} {m : ℂ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (φ : ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖cx p - m‖ ≤ r₁) :
    tubeRotMap r₁ r₂ m φ p = tubeRot m φ p :=
  tubeRotMap_of_norm_le hr₁ hr φ (by linarith)

/-- Outside the radius `(r₁ + 2 r₂) / 3` about the centre line the cut-off turn is the
identity. -/
theorem tubeRotMap_of_le_norm {r₁ r₂ : ℝ} {m : ℂ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (φ : ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : (r₁ + 2 * r₂) / 3 ≤ ‖cx p - m‖) :
    tubeRotMap r₁ r₂ m φ p = p :=
  (isStripMove_tubeRotMap (J := univ) hr₁ hr le_rfl (φ := φ)
    fun y hy => absurd (mem_univ y) hy).stripMap_of_forall_le fun _ _ => hp

/-- Outside the radius `r₂` about the centre line the cut-off turn is the identity. -/
theorem tubeRotMap_of_ge {r₁ r₂ : ℝ} {m : ℂ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (φ : ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : r₂ ≤ ‖cx p - m‖) : tubeRotMap r₁ r₂ m φ p = p :=
  tubeRotMap_of_le_norm hr₁ hr φ (by linarith)

/-- Where the angle vanishes the cut-off turn fixes the point. -/
theorem tubeRotMap_of_eq_zero (r₁ r₂ : ℝ) (m : ℂ) {φ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : φ (p 0) = 0) : tubeRotMap r₁ r₂ m φ p = p :=
  stripMap_eq_self fun _ => Or.inr ⟨rfl, by rw [h]; simp⟩

/-- The cut-off turns are jointly smooth in a parameter of the angle function and the point. -/
theorem contDiff_tubeRotMap (r₁ r₂ : ℝ) (m : ℂ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => tubeRotMap r₁ r₂ m (φ p.1) p.2 :=
  contDiff_stripMap _ _ (q₀ := fun _ : Fin 1 => fun _ => m) (fun _ => contDiff_const)
    (q := fun _ _ _ => m) (φ := fun u _ => φ u) (fun _ => contDiff_const) fun _ => hφ

variable {X Y : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℝ} {R r₁ r₂ : ℝ} {m : ℂ} {φ : ℝ → ℝ}

/-- The cut-off turn fixes the points of a set which over `J` lies outside the radius `r₂`
about the centre line, if the angle vanishes outside `J`. -/
theorem tubeRotMap_of_mem (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hφ0 : ∀ y, y ∉ J → φ y = 0)
    (hY : ∀ p ∈ Y, p 0 ∈ J → r₂ ≤ ‖cx p - m‖) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Y) :
    tubeRotMap r₁ r₂ m φ p = p := by
  by_cases hJ : p 0 ∈ J
  · exact tubeRotMap_of_ge hr₁ hr φ (hY p hp hJ)
  · exact tubeRotMap_of_eq_zero r₁ r₂ m (hφ0 _ hJ)

/-- The image under the cut-off turn of a set `X` within the radius `r₁` of the centre line
and a set `Y` which over `J` lies outside the radius `r₂`: the set `X` is turned. -/
theorem tubeRotMap_image (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hφ0 : ∀ y, y ∉ J → φ y = 0)
    (hX : ∀ p ∈ X, ‖cx p - m‖ ≤ r₁) (hY : ∀ p ∈ Y, p 0 ∈ J → r₂ ≤ ‖cx p - m‖) :
    tubeRotMap r₁ r₂ m φ '' (Y ∪ X) = Y ∪ tubeRot m φ '' X := by
  rw [image_union]
  congr 1
  · exact (image_congr fun p hp => tubeRotMap_of_mem hr₁ hr hφ0 hY hp).trans (image_id _)
  · exact image_congr fun p hp => tubeRotMap_of_le hr₁ hr φ (hX p hp)

/-- The cut-off turn is injective on the union of a set `X` in the tube of radius `r₁` over
`J` and a set `Y` which over `J` lies outside the radius `r₂`. -/
theorem injOn_tubeRotMap (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hφ0 : ∀ y, y ∉ J → φ y = 0)
    (hX : ∀ p ∈ X, p 0 ∈ J ∧ ‖cx p - m‖ ≤ r₁) (hY : ∀ p ∈ Y, p 0 ∈ J → r₂ ≤ ‖cx p - m‖) :
    InjOn (tubeRotMap r₁ r₂ m φ) (Y ∪ X) := by
  have hfix : ∀ p ∈ Y, tubeRotMap r₁ r₂ m φ p = p := fun p hp =>
    tubeRotMap_of_mem hr₁ hr hφ0 hY hp
  have hrot : ∀ p ∈ X, tubeRotMap r₁ r₂ m φ p = tubeRot m φ p := fun p hp =>
    tubeRotMap_of_le hr₁ hr φ (hX p hp).2
  have hne : ∀ p ∈ Y, ∀ p' ∈ X, p ≠ tubeRot m φ p' := by
    intro p hp p' hp' h
    have h0 : p 0 ∈ J := by rw [h]; exact (hX p' hp').1
    have h1 := hY p hp h0
    rw [h, norm_cx_tubeRot_sub] at h1
    linarith [(hX p' hp').2]
  intro p hp p' hp' hpp
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · rwa [hfix p hp, hfix p' hp'] at hpp
  · rw [hfix p hp, hrot p' hp'] at hpp
    exact absurd hpp (hne p hp p' hp')
  · rw [hrot p hp, hfix p' hp'] at hpp
    exact absurd hpp.symm (hne p' hp' p hp)
  · rw [hrot p hp, hrot p' hp'] at hpp
    exact tubeRot_injective m φ hpp

/-- The derivative of the cut-off turn is injective at the points of a set `X` within the
radius `r₁` of the centre line and of a set `Y` which over the closed set `J` lies outside the
radius `r₂`. -/
theorem injective_fderiv_tubeRotMap (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hJ : IsClosed J)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ y, y ∉ J → φ y = 0) (hX : ∀ p ∈ X, ‖cx p - m‖ ≤ r₁)
    (hY : ∀ p ∈ Y, p 0 ∈ J → r₂ ≤ ‖cx p - m‖) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Y ∪ X) : Injective (fderiv ℝ (tubeRotMap r₁ r₂ m φ) p) := by
  have hdist : Continuous fun x : EuclideanSpace ℝ (Fin 3) => ‖cx x - m‖ :=
    (contDiff_cx.continuous.sub continuous_const).norm
  rcases hp with hp | hp
  · -- near a point of `Y` the map is the identity
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 0 ∉ J ∨
        (r₁ + 2 * r₂) / 3 < ‖cx x - m‖} :=
      (hJ.isOpen_compl.preimage contDiff_apply_zero.continuous).union
        (isOpen_lt continuous_const hdist)
    have hmem : p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 ∉ J ∨
        (r₁ + 2 * r₂) / 3 < ‖cx x - m‖} := by
      by_cases hpJ : p 0 ∈ J
      · exact Or.inr (by linarith [hY p hp hpJ])
      · exact Or.inl hpJ
    have hev : tubeRotMap r₁ r₂ m φ =ᶠ[𝓝 p] id := by
      filter_upwards [hopen.mem_nhds hmem] with x hx
      rcases hx with hx | hx
      · exact tubeRotMap_of_eq_zero r₁ r₂ m (hφ0 _ hx)
      · exact tubeRotMap_of_le_norm hr₁ hr φ hx.le
    rw [hev.fderiv_eq, fderiv_id]
    exact fun v w hvw => hvw
  · -- near a point of `X` the map is the turn
    have hlt : ‖cx p - m‖ < (2 * r₁ + r₂) / 3 := by linarith [hX p hp]
    have hev : tubeRotMap r₁ r₂ m φ =ᶠ[𝓝 p] tubeRot m φ := by
      filter_upwards [(isOpen_lt hdist continuous_const).mem_nhds hlt] with x hx
      exact tubeRotMap_of_norm_le hr₁ hr φ (le_of_lt hx)
    rw [hev.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (tubeRot m φ) p :=
      ((contDiff_tubeRot m hφ).differentiable (by simp)).differentiableAt
    have hd2 : DifferentiableAt ℝ (tubeRot m fun y => -φ y) (tubeRot m φ p) :=
      ((contDiff_tubeRot m hφ.neg).differentiable (by simp)).differentiableAt
    exact Skein.injective_fderiv_of_eventually_leftInverse hd1 hd2
      (Eventually.of_forall (tubeRot_neg_tubeRot m φ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Turning the content of a tube is an isotopy of bands.**  Let the framed link `L` meet the
image of the chart in the image of a set `X` inside the tube of radius `r₁` about the constant
centre line `m` over the heights `[y₀, y₁]` and of a set `Y` which over these heights lies
outside the radius `r₂ > r₁`, and let the angle function `φ` be smooth and vanish outside
`[y₀, y₁]`.  Then every framed link which is `L` outside the chart and meets it in `Y` and in
the set `X` turned about `m` by the angles `φ` is joined to `L` by an isotopy of bands. -/
theorem bandIsotopic_tubeRot [T2Space M] {y₀ y₁ : ℝ} (hc : IsChartOn IM c c' Z)
    (hZ : cyl (Icc y₀ y₁) R ⊆ Z) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hR : ‖m‖ + r₂ ≤ R)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ y, y ∉ Icc y₀ y₁ → φ y = 0)
    (hX : ∀ p ∈ X, p 0 ∈ Icc y₀ y₁ ∧ ‖cx p - m‖ ≤ r₁) (hYZ : Y ⊆ Z)
    (hY : ∀ p ∈ Y, p 0 ∈ Icc y₀ y₁ → r₂ ≤ ‖cx p - m‖) {L L' : FramedLink IM M}
    (hL : (L : Set M) ∩ c '' Z = c '' (Y ∪ X))
    (hL' : (L' : Set M) = ((L : Set M) \ c '' Z) ∪ c '' (Y ∪ tubeRot m φ '' X)) :
    L.BandIsotopic L' := by
  have hφu : ∀ u : ℝ, ∀ y, y ∉ Icc y₀ y₁ → u * φ y = 0 := fun u y hy => by
    rw [hφ0 y hy, mul_zero]
  have hmove : ∀ u : ℝ, IsStripMove (Icc y₀ y₁) R ((2 * r₁ + r₂) / 3) ((r₁ + 2 * r₂) / 3)
      (fun _ : Fin 1 => fun _ => m) (fun _ _ => 0) (fun _ _ => m) fun _ y => u * φ y :=
    fun u => isStripMove_tubeRotMap hr₁ hr hR (hφu u)
  have hXcyl : X ⊆ cyl (Icc y₀ y₁) R := fun p hp => by
    refine ⟨(hX p hp).1, ?_⟩
    have h1 := norm_add_le (cx p - m) m
    rw [sub_add_cancel] at h1
    linarith [(hX p hp).2]
  have hXZ : Y ∪ X ⊆ Z := union_subset hYZ (hXcyl.trans hZ)
  have hX' : ∀ p ∈ X, ‖cx p - m‖ ≤ r₁ := fun p hp => (hX p hp).2
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * φ p.2 :=
    contDiff_fst.mul (hφ.comp contDiff_snd)
  set Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    tubeRotMap r₁ r₂ m fun y => u * φ y with hΦdef
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ p.1 p.2 :=
    contDiff_tubeRotMap r₁ r₂ m (φ := fun u y => u * φ y) hsm
  have hΦZ : ∀ u, MapsTo (Φ u) Z Z := fun u => (hmove u).mapsTo_stripMap hZ
  have hΦK : ∀ u p, p ∉ cyl (Icc y₀ y₁) R → Φ u p = p := fun u p hp =>
    (hmove u).stripMap_of_notMem_cyl hp
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (Φ u) (Y ∪ X) := fun u _ =>
    injOn_tubeRotMap hr₁ hr (hφu u) hX hY
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Y ∪ X, Injective (fderiv ℝ (Φ u) p) := fun u _ p hp =>
    injective_fderiv_tubeRotMap hr₁ hr isClosed_Icc (contDiff_const.mul hφ) (hφu u) hX' hY hp
  have h0 : Φ 0 '' (Y ∪ X) = Y ∪ X := by
    refine (image_congr fun p _ => ?_).trans (image_id _)
    exact tubeRotMap_of_eq_zero r₁ r₂ m (zero_mul _)
  have h1 : Φ 1 '' (Y ∪ X) = Y ∪ tubeRot m φ '' X := by
    have h := tubeRotMap_image hr₁ hr (hφu 1) hX' hY
    simp only [one_mul] at h
    simpa only [hΦdef, one_mul] using h
  refine hc.bandIsotopic_chartMap (L := L) (isCompact_cyl y₀ y₁ R) hZ hΦ hΦZ hΦK hL hXZ hinj hd
    ?_ ?_
  · rw [h0, ← hL, sdiff_union_inter]
  · rw [hL', h1]

/-- **Turning the content of a tube in an open subset of `ℝ³`.**  The statement of
`Skein.StripTube.bandIsotopic_tubeRot` for framed links of an open subset `U` of `ℝ³` and a
chart given as a map `χ` of `ℝ³` which, on the open set `Z`, is smooth and injective, has
positive Jacobian determinant and takes its values in `U`. -/
theorem bandIsotopic_tubeRot_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (hZo : IsOpen Z) {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffOn ℝ ∞ χ Z) (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) {y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) (hZ : cyl (Icc y₀ y₁) R ⊆ Z) (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hR : ‖m‖ + r₂ ≤ R) (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ y, y ∉ Icc y₀ y₁ → φ y = 0) (hX : ∀ p ∈ X, p 0 ∈ Icc y₀ y₁ ∧ ‖cx p - m‖ ≤ r₁)
    (hYZ : Y ⊆ Z) (hY : ∀ p ∈ Y, p 0 ∈ Icc y₀ y₁ → r₂ ≤ ‖cx p - m‖)
    {L L' : FramedLink (𝓡 3) U}
    (hL : Subtype.val '' (L : Set U) ∩ χ '' Z = χ '' (Y ∪ X))
    (hL' : Subtype.val '' (L' : Set U) =
      (Subtype.val '' (L : Set U) \ χ '' Z) ∪ χ '' (Y ∪ tubeRot m φ '' X)) :
    L.BandIsotopic L' := by
  have hne : Z.Nonempty :=
    ⟨pt y₀ 0, hZ ⟨⟨le_rfl, hy⟩, by
      rw [cx_pt, norm_zero]
      linarith [norm_nonneg m]⟩⟩
  obtain ⟨c, c', hcχ, hc, -⟩ := IsChartOn.exists_of_contDiffOn_opens U hZo hne hχ hχU hχdet hχi
  have hval : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ Z → Subtype.val '' (c '' S) = χ '' S :=
    fun S hS => by
      rw [image_image]
      exact image_congr fun p hp => hcχ p (hS hp)
  have hinj : Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) := Subtype.val_injective
  have hcyl : ∀ p, p 0 ∈ Icc y₀ y₁ → ‖cx p - m‖ ≤ r₁ → p ∈ cyl (Icc y₀ y₁) R := fun p h0 h1 => by
    refine ⟨h0, ?_⟩
    have h2 := norm_add_le (cx p - m) m
    rw [sub_add_cancel] at h2
    linarith
  have hXZ : Y ∪ X ⊆ Z :=
    union_subset hYZ fun p hp => hZ (hcyl p (hX p hp).1 (hX p hp).2)
  have hXZ' : Y ∪ tubeRot m φ '' X ⊆ Z := by
    refine union_subset hYZ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hZ (hcyl _ (hX p hp).1 (by rw [norm_cx_tubeRot_sub]; exact (hX p hp).2))
  refine bandIsotopic_tubeRot hc hZ hr₁ hr hR hφ hφ0 hX hYZ hY ?_ ?_
  · apply hinj.image_injective
    rw [image_inter hinj, hval _ subset_rfl, hval _ hXZ]
    exact hL
  · apply hinj.image_injective
    rw [image_union, image_sdiff hinj, hval _ subset_rfl, hval _ hXZ']
    exact hL'

end Skein.StripTube
