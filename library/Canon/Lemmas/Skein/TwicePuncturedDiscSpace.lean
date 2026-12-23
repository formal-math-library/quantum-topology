/-
The thickened twice-punctured disc in Euclidean 3-space, and the framing of a figure-eight knot.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Lemmas.Skein.VerticalFraming
import Canon.Skein.TwicePuncturedDisc.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The thickened twice-punctured disc in `ℝ³`

The thickened twice-punctured disc is an open subset of the thickened plane, which is `ℝ³`.  The
inclusion `Skein.TwicePuncturedDisc.toSpace` is smooth, injective and orientation-preserving,
so that it induces a homomorphism from the skein algebra of the twice-punctured disc to the
skein module of `ℝ³`.

In `ℝ³` the vertical band over the figure-eight curve
`t ↦ (10 / 3 sin 2πt, 10 / 3 sin 2πt cos 2πt)` at the heights `ε cos 2πt`, for a sign `ε`, has
framing integral `4πε`: the diagram has one double point, of sign `ε`.  A band over a plane curve
whose two edges are level has framing integral `0`.

For `A ^ 12 = 1`, composing the homomorphism with the linking functional of `ℝ³` gives a linear
functional on the skein algebra of the twice-punctured disc, which is computed on the classes of
framed knots and on the products of two of them from the framing integrals in `ℝ³`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.toSpace`, `contMDiff_toSpace`, `injective_toSpace`,
  `preserves_toSpace`: the inclusion in `ℝ³`.
* `Skein.TwicePuncturedDisc.framingIntegral_eight`: the framing integral of the vertical band
  over the figure-eight curve.
* `Skein.TwicePuncturedDisc.framingIntegral_toSpace_of_level`: a band with level edges is
  untwisted.
* `Skein.TwicePuncturedDisc.linkingFunctional_map_toSpace_thread_X`,
  `linkingFunctional_map_toSpace_thread_X_mul_thread_X`: the values of the linking functional of
  `ℝ³` on the image of a framed knot and of a product of two framed knots.
-/

open scoped Manifold ContDiff
open Real TopologicalSpace GaussLinking

noncomputable section

namespace Skein.TwicePuncturedDisc

open Knot (coords3 coords3_apply)

/-- The inclusion of the thickened twice-punctured disc in `ℝ³`: the point at the height `h`
over the point `(x, y)` of the disc is sent to `(x, y, h)`. -/
def toSpace (p : Opens.interior twicePuncturedDisc × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  joinEuclidean ((p.1 : EuclideanSpace ℝ (Fin 2)), p.2)

/-- The coordinates of a point of the thickened twice-punctured disc in `ℝ³`. -/
theorem coords3_toSpace (p : Opens.interior twicePuncturedDisc × ℝ) :
    coords3 (toSpace p) =
      ((p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2) := by
  simp [toSpace, joinEuclidean, coords3_apply]

/-- The inclusion of the thickened twice-punctured disc in `ℝ³` is smooth. -/
theorem contMDiff_toSpace : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ toSpace :=
  contMDiff_joinEuclidean.comp (contMDiff_subtype_val.prodMap contMDiff_id)

/-- The inclusion of the thickened twice-punctured disc in `ℝ³` is injective. -/
theorem injective_toSpace : Function.Injective toSpace :=
  injective_joinEuclidean.comp
    (Function.Injective.prodMap Subtype.val_injective Function.injective_id)

/-- The inclusion of the thickened twice-punctured disc in `ℝ³` preserves orientation. -/
theorem preserves_toSpace :
    (thickenedOrientation orientation).Preserves (Manifold.Orientation.euclidean 3) toSpace :=
  fun x =>
  Manifold.Orientation.PreservesAt.comp (g := joinEuclidean)
    (f := Prod.map (Subtype.val : Opens.interior twicePuncturedDisc → _) (id : ℝ → ℝ))
    (preserves_joinEuclidean _)
    (preserves_prodMap_realLine
      ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) x)
    ((contMDiff_joinEuclidean.of_le (m := 1) (by simp)).mdifferentiableAt one_ne_zero)
    (((contMDiff_subtype_val (n := 1)).prodMap contMDiff_id).mdifferentiableAt one_ne_zero)

/-- The lower edge of the vertical band of half-height `1 / 4` over the figure-eight curve at
the heights `ε cos 2πt`, in coordinates. -/
def eightEdge (ε t : ℝ) : ℝ × ℝ × ℝ :=
  (10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t),
    ε * cos (2 * π * t) - 1 / 4)

/-- The velocity of the curve `eightEdge ε`. -/
theorem hasDerivAt_eightEdge (ε t : ℝ) :
    HasDerivAt (eightEdge ε)
      (10 / 3 * (cos (2 * π * t) * (2 * π)),
        10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
          10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π)),
        ε * (-sin (2 * π * t) * (2 * π))) t := by
  have hd : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact (hd.sin.const_mul (10 / 3)).prodMk
    (((hd.sin.const_mul (10 / 3)).mul hd.cos).prodMk ((hd.cos.const_mul ε).sub_const (1 / 4)))

/-- The first coordinate of the curve `eightEdge ε`. -/
theorem eightEdge_fst (ε t : ℝ) : (eightEdge ε t).1 = 10 / 3 * sin (2 * π * t) := rfl

/-- The second coordinate of the curve `eightEdge ε`. -/
theorem eightEdge_snd_fst (ε t : ℝ) :
    (eightEdge ε t).2.1 = 10 / 3 * sin (2 * π * t) * cos (2 * π * t) := rfl

/-- The height of the curve `eightEdge ε`. -/
theorem eightEdge_snd_snd (ε t : ℝ) : (eightEdge ε t).2.2 = ε * cos (2 * π * t) - 1 / 4 := rfl

/-- The determinant of the plane projections of the velocities of `eightEdge ε` at two
parameters. -/
theorem crossDet_eightEdge (ε s t : ℝ) :
    crossDet (eightEdge ε) (eightEdge ε) (s, t) =
      10 / 3 * (cos (2 * π * s) * (2 * π)) *
          (10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
            10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))) -
        (10 / 3 * (cos (2 * π * s) * (2 * π)) * cos (2 * π * s) +
            10 / 3 * sin (2 * π * s) * (-sin (2 * π * s) * (2 * π))) *
          (10 / 3 * (cos (2 * π * t) * (2 * π))) := by
  unfold crossDet
  rw [(hasDerivAt_eightEdge ε s).deriv, (hasDerivAt_eightEdge ε t).deriv]

/-- The double points of the figure-eight curve: two points of the curve `eightEdge ε`, for
`ε = ±1`, lying on one vertical line at different heights are the two points over the centre;
the higher one has `cos 2πs = ε`. -/
theorem eightEdge_crossing {ε s t : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h0 : planeDistSq (eightEdge ε) (eightEdge ε) (s, t) = 0)
    (hh : 0 < heightDiff (eightEdge ε) (eightEdge ε) (s, t)) :
    (cos (2 * π * s) = ε ∧ sin (2 * π * s) = 0) ∧ cos (2 * π * t) = -ε ∧ sin (2 * π * t) = 0 := by
  simp only [planeDistSq, eightEdge_fst, eightEdge_snd_fst] at h0
  simp only [heightDiff, eightEdge_snd_snd] at hh
  have hX2 : (10 / 3 * sin (2 * π * s) - 10 / 3 * sin (2 * π * t)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (10 / 3 * sin (2 * π * s) - 10 / 3 * sin (2 * π * t)),
      sq_nonneg (10 / 3 * sin (2 * π * s) * cos (2 * π * s) -
        10 / 3 * sin (2 * π * t) * cos (2 * π * t))]
  have hY2 : (10 / 3 * sin (2 * π * s) * cos (2 * π * s) -
      10 / 3 * sin (2 * π * t) * cos (2 * π * t)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (10 / 3 * sin (2 * π * s) - 10 / 3 * sin (2 * π * t)),
      sq_nonneg (10 / 3 * sin (2 * π * s) * cos (2 * π * s) -
        10 / 3 * sin (2 * π * t) * cos (2 * π * t))]
  have hX := (pow_eq_zero_iff two_ne_zero).1 hX2
  have hY := (pow_eq_zero_iff two_ne_zero).1 hY2
  have hsin : sin (2 * π * s) = sin (2 * π * t) := by linarith
  have hcne : cos (2 * π * s) - cos (2 * π * t) ≠ 0 := fun h => by
    have h' : cos (2 * π * s) = cos (2 * π * t) := by linarith
    rw [h'] at hh
    linarith
  have h3 : sin (2 * π * s) * (cos (2 * π * s) - cos (2 * π * t)) = 0 := by
    rw [← hsin] at hY
    linarith
  have hs0 : sin (2 * π * s) = 0 := (mul_eq_zero.1 h3).resolve_right hcne
  have ht0 : sin (2 * π * t) = 0 := hsin ▸ hs0
  have ha := sin_sq_add_cos_sq (2 * π * s)
  have hb := sin_sq_add_cos_sq (2 * π * t)
  rw [hs0] at ha
  rw [ht0] at hb
  have ha' : (cos (2 * π * s) - 1) * (cos (2 * π * s) + 1) = 0 := by linear_combination ha
  have hb' : (cos (2 * π * t) - 1) * (cos (2 * π * t) + 1) = 0 := by linear_combination hb
  have hcs : cos (2 * π * s) = ε ∧ cos (2 * π * t) = -ε := by
    rcases hε with rfl | rfl <;> rcases mul_eq_zero.1 ha' with h | h <;>
      rcases mul_eq_zero.1 hb' with h' | h' <;> exact ⟨by linarith, by linarith⟩
  exact ⟨⟨hcs.1, hs0⟩, hcs.2, ht0⟩

/-- The double point of the figure-eight curve.  For a sign `ε`, let `s₀` and `t₀` be
parameters of the upper and of the lower branch through the centre: `cos 2πs₀ = ε`,
`cos 2πt₀ = -ε`.  The vertical band of `ℝ³` over the figure-eight curve at the heights
`ε cos 2πt` then has framing integral `4πε`. -/
theorem framingIntegral_eight_aux {ε s₀ t₀ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs₀ : cos (2 * π * s₀) = ε) (hs₀' : sin (2 * π * s₀) = 0) (ht₀ : cos (2 * π * t₀) = -ε)
    (ht₀' : sin (2 * π * t₀) = 0) {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ t s, coords3 (b (t, s)) = (10 / 3 * sin (2 * π * t),
      10 / 3 * sin (2 * π * t) * cos (2 * π * t), ε * cos (2 * π * t) + s / 4)) :
    framingIntegral (fun _ : Fin 1 => b) = 4 * π * ε := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hc : ContDiff ℝ 2 (eightEdge ε) := by
    unfold eightEdge
    fun_prop
  have hp : Function.Periodic (eightEdge ε) 1 := fun t => by
    simp only [eightEdge, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  have hlow : ∀ s, coords3 (b (s, -1)) = eightEdge ε s := fun s => by
    rw [hb]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rw [eightEdge_snd_snd]
    ring
  have hup : ∀ s, coords3 (b (s, 1)) = eightEdge ε s + (0, 0, 1 / 2) := fun s => by
    rw [hb]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_add, eightEdge_fst, add_zero]
    · rw [Prod.snd_add, Prod.fst_add, eightEdge_snd_fst, add_zero]
    · rw [Prod.snd_add, Prod.snd_add, eightEdge_snd_snd]
      ring
  have hcross : crossDet (eightEdge ε) (eightEdge ε) (s₀, t₀) = 2 * ε * (20 / 3 * π) ^ 2 := by
    rw [crossDet_eightEdge, hs₀, hs₀', ht₀, ht₀']
    linear_combination (2 * (20 / 3 * π) ^ 2 * ε) * hε2
  have hP : ∀ q ∈ ({(s₀, t₀)} : Finset (ℝ × ℝ)),
      planeDistSq (eightEdge ε) (eightEdge ε) q = 0 := fun q hq => by
    rw [Finset.mem_singleton.1 hq]
    simp only [planeDistSq, eightEdge_fst, eightEdge_snd_fst, hs₀', ht₀']
    ring
  have hall : ∀ s t, planeDistSq (eightEdge ε) (eightEdge ε) (s, t) = 0 →
      0 < heightDiff (eightEdge ε) (eightEdge ε) (s, t) →
      ∃ q ∈ ({(s₀, t₀)} : Finset (ℝ × ℝ)),
        (∃ m : ℤ, s = q.1 + m * 1) ∧ ∃ n : ℤ, t = q.2 + n * 1 := by
    intro s t h0 hh
    obtain ⟨⟨hs, hs'⟩, ht, ht'⟩ := eightEdge_crossing hε h0 hh
    obtain ⟨k, hk⟩ := exists_int_eq_add_of_cos_eq_of_sin_eq (t := s₀) (t' := s)
      (by rw [hs₀, hs]) (by rw [hs₀', hs'])
    obtain ⟨l, hl⟩ := exists_int_eq_add_of_cos_eq_of_sin_eq (t := t₀) (t' := t)
      (by rw [ht₀, ht]) (by rw [ht₀', ht'])
    exact ⟨(s₀, t₀), Finset.mem_singleton_self _, ⟨k, by rw [hk, mul_one]⟩,
      ⟨l, by rw [hl, mul_one]⟩⟩
  have hinj : ∀ q ∈ ({(s₀, t₀)} : Finset (ℝ × ℝ)), ∀ q' ∈ ({(s₀, t₀)} : Finset (ℝ × ℝ)),
      (∃ n : ℤ, q.2 = q'.2 + n * 1) → q = q' := fun q hq q' hq' _ => by
    rw [Finset.mem_singleton.1 hq, Finset.mem_singleton.1 hq']
  have hpos : (0 : ℝ) < (20 / 3 * π) ^ 2 := by positivity
  have htrans : ∀ q ∈ ({(s₀, t₀)} : Finset (ℝ × ℝ)),
      crossDet (eightEdge ε) (eightEdge ε) q ≠ 0 := fun q hq => by
    rw [Finset.mem_singleton.1 hq, hcross]
    rcases hε with rfl | rfl
    · exact (by linarith : (0 : ℝ) < 2 * 1 * (20 / 3 * π) ^ 2).ne'
    · exact (by linarith : 2 * (-1 : ℝ) * (20 / 3 * π) ^ 2 < 0).ne
  have hu : ∀ q ∈ ({(s₀, t₀)} : Finset (ℝ × ℝ)),
      1 / 2 < heightDiff (eightEdge ε) (eightEdge ε) q := fun q hq => by
    rw [Finset.mem_singleton.1 hq]
    simp only [heightDiff, eightEdge_snd_snd, hs₀, ht₀]
    linarith
  rw [framingIntegral_of_vertical hlow hup hc hp _ hP hall hinj htrans (by norm_num) hu,
    Finset.sum_singleton, hcross]
  rcases hε with rfl | rfl
  · rw [Real.sign_of_pos (by linarith)]
  · rw [Real.sign_of_neg (by linarith)]

/-- **The framing of the figure-eight knots in `ℝ³`.**  For a sign `ε`, the vertical band of
`ℝ³` of half-height `1 / 4` over the figure-eight curve
`t ↦ (10 / 3 sin 2πt, 10 / 3 sin 2πt cos 2πt)` at the heights `ε cos 2πt` has framing integral
`4πε`: its two edges have linking number `ε`, the sign of the double point of the diagram. -/
theorem framingIntegral_eight {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ t s, coords3 (b (t, s)) = (10 / 3 * sin (2 * π * t),
      10 / 3 * sin (2 * π * t) * cos (2 * π * t), ε * cos (2 * π * t) + s / 4)) :
    framingIntegral (fun _ : Fin 1 => b) = 4 * π * ε := by
  have h2 : 2 * π * (1 / 2) = π := by ring
  rcases hε with rfl | rfl
  · exact framingIntegral_eight_aux (s₀ := 0) (t₀ := 1 / 2) (Or.inl rfl)
      (by rw [mul_zero, cos_zero]) (by rw [mul_zero, sin_zero]) (by rw [h2, cos_pi])
      (by rw [h2, sin_pi]) hb
  · exact framingIntegral_eight_aux (s₀ := 1 / 2) (t₀ := 0) (Or.inr rfl)
      (by rw [h2, cos_pi]) (by rw [h2, sin_pi]) (by rw [mul_zero, cos_zero, neg_neg])
      (by rw [mul_zero, sin_zero]) hb

/-- **A band with level edges is untwisted.**  If a band of the thickened twice-punctured disc
lies over the closed plane curve `c`, of period `1` and class `C²`, its lower edge at the height
`l` and its upper edge at the height `u > l`, its image in `ℝ³` has framing integral `0`. -/
theorem framingIntegral_toSpace_of_level {b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {l u : ℝ} (hlu : l < u) (hc : ContDiff ℝ 2 c)
    (hp : Function.Periodic c 1)
    (hb : ∀ t s, ((b (t, s)).1 : EuclideanSpace ℝ (Fin 2)) = c t) (hl : ∀ t, (b (t, -1)).2 = l)
    (hu : ∀ t, (b (t, 1)).2 = u) :
    framingIntegral (fun _ : Fin 1 => fun p => toSpace (b p)) = 0 := by
  refine framingIntegral_of_vertical_of_le (c := fun t => (c t 0, c t 1, l)) (u := u - l)
    (M := 0) (fun s => ?_) (fun s => ?_) ?_ (fun t => ?_) (fun s t => ?_) (by linarith)
  · rw [coords3_toSpace, hb, hl]
  · rw [coords3_toSpace, hb, hu]
    simp
  · exact (contDiff_euclidean.1 hc 0).prodMk ((contDiff_euclidean.1 hc 1).prodMk contDiff_const)
  · simp only [hp t]
  · simp

section Linking

open Polynomial

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The value of the linking functional of `ℝ³` on the image of the class of a framed link of
the thickened twice-punctured disc: if the link is swept out by `n` bands whose images in `ℝ³`
have total linking integral `4πz`, the value is `(-A² - A⁻²) ^ n * κ ^ (z mod 4)` with
`κ = -A³`. -/
theorem linkingFunctional_map_toSpace_mk (hA : A ^ 12 = 1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet b) {z : ℤ}
    (hz : totalLinkingIntegral (fun i p => toSpace (b i p)) = 4 * π * z) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A L)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ n *
        ((linkingUnit R A 1 : Rˣ) : R) ^ (z : ZMod 4).val := by
  have hL' : ((L.map toSpace : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet fun i p => toSpace (b i p) := by
    rw [FramedLink.coe_map contMDiff_toSpace injective_toSpace preserves_toSpace, hL,
      bandSet_comp]
  rw [SkeinModule.map_mk contMDiff_toSpace injective_toSpace preserves_toSpace,
    linkingFunctional_mk]
  exact linkingValue_of_totalLinkingIntegral R A
    (hb.comp_of_preserves contMDiff_toSpace injective_toSpace preserves_toSpace) hL' hz

/-- The value of the linking functional of `ℝ³` on the image of the class of a framed knot of
the thickened twice-punctured disc: if the image in `ℝ³` of the band of the knot has framing
integral `4πz`, the value is `(-A² - A⁻²) * κ ^ (z mod 4)` with `κ = -A³`. -/
theorem linkingFunctional_map_toSpace_thread_X (hA : A ^ 12 = 1)
    {b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b) {z : ℤ}
    (hz : framingIntegral (fun _ : Fin 1 => fun p => toSpace (b p)) = 4 * π * z) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            fun _ => b)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        ((linkingUnit R A 1 : Rˣ) : R) ^ (z : ZMod 4).val := by
  rw [thread_X (thickenedOrientation orientation) A hb ⟨_, 1, _, hb, rfl⟩ rfl,
    linkingFunctional_map_toSpace_mk R A hA hb rfl (z := z)
      ((totalLinkingIntegral_fin_one _).trans hz), pow_one]

/-- The value of the linking functional of `ℝ³` on the image of the product of the classes of
two framed knots of the thickened twice-punctured disc.  The product is the class of the first
knot pushed to positive heights and the second pushed to negative heights; if the images in `ℝ³`
of the two pushed bands have framing integrals `4πz` and `4πz'`, the value is
`(-A² - A⁻²) ^ 2 * κ ^ (z + z' mod 4)` with `κ = -A³`: two knots separated by a horizontal plane
are not linked. -/
theorem linkingFunctional_map_toSpace_thread_X_mul_thread_X (hA : A ^ 12 = 1)
    {b b' : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b)
    (hb' : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b') {z z' : ℤ}
    (hz : framingIntegral (fun _ : Fin 1 => fun p => toSpace ((b p).1, Height.up (b p).2)) =
      4 * π * z)
    (hz' : framingIntegral (fun _ : Fin 1 => fun p => toSpace ((b' p).1, Height.down (b' p).2)) =
      4 * π * z') :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              (fun _ => b) *
            threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              fun _ => b')) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 *
        ((linkingUnit R A 1 : Rˣ) : R) ^ ((z + z' : ℤ) : ZMod 4).val := by
  have hst := IsBandFamily.stack hb hb'
  rw [← thread_const_stack orientation A hb hb' X,
    thread_X (thickenedOrientation orientation) A hst ⟨_, _, _, hst, rfl⟩ rfl]
  refine linkingFunctional_map_toSpace_mk R A hA hst rfl ?_
  have e : (fun i p => toSpace (Fin.append
      (fun (_ : Fin 1) (p : ℝ × ℝ) => ((b p).1, Height.up (b p).2))
      (fun (_ : Fin 1) (p : ℝ × ℝ) => ((b' p).1, Height.down (b' p).2)) i p)) =
      Fin.append (fun _ : Fin 1 => fun p => toSpace ((b p).1, Height.up (b p).2))
        fun _ : Fin 1 => fun p => toSpace ((b' p).1, Height.down (b' p).2) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]
    | right j => rw [Fin.append_right, Fin.append_right]
  rw [e, totalLinkingIntegral_append_of_lt_of_le (h := 0)
    ((hb.prodMap_id Height.contDiff_up Height.deriv_up_pos).comp_of_preserves contMDiff_toSpace
      injective_toSpace preserves_toSpace)
    ((hb'.prodMap_id Height.contDiff_down Height.deriv_down_pos).comp_of_preserves
      contMDiff_toSpace injective_toSpace preserves_toSpace)
    (fun p => by rw [coords3_toSpace]; exact (Height.up_pos _).le)
    (fun p => by rw [coords3_toSpace]; exact Height.down_neg _), hz, hz']
  push_cast
  ring

end Linking

end Skein.TwicePuncturedDisc
