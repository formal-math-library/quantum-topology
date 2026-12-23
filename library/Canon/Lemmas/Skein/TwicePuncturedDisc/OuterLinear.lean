/-
Links over the outer annulus pass through the shrinking for the curve `Φ₀`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.CollarStack
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiZeroShrink

/-!
# Links next to the outer wall and the curve `Φ₀`

The pushed-in curve `Φ₀` runs over a flat ellipse about the origin, in the channel between the
two holes, and the shrinking that makes room for it moves the points of the plane only next to
that channel.  A framed link over the outer annulus, the points at distance at least `7 / 2`
from the origin, is therefore not moved in the plane, and it can be taken out of a shrunk stack
and put above everything without meeting the curve.

The collar along which the link is raised must be the identity over the outer annulus and must
miss the ellipse.  It pushes the channel to the right, against the wall of the right hole: in
the rows `|y| ≤ 1 / 4` of the ellipse the points of the disc between the holes go to the right
of `x = 15 / 16`, past the right end of the ellipse, and nothing else in these rows moves.

## Main definitions and results

* `Skein.TwicePuncturedDisc.scaledPushRight b s`: the push of the line to the right at `b`, at
  the scale `s`.
* `Skein.TwicePuncturedDisc.outerProfile`: three such pushes in a row, which fix `(-∞, -53 / 20]`
  and `[1, ∞)` and send `[-21 / 20, 1)` into `(15 / 16, 1)`.
* `Skein.TwicePuncturedDisc.outerCollar`: the self-map of the thickened disc that pushes the
  plane by this profile inside the strip `|y| < 3 / 4`; it is smooth, injective and
  orientation-preserving.
* `Skein.TwicePuncturedDisc.mk_stack_phiZero_outer_eq`: a framed link over the outer annulus
  passes the curve `Φ₀`.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### Pushes of the line at a scale -/

/-- The push of the line to the right at `b`, at the scale `s`: a smooth increasing
reparametrisation of the line which fixes the points `x ≥ b` and the points `x ≤ b - 2 s` and
sends the points of `[b - s, b)` into `(b - s / 4, b)`. -/
def scaledPushRight (b s x : ℝ) : ℝ := s * pushRight (b / s) (x / s)

variable {b s x : ℝ}

/-- The push to the right at `b` fixes the points on the right of `b`. -/
theorem scaledPushRight_of_ge (hs : 0 < s) (h : b ≤ x) : scaledPushRight b s x = x := by
  unfold scaledPushRight
  rw [pushRight_of_ge (div_le_div_of_nonneg_right h hs.le), mul_div_cancel₀ _ hs.ne']

/-- The push to the right at `b`, at the scale `s`, fixes the points `x ≤ b - 2 s`. -/
theorem scaledPushRight_of_le (hs : 0 < s) (h : x ≤ b - 2 * s) : scaledPushRight b s x = x := by
  have e : x / s ≤ b / s - 2 := by
    rw [div_sub' hs.ne', div_le_div_iff_of_pos_right hs]
    linarith
  unfold scaledPushRight
  rw [pushRight_of_le e, mul_div_cancel₀ _ hs.ne']

/-- The push to the right moves no point to the left. -/
theorem le_scaledPushRight (hs : 0 < s) : x ≤ scaledPushRight b s x := by
  have h := mul_le_mul_of_nonneg_left (le_pushRight (b / s) (x / s)) hs.le
  rwa [mul_div_cancel₀ _ hs.ne'] at h

/-- The push to the right at `b` keeps the points on the left of `b` on the left of `b`. -/
theorem scaledPushRight_lt (hs : 0 < s) (h : x < b) : scaledPushRight b s x < b := by
  have h' := mul_lt_mul_of_pos_left
    (pushRight_lt (a := b / s) (x := x / s) (div_lt_div_of_pos_right h hs)) hs
  rwa [mul_div_cancel₀ _ hs.ne'] at h'

/-- The push to the right at `b`, at the scale `s`, sends the points `x ≥ b - s` to the right of
`b - s / 4`. -/
theorem lt_scaledPushRight (hs : 0 < s) (h : b - s ≤ x) : b - s / 4 < scaledPushRight b s x := by
  have e : b / s - 1 ≤ x / s := by
    rw [div_sub' hs.ne', div_le_div_iff_of_pos_right hs]
    linarith
  have h' := mul_lt_mul_of_pos_left (lt_pushRight (a := b / s) (x := x / s) e) hs
  have e' : s * (b / s - 1 / 4) = b - s / 4 := by
    field_simp
  rwa [e'] at h'

/-- The push to the right at a scale is smooth. -/
theorem contDiff_scaledPushRight (b s : ℝ) : ContDiff ℝ ∞ (scaledPushRight b s) :=
  contDiff_const.mul ((contDiff_pushRight _).comp (contDiff_id.div_const s))

/-- The push to the right at a positive scale has positive derivative. -/
theorem deriv_scaledPushRight_pos (b : ℝ) (hs : 0 < s) (x : ℝ) :
    0 < deriv (scaledPushRight b s) x := by
  have h : HasDerivAt (pushRight (b / s)) (deriv (pushRight (b / s)) (x / s)) (x / s) :=
    ((contDiff_pushRight (b / s)).differentiable (by simp) _).hasDerivAt
  have hd : HasDerivAt (fun y : ℝ => y / s) (1 / s) x := (hasDerivAt_id x).div_const s
  have hc : HasDerivAt (fun y : ℝ => pushRight (b / s) (y / s))
      (deriv (pushRight (b / s)) (x / s) * (1 / s)) x :=
    HasDerivAt.comp (h₂ := pushRight (b / s)) (h := fun y : ℝ => y / s) x h hd
  have h' : HasDerivAt (scaledPushRight b s)
      (s * (deriv (pushRight (b / s)) (x / s) * (1 / s))) x := hc.const_mul s
  rw [h'.deriv]
  have := deriv_pushRight_pos (b / s) (x / s)
  have e : s * (deriv (pushRight (b / s)) (x / s) * (1 / s)) =
      deriv (pushRight (b / s)) (x / s) := by
    field_simp
  rw [e]
  exact this

/-! ### The profile of the outer collar -/

/-- The reparametrisation of the horizontal axis for the outer collar: three pushes to the
right in a row, at `11 / 20` with the scale `8 / 5` and at `1` with the scales `17 / 20` and
`1 / 4`.  It fixes the points `x ≤ -53 / 20` and the points `x ≥ 1`, moves no point to the left
or past `1`, and sends the points of `[-21 / 20, 1)` into `(15 / 16, 1)`. -/
def outerProfile (x : ℝ) : ℝ :=
  scaledPushRight 1 (1 / 4) (scaledPushRight 1 (17 / 20) (scaledPushRight (11 / 20) (8 / 5) x))

/-- The profile is smooth. -/
theorem contDiff_outerProfile : ContDiff ℝ ∞ outerProfile :=
  (contDiff_scaledPushRight _ _).comp
    ((contDiff_scaledPushRight _ _).comp (contDiff_scaledPushRight _ _))

/-- The profile has positive derivative. -/
theorem deriv_outerProfile_pos (x : ℝ) : 0 < deriv outerProfile x :=
  Collar.deriv_comp_pos (f := scaledPushRight 1 (1 / 4))
    (g := fun x => scaledPushRight 1 (17 / 20) (scaledPushRight (11 / 20) (8 / 5) x))
    ((contDiff_scaledPushRight _ _).differentiable (by simp))
    (((contDiff_scaledPushRight _ _).comp (contDiff_scaledPushRight _ _)).differentiable
      (by simp))
    (deriv_scaledPushRight_pos _ (by norm_num))
    (Collar.deriv_comp_pos (f := scaledPushRight 1 (17 / 20))
      (g := scaledPushRight (11 / 20) (8 / 5))
      ((contDiff_scaledPushRight _ _).differentiable (by simp))
      ((contDiff_scaledPushRight _ _).differentiable (by simp))
      (deriv_scaledPushRight_pos _ (by norm_num)) (deriv_scaledPushRight_pos _ (by norm_num)))
    x

/-- The profile is strictly increasing. -/
theorem strictMono_outerProfile : StrictMono outerProfile :=
  strictMono_of_deriv_pos deriv_outerProfile_pos

/-- The profile fixes the points `x ≥ 1`. -/
theorem outerProfile_of_ge (h : 1 ≤ x) : outerProfile x = x := by
  unfold outerProfile
  rw [scaledPushRight_of_ge (b := 11 / 20) (s := 8 / 5) (x := x) (by norm_num) (by linarith),
    scaledPushRight_of_ge (b := 1) (s := 17 / 20) (x := x) (by norm_num) h,
    scaledPushRight_of_ge (by norm_num) h]

/-- The profile fixes the points `x ≤ -53 / 20`. -/
theorem outerProfile_of_le (h : x ≤ -53 / 20) : outerProfile x = x := by
  unfold outerProfile
  rw [scaledPushRight_of_le (b := 11 / 20) (s := 8 / 5) (x := x) (by norm_num) (by linarith),
    scaledPushRight_of_le (b := 1) (s := 17 / 20) (x := x) (by norm_num) (by linarith),
    scaledPushRight_of_le (by norm_num) (by linarith)]

/-- The profile moves no point to the left. -/
theorem le_outerProfile (x : ℝ) : x ≤ outerProfile x :=
  (le_scaledPushRight (by norm_num)).trans
    ((le_scaledPushRight (by norm_num)).trans (le_scaledPushRight (by norm_num)))

/-- The profile keeps the points on the left of `1` on the left of `1`. -/
theorem outerProfile_lt (h : x < 1) : outerProfile x < 1 := by
  have h1 : scaledPushRight (11 / 20) (8 / 5) x < 1 := by
    rcases lt_or_ge x (11 / 20) with hx | hx
    · exact (scaledPushRight_lt (by norm_num) hx).trans (by norm_num)
    · rwa [scaledPushRight_of_ge (by norm_num) hx]
  exact scaledPushRight_lt (by norm_num) (scaledPushRight_lt (by norm_num) h1)

/-- The profile sends the points `x ≥ -21 / 20` to the right of `15 / 16`. -/
theorem lt_outerProfile (h : -21 / 20 ≤ x) : 15 / 16 < outerProfile x := by
  have h1 : 3 / 20 < scaledPushRight (11 / 20) (8 / 5) x := by
    have := lt_scaledPushRight (b := 11 / 20) (s := 8 / 5) (x := x) (by norm_num) (by linarith)
    linarith
  have h2 : 3 / 4 < scaledPushRight 1 (17 / 20) (scaledPushRight (11 / 20) (8 / 5) x) := by
    have := lt_scaledPushRight (b := 1) (s := 17 / 20)
      (x := scaledPushRight (11 / 20) (8 / 5) x) (by norm_num) (by linarith)
    linarith
  have := lt_scaledPushRight (b := 1) (s := 1 / 4)
    (x := scaledPushRight 1 (17 / 20) (scaledPushRight (11 / 20) (8 / 5) x)) (by norm_num)
    (by linarith)
  unfold outerProfile
  linarith

/-- The profile fixes the points `x` with `|x| ≥ 3`. -/
theorem outerProfile_of_le_abs (h : 3 ≤ |x|) : outerProfile x = x := by
  rcases le_abs.1 h with h' | h'
  · exact outerProfile_of_ge (by linarith)
  · exact outerProfile_of_le (by linarith)

/-- The profile for the curve `Φ₀` fixes the points `x` with `|x| ≥ 3`. -/
theorem phiZeroProfile_of_le_abs (h : 3 ≤ |x|) : phiZeroProfile x = x := by
  rcases le_abs.1 h with h' | h'
  · rw [phiZeroProfile_of_ge (by linarith), pushLeft_of_ge (by linarith)]
  · rw [phiZeroProfile_of_le (by linarith), pushRight_of_le (by linarith)]

/-! ### The push of the plane by the profile -/

/-- The pushes of the plane by a profile that fixes the points `x` with `|x| ≥ 3` fix the points
at distance at least `7 / 2` from the origin: inside the strip `|y| < 3 / 4` these have
`|x| ≥ 3`. -/
theorem stripPush_of_sq_le {P : ℝ → ℝ} (hP : ∀ x, 3 ≤ |x| → P x = x) (u : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (h : (7 / 2 : ℝ) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2) :
    stripPush P (u, p) = p := by
  rcases le_or_gt (3 / 4) |p 1| with hy | hy
  · exact stripPush_of_le_abs _ _ hy
  · refine stripPush_of_eq u (hP _ ?_)
    have hb : p 1 ^ 2 < 9 / 16 := by
      have := abs_nonneg (p 1)
      rw [← sq_abs]
      nlinarith
    by_contra hcon
    rw [not_le] at hcon
    have hx : p 0 ^ 2 < 9 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (p 0)]
    linarith

/-- The parameter `1` of the pushes lies in `[0, 1]`. -/
private theorem outer_one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The push of the plane by the profile maps the interior of the twice-punctured disc into
itself: inside the strip only the points of the channel between the two holes move, to the
right, and they do not reach the wall of the right hole. -/
theorem stripPush_outerProfile_mem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc) :
    stripPush outerProfile (1, p) ∈ Opens.interior twicePuncturedDisc := by
  rcases le_or_gt (3 / 4) |p 1| with hy | hy
  · rwa [stripPush_of_le_abs _ _ hy]
  rcases le_or_gt (p 0) (-53 / 20) with ha | ha
  · rwa [stripPush_of_eq 1 (outerProfile_of_le ha)]
  rcases le_or_gt 1 (p 0) with hc | hc
  · rwa [stripPush_of_eq 1 (outerProfile_of_ge hc)]
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 < 9 / 16 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  obtain ⟨s, hs, hx⟩ := exists_stripPush_apply_zero outerProfile outer_one_mem_Icc p
  rw [← euclidean_two_eta (stripPush outerProfile (1, p)), stripPush_apply_one, hx]
  have e1 := le_outerProfile (p 0)
  have e2 := outerProfile_lt hc
  -- the point lies in the channel, on the right of the left hole
  have hleft : -27 / 20 < p 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p 0 + 53 / 20)
      (by linarith : (0 : ℝ) ≤ -27 / 20 - p 0)]
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = (1 - s) * p 0 + s * outerProfile (p 0) := ⟨_, rfl⟩
  have l1 : p 0 ≤ x' := by
    rw [hx']
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 e1)]
  have l2 : x' < 1 := by
    rw [hx']
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 e1)]
  rw [← hx']
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < x' + 27 / 20) (by linarith : (0 : ℝ) < 1 - x')]
  · nlinarith [mul_nonneg (sub_nonneg.2 l1) (by linarith : (0 : ℝ) ≤ x' + p 0 + 4)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - x') (by linarith : (0 : ℝ) < 3 - x'),
      sq_nonneg (p 1)]

/-- The push of the plane by the profile sends no point of the interior of the twice-punctured
disc to a point `(x, y)` with `|x| ≤ 15 / 16` and `|y| ≤ 1 / 4`: in these rows the points on the
left of the left hole and on the right of the channel stay where they are, and the points of
the channel go to the right of `15 / 16`. -/
theorem stripPush_outerProfile_notMem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hy : |stripPush outerProfile (1, p) 1| ≤ 1 / 4) :
    15 / 16 < |stripPush outerProfile (1, p) 0| := by
  rw [stripPush_apply_one] at hy
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  have hb : p 1 ^ 2 ≤ 1 / 16 := by
    have := abs_nonneg (p 1)
    rw [← sq_abs]
    nlinarith
  have e : stripPush outerProfile (1, p) 0 = outerProfile (p 0) := by
    rw [stripPush_one_of_abs_le _ (hy.trans (by norm_num))]
    rfl
  rw [e]
  rcases le_or_gt (p 0) (-53 / 20) with ha | ha
  · rw [outerProfile_of_le ha, abs_of_neg (by linarith)]
    linarith
  · have hleft : -21 / 20 ≤ p 0 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p 0 + 53 / 20)
        (by linarith : (0 : ℝ) ≤ -21 / 20 - p 0)]
    exact (lt_outerProfile hleft).trans_le (le_abs_self _)

/-! ### The outer collar -/

/-- The self-map of the thickened twice-punctured disc that pushes the plane by `outerProfile`
inside the strip `|y| < 3 / 4` and keeps the heights. -/
def outerCollar : Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap (fun p => stripPush outerProfile (1, p)) id

/-- The point of the plane under the image of a point by `outerCollar`. -/
theorem coe_outerCollar_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((outerCollar q).1 : EuclideanSpace ℝ (Fin 2)) = stripPush outerProfile (1, q.1) :=
  coe_ofPlaneMap_fst (fun _ hp => stripPush_outerProfile_mem hp) _ q

/-- The map `outerCollar` fixes the points over the outer annulus, the points of the disc at
distance at least `7 / 2` from the origin. -/
theorem outerCollar_of_le {q : Opens.interior twicePuncturedDisc × ℝ}
    (h : (7 / 2 : ℝ) ^ 2 ≤ (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) : outerCollar q = q :=
  Prod.ext (Subtype.ext ((coe_outerCollar_fst q).trans
    (stripPush_of_sq_le (fun _ => outerProfile_of_le_abs) 1 h))) rfl

/-- The map `outerCollar` is smooth. -/
theorem contMDiff_outerCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ outerCollar :=
  contMDiff_ofPlaneMap
    ((contDiff_stripPush contDiff_outerProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_outerProfile_mem hp) contDiff_id

/-- The map `outerCollar` is injective. -/
theorem injective_outerCollar : Injective outerCollar :=
  injective_ofPlaneMap (fun _ hp => stripPush_outerProfile_mem hp)
    (injective_stripPush strictMono_outerProfile outer_one_mem_Icc).injOn injective_id

/-- The map `outerCollar` preserves the orientation of the thickened disc. -/
theorem preserves_outerCollar :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      outerCollar :=
  preserves_ofPlaneMap
    ((contDiff_stripPush contDiff_outerProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_outerProfile_mem hp)
    (fun p _ => det_fderiv_stripPush_pos contDiff_outerProfile deriv_outerProfile_pos
      outer_one_mem_Icc p)
    contDiff_id Height.deriv_id_pos

/-! ### Links over the outer annulus -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A link over the outer annulus passes the curve `Φ₀`.**  Let `L₀` be a framed link over the
points of the disc at distance at least `7 / 2` from the origin, let `K₁` be the union of the
shrunk copy of the stack of `L₀` on `L` with the pushed-in curve `Φ₀`, and let `K₂` be the union
of the shrunk copy of the stack of the empty link on `L` with the curve.  Then the stack of the
empty link on `K₁` and the stack of `L₀` on `K₂` have the same class. -/
theorem mk_stack_phiZero_outer_eq
    {L₀ L K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (7 / 2 : ℝ) ^ 2 ≤ (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2)
    (hK₁ : (K₁ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiZeroShrink '' (L₀.stack L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiZeroBand)
    (hK₂ : (K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiZeroShrink '' ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack L :
            Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiZeroBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack K₁) =
      SkeinModule.mk (thickenedOrientation orientation) R A (L₀.stack K₂) := by
  refine mk_stack_eq_of_collar R A contMDiff_outerCollar injective_outerCollar
    preserves_outerCollar (fun _ => rfl) phiZeroShrink_snd ?_ (fun q hq z => ?_) hK₁ hK₂
  · -- the image of the collar misses the ellipse `|x| ≤ 15 / 16`, `|y| ≤ 1 / 4`
    rintro p _ ⟨-, t, s, -, rfl⟩
    intro h
    have h2 : stripPush outerProfile (1, (p.1 : EuclideanSpace ℝ (Fin 2))) =
        !₂[15 / 16 * cos (2 * π * t), 1 / 4 * sin (2 * π * t)] := by
      rw [← coe_outerCollar_fst, h, coe_phiZeroBand_fst]
    have hy : |stripPush outerProfile (1, (p.1 : EuclideanSpace ℝ (Fin 2))) 1| ≤ 1 / 4 := by
      rw [h2]
      change |1 / 4 * sin (2 * π * t)| ≤ 1 / 4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      nlinarith [abs_sin_le_one (2 * π * t)]
    have hx := stripPush_outerProfile_notMem p.1.2 hy
    rw [h2] at hx
    change 15 / 16 < |15 / 16 * cos (2 * π * t)| at hx
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)] at hx
    nlinarith [abs_cos_le_one (2 * π * t)]
  · -- over the outer annulus neither the collar nor the shrinking moves the point of the plane
    have h := hL₀ q hq
    refine ⟨outerCollar_of_le h, Subtype.ext ?_⟩
    rw [coe_phiZeroShrink_fst]
    exact stripPush_of_sq_le (fun _ => phiZeroProfile_of_le_abs) 1 h

end Skein.TwicePuncturedDisc
