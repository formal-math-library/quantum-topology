import Canon.Lemmas.Skein.TwistCount

/-!
# The curl with the other strand on top

The reflection of `ℝ³` in the plane `z = 0` carries the standard crossing to the crossing with
the other strand on top (`Skein.oppositeCrossingTangle`), and the curl `Skein.Curl.curl` to the
strip along the same walk with the opposite height function: the curl with the other strand on
top, `Skein.Curl.curlMirror`.  It differs from the curl only in the cube of the crossing, where
it is the crossing with the other strand on top, and it is joined to the strip with one full
left-handed turn.

## Main statements

* `Skein.Curl.isStripOn_curlMirror`: the curl with the other strand on top is an embedded band of
  the standard cube.
* `Skein.Curl.stripIsotopic_curlMirror`: it is joined to the strip with the angle `-twistAngle`.
* `Skein.Curl.curlMirror_over`, `Skein.Curl.curlMirror_under`: the two bands of the crossing with
  the other strand on top, in the coordinates `Skein.Curl.crossChart`, are pieces of it run
  through lengthwise.
* `Skein.Curl.curlMirror_inter`, `Skein.Curl.curl_diff_eq_curlMirror_diff`: in the cube of the
  crossing it is the crossing with the other strand on top, and outside it agrees with the curl.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.Curl

open StripSurgery

/-! ### The reflection in the horizontal plane -/

/-- The reflection of `ℝ³` in the plane `z = 0`. -/
def reflect (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, -p 2]

/-- The reflection is an involution. -/
theorem reflect_reflect (p : EuclideanSpace ℝ (Fin 3)) : reflect (reflect p) = p := by
  ext k
  fin_cases k <;> simp [reflect]

/-- The reflection is injective. -/
theorem reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_reflect

/-- The image of a set under the reflection is its preimage. -/
theorem reflect_image (S : Set (EuclideanSpace ℝ (Fin 3))) : reflect '' S = reflect ⁻¹' S := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show reflect (reflect q) ∈ S
    rwa [reflect_reflect]
  · intro hp
    exact ⟨reflect p, hp, reflect_reflect p⟩

/-- The reflection preserves the standard cube. -/
theorem reflect_image_standardBall : reflect '' standardBall = standardBall := by
  rw [reflect_image]
  ext p
  constructor
  · intro hp k
    have := hp k
    fin_cases k <;> simpa [reflect] using this
  · intro hp k
    have := hp k
    fin_cases k <;> simpa [reflect] using this

/-- The reflection commutes with the coordinates of the cube of the crossing. -/
theorem reflect_crossChart (p : EuclideanSpace ℝ (Fin 3)) :
    reflect (crossChart p) = crossChart (reflect p) := by
  ext k
  fin_cases k <;> simp [reflect, crossChart]

/-- The reflection preserves the cube of the crossing. -/
theorem reflect_image_crossChart_ball :
    reflect '' (crossChart '' standardBall) = crossChart '' standardBall := by
  rw [image_image]
  simp_rw [reflect_crossChart]
  rw [← image_image crossChart reflect, reflect_image_standardBall]

/-- The reflection carries the standard crossing to the crossing with the other strand on
top. -/
theorem reflect_image_crossingTangle : reflect '' crossingTangle = oppositeCrossingTangle := by
  rw [reflect_image]
  ext p
  simp only [crossingTangle, oppositeCrossingTangle, mem_preimage, mem_union, mem_ofPred_eq]
  have e0 : reflect p 0 = p 0 := by simp [reflect]
  have e1 : reflect p 1 = p 1 := by simp [reflect]
  have e2 : reflect p 2 = -p 2 := by simp [reflect]
  rw [e0, e1, e2]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, by linarith⟩

/-- The reflection carries the upper band of the standard crossing to the lower band of the
crossing with the other strand on top. -/
theorem reflect_overStrip (q : ℝ × ℝ) : reflect (overStrip q) = oppositeUnderStrip q := by
  ext k
  fin_cases k <;> simp [reflect, overStrip, oppositeUnderStrip]

/-- The reflection carries the lower band of the standard crossing to the upper band of the
crossing with the other strand on top. -/
theorem reflect_underStrip (q : ℝ × ℝ) : reflect (underStrip q) = oppositeOverStrip q := by
  ext k
  fin_cases k <;> simp [reflect, underStrip, oppositeOverStrip]

/-- The strip along a walk with the opposite height function is the reflection of the strip. -/
theorem strip_neg (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) (q : ℝ × ℝ) :
    strip c m (fun Λ => -H Λ) q = reflect (strip c m H q) := by
  ext k
  fin_cases k <;> simp [reflect, strip, neg_div]

/-! ### The curl with the other strand on top -/

/-- The curl with the other strand on top: the strip along the walk `cellK` with the opposite
height function, passing under itself at the grid point `(-1, 0)`.  It is the reflection of the
curl in the plane `z = 0`. -/
def curlMirror : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  strip cellK 3 fun Λ => -curlHeight Λ

/-- The curl with the other strand on top is the reflection of the curl. -/
theorem curlMirror_eq (q : ℝ × ℝ) : curlMirror q = reflect (curl q) :=
  strip_neg cellK 3 curlHeight q

/-- The curl with the other strand on top is an embedded band of the standard cube. -/
theorem isStripOn_curlMirror (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsStripOn 1 curlMirror ℓ := by
  refine isCurlWalk_cellK.isStripOn contDiff_curlHeight.neg
    (fun Λ h => by rw [curlHeight_of_le h, neg_zero])
    (fun Λ h => by rw [curlHeight_of_ge (by push_cast at h; linarith), neg_zero])
    (fun Λ => by rw [abs_neg]; exact abs_curlHeight_le Λ) ?_ ℓ
  intro t s t' s' hs hs' hne hx hy heq
  have heq' : curl (t, s) = curl (t', s') := by
    apply reflect_injective
    rw [← curlMirror_eq, ← curlMirror_eq]
    exact heq
  have hb : ∀ {τ : ℝ}, round (param 3 τ) = 1 ∨ round (param 3 τ) = 5 → τ ∈ Icc (-3 : ℝ) 3 := by
    intro τ hτ
    have h54 : |τ| ≤ 5 / 4 := by
      rcases hτ with h | h
      · exact (abs_le_of_round (by rw [h]; norm_num) (by rw [h]; norm_num)).trans (by norm_num)
      · exact (abs_le_of_round (by rw [h]; norm_num) (by rw [h]; norm_num)).trans (by norm_num)
    have := abs_le.1 h54
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rcases cellK_vertex hx hy with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hne h
  · have := ((isStripOn_curl ℓ).inj t (hb (Or.inl h)) t' (hb (Or.inr h')) s s' hs hs' heq').1
    rw [this] at h
    omega
  · have := ((isStripOn_curl ℓ).inj t (hb (Or.inr h)) t' (hb (Or.inl h')) s s' hs hs' heq').1
    rw [this] at h
    omega

/-- The curl with the other strand on top is joined to the strip with one full left-handed turn
by a family of germs of bands. -/
theorem stripIsotopic_curlMirror (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripIsotopic curlMirror ℓ (angleStrip fun t => -twistAngle t) ℓ := by
  refine isCurlWalk_cellK.stripIsotopic_strip contDiff_curlHeight.neg
    (fun Λ h => by rw [curlHeight_of_le h, neg_zero])
    (fun Λ h => by rw [curlHeight_of_ge (by push_cast at h; linarith), neg_zero])
    (fun Λ => by rw [abs_neg]; exact abs_curlHeight_le Λ) (e := 1) (Or.inl rfl)
    contDiff_twistAngle.neg (fun t ht => ?_) (fun t ht => ?_) (fun Λ Λ' hlt hx hy hch => ?_) ℓ
  · rw [twistAngle_of_le (by linarith), neg_zero]
  · rw [twistAngle_of_ge (by linarith)]
    push_cast
    ring
  · obtain ⟨h1, h5⟩ : round Λ = 1 ∧ round Λ' = 5 := by
      rcases cellK_vertex hx hy with h | h | h <;> omega
    rw [chain_cellK_one h1 (by simp), chain_cellK_five h5 (by simp)] at hch
    have e1 := (Prod.ext_iff.1 hch).1
    have e2 := (Prod.ext_iff.1 hch).2
    simp only at e1 e2
    have hΛ : Λ = 1 := by linarith
    have hΛ' : Λ' = 5 := by linarith
    rw [hΛ, hΛ', curlHeight_near_one (Λ := 1) (by norm_num),
      curlHeight_near_five (Λ := 5) (by norm_num)]
    norm_num [hill_zero]

/-- The upper band of the crossing with the other strand on top, in the coordinates of the small
cube, is a piece of the curl with the other strand on top run through lengthwise, with its
cross-sections reversed. -/
theorem curlMirror_over : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    0 + 1 / 80 * t ∈ Icc (-3 : ℝ) 3 ∧
      curlMirror (0 + 1 / 80 * t, -1 * s) = crossChart (oppositeOverStrip (t, s)) := by
  intro t ht s hs
  obtain ⟨hmem, h⟩ := curl_under t ht s hs
  exact ⟨hmem, by rw [curlMirror_eq, h, reflect_crossChart, reflect_underStrip]⟩

/-- The lower band of the crossing with the other strand on top, in the coordinates of the small
cube, is a piece of the curl with the other strand on top run through lengthwise. -/
theorem curlMirror_under : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    -(4 / 5) + 1 / 80 * t ∈ Icc (-3 : ℝ) 3 ∧
      curlMirror (-(4 / 5) + 1 / 80 * t, 1 * s) = crossChart (oppositeUnderStrip (t, s)) := by
  intro t ht s hs
  obtain ⟨hmem, h⟩ := curl_over t ht s hs
  exact ⟨hmem, by rw [curlMirror_eq, h, reflect_crossChart, reflect_overStrip]⟩

/-- The curl with the other strand on top sweeps out the reflection of the curl. -/
theorem stripSet_curlMirror (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    stripSet curlMirror ℓ = reflect '' stripSet curl ℓ := by
  simp only [stripSet, iUnion_of_empty, union_empty]
  rw [image_image]
  exact image_congr fun q _ => curlMirror_eq q

/-- In the cube of the crossing the curl with the other strand on top is the crossing with the
other strand on top. -/
theorem curlMirror_inter (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    stripSet curlMirror ℓ ∩ crossChart '' standardBall =
      crossChart '' (oppositeCrossingTangle ∩ standardBall) := by
  rw [stripSet_curlMirror, ← reflect_image_crossChart_ball,
    ← image_inter reflect_injective, curl_inter, image_image]
  simp_rw [reflect_crossChart]
  rw [← image_image crossChart reflect, image_inter reflect_injective,
    reflect_image_crossingTangle, reflect_image_standardBall]

/-- Outside the cube of the crossing the curl with the other strand on top agrees with the
curl. -/
theorem curl_diff_eq_curlMirror_diff (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    stripSet curl ℓ \ crossChart '' standardBall =
      stripSet curlMirror ℓ \ crossChart '' standardBall := by
  have hfix : reflect '' (stripSet detour ℓ \ crossChart '' standardBall) =
      stripSet detour ℓ \ crossChart '' standardBall := by
    have : ∀ p ∈ stripSet detour ℓ \ crossChart '' standardBall, reflect p = p := by
      rintro p ⟨hp, -⟩
      simp only [stripSet, iUnion_of_empty, union_empty] at hp
      obtain ⟨q, -, rfl⟩ := hp
      have h2 : detour q 2 = 0 := by
        unfold detour
        rw [strip_apply_two, zero_div]
      ext k
      fin_cases k <;> simp [reflect, h2]
    rw [image_congr this, image_id']
  rw [stripSet_curlMirror]
  nth_rewrite 2 [← reflect_image_crossChart_ball]
  rw [← image_sdiff reflect_injective, curl_diff_eq_detour_diff, hfix]

end Skein.Curl
