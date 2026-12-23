/-
The blow-down map of Euclidean 3-space: from a family of curves crossing a plane twice to a
positive unfolding with one more double point, and the vanishing of its alternating corner sum.
-/
import Canon.Lemmas.Vassiliev.Curve
import Canon.Lemmas.Vassiliev.Cube
import Canon.Lemmas.Vassiliev.Twist
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Blowing down a plane: double points whose resolutions differ by a twist

The blow-down map with parameter `u` multiplies the horizontal plane of height `z` of `ℝ³`, seen
as the complex line, by `z + u i`.  For `u ≠ 0` it is injective; for `u = 0` it collapses the
plane of height `0` to the origin and is injective elsewhere.  Hence a curve that crosses the
plane of height `0` at exactly two parameters is blown down, with the parameter `0`, to a curve
with one more double point, at the origin, and the blow-downs with the parameters `u` near `0`
form an unfolding of this double point.

The blow-downs with the parameters `η` and `-η` differ by a twist about the vertical axis,
because `(z - η i) / (z + η i)` has absolute value `1`.  So the two resolutions of the new double
point are isotopic, and the alternating sum of an isotopy invariant over the corners of the
blown-down family vanishes.  This is the geometric content of the one-term relation for a double
point whose two lobes lie on the two sides of a plane.

## Main definitions and results

* `Vassiliev.blowDown u`: the blow-down map with parameter `u`.
* `Vassiliev.twist_blowDown`: a twist carries the blow-down with parameter `η` to the one with
  parameter `-η`.
* `Vassiliev.blowDownFamily j₀ Y`: the family of curves obtained from the family `Y` by blowing
  down, with the `j₀`-th coordinate as parameter.
* `Vassiliev.isPosUnfOn_blowDownFamily`: the blown-down family of a positive unfolding is a
  positive unfolding with one more chord.
* `Vassiliev.cornerSum_blowDownFamily`: the alternating sum of an isotopy invariant over the
  corners of a blown-down family vanishes.
-/

open scoped ContDiff

namespace Vassiliev

/-- The blow-down map of `ℝ³` with parameter `u`: the horizontal plane at height `z`, seen as the
complex line, is multiplied by `z + u i`.  For `u ≠ 0` it is injective; for `u = 0` it
collapses the plane of height `0` to the origin and is injective elsewhere. -/
noncomputable def blowDown (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 2 * p 0 - u * p 1, p 2 * p 1 + u * p 0, p 2]

/-- The first coordinate of a blown-down point. -/
theorem blowDown_apply_zero (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    blowDown u p 0 = p 2 * p 0 - u * p 1 := rfl

/-- The second coordinate of a blown-down point. -/
theorem blowDown_apply_one (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    blowDown u p 1 = p 2 * p 1 + u * p 0 := rfl

/-- The blow-down map preserves the height. -/
theorem blowDown_apply_two (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : blowDown u p 2 = p 2 := rfl

/-- Two points of `ℝ³` with the same three coordinates are equal. -/
theorem ext_three {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Two points have the same image under the blow-down map with parameter `u` exactly when they
are equal, or `u = 0` and both have height `0`. -/
theorem blowDown_eq_iff {u : ℝ} {p q : EuclideanSpace ℝ (Fin 3)} :
    blowDown u p = blowDown u q ↔ p 2 = q 2 ∧ ((u = 0 ∧ p 2 = 0) ∨ p = q) := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : blowDown u p 2 = blowDown u q 2 := by rw [h]
    rw [blowDown_apply_two, blowDown_apply_two] at h2
    simp only [blowDown_apply_zero, blowDown_apply_one] at h0 h1
    refine ⟨h2, ?_⟩
    by_cases hz : u = 0 ∧ p 2 = 0
    · exact Or.inl hz
    · right
      have hpos : 0 < p 2 ^ 2 + u ^ 2 := by
        by_contra hcon
        have h3 : p 2 ^ 2 + u ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
        exact hz ⟨by nlinarith [sq_nonneg (p 2), sq_nonneg u], by
          nlinarith [sq_nonneg (p 2), sq_nonneg u]⟩
      rw [← h2] at h0 h1
      have e0 : (p 2 ^ 2 + u ^ 2) * (p 0 - q 0) = 0 := by
        linear_combination p 2 * h0 + u * h1
      have e1 : (p 2 ^ 2 + u ^ 2) * (p 1 - q 1) = 0 := by
        linear_combination p 2 * h1 - u * h0
      exact ext_three (sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left hpos.ne'))
        (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hpos.ne')) h2
  · rintro ⟨h2, ⟨hu, hp⟩ | rfl⟩
    · have hq : q 2 = 0 := h2 ▸ hp
      exact ext_three (by simp [blowDown_apply_zero, hu, hp, hq])
        (by simp [blowDown_apply_one, hu, hp, hq]) h2
    · rfl

/-- A smoothly moving point, blown down with a smoothly varying parameter, moves smoothly. -/
theorem contDiff_blowDown_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => blowDown (f x) (g x) := by
  rw [contDiff_euclidean]
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => g x j := fun j => (contDiff_euclidean.1 hg) j
  intro i
  fin_cases i
  · exact ((hp 2).mul (hp 0)).sub (hf.mul (hp 1))
  · exact ((hp 2).mul (hp 1)).add (hf.mul (hp 0))
  · exact hp 2

/-- The velocity of the blown-down image of a point at `p` moving with velocity `w`. -/
noncomputable def blowDownDeriv (u : ℝ) (p w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[w 2 * p 0 + p 2 * w 0 - u * w 1, w 2 * p 1 + p 2 * w 1 + u * w 0, w 2]

/-- The derivative of the blown-down image of a curve. -/
theorem hasDerivAt_blowDown_comp (u : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => blowDown u (γ s)) (blowDownDeriv u (γ t) γ') t := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (γ' i) t :=
    Knot.hasDerivAt_euclidean_iff.1 h
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hc 2).mul (hc 0)).sub ((hc 1).const_mul u)
  · exact ((hc 2).mul (hc 1)).add ((hc 0).const_mul u)
  · exact hc 2

/-- The derivative of the blown-down image of a point with respect to the parameter. -/
theorem hasDerivAt_blowDown_param (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s => blowDown s p) !₂[-p 1, p 0, 0] u := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun s : ℝ => p 2 * p 0 - s * p 1) (-p 1) u
    have h := ((hasDerivAt_id u).mul_const (p 1)).const_sub (p 2 * p 0)
    simp only [id, one_mul] at h
    exact h
  · show HasDerivAt (fun s : ℝ => p 2 * p 1 + s * p 0) (p 0) u
    have h := ((hasDerivAt_id u).mul_const (p 0)).const_add (p 2 * p 1)
    simp only [id, one_mul] at h
    exact h
  · exact hasDerivAt_const u (p 2)

/-- The blow-down map multiplies the triple product of three velocities at a point of height `z`
by `z ^ 2 + u ^ 2`. -/
theorem tripleProduct_blowDownDeriv (u : ℝ) (p x y z : EuclideanSpace ℝ (Fin 3)) :
    Knot.tripleProduct (blowDownDeriv u p x) (blowDownDeriv u p y) (blowDownDeriv u p z) =
      (p 2 ^ 2 + u ^ 2) * Knot.tripleProduct x y z := by
  simp only [tripleProduct_eq, blowDownDeriv]
  simp
  ring

/-- The velocity of the blown-down image is additive in the velocity. -/
theorem blowDownDeriv_sub (u : ℝ) (p x y : EuclideanSpace ℝ (Fin 3)) :
    blowDownDeriv u p (x - y) = blowDownDeriv u p x - blowDownDeriv u p y := by
  apply ext_three <;> simp [blowDownDeriv] <;> ring

/-- The velocity of the blown-down image is a linear function of the velocity. -/
theorem blowDownDeriv_smul_add_smul (u : ℝ) (p x y : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    blowDownDeriv u p (s • x + t • y) = s • blowDownDeriv u p x + t • blowDownDeriv u p y := by
  apply ext_three <;> simp [blowDownDeriv] <;> ring

/-- The blown-down image of a point at rest is at rest. -/
theorem blowDownDeriv_zero_right (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    blowDownDeriv u p 0 = 0 := by
  apply ext_three <;> simp [blowDownDeriv]

/-- The blow-down map carries nonzero velocities to nonzero velocities, except for horizontal
velocities at the points of height `0` when the parameter vanishes. -/
theorem blowDownDeriv_ne_zero {u : ℝ} {p w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0)
    (h : u = 0 → p 2 = 0 → w 2 ≠ 0) : blowDownDeriv u p w ≠ 0 := by
  intro h0
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  simp only [blowDownDeriv, PiLp.zero_apply] at e0 e1 e2
  simp at e0 e1 e2
  rw [e2] at e0 e1
  by_cases hz : u = 0 ∧ p 2 = 0
  · exact h hz.1 hz.2 e2
  · have hpos : 0 < p 2 ^ 2 + u ^ 2 := by
      by_contra hcon
      have h3 : p 2 ^ 2 + u ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
      exact hz ⟨by nlinarith [sq_nonneg (p 2), sq_nonneg u], by
        nlinarith [sq_nonneg (p 2), sq_nonneg u]⟩
    have f0 : (p 2 ^ 2 + u ^ 2) * w 0 = 0 := by linear_combination p 2 * e0 + u * e1
    have f1 : (p 2 ^ 2 + u ^ 2) * w 1 = 0 := by linear_combination p 2 * e1 - u * e0
    exact hw (ext_three ((mul_eq_zero.1 f0).resolve_left hpos.ne')
      ((mul_eq_zero.1 f1).resolve_left hpos.ne') e2)

/-- The triple product, at two points `p`, `q` of height `0` and for the parameter `0`, of the
blown-down velocities and the difference of the velocities with respect to the parameter. -/
theorem tripleProduct_blowDownDeriv_zero {p q : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0)
    (hq : q 2 = 0) (x y : EuclideanSpace ℝ (Fin 3)) :
    Knot.tripleProduct (blowDownDeriv 0 p x) (blowDownDeriv 0 q y)
        (!₂[-p 1, p 0, 0] - !₂[-q 1, q 0, 0]) =
      -(x 2 * y 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) := by
  simp only [tripleProduct_eq, blowDownDeriv, hp, hq]
  simp
  ring

/-- The angle by which the twist that carries the blow-down with parameter `1` to the one with
parameter `-1` turns the plane of height `z`. -/
noncomputable def twistAngle (z : ℝ) : ℝ := 2 * Real.arctan z - Real.pi

/-- The twist angle is a smooth function of the height. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  (contDiff_const.mul Real.contDiff_arctan).sub contDiff_const

/-- The cosine of the twist angle. -/
theorem cos_twistAngle (z : ℝ) : Real.cos (twistAngle z) = (z ^ 2 - 1) / (z ^ 2 + 1) := by
  have h : 0 < 1 + z ^ 2 := by positivity
  have hs := Real.sq_sqrt h.le
  unfold twistAngle
  rw [Real.cos_sub_pi, Real.cos_two_mul, Real.cos_arctan]
  field_simp
  rw [hs]
  ring

/-- The sine of the twist angle. -/
theorem sin_twistAngle (z : ℝ) : Real.sin (twistAngle z) = -(2 * z) / (z ^ 2 + 1) := by
  have h : 0 < 1 + z ^ 2 := by positivity
  have hs := Real.sq_sqrt h.le
  unfold twistAngle
  rw [Real.sin_sub_pi, Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
  field_simp
  rw [hs]
  ring

/-- The twist by the angle function `z ↦ twistAngle (z / η)` carries the blow-down with parameter
`η > 0` to the blow-down with parameter `-η`. -/
theorem twist_blowDown {η : ℝ} (hη : 0 < η) (p : EuclideanSpace ℝ (Fin 3)) :
    twist (fun z => twistAngle (z / η)) (blowDown η p) = blowDown (-η) p := by
  have h : 0 < p 2 ^ 2 + η ^ 2 := by positivity
  have hc : Real.cos (twistAngle (p 2 / η)) = (p 2 ^ 2 - η ^ 2) / (p 2 ^ 2 + η ^ 2) := by
    rw [cos_twistAngle]
    field_simp
  have hs : Real.sin (twistAngle (p 2 / η)) = -(2 * p 2 * η) / (p 2 ^ 2 + η ^ 2) := by
    rw [sin_twistAngle]
    field_simp
  unfold twist
  rw [Knot.rotZ_apply]
  simp only [blowDown_apply_zero, blowDown_apply_one, blowDown_apply_two, hc, hs]
  apply ext_three
  · simp [blowDown]
    field_simp
    ring
  · simp [blowDown]
    field_simp
    ring
  · simp [blowDown]

/-- The derivative of a periodic function takes the same value at parameters that are the same
point of the circle. -/
theorem SamePt.deriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ∀ t, f (t + 2 * Real.pi) = f t) {s t : ℝ} (h : SamePt s t) : deriv f s = deriv f t := by
  obtain ⟨m, hm⟩ := h
  have hs : s = t + m * (2 * Real.pi) := by linarith
  have hp : Function.Periodic f (2 * Real.pi) := hf
  have hfun : (fun x => f (x + m * (2 * Real.pi))) = f :=
    funext fun x => by exact_mod_cast hp.int_mul m x
  rw [hs, ← deriv_comp_add_const, hfun]

/-- The family of curves obtained from a family `Y` with one parameter less by blowing down, the
`j₀`-th coordinate of `u` being the parameter of the blow-down. -/
noncomputable def blowDownFamily {m : ℕ} (j₀ : Fin (m + 1))
    (Y : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (u : Fin (m + 1) → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  blowDown (u j₀) (Y (j₀.removeNth u) t)

/-- Blowing down a positive unfolding `Y` of a singular curve with the chords other than `j₀`,
whose members cross the plane of height `0` exactly at the two ends of the chord `j₀`, upwards at
one of them and downwards at the other, gives a positive unfolding with all the chords: the new
double point is the origin, to which the blow-down with parameter `0` collapses that plane. -/
theorem isPosUnfOn_blowDownFamily {m : ℕ} {j₀ : Fin (m + 1)} {a b : Fin (m + 1) → ℝ}
    (hab : IsChordParams a b) {Y : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hY : IsPosUnfOn δ Y (j₀.removeNth a) (j₀.removeNth b))
    (hz : ∀ u : Fin m → ℝ, (∀ l, |u l| < δ) →
      ∀ t, Y u t 2 = 0 ↔ SamePt t (a j₀) ∨ SamePt t (b j₀))
    (hsign : ∀ u : Fin m → ℝ, (∀ l, |u l| < δ) →
      deriv (fun t => Y u t 2) (a j₀) * deriv (fun t => Y u t 2) (b j₀) < 0) :
    IsPosUnfOn δ (blowDownFamily j₀ Y) a b := by
  refine ⟨?_, fun u t => ?_, fun u hu => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : (Fin (m + 1) → ℝ) × ℝ => j₀.removeNth p.1 :=
      contDiff_pi.2 fun l => (contDiff_apply ℝ ℝ (j₀.succAbove l)).comp contDiff_fst
    exact contDiff_blowDown_comp ((contDiff_apply ℝ ℝ j₀).comp contDiff_fst)
      (hY.1.comp (h1.prodMk contDiff_snd))
  · unfold blowDownFamily
    rw [hY.2.1]
  · have hu' : ∀ l, |j₀.removeNth u l| < δ := fun l => hu (j₀.succAbove l)
    obtain ⟨hd, hc, hwall⟩ := hY.2.2 (j₀.removeNth u) hu'
    have hdiff : ∀ t, DifferentiableAt ℝ (Y (j₀.removeNth u)) t := fun t =>
      (hY.contDiff (j₀.removeNth u)).differentiable (by simp) t
    have hderiv : ∀ t, deriv (blowDownFamily j₀ Y u) t =
        blowDownDeriv (u j₀) (Y (j₀.removeNth u) t) (deriv (Y (j₀.removeNth u)) t) := fun t =>
      (hasDerivAt_blowDown_comp (u j₀) (hdiff t).hasDerivAt).deriv
    have hper2 : ∀ t, (fun s => Y (j₀.removeNth u) s 2) (t + 2 * Real.pi) =
        (fun s => Y (j₀.removeNth u) s 2) t := fun t => by
      simp only [hY.2.1]
    have hd2 : ∀ t, deriv (Y (j₀.removeNth u)) t 2 = deriv (fun s => Y (j₀.removeNth u) s 2) t :=
      fun t => deriv_euclidean_apply (hdiff t) 2
    have hz' := hz (j₀.removeNth u) hu'
    have hd' := hsign (j₀.removeNth u) hu'
    have hda' := (mul_ne_zero_iff.1 hd'.ne).1
    have hdb' := (mul_ne_zero_iff.1 hd'.ne).2
    refine ⟨fun t => ?_, fun s t => ?_, fun j hj => ?_⟩
    · rw [hderiv]
      refine blowDownDeriv_ne_zero (hd t) fun _ hp => ?_
      rw [hd2]
      rcases (hz' t).1 hp with h | h
      · rw [h.deriv_eq hper2]
        exact hda'
      · rw [h.deriv_eq hper2]
        exact hdb'
    · show blowDown (u j₀) (Y (j₀.removeNth u) s) = blowDown (u j₀) (Y (j₀.removeNth u) t) ↔ _
      rw [blowDown_eq_iff]
      constructor
      · rintro ⟨h2, ⟨h0, hs⟩ | h⟩
        · have ht : Y (j₀.removeNth u) t 2 = 0 := h2 ▸ hs
          rcases (hz' s).1 hs with hs | hs <;> rcases (hz' t).1 ht with ht | ht
          · exact Or.inl (hs.trans ht.symm)
          · exact Or.inr ⟨j₀, h0, Or.inl ⟨hs, ht⟩⟩
          · exact Or.inr ⟨j₀, h0, Or.inr ⟨hs, ht⟩⟩
          · exact Or.inl (hs.trans ht.symm)
        · rcases (hc s t).1 h with h | ⟨l, hl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨j₀.succAbove l, hl, h⟩
      · rintro (h | ⟨j, hj, h⟩)
        · have h1 := h.apply_eq (hY.2.1 (j₀.removeNth u))
          exact ⟨by rw [h1], Or.inr h1⟩
        · rcases Fin.eq_self_or_eq_succAbove j₀ j with hjj | ⟨l, hjl⟩
          · rw [hjj] at hj h
            have hs : Y (j₀.removeNth u) s 2 = 0 :=
              (hz' s).2 (h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1)
            have ht : Y (j₀.removeNth u) t 2 = 0 :=
              (hz' t).2 (h.elim (fun h => Or.inr h.2) fun h => Or.inl h.2)
            exact ⟨by rw [hs, ht], Or.inl ⟨hj, hs⟩⟩
          · rw [hjl] at hj h
            have h1 := (hc s t).2 (Or.inr ⟨l, hj, h⟩)
            exact ⟨by rw [h1], Or.inr h1⟩
    · rcases Fin.eq_self_or_eq_succAbove j₀ j with hjj | ⟨l, hjl⟩
      · rw [hjj] at hj ⊢
        have hP : Y (j₀.removeNth u) (a j₀) 2 = 0 := (hz' _).2 (Or.inl (SamePt.refl _))
        have hQ : Y (j₀.removeNth u) (b j₀) 2 = 0 := (hz' _).2 (Or.inr (SamePt.refl _))
        have hsep : sepVel (blowDownFamily j₀ Y) a b u j₀ =
            !₂[-Y (j₀.removeNth u) (a j₀) 1, Y (j₀.removeNth u) (a j₀) 0, 0] -
              !₂[-Y (j₀.removeNth u) (b j₀) 1, Y (j₀.removeNth u) (b j₀) 0, 0] := by
          unfold sepVel blowDownFamily
          simp only [Function.update_self, Fin.removeNth_update]
          rw [(hasDerivAt_blowDown_param 0 _).deriv, (hasDerivAt_blowDown_param 0 _).deriv]
        rw [hderiv, hderiv, hsep, hj, tripleProduct_blowDownDeriv_zero hP hQ, hd2, hd2]
        have hne : Y (j₀.removeNth u) (a j₀) ≠ Y (j₀.removeNth u) (b j₀) := by
          intro h
          rcases (hc _ _).1 h with h | ⟨l, -, h | h⟩
          · exact hab.2.2 _ _ h
          · exact Fin.succAbove_ne j₀ l (hab.1 _ _ h.1).symm
          · exact hab.2.2 _ _ h.1
        have hsq : 0 < (Y (j₀.removeNth u) (a j₀) 0 - Y (j₀.removeNth u) (b j₀) 0) ^ 2 +
            (Y (j₀.removeNth u) (a j₀) 1 - Y (j₀.removeNth u) (b j₀) 1) ^ 2 := by
          by_contra hcon
          have h0 : (Y (j₀.removeNth u) (a j₀) 0 - Y (j₀.removeNth u) (b j₀) 0) ^ 2 +
              (Y (j₀.removeNth u) (a j₀) 1 - Y (j₀.removeNth u) (b j₀) 1) ^ 2 = 0 :=
            le_antisymm (not_lt.1 hcon) (by positivity)
          refine hne (ext_three ?_ ?_ (hP.trans hQ.symm))
          · nlinarith [sq_nonneg (Y (j₀.removeNth u) (a j₀) 0 - Y (j₀.removeNth u) (b j₀) 0),
              sq_nonneg (Y (j₀.removeNth u) (a j₀) 1 - Y (j₀.removeNth u) (b j₀) 1)]
          · nlinarith [sq_nonneg (Y (j₀.removeNth u) (a j₀) 0 - Y (j₀.removeNth u) (b j₀) 0),
              sq_nonneg (Y (j₀.removeNth u) (a j₀) 1 - Y (j₀.removeNth u) (b j₀) 1)]
        have h3 := mul_pos (neg_pos.2 hd') hsq
        linarith
      · rw [hjl] at hj ⊢
        have hl : j₀.removeNth u l = 0 := hj
        have hpq : Y (j₀.removeNth u) (a (j₀.succAbove l)) =
            Y (j₀.removeNth u) (b (j₀.succAbove l)) :=
          (hc _ _).2 (Or.inr ⟨l, hl, isChordPair_self _ _ l⟩)
        have hp2 : Y (j₀.removeNth u) (a (j₀.succAbove l)) 2 ≠ 0 := by
          intro h
          rcases (hz' _).1 h with h | h
          · exact Fin.succAbove_ne j₀ l (hab.1 _ _ h)
          · exact hab.2.2 _ _ h
        have hupd : ∀ s, j₀.removeNth (Function.update u (j₀.succAbove l) s) =
            Function.update (j₀.removeNth u) l s := fun s =>
          Fin.removeNth_update_succAbove j₀ l s u
        have hupd0 : Function.update (j₀.removeNth u) l 0 = j₀.removeNth u := by
          rw [← hl]
          exact Function.update_eq_self l (j₀.removeNth u)
        have hsm : ∀ t, DifferentiableAt ℝ
            (fun s => Y (Function.update (j₀.removeNth u) l s) t) 0 := fun t => by
          have h1 : ContDiff ℝ ∞ fun s : ℝ => (Function.update (j₀.removeNth u) l s, t) :=
            (contDiff_update ∞ (j₀.removeNth u) l).prodMk contDiff_const
          exact ((hY.1.comp h1).differentiable (by simp)) 0
        have hsep : sepVel (blowDownFamily j₀ Y) a b u (j₀.succAbove l) =
            blowDownDeriv (u j₀) (Y (j₀.removeNth u) (a (j₀.succAbove l)))
              (sepVel Y (j₀.removeNth a) (j₀.removeNth b) (j₀.removeNth u) l) := by
          unfold sepVel blowDownFamily
          simp only [hupd, Function.update_of_ne (Fin.succAbove_ne j₀ l).symm]
          rw [(hasDerivAt_blowDown_comp (u j₀) (hsm _).hasDerivAt).deriv,
            (hasDerivAt_blowDown_comp (u j₀) (hsm _).hasDerivAt).deriv, hupd0, ← hpq,
            ← blowDownDeriv_sub]
          rfl
        rw [hderiv, hderiv, hsep, ← hpq, tripleProduct_blowDownDeriv]
        exact mul_pos (by positivity) (hwall l hl)

/-- The image of an embedded curve under a twist by a smooth angle function is an embedded
curve. -/
theorem IsEmbCurve.twist {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbCurve γ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) : IsEmbCurve fun t => twist θ (γ t) := by
  refine ⟨(contDiff_twist hθ).comp h.1, fun t =>
    deriv_twist_comp_ne_zero hθ (h.1.differentiable (by simp) t) (h.2.1 t), fun s t => ?_⟩
  rw [(twist_injective θ).eq_iff]
  exact h.2.2 s t

/-- An isotopy invariant function of curves takes the same value at an embedded curve and at its
image under a twist by a smooth angle function. -/
theorem IsIsotopyInvariant.apply_twist {A : Type*} {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbCurve γ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) : w (fun t => twist θ (γ t)) = w γ := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.1 * θ q.2 :=
    (contDiff_fst.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have h2 := hw (fun τ t => twist (fun z => τ * θ z) (γ t))
    (contDiff_twist_comp (θ := fun (p : ℝ × ℝ) z => p.1 * θ z) h1 (h.1.comp contDiff_snd))
    fun τ _ => h.twist (contDiff_const.mul hθ)
  simp only [zero_mul, one_mul, twist_zero] at h2
  exact h2.symm

/-- If the function `w` of curves takes the same value at the two corners of every edge of the
cube in the direction `j₀`, then its alternating sum over the corners vanishes. -/
theorem cornerSum_eq_zero_of_update {k : ℕ} {A : Type*} [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {η : ℝ} (j₀ : Fin k)
    (h : ∀ ε : Fin k → Bool, ε j₀ = true →
      w (X (cubeCorner η (Function.update ε j₀ false))) = w (X (cubeCorner η ε))) :
    cornerSum w X η = 0 := by
  have hflip : ∀ ε : Fin k → Bool,
      w (X (cubeCorner η (Cube.flip j₀ ε))) = w (X (cubeCorner η ε)) := by
    intro ε
    cases hε : ε j₀
    · have h1 := h (Cube.flip j₀ ε) (by simp [Cube.flip, hε])
      have h2 : Function.update (Cube.flip j₀ ε) j₀ false = ε := by
        unfold Cube.flip
        rw [Function.update_idem, ← hε]
        exact Function.update_eq_self j₀ ε
      rw [h2] at h1
      exact h1.symm
    · have h2 : Cube.flip j₀ ε = Function.update ε j₀ false := by simp [Cube.flip, hε]
      rw [h2]
      exact h ε hε
  unfold cornerSum
  refine Finset.sum_involution (fun ε _ => Cube.flip j₀ ε) (fun ε _ => ?_) (fun ε _ _ => ?_)
    (fun ε _ => Finset.mem_univ _) (fun ε _ => Cube.flip_flip j₀ ε)
  · have h1 := Cube.neg_one_pow_numFalse_flip j₀ ε
    unfold Cube.numFalse at h1
    rw [h1, hflip, neg_smul, add_neg_cancel]
  · intro hcon
    have h1 := congrFun hcon j₀
    simp [Cube.flip] at h1

/-- The alternating sum of an isotopy invariant function of curves over the corners of a
blown-down family vanishes: the two corners of an edge of the cube in the direction `j₀` are the
blow-downs of the same curve with the parameters `η` and `-η`, and a twist carries the one to the
other. -/
theorem cornerSum_blowDownFamily {A : Type*} [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) {m : ℕ}
    {j₀ : Fin (m + 1)} {a b : Fin (m + 1) → ℝ}
    {Y : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ η : ℝ}
    (hX : IsPosUnfOn δ (blowDownFamily j₀ Y) a b) (hη : 0 < η) (hηδ : η < δ) :
    cornerSum w (blowDownFamily j₀ Y) η = 0 := by
  refine cornerSum_eq_zero_of_update j₀ fun ε hε => ?_
  have hemb := hX.isEmbCurve_cubeCorner hη hηδ ε
  have hθ : ContDiff ℝ ∞ fun z : ℝ => twistAngle (z / η) :=
    contDiff_twistAngle.comp (contDiff_id.div_const η)
  rw [← hw.apply_twist hemb hθ]
  congr 1
  funext t
  unfold blowDownFamily
  have h1 : cubeCorner η ε j₀ = η := by simp [cubeCorner, hε]
  have h2 : cubeCorner η (Function.update ε j₀ false) j₀ = -η := by simp [cubeCorner]
  have h3 : j₀.removeNth (cubeCorner η (Function.update ε j₀ false)) =
      j₀.removeNth (cubeCorner η ε) := by
    funext l
    simp [Fin.removeNth, cubeCorner]
  rw [h1, h2, h3, twist_blowDown hη]

end Vassiliev
