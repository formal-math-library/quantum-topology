/-
The diagram of the trefoil with one crossing switched: a diagram of the unknot.
-/
import Canon.Models.CableModels
import Canon.Topology.Knot.UnknottedDiagram

/-!
# The trefoil diagram with one crossing switched

The diagram `Khovanov.PlaneDiagram.CableModelsLift.negTrefoil` of the trefoil has the picture
`t ↦ (2 + cos 6πt) (cos 4πt, sin 4πt)`, a curve that runs twice round the origin and crosses
itself three times, and the height `sin 6πt`, for which the crossings alternate.  Here the same
picture is given the height `sin 2πt / (20 - 19 cos 2πt)`.  At each of the three crossings the
first round now lies over the second, so exactly one crossing of the trefoil diagram, the one
over `(-2, 0)`, is switched.

The new diagram is unknotted.  Seen along the second axis of the plane its knot has no crossing:
the height is a function of the slope of the line from the point `(20 / 19, 0)` to the point of
angle `2πt` of the unit circle, and a line through that point meets the circle once on the arc
`cos 2πt > 19 / 20` and once on the arc `cos 2πt < 19 / 20`, while the first coordinate of the
picture is larger on the first arc than on the second.  A quarter turn of space about the first
axis therefore carries the knot to the knot of a diagram without crossings.

## Main definitions and results

* `Khovanov.PlaneDiagram.SwitchedTrefoil.switched`: the diagram.
* `Khovanov.PlaneDiagram.SwitchedTrefoil.height_half_lt_iff`: at two points over a crossing the
  one with the positive `sin 2πt` is the higher one.
* `Khovanov.PlaneDiagram.SwitchedTrefoil.isUnknotted_switched`: the diagram is unknotted.
-/

noncomputable section

namespace Khovanov.PlaneDiagram.SwitchedTrefoil

open Set Real CableModelsLift

/-- The height `sin 2πt / (20 - 19 cos 2πt)` of the switched diagram. -/
def height (t : ℝ) : ℝ := sin (2 * π * t) / (20 - 19 * cos (2 * π * t))

theorem denom_pos (t : ℝ) : 0 < 20 - 19 * cos (2 * π * t) := by
  linarith [cos_le_one (2 * π * t)]

theorem height_periodic : Function.Periodic height 1 := fun t => by
  simp only [height, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

theorem sin2_half (s : ℝ) (m : ℤ) : sin (2 * π * (s + 1 / 2 + m)) = -sin (2 * π * s) := by
  rw [show 2 * π * (s + 1 / 2 + m) = (2 * π * s + π) + (m : ℝ) * (2 * π) by ring,
    sin_add_int_mul_two_pi, sin_add_pi]

theorem cos2_half (s : ℝ) (m : ℤ) : cos (2 * π * (s + 1 / 2 + m)) = -cos (2 * π * s) := by
  rw [show 2 * π * (s + 1 / 2 + m) = (2 * π * s + π) + (m : ℝ) * (2 * π) by ring,
    cos_add_int_mul_two_pi, cos_add_pi]

/-- Half a period later the height is `-sin 2πs / (20 + 19 cos 2πs)`. -/
theorem height_half (s : ℝ) (m : ℤ) :
    height (s + 1 / 2 + m) = -sin (2 * π * s) / (20 + 19 * cos (2 * π * s)) := by
  rw [height, sin2_half, cos2_half]
  congr 1
  ring

/-- The difference of the heights of two points half a period apart. -/
theorem height_sub_height_half (s : ℝ) (m : ℤ) :
    height s - height (s + 1 / 2 + m) =
      40 * sin (2 * π * s) / ((20 - 19 * cos (2 * π * s)) * (20 + 19 * cos (2 * π * s))) := by
  have h₁ := denom_pos s
  have h₂ : 0 < 20 + 19 * cos (2 * π * s) := by linarith [neg_one_le_cos (2 * π * s)]
  rw [height_half, height]
  field_simp
  ring

/-- Of two points of the switched diagram half a period apart the higher one is the one at
which `sin 2πt` is positive. -/
theorem height_half_lt_iff (s : ℝ) (m : ℤ) :
    height (s + 1 / 2 + m) < height s ↔ 0 < sin (2 * π * s) := by
  have h₁ := denom_pos s
  have h₂ : 0 < 20 + 19 * cos (2 * π * s) := by linarith [neg_one_le_cos (2 * π * s)]
  rw [← sub_pos, height_sub_height_half, div_pos_iff_of_pos_right (mul_pos h₁ h₂)]
  constructor <;> intro h <;> linarith

/-- Where the picture of the trefoil crosses itself, `sin 2πs` does not vanish. -/
theorem sin_ne_zero_of_cos_six (s : ℝ) (h0 : cos (6 * π * s) = 0) : sin (2 * π * s) ≠ 0 := by
  intro h
  rw [show 6 * π * s = 3 * (2 * π * s) by ring, cos_three_mul] at h0
  have h1 := sin_sq_add_cos_sq (2 * π * s)
  rw [h, zero_pow two_ne_zero, zero_add] at h1
  have : cos (2 * π * s) * (4 * cos (2 * π * s) ^ 2 - 3) = 0 := by linear_combination h0
  rw [h1] at this
  have hc : cos (2 * π * s) = 0 := by linarith
  rw [hc] at h1
  norm_num at h1

/-- The point of the switched diagram at the parameter `t`: the point of the picture of the
trefoil, at the height `height t`. -/
def swFun (t : ℝ) : (ℝ × ℝ) × ℝ := ((torFun 1 t).1, height t)

theorem swFun_add_int (s : ℝ) (m : ℤ) : swFun (s + m) = swFun s := by
  have h : height (s + m) = height s := by
    simpa only [mul_one] using height_periodic.int_mul m s
  rw [swFun, swFun, torFun_add_int, h]

/-- Two points of the switched diagram over one point of the plane: either the parameters
differ by an integer, or the point is a crossing and they differ by half a period. -/
theorem swFun_eq {s t : ℝ} (h : swFun s = swFun t) : ∃ m : ℤ, t = s + m := by
  have h1 : (swFun s).1 = (swFun t).1 := congrArg Prod.fst h
  rcases torFun_proj_eq (c := 1) h1 with hm | ⟨h0, m, rfl⟩
  · exact hm
  · have h2 : (swFun s).2 = (swFun (s + 1 / 2 + m)).2 := congrArg Prod.snd h
    change height s = height (s + 1 / 2 + m) at h2
    have h3 := height_sub_height_half s m
    rw [h2, sub_self] at h3
    have h₁ := denom_pos s
    have h₂ : 0 < 20 + 19 * cos (2 * π * s) := by linarith [neg_one_le_cos (2 * π * s)]
    have h4 : 40 * sin (2 * π * s) = 0 := by
      rcases div_eq_zero_iff.1 h3.symm with h | h
      · exact h
      · exact absurd h (mul_pos h₁ h₂).ne'
    exact absurd (by linarith) (sin_ne_zero_of_cos_six s h0)

/-- The diagram of the trefoil with the crossing over `(-2, 0)` switched: the picture
`t ↦ (2 + cos 6πt) (cos 4πt, sin 4πt)` of the trefoil at the height
`sin 2πt / (20 - 19 cos 2πt)`. -/
def switched : PlaneDiagram where
  n := 1
  toFun _ := swFun
  smooth _ := by
    unfold swFun torFun height
    exact ContDiff.prodMk (by fun_prop)
      (ContDiff.div (by fun_prop) (by fun_prop) fun t => (denom_pos t).ne')
  periodic _ t := by simpa using swFun_add_int t 1
  eq _ _ s t h := ⟨Subsingleton.elim _ _, swFun_eq h⟩
  deriv_ne_zero _ t := (torus 1 one_ne_zero).deriv_ne_zero (0 : Fin 1) t
  no_triple _ _ _ s t u h h' := by
    show swFun s = swFun t ∨ swFun s = swFun u ∨ swFun t = swFun u
    rcases torFun_proj_eq (c := 1) h with ⟨m, rfl⟩ | ⟨-, m, rfl⟩
    · exact Or.inl (swFun_add_int s m).symm
    rcases torFun_proj_eq (c := 1) h' with ⟨m', rfl⟩ | ⟨-, m', rfl⟩
    · exact Or.inr (Or.inl (swFun_add_int s m').symm)
    · exact Or.inr (Or.inr (by rw [swFun_add_int, swFun_add_int]))
  transverse _ _ s t h hne := by
    show (deriv (fun t => (torFun 1 t).1) s).1 * (deriv (fun t => (torFun 1 t).1) t).2 -
      (deriv (fun t => (torFun 1 t).1) s).2 * (deriv (fun t => (torFun 1 t).1) t).1 ≠ 0
    rcases torFun_proj_eq (c := 1) h with ⟨m, rfl⟩ | ⟨h0, m, rfl⟩
    · exact absurd (swFun_add_int s m).symm hne
    · rw [torFun_det h0]
      exact mul_ne_zero (by positivity) (CableModelsLift.sin_ne_zero_of_cos_eq_zero h0)
  finite := by
    have hpts : pts.Finite :=
      Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
    refine hpts.subset ?_
    rintro p ⟨_, _, s, t, hs, ht, hne⟩
    rcases torFun_proj_eq (c := 1) (hs.trans ht.symm) with ⟨m, rfl⟩ | ⟨h0, -, -⟩
    · exact absurd (swFun_add_int s m).symm hne
    · rw [← hs]; exact torFun_mem_pts (c := 1) h0

/-! ### The knot seen along the second axis of the plane -/

/-- The polynomial with `(2 + cos 3u) cos 2u = xPoly (cos u)`: the first coordinate of the picture
of the trefoil, as a function of `cos 2πt`. -/
def xPoly (c : ℝ) : ℝ := 8 * c ^ 5 - 10 * c ^ 3 + 4 * c ^ 2 + 3 * c - 2

theorem fst_eq_xPoly (t : ℝ) : (torFun 1 t).1.1 = xPoly (cos (2 * π * t)) := by
  show (2 + cos (6 * π * t)) * cos (4 * π * t) = _
  rw [show 6 * π * t = 3 * (2 * π * t) by ring, show 4 * π * t = 2 * (2 * π * t) by ring,
    cos_three_mul, cos_two_mul, xPoly]
  ring

/-- The quotient of `xPoly c - xPoly (19 / 20)` by `c - 19 / 20`. -/
def quartic (c : ℝ) : ℝ :=
  8 * c ^ 4 + 38 / 5 * c ^ 3 - 139 / 50 * c ^ 2 + 1359 / 1000 * c + 85821 / 20000

theorem xPoly_sub (c : ℝ) : xPoly c - xPoly (19 / 20) = (c - 19 / 20) * quartic c := by
  unfold xPoly quartic
  ring

theorem quartic_pos (c : ℝ) : 0 < quartic c := by
  unfold quartic
  nlinarith [sq_nonneg (c ^ 2 + 19 / 40 * c - 1 / 2), sq_nonneg (c + 5159 / 6830)]

/-- The first coordinate of the picture is larger than `xPoly (19 / 20)` where
`cos 2πt > 19 / 20` and smaller where `cos 2πt < 19 / 20`: two parameters with the same first
coordinate, of which one has `cos 2πt ≥ 19 / 20` and the other `cos 2πt ≤ 19 / 20`, both have
`cos 2πt = 19 / 20`. -/
theorem eq_of_xPoly_eq {c c' : ℝ} (h : xPoly c = xPoly c')
    (hcc : (20 * c - 19) * (20 * c' - 19) ≤ 0) : 20 * c = 19 := by
  have hR := quartic_pos c
  have hR' := quartic_pos c'
  have key : (c - 19 / 20) * quartic c = (c' - 19 / 20) * quartic c' := by
    rw [← xPoly_sub, ← xPoly_sub, h]
  have h1 : (c - 19 / 20) ^ 2 * quartic c = (c - 19 / 20) * (c' - 19 / 20) * quartic c' := by
    linear_combination (c - 19 / 20) * key
  have h2 : (c - 19 / 20) * (c' - 19 / 20) * quartic c' ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hR'.le
  have h3 : (c - 19 / 20) ^ 2 ≤ 0 := by
    by_contra hh
    rw [not_le] at hh
    nlinarith [mul_pos hh hR]
  nlinarith [sq_nonneg (c - 19 / 20)]

/-- The point at the parameter `t` of the knot of the switched diagram after a quarter turn of
space about the first axis. -/
def flatFun (t : ℝ) : (ℝ × ℝ) × ℝ := (((torFun 1 t).1.1, height t), -(torFun 1 t).1.2)

theorem flatFun_add_int (s : ℝ) (m : ℤ) : flatFun (s + m) = flatFun s := by
  have h : height (s + m) = height s := by
    simpa only [mul_one] using height_periodic.int_mul m s
  rw [flatFun, flatFun, torFun_add_int, h]

/-- Seen along the second axis of the plane the knot of the switched diagram has no crossing. -/
theorem flatFun_fst_eq {s t : ℝ} (h : (flatFun s).1 = (flatFun t).1) : ∃ m : ℤ, t = s + m := by
  have hx₁ : (flatFun s).1.1 = (flatFun t).1.1 := congrArg Prod.fst h
  have hx : xPoly (cos (2 * π * s)) = xPoly (cos (2 * π * t)) := by
    rw [← fst_eq_xPoly, ← fst_eq_xPoly]
    exact hx₁
  have hh₁ : (flatFun s).1.2 = (flatFun t).1.2 := congrArg Prod.snd h
  have hh : height s = height t := hh₁
  rw [height, height, div_eq_div_iff (denom_pos s).ne' (denom_pos t).ne'] at hh
  have e1 : sin (2 * π * s) - sin (2 * π * t) =
      2 * sin ((2 * π * s - 2 * π * t) / 2) * cos ((2 * π * s + 2 * π * t) / 2) :=
    sin_sub_sin _ _
  have e2 : sin (2 * π * s - 2 * π * t) =
      2 * sin ((2 * π * s - 2 * π * t) / 2) * cos ((2 * π * s - 2 * π * t) / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring
  have e3 := sin_sub (2 * π * s) (2 * π * t)
  have cu : cos (2 * π * s) = cos ((2 * π * s + 2 * π * t) / 2) *
      cos ((2 * π * s - 2 * π * t) / 2) - sin ((2 * π * s + 2 * π * t) / 2) *
        sin ((2 * π * s - 2 * π * t) / 2) := by
    rw [← cos_add]
    congr 1
    ring
  have cv : cos (2 * π * t) = cos ((2 * π * s + 2 * π * t) / 2) *
      cos ((2 * π * s - 2 * π * t) / 2) + sin ((2 * π * s + 2 * π * t) / 2) *
        sin ((2 * π * s - 2 * π * t) / 2) := by
    rw [← cos_sub]
    congr 1
    ring
  have hp := sin_sq_add_cos_sq ((2 * π * s + 2 * π * t) / 2)
  have hq := sin_sq_add_cos_sq ((2 * π * s - 2 * π * t) / 2)
  have h0 : sin ((2 * π * s - 2 * π * t) / 2) = 0 := by
    by_contra hne
    have e4 : 20 * cos ((2 * π * s + 2 * π * t) / 2) =
        19 * cos ((2 * π * s - 2 * π * t) / 2) := by
      have e5 : 2 * sin ((2 * π * s - 2 * π * t) / 2) *
          (20 * cos ((2 * π * s + 2 * π * t) / 2) -
            19 * cos ((2 * π * s - 2 * π * t) / 2)) = 0 := by
        linear_combination (-20) * e1 + 19 * e2 - 19 * e3 + hh
      rcases mul_eq_zero.1 e5 with h' | h'
      · exact absurd (by linarith) hne
      · linarith
    have hprod : (20 * cos (2 * π * s) - 19) * (20 * cos (2 * π * t) - 19) =
        -39 * sin ((2 * π * s - 2 * π * t) / 2) ^ 2 := by
      rw [cu, cv]
      linear_combination (361 * (sin ((2 * π * s - 2 * π * t) / 2) ^ 2 +
          cos ((2 * π * s - 2 * π * t) / 2) ^ 2 - 1) -
        361 * sin ((2 * π * s - 2 * π * t) / 2) ^ 2 +
        38 * cos ((2 * π * s - 2 * π * t) / 2) *
          (20 * cos ((2 * π * s + 2 * π * t) / 2) -
            19 * cos ((2 * π * s - 2 * π * t) / 2))) * hq +
        ((cos ((2 * π * s - 2 * π * t) / 2) ^ 2 + sin ((2 * π * s - 2 * π * t) / 2) ^ 2) *
          (20 * cos ((2 * π * s + 2 * π * t) / 2) -
            19 * cos ((2 * π * s - 2 * π * t) / 2))) * e4 -
        400 * sin ((2 * π * s - 2 * π * t) / 2) ^ 2 * hp
    have hle : (20 * cos (2 * π * s) - 19) * (20 * cos (2 * π * t) - 19) ≤ 0 := by
      rw [hprod]
      nlinarith [sq_nonneg (sin ((2 * π * s - 2 * π * t) / 2))]
    have hs := eq_of_xPoly_eq hx hle
    have hsq : sin ((2 * π * s - 2 * π * t) / 2) ^ 2 = 0 := by
      rw [hs, sub_self, zero_mul] at hprod
      linarith
    exact hne (pow_eq_zero_iff two_ne_zero |>.1 hsq)
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h0
  refine ⟨-k, ?_⟩
  have h1 : 2 * π * (s - t) = 2 * π * k := by linear_combination (-2 : ℝ) * hk
  have h2 := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h1
  push_cast
  linarith

theorem flatFun_eq_of_fst_eq {s t : ℝ} (h : (flatFun s).1 = (flatFun t).1) :
    flatFun s = flatFun t := by
  obtain ⟨m, rfl⟩ := flatFun_fst_eq h
  exact (flatFun_add_int s m).symm

/-- The velocity of the picture of `flatFun`. -/
theorem hasDerivAt_flatFun_fst (t : ℝ) : HasDerivAt (fun t => (flatFun t).1)
    (-sin (6 * π * t) * (6 * π) * cos (4 * π * t) +
        (2 + cos (6 * π * t)) * (-sin (4 * π * t) * (4 * π)),
      (cos (2 * π * t) * (2 * π) * (20 - 19 * cos (2 * π * t)) -
        sin (2 * π * t) * (-(19 * (-sin (2 * π * t) * (2 * π))))) /
          (20 - 19 * cos (2 * π * t)) ^ 2) t := by
  have hχ : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t :=
    ((hasDerivAt_id' t).const_mul (2 * π)).congr_deriv (mul_one _)
  have hφ : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) t :=
    ((hasDerivAt_id' t).const_mul (4 * π)).congr_deriv (mul_one _)
  have hψ : HasDerivAt (fun t : ℝ => 6 * π * t) (6 * π) t :=
    ((hasDerivAt_id' t).const_mul (6 * π)).congr_deriv (mul_one _)
  exact ((hψ.cos.const_add 2).mul hφ.cos).prodMk
    (hχ.sin.div ((hχ.cos.const_mul 19).const_sub 20) (denom_pos t).ne')

/-- The knot of the switched diagram after a quarter turn of space about the first axis, as a
plane diagram: it has no crossing. -/
def flat : PlaneDiagram where
  n := 1
  toFun _ := flatFun
  smooth _ := by
    unfold flatFun torFun height
    exact ContDiff.prodMk (ContDiff.prodMk (by fun_prop)
      (ContDiff.div (by fun_prop) (by fun_prop) fun t => (denom_pos t).ne')) (by fun_prop)
  periodic _ t := by simpa using flatFun_add_int t 1
  eq _ _ s t h := ⟨Subsingleton.elim _ _, flatFun_fst_eq (congrArg Prod.fst h)⟩
  deriv_ne_zero _ t := by
    show deriv (fun t => (flatFun t).1) t ≠ 0
    rw [(hasDerivAt_flatFun_fst t).deriv]
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hd := denom_pos t
    have hsc := sin_sq_add_cos_sq (2 * π * t)
    have hc : 20 * cos (2 * π * t) = 19 := by
      rcases div_eq_zero_iff.1 h2 with h' | h'
      · have : 2 * π * (20 * cos (2 * π * t) - 19) = 0 := by
          linear_combination h' + 38 * π * hsc
        rcases mul_eq_zero.1 this with h'' | h''
        · exact absurd h'' (by positivity)
        · linarith
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h') hd.ne'
    have hc' : cos (2 * π * t) = 19 / 20 := by linarith
    rw [show 6 * π * t = 3 * (2 * π * t) by ring, show 4 * π * t = 2 * (2 * π * t) by ring,
      sin_three_mul, cos_three_mul, sin_two_mul, cos_two_mul, hc'] at h1
    rw [hc'] at hsc
    have hs2 : sin (2 * π * t) ^ 2 = 39 / 400 := by linarith
    have h3 : sin (2 * π * t) * π = 0 := by
      have : sin (2 * π * t) * π * (64421 / 2000) = 0 := by
        linear_combination (-1 : ℝ) * h1 + (483 / 25 : ℝ) * sin (2 * π * t) * π * hs2
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · norm_num at h'
    rcases mul_eq_zero.1 h3 with h' | h'
    · rw [h', zero_pow two_ne_zero] at hs2
      norm_num at hs2
    · exact absurd h' pi_ne_zero
  no_triple _ _ _ _ _ _ h _ := Or.inl (flatFun_eq_of_fst_eq h)
  transverse _ _ _ _ h hne := (hne (flatFun_eq_of_fst_eq h)).elim
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (flatFun_eq_of_fst_eq (hs.trans ht.symm))

/-- The turned knot is a single loop without crossings. -/
theorem flat_isTrivialKnot : flat.IsTrivialKnot :=
  ⟨rfl, eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (flatFun_eq_of_fst_eq (hs.trans ht.symm))⟩

/-- The turn of `ℝ³` about the first axis by the angle `a`. -/
def turn (a : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun y := ((y.1.1, y.1.2 * cos a + y.2 * sin a), -(y.1.2 * sin a) + y.2 * cos a)
  invFun y := ((y.1.1, y.1.2 * cos a - y.2 * sin a), y.1.2 * sin a + y.2 * cos a)
  left_inv y := by
    have h := sin_sq_add_cos_sq a
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · show (y.1.2 * cos a + y.2 * sin a) * cos a - (-(y.1.2 * sin a) + y.2 * cos a) * sin a = y.1.2
      linear_combination y.1.2 * h
    · show (y.1.2 * cos a + y.2 * sin a) * sin a + (-(y.1.2 * sin a) + y.2 * cos a) * cos a = y.2
      linear_combination y.2 * h
  right_inv y := by
    have h := sin_sq_add_cos_sq a
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · show (y.1.2 * cos a - y.2 * sin a) * cos a + (y.1.2 * sin a + y.2 * cos a) * sin a = y.1.2
      linear_combination y.1.2 * h
    · show -((y.1.2 * cos a - y.2 * sin a) * sin a) + (y.1.2 * sin a + y.2 * cos a) * cos a = y.2
      linear_combination y.2 * h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A quarter turn of space about the first axis carries the knot of the switched diagram to the
knot of `flat`. -/
theorem switched_isotopicIn_flat : switched.IsotopicIn univ flat := by
  refine ⟨fun t => turn ((t : ℝ) * (π / 2)), ?_, ?_, fun t y hy => ?_, Equiv.refl _, fun i =>
    ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun s => ?_⟩⟩
  · show Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
      ((p.2.1.1, p.2.1.2 * cos ((p.1 : ℝ) * (π / 2)) + p.2.2 * sin ((p.1 : ℝ) * (π / 2))),
        -(p.2.1.2 * sin ((p.1 : ℝ) * (π / 2))) + p.2.2 * cos ((p.1 : ℝ) * (π / 2)))
    fun_prop
  · refine Homeomorph.ext fun y => ?_
    show ((y.1.1, y.1.2 * cos (((0 : unitInterval) : ℝ) * (π / 2)) +
      y.2 * sin (((0 : unitInterval) : ℝ) * (π / 2))),
        -(y.1.2 * sin (((0 : unitInterval) : ℝ) * (π / 2))) +
          y.2 * cos (((0 : unitInterval) : ℝ) * (π / 2))) = y
    simp
  · rw [interior_univ] at hy
    exact absurd (mem_univ _) hy
  · show ((_, _ * cos (((1 : unitInterval) : ℝ) * (π / 2)) + _ * sin (((1 : unitInterval) : ℝ) *
      (π / 2))), -(_ * sin (((1 : unitInterval) : ℝ) * (π / 2))) +
        _ * cos (((1 : unitInterval) : ℝ) * (π / 2))) = _
    simp [swFun, flatFun, switched, flat]

/-- The trefoil diagram with the crossing over `(-2, 0)` switched is unknotted. -/
theorem isUnknotted_switched : switched.IsUnknotted :=
  ⟨flat, switched_isotopicIn_flat, flat_isTrivialKnot⟩

end Khovanov.PlaneDiagram.SwitchedTrefoil
