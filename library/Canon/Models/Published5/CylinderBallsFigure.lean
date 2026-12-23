/-
The arcs in the two balls of a cut cylinder.
-/
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.TwoPointSphere
import Canon.Lemmas.Published5.SphereSum.Balls
import Canon.Lemmas.Published5.SphereSum.SphereCharts
import Canon.Models.Published5.CylinderBalls

/-!
# The arcs in the two balls of a cut cylinder

A straight ribbon on a diameter of the unit ball is a straight arc in the ball chart
`Published5.CylinderBalls.ballChart`.  Outside the unit balls of the charts, the arcs of two balls
form the two vertical ribbons of the cylinder over the sphere with two marked points.
-/

open Set Metric CGP CGP.UnitBall BordismB Filter SmoothReparam RibbonGraphB CategoryTheory
open QuantumGroup.UnrolledSl2 Published5.IsSphereSum Published5.UnknotBalls
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published5.CylinderBalls

variable (B : UnitBall.Model)

/-! ### The figures -/

section Figure

variable {C : Type*}

/-- Ribbons of the ball in the Euclidean coordinates. -/
theorem move_coord (S : Set (Σ w : B.W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) :
    move (𝓡 3) (𝓡∂ (2 + 1)) (coord B) S =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨Skein.ofCoords3 q.1, Skein.ofCoords3 q.2.1, Skein.ofCoords3 q.2.2.1, q.2.2.2⟩ :
          Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)) ''
        ((fun z => (B.ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.2.1, z.2.2.2)) '' S) := by
  rw [image_image]
  refine image_congr fun z _ => ?_
  have h : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (coord B) z.1 v =
      Skein.ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 v) := fun v => by
    have h1 := mfderiv_comp z.1 (Skein.ofCoords3.hasFDerivAt (x := B.ι z.1)
      |>.differentiableAt.mdifferentiableAt) ((B.isSpaceModel.1 z.1).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, Skein.ofCoords3.fderiv] at h1
    exact congrArg (fun A => A v) h1
  exact sigma_tangent_ext rfl (Prod.ext (h _) (Prod.ext (h _) rfl))

/-- Ribbons of the ball away from its boundary, read in the coordinates and back. -/
theorem move_point_move_coord {S : Set (Σ w : B.W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)}
    (hS : ∀ z ∈ S, ‖coord B z.1‖ < 1) :
    move (𝓡∂ (2 + 1)) (𝓡 3) (point B) (move (𝓡 3) (𝓡∂ (2 + 1)) (coord B) S) = S := by
  rw [move_move (fun z _ => (contMDiff_coord B z.1).mdifferentiableAt (by simp))
    fun z hz => (isLocalDiffeomorphAt_point B (hS z hz)).mdifferentiableAt (by simp),
    show point B ∘ coord B = id from funext (point_coord B)]
  refine (image_congr fun z _ => ?_).trans (image_id' S)
  exact sigma_tangent_ext rfl (by simp only [mfderiv_id]; rfl)

/-- The part over `A` of the straight ribbon of space through the origin in the direction `p`, of
the colour `X` and framed against the second axis. -/
def ribbon (X : C) (p : EuclideanSpace ℝ (Fin 3)) (A : Set ℝ) :
    Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ t ∈ A, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨t • p, a • p, b • -EuclideanSpace.single 1 1 + c • p, X⟩}

/-- A ribbon of the ball that runs along a diameter in the coordinates. -/
theorem eq_move_point_ribbon {X : C} {ε : ℝ} (hε : |ε| = 1) {S : Set (Σ w : B.W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)}
    (h : (fun z => (B.ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.2.1, z.2.2.2)) '' S =
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (((ε * (2 * s - 1), 0, 0) : ℝ × ℝ × ℝ), a • ((ε * 2, 0, 0) : ℝ × ℝ × ℝ),
          b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((ε * 2, 0, 0) : ℝ × ℝ × ℝ), X)}) :
    S = move (𝓡∂ (2 + 1)) (𝓡 3) (point B)
      (ribbon X (ε • EuclideanSpace.single 0 1) (Ioo (-1) 1)) := by
  have key : ∀ s a b c : ℝ, (⟨Skein.ofCoords3 (ε * (2 * s - 1), 0, 0),
      Skein.ofCoords3 (a • ((ε * 2, 0, 0) : ℝ × ℝ × ℝ)),
      Skein.ofCoords3 (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((ε * 2, 0, 0) : ℝ × ℝ × ℝ)), X⟩ :
      Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨(2 * s - 1) • ε • EuclideanSpace.single 0 1, (2 * a) • ε • EuclideanSpace.single 0 (1 : ℝ),
        b • -EuclideanSpace.single 1 (1 : ℝ) + (2 * c) • ε • EuclideanSpace.single 0 (1 : ℝ), X⟩ :=
      fun s a b c => by
    refine sigma_tangent_ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · ext i
      fin_cases i <;> simp [Skein.ofCoords3_apply]
      ring
    · show Skein.ofCoords3 _ = (2 * a) • ε • EuclideanSpace.single 0 (1 : ℝ)
      ext i
      fin_cases i <;> simp [Skein.ofCoords3_apply]
      ring
    · show Skein.ofCoords3 _ = b • -EuclideanSpace.single 1 (1 : ℝ) +
        (2 * c) • ε • EuclideanSpace.single 0 (1 : ℝ)
      ext i
      fin_cases i <;> simp [Skein.ofCoords3_apply]
      ring
  have hS : move (𝓡 3) (𝓡∂ (2 + 1)) (coord B) S =
      ribbon X (ε • EuclideanSpace.single 0 1) (Ioo (-1) 1) := by
    rw [move_coord, h]
    ext z
    constructor
    · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, 2 * a, by positivity, b, hb, _,
        key s a b c⟩
    · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, a / 2, by positivity, b,
        hb, c / 2, rfl⟩, (key _ _ _ _).trans ?_⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero,
        mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
  rw [← hS]
  refine (move_point_move_coord B fun z hz => ?_).symm
  obtain ⟨t, ht, a, -, b, -, c, h⟩ := hS.subset ⟨z, hz, rfl⟩
  rw [show coord B z.1 = t • ε • EuclideanSpace.single 0 1 from congrArg Sigma.fst h, norm_smul,
    norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, hε, mul_one]
  exact abs_lt.2 ht

/-- The distance from the centre of the ball of the points at the distance `t` from the origin of
the ball chart. -/
def radius (t : ℝ) : ℝ :=
  1 / 2 * (√(1 + t ^ 2))⁻¹ * t

theorem univBall_smul {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (t : ℝ) :
    OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) (t • p) =
      radius t • p := by
  rw [univBall_eq_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs, smul_smul, radius]

/-- The differential of the contraction of space onto the ball of radius `1 / 2`. -/
theorem fderiv_univBall {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) (t • p) y =
      (1 / 2 * (√(1 + t ^ 2))⁻¹) • y -
        (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 * t ^ 2 * inner ℝ p y) • p := by
  have hs : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hx : ‖t • p‖ ^ 2 = t ^ 2 := by rw [norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
  have h1 : HasDerivAt (fun u : ℝ => 1 / 2 * (√(1 + u))⁻¹)
      (-(1 / 4) * (√(1 + t ^ 2))⁻¹ ^ 3) (‖t • p‖ ^ 2) := by
    rw [hx]
    have h := ((hasDerivAt_id (t ^ 2)).const_add 1).sqrt hs.ne'
    refine ((h.inv (Real.sqrt_pos.2 hs).ne').const_mul (1 / 2)).congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
  have h2 := ((HasDerivAt.comp_hasFDerivAt (f := fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2) _ h1
    (hasStrictFDerivAt_norm_sq (t • p)).hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) (t • p)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun x => univBall_eq_smul x)
  rw [h2.fderiv]
  simp only [hx, Function.comp_apply, id, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  simp
  ring

/-- The contraction of space onto the ball of radius `1 / 2` keeps straight ribbons through the
origin. -/
theorem move_univBall_ribbon (X : C) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (A : Set ℝ) :
    move (𝓡 3) (𝓡 3) (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
      (ribbon X p A) = ribbon X p (radius '' A) := by
  have hpp : inner ℝ p p = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hκ : ∀ t : ℝ, 1 / 2 * (√(1 + t ^ 2))⁻¹ =
      1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 + 1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 * t ^ 2 := fun t => by
    have hs : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h1 := Real.sq_sqrt hs.le
    have h2 : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    field_simp
    linarith
  let v : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 1 1
  have key : ∀ t a b c : ℝ, (⟨OpenPartialHomeomorph.univBall 0 (1 / 2) (t • p),
      mfderiv (𝓡 3) (𝓡 3) (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
        (t • p) (a • p),
      mfderiv (𝓡 3) (𝓡 3) (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
        (t • p) (b • v + c • p), X⟩ :
        Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨radius t • p, (a * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3)) • p,
        (b * (1 / 2 * (√(1 + t ^ 2))⁻¹)) • v + (c * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3) -
          b * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 * t ^ 2 * inner ℝ p v)) • p, X⟩ := by
    intro t a b c
    have e1 : fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
        (t • p) (a • p) = (a * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3)) • p := by
      rw [fderiv_univBall hp, inner_smul_right, hpp, smul_smul, ← sub_smul, hκ]
      congr 1
      ring
    have e2 : fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
        (t • p) (b • v + c • p) =
        (b * (1 / 2 * (√(1 + t ^ 2))⁻¹)) • v + (c * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3) -
          b * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 * t ^ 2 * inner ℝ p v)) • p := by
      rw [fderiv_univBall hp, inner_add_right, inner_smul_right, inner_smul_right, hpp]
      rw [hκ]
      module
    have h := (mfderiv_eq_fderiv (𝕜 := ℝ) (f := OpenPartialHomeomorph.univBall
      (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) (x := t • p))
    exact sigma_tangent_ext (univBall_smul hp t) (Prod.ext
      ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        L _) h).trans e1)
      (Prod.ext ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        L _) h).trans e2) rfl))
  have hpos : ∀ t : ℝ, 0 < 1 / 2 * (√(1 + t ^ 2))⁻¹ := fun t => by positivity
  have hpos3 : ∀ t : ℝ, 0 < 1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 := fun t => by positivity
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, _, mul_pos ha (hpos3 t), _, mul_pos hb (hpos t), _, key t a b c⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨t, ht, _, div_pos ha (hpos3 t), _, div_pos hb (hpos t), (c + b /
      (1 / 2 * (√(1 + t ^ 2))⁻¹) * (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3 * t ^ 2 * inner ℝ p v)) /
        (1 / 2 * (√(1 + t ^ 2))⁻¹ ^ 3), rfl⟩, (key t _ _ _).trans ?_⟩
    rw [div_mul_cancel₀ _ (hpos3 t).ne', div_mul_cancel₀ _ (hpos t).ne',
      div_mul_cancel₀ _ (hpos3 t).ne', add_sub_cancel_right]
    rfl

theorem radius_mem_Ioo (t : ℝ) : radius t ∈ Ioo (-1) 1 := by
  have h : ‖OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)
      (t • EuclideanSpace.single 0 1)‖ < 1 / 2 := norm_univBall_lt _
  rw [univBall_smul (by simp), norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs] at h
  exact abs_lt.1 (h.trans (by norm_num))

theorem exists_of_point_eq_ballChart {p x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hp : ‖p‖ = 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (h : point B (t • p) = ballChart B x) :
    ∃ s, x = s • p ∧ radius s = t := by
  have hn : ‖t • p‖ ≤ 1 := by
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs]
    exact (abs_lt.2 ht).le
  have h1 := congrArg (coord B) h
  rw [coord_point B hn, coord_ballChart, univBall_eq_smul] at h1
  have hκ : 0 < 1 / 2 * (√(1 + ‖x‖ ^ 2))⁻¹ := by positivity
  have hx : x = ((1 / 2 * (√(1 + ‖x‖ ^ 2))⁻¹)⁻¹ * t) • p := by
    rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  refine ⟨_, hx, smul_left_injective ℝ (m := p) ?_ ?_⟩
  · rintro rfl
    simp at hp
  · show radius _ • p = t • p
    rw [← univBall_smul hp, ← hx, univBall_eq_smul, h1]

/-- A straight ribbon on a diameter is a straight arc in the ball chart. -/
theorem isArc_ballChart [Category C] {X : C} {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
    {F : Set (Σ w : B.W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C) ×
      Set ((unitSquare → B.W.carrier) × Arrow C)}
    (hF : F.1 = move (𝓡∂ (2 + 1)) (𝓡 3) (point B) (ribbon X p (Ioo (-1) 1))) (hF₂ : F.2 = ∅) :
    IsArc (ballChart B) F (some X) p (-EuclideanSpace.single 1 1) := by
  have hl : line (some X) p (-EuclideanSpace.single 1 1) = ribbon X p univ := by
    ext z
    constructor
    · rintro ⟨Y, hY, t, ha⟩
      obtain rfl : X = Y := Option.mem_some_iff.1 hY
      exact ⟨t, trivial, ha⟩
    · rintro ⟨t, -, ha⟩
      exact ⟨X, rfl, t, ha⟩
  have hm : move (𝓡∂ (2 + 1)) (𝓡 3) (ballChart B) (ribbon X p univ) =
      move (𝓡∂ (2 + 1)) (𝓡 3) (point B) (ribbon X p (radius '' univ)) := by
    rw [← move_univBall_ribbon X hp, move_move (fun _ _ =>
      OpenPartialHomeomorph.contDiff_univBall.contMDiff.mdifferentiableAt (n := 1) (by simp))
      fun z _ => (isLocalDiffeomorphAt_point B
        ((norm_univBall_lt z.1).trans (by norm_num))).mdifferentiableAt (by simp)]
    rfl
  refine ⟨?_, fun w hw => absurd (hF₂.subset hw) (notMem_empty w)⟩
  rw [hl, hm, hF]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩, x, hx⟩
    obtain ⟨s, -, rfl⟩ := exists_of_point_eq_ballChart B hp ht hx.symm
    exact ⟨_, ⟨_, ⟨s, trivial, rfl⟩, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨_, ⟨s, -, rfl⟩, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨_, radius_mem_Ioo s, a, ha, b, hb, c, rfl⟩, rfl⟩, s • p,
      congrArg (point B) (univBall_smul hp s)⟩

end Figure

/-! ### The ribbons in the cylinder -/

section Embed

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  (χ : Y ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × (ClosedOrientedManifold.sphere 2).carrier))

/-- The map of the ball to the cylinder in the coordinates of the ball. -/
theorem embed_point_smul (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (p : (ClosedOrientedManifold.sphere 2).carrier) :
    (embed B χ b ∘ point B) (t • p.1) =
      χ.symm (projIcc 0 1 zero_le_one (height b t), p) := by
  have hp : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hn : ‖t • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = t := by
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg ht.1.le]
  show embed B χ b (point B _) = _
  rw [embed, coord_point B (hn.trans_le ht.2.le), hn, dir_smul_coe ht.1]

theorem height_mem_Ioo {b : Bool} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : height b s ∈ Ioo 0 1 := by
  have h0 := strictAntiOn_radialHeight ⟨hs.1.le, by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩ hs.2
  have h1 := (radialHeight_mem_Icc hs.1.le hs.2.le).2
  rw [radialHeight_one] at h0
  cases b <;> simp only [height, if_true, if_false, Bool.false_eq_true] <;> constructor <;> linarith

theorem mdifferentiableAt_embed_point (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (p : (ClosedOrientedManifold.sphere 2).carrier) :
    MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1) := by
  have hp : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hn : ‖t • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = t := by
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg ht.1.le]
  refine ((isLocalDiffeomorphAt_embed B χ b ?_).mdifferentiableAt (by simp)).comp _
    ((isLocalDiffeomorphAt_point B (hn.trans_lt ht.2)).mdifferentiableAt (by simp))
  rw [coord_point B (hn.trans_le ht.2.le), ← norm_ne_zero_iff, hn]
  exact ht.1.ne'

/-- The differential of the map of the ball to the cylinder along a ray. -/
theorem mfderiv_embed_point_radial (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (p : (ClosedOrientedManifold.sphere 2).carrier) :
    mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1) p.1 =
      (deriv (height b) t) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) (height b t) 1 := by
  have hc : HasDerivAt (fun s : ℝ => s • (p.1 : EuclideanSpace ℝ (Fin 3))) p.1 t := by
    simpa using (hasDerivAt_id t).smul_const (p.1 : EuclideanSpace ℝ (Fin 3))
  have h1 := mfderiv_comp t (mdifferentiableAt_embed_point B χ b ht p)
    hc.differentiableAt.mdifferentiableAt
  have hh : HasDerivAt (height b) (deriv (height b) t) t :=
    (hasDerivAt_height b (by linarith [ht.2])).differentiableAt.hasDerivAt
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) (height b t) := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    exact (χ.symm.contMDiff.contMDiffAt).comp _ (ContMDiffAt.comp (height b t)
      (contMDiffAt_projIcc_prodMk (height_mem_Ioo ht) p) (contMDiffAt_id.prodMk contMDiffAt_const))
  have h2 := mfderiv_comp t hj hh.differentiableAt.mdifferentiableAt
  have h3 : (embed B χ b ∘ point B) ∘ (fun s : ℝ => s • (p.1 : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t]
      (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) ∘ height b :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => embed_point_smul B χ b hs p
  have h4 := h3.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
  have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => s • (p.1 : EuclideanSpace ℝ (Fin 3))) t (1 : ℝ) =
      p.1 := by
    rw [mfderiv_eq_fderiv]
    exact hc.hasFDerivAt.fderiv ▸ one_smul ℝ _
  have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (height b) t (1 : ℝ) = deriv (height b) t • (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := height b) (x := t)).trans (mul_one (_ : ℝ)).symm
  have h5 := (congrArg (fun L => L (1 : ℝ)) h1).symm.trans ((congrArg (fun L => L (1 : ℝ)) h4).trans
    (congrArg (fun L => L (1 : ℝ)) h2))
  refine (congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1)) e1).symm.trans
    (h5.trans ?_)
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) (height b t)) e2).trans ?_
  exact map_smul _ _ _

/-- The differential of the map of the ball to the cylinder across a ray. -/
theorem mfderiv_embed_point_spaceVector (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (p : (ClosedOrientedManifold.sphere 2).carrier) (w : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1) (t • spaceVector p w) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => χ.symm (projIcc 0 1 zero_le_one (height b t), x)) p w := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv : MDifferentiableAt (𝓡 2) (𝓡 3)
      (Subtype.val : (ClosedOrientedManifold.sphere 2).carrier → EuclideanSpace ℝ (Fin 3)) p :=
    (contMDiff_coe_sphere (n := 2) (m := 1) (E := EuclideanSpace ℝ (Fin (2 + 1)))
      p).mdifferentiableAt (by simp)
  have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => t • x)
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p.1 :=
    (hasFDerivAt_id _).const_smul t
  have h0 := mfderiv_comp p hs.differentiableAt.mdifferentiableAt hv
  have h1 := mfderiv_comp p (mdifferentiableAt_embed_point B χ b ht p)
    (MDifferentiableAt.comp p hs.differentiableAt.mdifferentiableAt hv)
  have h3 : (embed B χ b ∘ point B) ∘ ((fun x : EuclideanSpace ℝ (Fin 3) => t • x) ∘
      (Subtype.val : (ClosedOrientedManifold.sphere 2).carrier → EuclideanSpace ℝ (Fin 3))) =
      fun x => χ.symm (projIcc 0 1 zero_le_one (height b t), x) :=
    funext fun x => embed_point_smul B χ b ht x
  have e1 : mfderiv (𝓡 2) (𝓡 3) ((fun x : EuclideanSpace ℝ (Fin 3) => t • x) ∘
      (Subtype.val : (ClosedOrientedManifold.sphere 2).carrier → EuclideanSpace ℝ (Fin 3))) p w =
      t • spaceVector p w := by
    refine (congrArg (fun L => L w) h0).trans ?_
    rw [mfderiv_eq_fderiv, hs.fderiv]
    rfl
  refine (congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1)) e1).symm.trans
    ((congrArg (fun L => L w) h1).symm.trans ?_)
  exact congrArg (fun f : (ClosedOrientedManifold.sphere 2).carrier → Y =>
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f p w : EuclideanSpace ℝ (Fin (2 + 1)))) h3

/-- A radial ribbon of the ball in the cylinder. -/
theorem embed_ray {C : Type*} (X : C) (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (p : (ClosedOrientedManifold.sphere 2).carrier) (w : TangentSpace (𝓡 2) p) (α β γ : ℝ) :
    (⟨(embed B χ b ∘ point B) (t • p.1),
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1) (α • p.1),
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1)
        (β • -spaceVector p w + γ • p.1), X⟩ :
      Σ y : Y, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) =
    ⟨χ.symm (projIcc 0 1 zero_le_one (height b t), p),
      (α * deriv (height b) t) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) (height b t) 1,
      (β / t) • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => χ.symm (projIcc 0 1 zero_le_one (height b t), x)) p (-w) +
        (γ * deriv (height b) t) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) (height b t) 1, X⟩ := by
  have h1 : ∀ δ : ℝ, (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1) (δ • p.1) :
      EuclideanSpace ℝ (Fin (2 + 1))) = (δ * deriv (height b) t) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => χ.symm (projIcc 0 1 zero_le_one s, p)) (height b t) 1 := fun δ => by
    refine (map_smul _ δ _).trans ?_
    rw [mul_smul]
    exact congrArg (fun x : EuclideanSpace ℝ (Fin (2 + 1)) => δ • x)
      (mfderiv_embed_point_radial B χ b ht p)
  have h2 : (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1)
      (β • -spaceVector p w) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (β / t) • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => χ.symm (projIcc 0 1 zero_le_one (height b t), x)) p (-w) := by
    have h3 : β • -spaceVector p w = (β / t) • t • spaceVector p (-w) := by
      rw [smul_smul, div_mul_cancel₀ _ ht.1.ne', map_neg]
    rw [← mfderiv_embed_point_spaceVector B χ b ht p (-w)]
    exact (congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (embed B χ b ∘ point B) (t • p.1)) h3).trans
      (map_smul _ (β / t) _)
  exact sigma_tangent_ext (embed_point_smul B χ b ht p) (Prod.ext (h1 α) (Prod.ext
    ((map_add _ _ _).trans (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin (2 + 1)) => x + y) h2
      (h1 γ))) rfl))

/-- Every height strictly between the two ends of the cylinder is the height of the points of one of
the two balls at a certain distance from its centre, outside the unit ball of the ball chart. -/
theorem exists_height_eq {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ b, ∃ t ∈ Ioo (0 : ℝ) 1, height b t = h ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → point B (t • p) ∉ ballChart B '' ball 0 1 := by
  -- heights at most `1 / 2`, from either end
  have key : ∀ u ∈ Ioc (0 : ℝ) (1 / 2), ∃ t ∈ Ioo (0 : ℝ) 1, radialHeight t = u ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → point B (t • p) ∉ ballChart B '' ball 0 1 := by
    rintro u ⟨hu0, hu1⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ : u ∈ radialHeight '' Icc 0 1 := by
      refine intermediate_value_Icc' zero_le_one
        (contDiffOn_radialHeight.continuousOn.mono fun s hs => hs.2.trans_lt (by norm_num)) ⟨?_, ?_⟩
      · rw [radialHeight_one]
        exact hu0.le
      · rw [radialHeight_of_le (s := 0) (by norm_num)]
        linarith
    have ht0' : t ≠ 0 := by
      rintro rfl
      rw [radialHeight_of_le (s := 0) (by norm_num)] at hu1
      norm_num at hu1
    have ht1' : t ≠ 1 := by
      rintro rfl
      exact hu0.ne' radialHeight_one
    refine ⟨t, ⟨ht0.lt_of_ne' ht0', ht1.lt_of_ne ht1'⟩, rfl, ?_⟩
    rintro p hp ⟨x, hx, hxt⟩
    have hn : ‖t • p‖ = t := by rw [norm_smul, hp, mul_one, Real.norm_of_nonneg ht0]
    have h1 := congrArg (coord B) hxt
    rw [coord_ballChart, coord_point B (hn.trans_le ht1)] at h1
    have h2 := norm_univBall_lt x
    have h3 : t = 1 / 2 * (√(1 + ‖x‖ ^ 2))⁻¹ * ‖x‖ := by
      rw [← hn, ← h1, univBall_eq_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [h1, hn] at h2
    rw [radialHeight_of_le h2.le, h3] at hu1
    have h4 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    have h5 : ‖x‖ ^ 2 < 1 := by
      rw [mem_ball_zero_iff] at hx
      exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
    have h6 : (1 / 2 * (√(1 + ‖x‖ ^ 2))⁻¹ * ‖x‖) ^ 2 = 1 / 4 * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt h4.le]
      ring
    rw [h6] at hu1
    have h7 : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ h4 two_pos]
      linarith
    linarith
  rcases le_total h (1 / 2) with h' | h'
  · obtain ⟨t, ht, rfl, hK⟩ := key h ⟨hh.1, h'⟩
    exact ⟨false, t, ht, rfl, hK⟩
  · obtain ⟨t, ht, hth, hK⟩ := key (1 - h) ⟨by linarith [hh.2], by linarith⟩
    refine ⟨true, t, ht, ?_, hK⟩
    show 1 - radialHeight t = h
    linarith

/-- A straight ribbon of the ball over a marked point of the sphere is vertical in the cylinder. -/
theorem embed_ribbon_apply {r : ℕ} [NeZero r] (b : Bool)
    {q : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hq : q ∈ (CGP.sphere r 0).marks) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (α β γ : ℝ) : (⟨embed B χ b (point B (t • q.pt.1)),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (embed B χ b) (point B (t • q.pt.1))
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (point B) (t • q.pt.1) (α • q.pt.1)),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (embed B χ b) (point B (t • q.pt.1))
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (point B) (t • q.pt.1)
          (β • -EuclideanSpace.single 1 1 + γ • q.pt.1)), q.colour⟩ :
      Σ y : Y, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × WeightModuleB r) =
    ⟨χ.symm (projIcc 0 1 zero_le_one (height b t), q.pt),
      (α * deriv (height b) t) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => χ.symm (projIcc 0 1 zero_le_one s, q.pt)) (height b t) 1,
      (β / t) • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => χ.symm (projIcc 0 1 zero_le_one (height b t), x)) q.pt (-q.vec) +
        (γ * deriv (height b) t) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => χ.symm (projIcc 0 1 zero_le_one s, q.pt)) (height b t) 1, q.colour⟩ := by
  have hv : spaceVector q.pt q.vec = EuclideanSpace.single 1 1 := by
    rw [marks_sphere_zero] at hq
    obtain rfl | rfl := hq
    exacts [spaceVector_sphereTangent _ _ (inner_single_one leftPole_one),
      spaceVector_sphereTangent _ _ (inner_single_one rightPole_one)]
  have hn : ‖t • (q.pt.1 : EuclideanSpace ℝ (Fin 3))‖ = t := by
    rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg ht.1.le]
  have h0 : coord B (point B (t • q.pt.1)) ≠ 0 := by
    rw [coord_point B (hn.trans_le ht.2.le), ← norm_ne_zero_iff, hn]
    exact ht.1.ne'
  have hc := mfderiv_comp (t • q.pt.1)
    ((isLocalDiffeomorphAt_embed B χ b h0).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_point B (hn.trans_lt ht.2)).mdifferentiableAt (by simp))
  rw [← hv]
  refine Eq.trans ?_ (embed_ray B χ q.colour b ht q.pt q.vec α β γ)
  exact sigma_tangent_ext rfl (Prod.ext (congrArg (fun L => L (α • q.pt.1)) hc).symm
    (Prod.ext (congrArg (fun L => L (β • -spaceVector q.pt q.vec + γ • q.pt.1)) hc).symm rfl))

/-- The direction of the arc of the ball `b` points to a marked point of the sphere or away from
it. -/
theorem smul_single_eq {r : ℕ} [NeZero r] (b : Bool)
    {q : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hq : q ∈ (CGP.sphere r 0).marks) :
    ((if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
      (if q.positive = b then 1 else -1 : ℝ) • q.pt.1 := by
  rw [marks_sphere_zero] at hq
  obtain rfl | rfl := hq <;> cases b <;> ext i <;> fin_cases i <;>
    simp [sphereLeftMark, sphereRightMark, sphereMark, leftPole, rightPole]

/-- In the cylinder, the arcs run upwards over the positive marked point and downwards over the
negative one. -/
theorem sign_mul_deriv_height_pos (b c : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (if c = b then 1 else -1) * deriv (height b) t * (if c then 1 else -1) := by
  have hd := deriv_radialHeight_neg ⟨ht.1, by linarith [ht.2]⟩
  rw [(hasDerivAt_height b (by linarith [ht.2])).deriv]
  cases b <;> cases c <;> simp [hd]

/-- The arcs of the two balls outside the unit balls of the charts form the vertical ribbons over
the two marked points. -/
theorem outside_sup_outside {r : ℕ} [NeZero r] {F : Bool → ManifoldFigure r B.W.carrier}
    (hF : ∀ b, (F b).1 = move (𝓡∂ (2 + 1)) (𝓡 3) (point B) (ribbon (typicalModule r 0)
      ((if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1) (Ioo (-1) 1)))
    (hF₂ : ∀ b, (F b).2 = ∅) :
    outside (𝓡∂ (2 + 1)) (F false) (ballChart B '' ball 0 1) (embed B χ false) ⊔
        outside (𝓡∂ (2 + 1)) (F true) (ballChart B '' ball 0 1) (embed B χ true) =
      verticalFigure (CGP.sphere r 0) (fun t x => χ.symm (projIcc 0 1 zero_le_one t, x)) := by
  let σ : Bool → Bool → ℝ := fun b c => if c = b then 1 else -1
  have hσ : ∀ b c, σ b c * σ b c = 1 := fun b c => by
    dsimp only [σ]
    split_ifs <;> norm_num
  -- the arcs near the marked points
  have key : ∀ b {q} (_ : q ∈ (CGP.sphere r 0).marks) {t : ℝ}
      (_ : t * σ b q.positive ∈ Ioo (0 : ℝ) 1) (α β γ : ℝ),
      (⟨embed B χ b (point B (t • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (embed B χ b) (point B _) (mfderiv (𝓡 3) (𝓡∂ (2 + 1))
          (point B) (t • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)
            (α • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (embed B χ b) (point B _) (mfderiv (𝓡 3) (𝓡∂ (2 + 1))
          (point B) (t • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)
            (β • -EuclideanSpace.single 1 1 +
              γ • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1)), typicalModule r 0⟩ :
        Σ y : Y, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × WeightModuleB r) =
      ⟨χ.symm (projIcc 0 1 zero_le_one (height b (t * σ b q.positive)), q.pt),
        (α * σ b q.positive * deriv (height b) (t * σ b q.positive)) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => χ.symm (projIcc 0 1 zero_le_one s, q.pt)) (height b (t * σ b q.positive)) 1,
        (β / (t * σ b q.positive)) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => χ.symm
            (projIcc 0 1 zero_le_one (height b (t * σ b q.positive)), x)) q.pt (-q.vec) +
          (γ * σ b q.positive * deriv (height b) (t * σ b q.positive)) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => χ.symm (projIcc 0 1 zero_le_one s, q.pt))
              (height b (t * σ b q.positive)) 1,
        q.colour⟩ := by
    intro b q hq t ht α β γ
    have hc : typicalModule r 0 = q.colour := by
      rw [marks_sphere_zero] at hq
      obtain rfl | rfl := hq <;> rfl
    have h : ∀ x : ℝ, (x • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 3)) = (x * σ b q.positive) • q.pt.1 := fun x => by
      rw [smul_single_eq b hq, smul_smul]
    have h' : (β • -EuclideanSpace.single 1 1 + γ • (if b then -1 else 1 : ℝ) •
        EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
        β • -EuclideanSpace.single 1 1 + (γ * σ b q.positive) • q.pt.1 := by rw [h]
    have hz : (⟨t • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1,
        α • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1, β • -EuclideanSpace.single 1 1 +
          γ • (if b then -1 else 1 : ℝ) • EuclideanSpace.single 0 1, typicalModule r 0⟩ :
        Σ x : EuclideanSpace ℝ (Fin 3),
          TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r) =
        ⟨(t * σ b q.positive) • q.pt.1, (α * σ b q.positive) • q.pt.1,
          β • -EuclideanSpace.single 1 1 + (γ * σ b q.positive) • q.pt.1, q.colour⟩ :=
      sigma_tangent_ext (h t) (Prod.ext (h α)
        (Prod.ext h' hc))
    exact (congrArg (fun z : Σ x : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r =>
        (⟨embed B χ b (point B z.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (embed B χ b) (point B z.1)
            (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (point B) z.1 z.2.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (embed B χ b) (point B z.1)
            (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (point B) z.1 z.2.2.1), z.2.2.2⟩ :
        Σ y : Y, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × WeightModuleB r))
      hz).trans (embed_ribbon_apply B χ b hq ht _ _ _)
  have hsub : ∀ b, (outside (𝓡∂ (2 + 1)) (F b) (ballChart B '' ball 0 1) (embed B χ b)).1 ⊆
      (verticalFigure (CGP.sphere r 0) (fun t x => χ.symm (projIcc 0 1 zero_le_one t, x))).1 := by
    rintro b _ ⟨z, ⟨hz, hK⟩, rfl⟩
    rw [hF b] at hz
    obtain ⟨_, ⟨t, ht, α, hα, β, hβ, γ, rfl⟩, rfl⟩ := hz
    have ht0 : t ≠ 0 := by
      rintro rfl
      refine hK ⟨0, mem_ball_self one_pos, ?_⟩
      rw [ballChart, univBall_eq_smul, smul_zero, zero_smul]
    obtain ⟨q, hq, hqt⟩ : ∃ q ∈ (CGP.sphere r 0).marks, 0 < t * σ b q.positive := by
      have hm : ∀ c : Bool, ∃ q ∈ (CGP.sphere r 0).marks, q.positive = c := fun c => by
        rw [marks_sphere_zero]
        cases c
        exacts [⟨_, Or.inr rfl, rfl⟩, ⟨_, Or.inl rfl, rfl⟩]
      rcases lt_or_gt_of_ne ht0 with h | h
      · obtain ⟨q, hq, hqb⟩ := hm (!b)
        refine ⟨q, hq, ?_⟩
        rw [show σ b q.positive = -1 from if_neg (by simp [hqb])]
        linarith
      · obtain ⟨q, hq, hqb⟩ := hm b
        refine ⟨q, hq, ?_⟩
        rwa [show σ b q.positive = 1 from if_pos hqb, mul_one]
    have ht1 : t * σ b q.positive ∈ Ioo (0 : ℝ) 1 := ⟨hqt, by
      dsimp only [σ]
      split_ifs <;> linarith [ht.1, ht.2]⟩
    have hs := sign_mul_deriv_height_pos b q.positive ht1
    refine ⟨q, hq, _, height_mem_Ioo ht1, _, mul_pos hα hs, _, div_pos hβ hqt, _,
      (key b hq ht1 α β γ).trans (sigma_tangent_ext rfl (Prod.ext ?_ rfl))⟩
    refine congrArg (fun x : ℝ => (x • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun s => χ.symm (projIcc 0 1 zero_le_one s, q.pt)) (height b (t * σ b q.positive)) 1 :
        EuclideanSpace ℝ (Fin 3))) ?_
    dsimp only [σ]
    split_ifs <;> ring
  refine Prod.ext (Subset.antisymm (union_subset (hsub false) (hsub true)) ?_) ?_
  · rintro _ ⟨q, hq, h, hh, α, hα, β, hβ, γ, rfl⟩
    obtain ⟨b, t, ht, rfl, hK⟩ := exists_height_eq B hh
    have hs := sign_mul_deriv_height_pos b q.positive ht
    set s : ℝ := if q.positive then 1 else -1 with hs'
    have hss : s * s = 1 := by
      rw [hs']
      split_ifs <;> norm_num
    have hs1 : 0 < σ b q.positive * deriv (height b) t * s := hs
    have hd : deriv (height b) t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs1.ne')
    have ht' : t * σ b q.positive * σ b q.positive = t := by rw [mul_assoc, hσ, mul_one]
    have hσ1 : |σ b q.positive| = 1 := by
      dsimp only [σ]
      split_ifs <;> simp
    have hmem := (hF b).superset ⟨_, ⟨t * σ b q.positive, abs_lt.1 (by
      rw [abs_mul, hσ1, mul_one, abs_of_pos ht.1]
      exact ht.2), α / (σ b q.positive * deriv (height b) t * s), div_pos hα hs1, β * t,
        mul_pos hβ ht.1, γ / deriv (height b) t * σ b q.positive, rfl⟩, rfl⟩
    have hk := key b hq (t := t * σ b q.positive) (ht'.symm ▸ ht)
      (α / (σ b q.positive * deriv (height b) t * s)) (β * t)
      (γ / deriv (height b) t * σ b q.positive)
    have e1 : α / (σ b q.positive * deriv (height b) t * s) * σ b q.positive *
        deriv (height b) t = α * s := by
      have h1 := hs1.ne'
      rw [mul_assoc, div_mul_eq_mul_div, div_eq_iff h1]
      linear_combination -(α * (σ b q.positive * deriv (height b) t)) * hss
    have e2 : γ / deriv (height b) t * σ b q.positive * σ b q.positive *
        deriv (height b) t = γ := by
      rw [mul_assoc (γ / _), hσ, mul_one, div_mul_cancel₀ _ hd]
    rw [ht', e1, e2, mul_div_cancel_right₀ _ ht.1.ne'] at hk
    have hK' : point B ((t * σ b q.positive) • (if b then -1 else 1 : ℝ) •
        EuclideanSpace.single 0 1) ∉ ballChart B '' ball 0 1 := by
      rw [smul_single_eq b hq, smul_smul,
        show t * σ b q.positive * (if q.positive = b then 1 else -1) = t from ht']
      exact hK _ (norm_coe_sphere _)
    cases b
    · exact Or.inl ⟨_, ⟨hmem, hK'⟩, hk⟩
    · exact Or.inr ⟨_, ⟨hmem, hK'⟩, hk⟩
  · show (fun w => _) '' {w ∈ (F false).2 | _} ∪ (fun w => _) '' {w ∈ (F true).2 | _} = ∅
    rw [hF₂, hF₂]
    simp

end Embed

end Published5.CylinderBalls
