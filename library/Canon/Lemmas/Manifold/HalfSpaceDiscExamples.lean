/-
Degenerate discs in the four-dimensional half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceDiscModel

/-!
# Degenerate discs in the half-space

* `cuspCoord`: the disc `(1 - |u|², u₀³, u₁, 0)`, injective and transverse to the boundary along
  its circle, whose differential at the origin is not injective.
* `liftedCoord`: the disc `(2 - |u|², u₀, u₁, 0)`, embedded off the boundary.
* `crossedCoord`: the disc `(1 - |u|², u₀³ - u₀/4, u₁, u₀ u₁)` with one transverse double point.
* `tangentDiscCoord`: the disc `((1 - |u|²)², u₀, u₁, 0)`, tangent to the boundary along the circle.
* `tangentSheets`: two sheets through one point with one tangent plane.
* `tripleCoord`: a map of the plane sending three points to one point, where the images of the
  differentials are three pairwise transverse planes.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.HalfSpace.DiscExamples

open DiscModel

/-- The derivative of a height `c - ‖u‖²` in the radial direction. -/
theorem radial_apply_zero {q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {q' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4)} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hq : HasFDerivAt q q' x)
    (hh : ∀ u, q u 0 = c - ‖u‖ ^ 2) (hx : ‖x‖ = 1) : q' x 0 = -2 := by
  have h1 : HasFDerivAt (fun u => q u 0)
      ((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp q') x :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x hq
  rw [funext hh] at h1
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => c - ‖u‖ ^ 2)
      (-(2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub c
  have h : (-(2 • innerSL ℝ x)) x = -2 := by
    rw [neg_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hx]
    norm_num
  rw [← h, ← h1.unique h2]
  rfl

/-- The disc with a cusp at the origin. -/
def cuspCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 - (u 0 ^ 2 + u 1 ^ 2), u 0 ^ 3, u 1, 0]

theorem contDiff_cuspCoord : ContDiff ℝ ∞ cuspCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [cuspCoord] <;> fun_prop

theorem hasFDerivAt_cuspCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cuspCoord (fderiv ℝ cuspCoord x) x :=
  ((contDiff_cuspCoord.differentiable (by simp)) x).hasFDerivAt

theorem cuspCoord_zero (u : EuclideanSpace ℝ (Fin 2)) : cuspCoord u 0 = 1 - ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  rfl

theorem cuspCoord_zero_nonneg {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 ≤ cuspCoord u 0 := by
  rw [cuspCoord_zero]
  nlinarith [norm_nonneg u, mem_closedBall_zero_iff.1 hu]

theorem injective_cuspCoord : Injective cuspCoord := by
  intro a b h
  have h1 : a 0 ^ 3 = b 0 ^ 3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  have h2 : a 1 = b 1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h
  ext i
  fin_cases i
  · exact (Odd.pow_inj (by decide : Odd 3)).1 h1
  · exact h2

theorem fderiv_cuspCoord_zero :
    fderiv ℝ cuspCoord 0 (EuclideanSpace.single 0 1) = 0 := by
  ext i
  have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp
    (0 : EuclideanSpace ℝ (Fin 2)) (hasFDerivAt_cuspCoord 0))
  have hp : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have key : ∀ L, HasFDerivAt (fun u => cuspCoord u i) L 0 →
      L (EuclideanSpace.single 0 1) = 0 →
      fderiv ℝ cuspCoord 0 (EuclideanSpace.single 0 1) i =
        (0 : EuclideanSpace ℝ (Fin 4)) i := fun L hL h0 => by
    have he := congrArg (fun K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ =>
      K (EuclideanSpace.single 0 1)) (h.unique hL)
    exact he.trans (h0.trans rfl)
  fin_cases i
  · exact key _ ((((hp 0).pow 2).add ((hp 1).pow 2)).const_sub 1) (by simp)
  · exact key _ ((hp 0).pow 3) (by simp)
  · exact key _ (hp 1) (by simp)
  · exact key _ (hasFDerivAt_const 0 0) (by simp)

/-- The disc lifted off the boundary. -/
def liftedCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2 - (u 0 ^ 2 + u 1 ^ 2), u 0, u 1, 0]

theorem contDiff_liftedCoord : ContDiff ℝ ∞ liftedCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [liftedCoord] <;> fun_prop

theorem hasFDerivAt_liftedCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt liftedCoord (fderiv ℝ liftedCoord x) x :=
  ((contDiff_liftedCoord.differentiable (by simp)) x).hasFDerivAt

theorem liftedCoord_zero (u : EuclideanSpace ℝ (Fin 2)) : liftedCoord u 0 = 2 - ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  rfl

theorem liftedCoord_zero_pos {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 < liftedCoord u 0 := by
  rw [liftedCoord_zero]
  nlinarith [norm_nonneg u, mem_closedBall_zero_iff.1 hu]

theorem injective_liftedCoord : Injective liftedCoord := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  · exact congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h

theorem injective_fderiv_liftedCoord (x : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ liftedCoord x) := by
  have h : ∀ (j : Fin 2) (i : Fin 4), (fun u => liftedCoord u i) = (fun u => u j) →
      ∀ v, fderiv ℝ liftedCoord x v i = v j := fun j i hi v => by
    have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hasFDerivAt_liftedCoord x)
    have h2 : HasFDerivAt (fun u => liftedCoord u i)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
      rw [hi]
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique h2)
  intro v w hvw
  ext i
  fin_cases i
  · exact (h 0 1 rfl v).symm.trans ((congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) hvw).trans
      (h 0 1 rfl w))
  · exact (h 1 2 rfl v).symm.trans ((congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) hvw).trans
      (h 1 2 rfl w))

/-- The point `(t, 0)` of the plane. -/
def nodePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 t

/-- A map of the plane with a triple point at the points `(0, 0)`, `(1, 0)`, `(2, 0)`. -/
def tripleCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.exp (u 0 * (u 0 - 1) * (u 0 - 2) * ((u 0 - 1) ^ 2 / 2)),
    u 1 * (u 0 - 1) ^ 2,
    u 0 * (u 0 - 1) * (u 0 - 2) * (5 / 4 * u 0 ^ 2 - 9 / 4 * u 0),
    u 1 * (u 0 * (3 - u 0) / 2)]

theorem contDiff_tripleCoord : ContDiff ℝ ∞ tripleCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [tripleCoord] <;> fun_prop

theorem tripleCoord_zero_nonneg (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ tripleCoord u 0 :=
  (Real.exp_pos _).le

/-- The three points of the triple point. -/
def nodes : Set (EuclideanSpace ℝ (Fin 2)) := {nodePoint 0, nodePoint 1, nodePoint 2}

theorem encard_nodes : nodes.encard = 3 := by
  have h : ∀ {s t : ℝ}, s ≠ t → nodePoint s ≠ nodePoint t := fun hst he => hst (by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) he
    simpa [nodePoint] using this)
  rw [nodes, encard_insert_of_notMem (by simp [h]), encard_pair (h (by norm_num))]
  rfl

theorem tripleCoord_node {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ nodes) :
    tripleCoord x = tripleCoord (nodePoint 0) := by
  rcases hx with rfl | rfl | rfl <;>
    (ext i; fin_cases i <;> simp [tripleCoord, nodePoint])

/-- The derivative at `(t, 0)`. -/
theorem fderiv_tripleCoord (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ tripleCoord (nodePoint t) v = WithLp.toLp 2
      ![Real.exp (t * (t - 1) * (t - 2) * ((t - 1) ^ 2 / 2)) *
          ((3 * t ^ 2 - 6 * t + 2) * ((t - 1) ^ 2 / 2) + t * (t - 1) * (t - 2) * (t - 1)) * v 0,
        (t - 1) ^ 2 * v 1,
        ((3 * t ^ 2 - 6 * t + 2) * (5 / 4 * t ^ 2 - 9 / 4 * t) +
          t * (t - 1) * (t - 2) * (5 / 2 * t - 9 / 4)) * v 0,
        t * (3 - t) / 2 * v 1] := by
  have hD := ((contDiff_tripleCoord.differentiable (by simp)) (nodePoint t)).hasFDerivAt
  have hp : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (nodePoint t) := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hc := ((hp 0).mul ((hp 0).sub_const 1)).mul ((hp 0).sub_const 2)
  have key : ∀ (i : Fin 4) L, HasFDerivAt (fun u => tripleCoord u i) L (nodePoint t) →
      fderiv ℝ tripleCoord (nodePoint t) v i = L v := fun i L hL =>
    congrArg (fun K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => K v)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp (nodePoint t)
        hD).unique hL)
  ext i
  fin_cases i
  · refine (key 0 _ (hc.mul ((((hp 0).sub_const 1).pow 2).mul_const (2 : ℝ)⁻¹)).exp).trans ?_
    simp [nodePoint]
    ring
  · refine (key 1 _ ((hp 1).mul (((hp 0).sub_const 1).pow 2))).trans ?_
    simp [nodePoint]
  · refine (key 2 _ (hc.mul ((((hp 0).pow 2).const_mul (5 / 4 : ℝ)).sub
      ((hp 0).const_mul (9 / 4 : ℝ))))).trans ?_
    simp [nodePoint]
    ring
  · refine (key 3 _ ((hp 1).mul (((hp 0).mul ((hp 0).const_sub 3)).mul_const (2 : ℝ)⁻¹))).trans ?_
    simp [nodePoint]

/-- At two of the three points the images of the differentials span. -/
theorem span_tripleCoord {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ nodes) (hy : y ∈ nodes)
    (hne : x ≠ y) (z : EuclideanSpace ℝ (Fin 4)) :
    ∃ u w, fderiv ℝ tripleCoord x u + fderiv ℝ tripleCoord y w = z := by
  have h01 : ∃ u w, fderiv ℝ tripleCoord (nodePoint 0) u +
      fderiv ℝ tripleCoord (nodePoint 1) w = z := by
    refine ⟨WithLp.toLp 2 ![z 0, z 1], WithLp.toLp 2 ![z 2, z 3], ?_⟩
    ext i
    fin_cases i <;> simp [fderiv_tripleCoord] <;> norm_num
  have h02 : ∃ u w, fderiv ℝ tripleCoord (nodePoint 0) u +
      fderiv ℝ tripleCoord (nodePoint 2) w = z := by
    refine ⟨WithLp.toLp 2 ![z 0 - z 2, z 1 - z 3], WithLp.toLp 2 ![z 2, z 3], ?_⟩
    ext i
    fin_cases i <;> simp [fderiv_tripleCoord] <;> norm_num
  have h12 : ∃ u w, fderiv ℝ tripleCoord (nodePoint 1) u +
      fderiv ℝ tripleCoord (nodePoint 2) w = z := by
    refine ⟨WithLp.toLp 2 ![z 2 - z 0, z 3 - z 1], WithLp.toLp 2 ![z 0, z 1], ?_⟩
    ext i
    fin_cases i <;> simp [fderiv_tripleCoord] <;> norm_num
  have swap : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      (∃ u w, fderiv ℝ tripleCoord a u + fderiv ℝ tripleCoord b w = z) →
      ∃ u w, fderiv ℝ tripleCoord b u + fderiv ℝ tripleCoord a w = z := by
    rintro a b ⟨u, w, h⟩
    exact ⟨w, u, (add_comm _ _).trans h⟩
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | exact h01
      | exact h02
      | exact h12
      | exact swap h01
      | exact swap h02
      | exact swap h12

/-- The disc with one transverse double point. -/
def crossedCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 - (u 0 ^ 2 + u 1 ^ 2), u 0 ^ 3 - u 0 / 4, u 1, u 0 * u 1]

theorem contDiff_crossedCoord : ContDiff ℝ ∞ crossedCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [crossedCoord] <;> fun_prop

theorem hasFDerivAt_crossedCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt crossedCoord (fderiv ℝ crossedCoord x) x :=
  ((contDiff_crossedCoord.differentiable (by simp)) x).hasFDerivAt

theorem crossedCoord_zero (u : EuclideanSpace ℝ (Fin 2)) : crossedCoord u 0 = 1 - ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  rfl

theorem crossedCoord_zero_nonneg {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 ≤ crossedCoord u 0 := by
  rw [crossedCoord_zero]
  nlinarith [norm_nonneg u, mem_closedBall_zero_iff.1 hu]

/-- The derivative of the disc with one double point. -/
theorem fderiv_crossedCoord (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ crossedCoord x v = WithLp.toLp 2
      ![-(2 * x 0 * v 0 + 2 * x 1 * v 1), (3 * x 0 ^ 2 - 1 / 4) * v 0, v 1,
        x 1 * v 0 + x 0 * v 1] := by
  have hp : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have key : ∀ (i : Fin 4) L, HasFDerivAt (fun u => crossedCoord u i) L x →
      fderiv ℝ crossedCoord x v i = L v := fun i L hL =>
    congrArg (fun K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => K v)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
        (hasFDerivAt_crossedCoord x)).unique hL)
  ext i
  fin_cases i
  · refine (key 0 _ ((((hp 0).pow 2).add ((hp 1).pow 2)).const_sub 1)).trans ?_
    simp

  · refine (key 1 _ (((hp 0).pow 3).sub ((hp 0).mul_const (4 : ℝ)⁻¹))).trans ?_
    simp
    ring
  · refine (key 2 _ (hp 1)).trans ?_
    simp
  · refine (key 3 _ ((hp 0).mul (hp 1))).trans ?_
    simp
    ring

theorem injective_fderiv_crossedCoord (x : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ crossedCoord x) := by
  intro v w h
  rw [fderiv_crossedCoord, fderiv_crossedCoord] at h
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h
  simp at h0 h1 h2
  ext i
  fin_cases i
  · show v 0 = w 0
    rcases eq_or_ne (x 0) 0 with hx | hx
    · rw [hx] at h1
      exact h1.resolve_right (by norm_num)
    · exact mul_left_cancel₀ hx (by rw [h2] at h0; linarith)
  · exact h2

/-- Two points with one image are equal or are `(±1/2, 0)`. -/
theorem crossedCoord_eq_iff {a b : EuclideanSpace ℝ (Fin 2)} (hne : a ≠ b) :
    crossedCoord a = crossedCoord b →
      a 1 = 0 ∧ b 1 = 0 ∧ b 0 = -a 0 ∧ a 0 ^ 2 = 1 / 4 := by
  intro h
  have h0 : 1 - (a 0 ^ 2 + a 1 ^ 2) = 1 - (b 0 ^ 2 + b 1 ^ 2) :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h
  have h1 : a 0 ^ 3 - a 0 / 4 = b 0 ^ 3 - b 0 / 4 :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  have h2 : a 1 = b 1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h
  have h3 : a 0 * a 1 = b 0 * b 1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h
  have hne0 : a 0 ≠ b 0 := fun he => hne (by ext i; fin_cases i <;> [exact he; exact h2])
  have hb : b 0 = -a 0 := by
    rw [h2] at h0
    exact ((sq_eq_sq_iff_eq_or_eq_neg.1 (show b 0 ^ 2 = a 0 ^ 2 by linarith)).resolve_left
      (Ne.symm hne0))
  have ha : a 0 ≠ 0 := fun ha => hne0 (by rw [hb, ha, neg_zero])
  rw [hb, ← h2] at h3
  have ha1 : a 1 = 0 := (mul_eq_zero.1 (show a 0 * a 1 = 0 by linarith)).resolve_left ha
  rw [hb] at h1
  refine ⟨ha1, h2 ▸ ha1, hb, ?_⟩
  have : a 0 * (a 0 ^ 2 - 1 / 4) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left ha]

theorem span_crossedCoord {a b : EuclideanSpace ℝ (Fin 2)} (hne : a ≠ b)
    (h : crossedCoord a = crossedCoord b) (z : EuclideanSpace ℝ (Fin 4)) :
    ∃ u w, fderiv ℝ crossedCoord a u + fderiv ℝ crossedCoord b w = z := by
  obtain ⟨ha1, hb1, hb, hsq⟩ := crossedCoord_eq_iff hne h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show a 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with ha | ha
  · refine ⟨WithLp.toLp 2 ![(2 * z 1 - z 0) / 2, (2 * z 3 + z 2) / 2],
      WithLp.toLp 2 ![(2 * z 1 + z 0) / 2, (z 2 - 2 * z 3) / 2], ?_⟩
    ext i
    fin_cases i <;> simp [fderiv_crossedCoord, ha1, hb1, hb, ha] <;> ring
  · refine ⟨WithLp.toLp 2 ![(2 * z 1 + z 0) / 2, (z 2 - 2 * z 3) / 2],
      WithLp.toLp 2 ![(2 * z 1 - z 0) / 2, (2 * z 3 + z 2) / 2], ?_⟩
    ext i
    fin_cases i <;> simp [fderiv_crossedCoord, ha1, hb1, hb, ha] <;> ring

/-- Two sheets through one point with the same tangent plane, at `(0, 0)` and `(1, 0)`. -/
def tangentSheets (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, u 0 * (u 0 - 1), u 1, 0]

theorem contDiff_tangentSheets : ContDiff ℝ ∞ tangentSheets := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [tangentSheets] <;> fun_prop

theorem tangentSheets_node :
    tangentSheets (nodePoint 0) = tangentSheets (nodePoint 1) := by
  ext i
  fin_cases i <;> simp [tangentSheets, nodePoint]

theorem nodePoint_zero_ne_one : nodePoint 0 ≠ nodePoint 1 := fun h => by
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
  simp [nodePoint] at this

/-- The last coordinate is constant, so no image of a differential reaches its direction. -/
theorem fderiv_tangentSheets_three (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ tangentSheets x v 3 = 0 :=
  congrArg (fun K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => K v)
    ((((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
      ((contDiff_tangentSheets.differentiable (by simp)) x).hasFDerivAt)).unique
      (hasFDerivAt_const (0 : ℝ) x))

/-- The disc tangent to the boundary along its circle. -/
def tangentDiscCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(1 - (u 0 ^ 2 + u 1 ^ 2)) ^ 2, u 0, u 1, 0]

theorem contDiff_tangentDiscCoord : ContDiff ℝ ∞ tangentDiscCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [tangentDiscCoord] <;> fun_prop

theorem hasFDerivAt_tangentDiscCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt tangentDiscCoord (fderiv ℝ tangentDiscCoord x) x :=
  ((contDiff_tangentDiscCoord.differentiable (by simp)) x).hasFDerivAt

theorem tangentDiscCoord_zero (u : EuclideanSpace ℝ (Fin 2)) :
    tangentDiscCoord u 0 = (1 - ‖u‖ ^ 2) ^ 2 := by
  rw [norm_sq_eq]
  rfl

theorem tangentDiscCoord_zero_nonneg (u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ tangentDiscCoord u 0 := by
  rw [tangentDiscCoord_zero]
  positivity

theorem injective_tangentDiscCoord : Injective tangentDiscCoord := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  · exact congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h

theorem injective_fderiv_tangentDiscCoord (x : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ tangentDiscCoord x) := by
  have h : ∀ (j : Fin 2) (i : Fin 4), (fun u => tangentDiscCoord u i) = (fun u => u j) →
      ∀ v, fderiv ℝ tangentDiscCoord x v i = v j := fun j i hi v => by
    have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hasFDerivAt_tangentDiscCoord x)
    have h2 : HasFDerivAt (fun u => tangentDiscCoord u i)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
      rw [hi]
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique h2)
  intro v w hvw
  ext i
  fin_cases i
  · exact (h 0 1 rfl v).symm.trans ((congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) hvw).trans
      (h 0 1 rfl w))
  · exact (h 1 2 rfl v).symm.trans ((congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) hvw).trans
      (h 1 2 rfl w))

end Manifold.HalfSpace.DiscExamples
