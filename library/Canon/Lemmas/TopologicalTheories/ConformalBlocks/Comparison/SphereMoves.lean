/-
The rotation, the twists at the points and the half twists of the standard marked spheres.
-/
import Canon.Bordism.StandardMarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EquatorTurn

/-!
# Moves of the standard marked spheres

The standard sphere with `n` points has three kinds of moves: the rotation by one step, the twist
by `k` full turns at a point and the half twist which exchanges two neighbouring points.  Each is
made of rotations of caps about points of the equator, so near every marked point it carries the
meridians exactly to meridians and hence the rays to the rays.  Positive angles are counterclockwise
for the standard orientation of the sphere, that is, by the right-hand rule about the outward
normal.  In the half twist the cap round the two points is turned by a half turn and each of the
two points is turned back by a half turn, so the rays keep pointing north.

## Main definitions and results

* `BordismB.MarkedSurface.capAngle A B c`: the angle `c` on the cap of radius `A`, `0` off the
  cap of radius `B`.
* `BordismB.MarkedSurface.markedDiffeoOfMeridians`: a diffeomorphism carrying the meridians at the
  standard points to such meridians, as a diffeomorphism of the standard sphere.
* `BordismB.MarkedSurface.rigidStep n`, `BordismB.MarkedSurface.pointTurn n j k`,
  `BordismB.MarkedSurface.halfTurn n hn j`: the three moves, with their values at the points.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-! ### The meridians -/

/-- The meridian of the sphere through the point of the equator at the angle `α`, parametrised by
latitude, as a curve in three-space. -/
def meridian (α t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.cos t * Real.cos α, Real.cos t * Real.sin α]

/-- The meridians of the standard points are meridians at their angles. -/
theorem standardMeridian_val (n : ℕ) (j : Fin n) (t : ℝ) :
    (standardMeridian n j t).1 = meridian (standardAngle n j) t :=
  rfl

/-- A standard point is the point of the equator at its angle. -/
theorem standardPoint_val (n : ℕ) (j : Fin n) :
    (standardPoint n j).1 = Surface.equatorPoint (standardAngle n j) := by
  simp [standardPoint, standardMeridian, Surface.equatorPoint]

/-- The meridians are unit curves. -/
theorem norm_meridian (α t : ℝ) : ‖meridian α t‖ = 1 := by
  rw [meridian, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, mul_pow]
  linear_combination Real.sin_sq_add_cos_sq t +
    Real.cos t ^ 2 * Real.sin_sq_add_cos_sq α

/-- The rotations about the polar axis carry meridians to meridians. -/
theorem rotAxis_meridian (a α t : ℝ) : Surface.rotAxis a (meridian α t) = meridian (α + a) t := by
  ext i
  fin_cases i <;> simp [meridian, Surface.rotAxis_apply, Real.cos_add, Real.sin_add] <;> ring

/-- The half turn about its own point of the equator runs a meridian backwards. -/
theorem equatorHalfTurn_meridian (α t : ℝ) :
    Surface.equatorHalfTurn α (meridian α t) = meridian α (-t) := by
  ext i
  fin_cases i <;>
    simp [Surface.equatorHalfTurn, meridian, Real.cos_two_mul', Real.sin_two_mul]
  · linear_combination Real.cos t * Real.cos α * Real.sin_sq_add_cos_sq α
  · linear_combination Real.cos t * Real.sin α * Real.sin_sq_add_cos_sq α

/-- The height of a meridian over a point of the equator. -/
theorem inner_meridian (β α t : ℝ) :
    ⟪Surface.equatorPoint β, meridian α t⟫ = Real.cos t * Real.cos (β - α) := by
  simp [Surface.equatorPoint, meridian, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
  ring

/-- Near the equator a meridian keeps above a height below that of its point. -/
theorem eventually_le_inner_meridian {c β α : ℝ} (h : c < Real.cos (β - α)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), c ≤ ⟪Surface.equatorPoint β, meridian α t⟫ := by
  have hc : Continuous fun t : ℝ => Real.cos t * Real.cos (β - α) := by fun_prop
  filter_upwards [(hc.tendsto' 0 (Real.cos (β - α)) (by simp)).eventually (le_mem_nhds h)] with t ht
  rwa [inner_meridian]

/-- Near the equator a meridian keeps below a height above that of its point. -/
theorem eventually_inner_meridian_le {c β α : ℝ} (h : Real.cos (β - α) < c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ⟪Surface.equatorPoint β, meridian α t⟫ ≤ c := by
  have hc : Continuous fun t : ℝ => Real.cos t * Real.cos (β - α) := by fun_prop
  filter_upwards [(hc.tendsto' 0 (Real.cos (β - α)) (by simp)).eventually (ge_mem_nhds h)] with t ht
  rwa [inner_meridian]

/-- The standard angles add modulo a full turn. -/
theorem standardAngle_add (n : ℕ) (i j : Fin n) :
    (standardAngle n (i + j) : Real.Angle) = standardAngle n i + standardAngle n j := by
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨-((((i : ℕ) + j) / n : ℕ) : ℤ), ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hdiv : ((((i : ℕ) + j) % n : ℕ) : ℝ) + n * (((i : ℕ) + j) / n : ℕ) = (i : ℕ) + j := by
    exact_mod_cast Nat.mod_add_div ((i : ℕ) + j) n
  generalize ((i : ℕ) + j) / n = k at hdiv ⊢
  simp only [standardAngle, Fin.val_add]
  push_cast
  field_simp
  linear_combination hdiv

/-- The angle of the first step. -/
theorem standardAngle_one (n : ℕ) [NeZero n] :
    (standardAngle n 1 : Real.Angle) = ↑(2 * Real.pi / n) := by
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [standardAngle, Fin.val_one', Nat.mod_eq_of_lt h]
    simp
  · obtain rfl : n = 1 := le_antisymm h (Nat.pos_of_ne_zero (NeZero.ne n))
    simp [standardAngle]

/-- The angle of the next point is one step more, modulo a full turn. -/
theorem standardAngle_add_one (n : ℕ) [NeZero n] (j : Fin n) :
    (standardAngle n (j + 1) : Real.Angle) = ↑(standardAngle n j + 2 * Real.pi / n) := by
  rw [standardAngle_add, standardAngle_one, Real.Angle.coe_add]

/-- Meridians at angles equal modulo a full turn agree. -/
theorem meridian_congr {α β : ℝ} (h : (α : Real.Angle) = β) : meridian α = meridian β := by
  have hc := congrArg Real.Angle.cos h
  have hs := congrArg Real.Angle.sin h
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
  funext t
  simp [meridian, hc, hs]

/-- The angle from `i` to `j` is the standard angle of `j - i`, modulo a full turn. -/
theorem standardAngle_sub (n : ℕ) [NeZero n] (i j : Fin n) :
    (standardAngle n j - standardAngle n i : Real.Angle) = standardAngle n (j - i) := by
  rw [sub_eq_iff_eq_add, ← standardAngle_add, sub_add_cancel]

/-- A cosine on `[a, 2π - a]` is at most that at `a`. -/
theorem cos_le_cos_of_mem {a x : ℝ} (ha : 0 ≤ a) (h₁ : a ≤ x) (h₂ : x ≤ 2 * Real.pi - a) :
    Real.cos x ≤ Real.cos a := by
  rcases le_total x Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha h h₁
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

/-- Two different standard points are at least one step apart. -/
theorem cos_standardAngle_sub_le {n : ℕ} [NeZero n] {i j : Fin n} (h : i ≠ j) :
    Real.cos (standardAngle n i - standardAngle n j) ≤ Real.cos (2 * Real.pi / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hd : 1 ≤ ((i - j : Fin n) : ℕ) := Nat.one_le_iff_ne_zero.2 fun h0 =>
    h (sub_eq_zero.1 (Fin.ext (by simpa using h0)))
  have hd' : (((i - j : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (i - j).2
  have hd1 : (1 : ℝ) ≤ ((i - j : Fin n) : ℕ) := by exact_mod_cast hd
  rw [← Real.Angle.cos_coe, Real.Angle.coe_sub, standardAngle_sub, Real.Angle.cos_coe,
    standardAngle]
  have hπ := Real.pi_pos
  refine cos_le_cos_of_mem (by positivity) ?_ ?_
  · rw [div_le_div_iff_of_pos_right hn]
    nlinarith
  · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
    nlinarith

/-- The middle between two neighbouring standard points is at least one step and a half away
from every other standard point. -/
theorem cos_middle_sub_le {n : ℕ} [NeZero n] {j k : Fin n} (h₁ : k ≠ j) (h₂ : k ≠ j + 1) :
    Real.cos (standardAngle n j + Real.pi / n - standardAngle n k) ≤
      Real.cos (3 * Real.pi / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hd0 : ((k - j : Fin n) : ℕ) ≠ 0 := fun h0 =>
    h₁ (sub_eq_zero.1 (Fin.ext (by simpa using h0)))
  have hd1 : ((k - j : Fin n) : ℕ) ≠ 1 := fun h1 => by
    refine h₂ ?_
    rw [← sub_eq_iff_eq_add']
    apply Fin.ext
    rw [h1, Fin.val_one', Nat.mod_eq_of_lt]
    have := (k - j).2
    omega
  have hd : (2 : ℝ) ≤ ((k - j : Fin n) : ℕ) := by exact_mod_cast (by omega :
    2 ≤ ((k - j : Fin n) : ℕ))
  have hd' : (((k - j : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (k - j).2
  have e : ((standardAngle n j + Real.pi / n - standardAngle n k : ℝ) : Real.Angle) =
      ↑(Real.pi / n - standardAngle n (k - j)) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_sub, ← standardAngle_sub]
    abel
  rw [← Real.Angle.cos_coe, e, Real.Angle.cos_coe, ← Real.cos_neg, neg_sub, standardAngle]
  have hπ := Real.pi_pos
  refine cos_le_cos_of_mem (by positivity) ?_ ?_
  · rw [le_sub_iff_add_le, ← add_div, div_le_div_iff_of_pos_right hn]
    nlinarith
  · rw [← sub_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
    nlinarith

/-! ### Angles of caps -/

/-- The angle `c` on the cap of radius `A`, going smoothly to `0` at the radius `B`, as a function
of the height. -/
def capAngle (A B c t : ℝ) : ℝ :=
  c * Real.smoothTransition ((t - Real.cos B) / (Real.cos A - Real.cos B))

/-- The angle of a cap is smooth. -/
theorem contDiff_capAngle (A B c : ℝ) : ContDiff ℝ ∞ (capAngle A B c) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- On the inner cap the angle is the given one. -/
theorem capAngle_of_le {A B c t : ℝ} (h : Real.cos B < Real.cos A) (ht : Real.cos A ≤ t) :
    capAngle A B c t = c := by
  rw [capAngle, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (sub_pos.2 h)]
  linarith

/-- Off the outer cap the angle is zero. -/
theorem capAngle_of_ge {A B c t : ℝ} (h : Real.cos B < Real.cos A) (ht : t ≤ Real.cos B) :
    capAngle A B c t = 0 := by
  rw [capAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The angles of one cap add. -/
theorem capAngle_add (A B c d : ℝ) :
    (fun t => capAngle A B c t + capAngle A B d t) = capAngle A B (c + d) := by
  funext t
  simp [capAngle, add_mul]

/-- The outer radius of the cap of a point is less than a step. -/
theorem cos_pointRadius (n : ℕ) [NeZero n] :
    Real.cos (Real.pi / (2 * n)) < Real.cos (Real.pi / (4 * n)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hπ := Real.pi_pos
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The radii of the cap of two neighbouring points. -/
theorem cos_pairRadius {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (7 * Real.pi / (4 * n)) < Real.cos (3 * Real.pi / (2 * n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### Diffeomorphisms carrying meridians to meridians -/

/-- The ray of the standard sphere at its `j`-th point is that of the `j`-th north vector. -/
theorem standardSphere_ray_numbering {n : ℕ} (j : Fin n) :
    (standardSphere n).ray (standardNumbering n j) =
      rayOfNeZero ℝ (standardVector n j : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero n j) :=
  congrArg (fun i : Fin n => rayOfNeZero ℝ (standardVector n i : EuclideanSpace ℝ (Fin 2))
    (standardVector_ne_zero n i)) (Equiv.symm_apply_apply (standardNumbering n) j)

/-- A diffeomorphism of the sphere which preserves orientation and carries the meridian at each
standard point, near the equator, to the meridian at another is one of the standard sphere. -/
theorem isMarkedDiffeo_of_meridians {n : ℕ}
    (f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) f)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ j, (fun t => f (standardMeridian n j t)) =ᶠ[𝓝 (0 : ℝ)] standardMeridian n (σ j)) :
    Morphism.IsMarkedDiffeo (standardSphere n) (standardSphere n) f := by
  have hp : ∀ j, f (standardPoint n j) = standardPoint n (σ j) := fun j => (h j).eq_of_nhds
  refine ⟨ho, ?_, fun p hp' => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_map.2 ⟨σ j, Finset.mem_univ _, (hp j).symm⟩
    · intro hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨standardPoint n (σ.symm j), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩,
        (hp _).trans (congrArg (standardPoint n) (σ.apply_symm_apply j))⟩
  · obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    have hray := @standardSphere_ray_numbering n
    refine (Morphism.ray_congr (standardSphere n) (hp j) hp'
      (standardNumbering n (σ j)).2).trans ((hray (σ j)).trans ?_)
    refine Eq.trans ?_ (congrArg (Module.Ray.map _) (hray j).symm)
    refine Eq.trans ?_ (Module.Ray.map_apply _ _ _).symm
    congr 1
    refine Eq.trans ?_ (mfderiv_comp_apply (0 : ℝ) (f.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_standardMeridian n j).mdifferentiableAt (by simp)) (1 : ℝ))
    rw [show (f ∘ standardMeridian n j) = fun t => f (standardMeridian n j t) from rfl,
      (h j).mfderiv_eq]
    rfl

/-- A diffeomorphism carrying the meridians at the standard points to such meridians, as a
diffeomorphism of the standard marked sphere. -/
def markedDiffeoOfMeridians {n : ℕ}
    (f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) f)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ j, (fun t => f (standardMeridian n j t)) =ᶠ[𝓝 (0 : ℝ)] standardMeridian n (σ j)) :
    Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) :=
  ⟨f, isMarkedDiffeo_of_meridians f ho σ h⟩

/-! ### The rotation by one step -/

/-- The rotation of the sphere about the polar axis by one step. -/
def stepTurn (n : ℕ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier where
  toEquiv := Manifold.sphereEquiv (Surface.rotAxis (2 * Real.pi / n))
  contMDiff_toFun :=
    (Manifold.contMDiff_sphereEquiv (n := 2) (Surface.rotAxis (2 * Real.pi / n))).of_le le_top
  contMDiff_invFun :=
    (Manifold.contMDiff_sphereEquiv (n := 2) (Surface.rotAxis (2 * Real.pi / n)).symm).of_le le_top

/-- The rotation by one step carries each meridian to the next. -/
theorem stepTurn_meridian (n : ℕ) [NeZero n] (j : Fin n) (t : ℝ) :
    stepTurn n (standardMeridian n j t) = standardMeridian n (j + 1) t :=
  Subtype.ext ((rotAxis_meridian _ _ _).trans
    (congrFun (meridian_congr (standardAngle_add_one n j).symm) t))

/-- **The rotation of the standard sphere by one step.** -/
def rigidStep (n : ℕ) [NeZero n] : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) :=
  markedDiffeoOfMeridians (stepTurn n)
    ((Manifold.preserves_sphereEquiv_iff 2 _).2 (Surface.det_rotAxis_pos _))
    (Equiv.addRight 1) fun j => .of_forall (stepTurn_meridian n j)

/-- The rotation carries the `j`-th point to the next. -/
theorem rigidStep_apply (n : ℕ) [NeZero n] (j : Fin n) :
    (rigidStep n).1 (standardPoint n j) = standardPoint n (j + 1) :=
  stepTurn_meridian n j 0

/-! ### The twist at a point -/

/-- The rotation of a small cap about the `j`-th standard point by the angle `c`. -/
def pointCap (n : ℕ) (j : Fin n) (c : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.sphereEquatorTurn (standardAngle n j)
    (capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) c) (contDiff_capAngle _ _ _)

/-- The rotations of small caps preserve orientation. -/
theorem preserves_pointCap (n : ℕ) [NeZero n] (j : Fin n) (c : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (pointCap n j c) := by
  refine Manifold.preserves_sphereEquatorTurn (contDiff_capAngle _ _ _) ?_
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hπ := Real.pi_pos
  have h : -1 < Real.cos (Real.pi / (2 * n)) := by
    rw [← Real.cos_pi]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [ge_mem_nhds h] with t ht
  rw [capAngle_of_ge (cos_pointRadius n) ht, Real.cos_zero]

/-- A small cap about another point leaves a meridian fixed near the equator. -/
theorem eventually_pointCap_of_ne {n : ℕ} [NeZero n] {j k : Fin n} (h : j ≠ k) (c : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Surface.equatorTurn (standardAngle n j)
      (capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) c) (meridian (standardAngle n k) t) =
      meridian (standardAngle n k) t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hn2 : (2 : ℝ) ≤ n := by
    exact_mod_cast (by have := Fin.val_ne_of_ne h; omega : 2 ≤ n)
  have hπ := Real.pi_pos
  have hlt : Real.cos (standardAngle n j - standardAngle n k) < Real.cos (Real.pi / (2 * n)) := by
    refine (cos_standardAngle_sub_le h).trans_lt
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
    · rw [div_le_iff₀ hn]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) hn]
      nlinarith
  filter_upwards [eventually_inner_meridian_le hlt] with t ht
  exact Surface.equatorTurn_of_cos_eq_one
    (by rw [capAngle_of_ge (cos_pointRadius n) ht, Real.cos_zero])

/-- The cap of a point turns it rigidly. -/
theorem eventually_le_pointCap {n : ℕ} [NeZero n] (j : Fin n) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (Real.pi / (4 * n)) ≤
      ⟪Surface.equatorPoint (standardAngle n j), meridian (standardAngle n j) t⟫ := by
  refine eventually_le_inner_meridian ?_
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hπ := Real.pi_pos
  rw [sub_self]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Full turns of a small cap fix every meridian near the equator. -/
theorem eventually_pointCap_full {n : ℕ} [NeZero n] (j l : Fin n) (k : ℤ) :
    (fun t => pointCap n j (2 * Real.pi * k) (standardMeridian n l t)) =ᶠ[𝓝 (0 : ℝ)]
      standardMeridian n l := by
  by_cases h : j = l
  · subst h
    filter_upwards [eventually_le_pointCap j] with t ht
    refine Subtype.ext (Surface.equatorTurn_of_cos_eq_one ?_)
    rw [standardMeridian_val, capAngle_of_le (cos_pointRadius n) ht]
    simpa [mul_comm] using Real.cos_int_mul_two_pi k
  · filter_upwards [eventually_pointCap_of_ne h (2 * Real.pi * k)] with t ht
    exact Subtype.ext ht

/-- **The twist by `k` full turns at the `j`-th standard point**, counterclockwise. -/
def pointTurn (n : ℕ) [NeZero n] (j : Fin n) (k : ℤ) :
    Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) :=
  markedDiffeoOfMeridians (pointCap n j (2 * Real.pi * k)) (preserves_pointCap n j _)
    (_root_.Equiv.refl (Fin n)) fun l => eventually_pointCap_full j l k

/-- The twist at a point fixes every marked point. -/
theorem pointTurn_apply (n : ℕ) [NeZero n] (j l : Fin n) (k : ℤ) :
    (pointTurn n j k).1 (standardPoint n l) = standardPoint n l :=
  (eventually_pointCap_full j l k).eq_of_nhds

/-! ### The half twist -/

/-- The rotation by the angle `c` of the cap round the `j`-th and the next standard point. -/
def pairCap (n : ℕ) (j : Fin n) (c : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.sphereEquatorTurn (standardAngle n j + Real.pi / n)
    (capAngle (3 * Real.pi / (2 * n)) (7 * Real.pi / (4 * n)) c) (contDiff_capAngle _ _ _)

/-- The rotations of the caps of pairs preserve orientation. -/
theorem preserves_pairCap {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (c : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (pairCap n j c) := by
  refine Manifold.preserves_sphereEquatorTurn (contDiff_capAngle _ _ _) ?_
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have h : -1 < Real.cos (7 * Real.pi / (4 * n)) := by
    rw [← Real.cos_pi]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [ge_mem_nhds h] with t ht
  rw [capAngle_of_ge (cos_pairRadius hn) ht, Real.cos_zero]

/-- The diffeomorphism of the half twist: the two small caps turned back by a half turn, then the
cap of the pair turned by a half turn. -/
def halfTurnMap (n : ℕ) [NeZero n] (j : Fin n) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  ((pointCap n j (-Real.pi)).trans (pointCap n (j + 1) (-Real.pi))).trans (pairCap n j Real.pi)

/-- The half twist on a point of three-space. -/
theorem halfTurnMap_val (n : ℕ) [NeZero n] (j : Fin n)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (halfTurnMap n j x).1 =
      Surface.equatorTurn (standardAngle n j + Real.pi / n)
        (capAngle (3 * Real.pi / (2 * n)) (7 * Real.pi / (4 * n)) Real.pi)
        (Surface.equatorTurn (standardAngle n (j + 1))
          (capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) (-Real.pi))
          (Surface.equatorTurn (standardAngle n j)
            (capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) (-Real.pi)) x.1)) := by
  rw [show halfTurnMap n j x = pairCap n j Real.pi
    (pointCap n (j + 1) (-Real.pi) (pointCap n j (-Real.pi) x)) from rfl]
  unfold pairCap pointCap
  exact (Manifold.sphereEquatorTurn_val _ _ _ _).trans (congrArg _
    ((Manifold.sphereEquatorTurn_val _ _ _ _).trans (congrArg _
      (Manifold.sphereEquatorTurn_val _ _ _ x))))

/-- The middle is half a step from each of its two points. -/
theorem cos_middle_sub {n : ℕ} [NeZero n] (j : Fin n) :
    Real.cos (standardAngle n j + Real.pi / n - standardAngle n j) = Real.cos (Real.pi / n) ∧
      Real.cos (standardAngle n j + Real.pi / n - standardAngle n (j + 1)) =
        Real.cos (Real.pi / n) := by
  refine ⟨by rw [add_sub_cancel_left], ?_⟩
  have e : ((standardAngle n j + Real.pi / n - standardAngle n (j + 1) : ℝ) : Real.Angle) =
      ↑(Real.pi / n - 2 * Real.pi / n) := by
    rw [Real.Angle.coe_sub, standardAngle_add_one, Real.Angle.coe_add, Real.Angle.coe_add,
      Real.Angle.coe_sub]
    abel
  rw [← Real.Angle.cos_coe, e, Real.Angle.cos_coe, ← Real.cos_neg]
  congr 1
  ring

/-- Near each of the two points, whose small cap is turned back, the half twist is the rotation
about the polar axis which carries it to the other. -/
theorem halfTurn_meridian_aux {n : ℕ} (hn : 2 ≤ n) {μ α : ℝ}
    (hα : Real.cos (μ - α) = Real.cos (Real.pi / n)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Surface.equatorTurn μ
      (capAngle (3 * Real.pi / (2 * n)) (7 * Real.pi / (4 * n)) Real.pi)
      (meridian α (-t)) = meridian (α + (2 * μ - 2 * α)) t := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have hlt : Real.cos (3 * Real.pi / (2 * n)) < Real.cos (μ - α) := by
    rw [hα]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  filter_upwards [eventually_le_inner_meridian hlt] with t ht
  have ht' : Real.cos (3 * Real.pi / (2 * n)) ≤ ⟪Surface.equatorPoint μ, meridian α (-t)⟫ := by
    rwa [inner_meridian, Real.cos_neg, ← inner_meridian]
  rw [Surface.equatorTurn_of_cos_eq_neg_one
    (by rw [capAngle_of_le (cos_pairRadius hn) ht', Real.cos_pi]),
    ← equatorHalfTurn_meridian, Surface.equatorHalfTurn_equatorHalfTurn, rotAxis_meridian]

/-- The half twist carries the meridian of each of its two points to that of the other and fixes
those of the rest, near the equator. -/
theorem eventually_halfTurnMap {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j l : Fin n) :
    (fun t => halfTurnMap n j (standardMeridian n l t)) =ᶠ[𝓝 (0 : ℝ)]
      standardMeridian n (Equiv.swap j (j + 1) l) := by
  have hne : j ≠ j + 1 := fun h => by
    have h1 := congrArg Fin.val (left_eq_add.1 h)
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h1
    simp at h1
  obtain ⟨hj, hk⟩ := cos_middle_sub j
  have hflip : ∀ k : Fin n, ∀ᶠ t in 𝓝 (0 : ℝ), Surface.equatorTurn (standardAngle n k)
      (capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) (-Real.pi))
      (meridian (standardAngle n k) t) = meridian (standardAngle n k) (-t) := fun k => by
    filter_upwards [eventually_le_pointCap k] with t ht
    rw [Surface.equatorTurn_of_cos_eq_neg_one
      (by rw [capAngle_of_le (cos_pointRadius n) ht, Real.cos_neg, Real.cos_pi]),
      equatorHalfTurn_meridian]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  by_cases h₁ : l = j
  · subst h₁
    filter_upwards [hflip l, hneg.eventually (eventually_pointCap_of_ne hne.symm (-Real.pi)),
      halfTurn_meridian_aux hn hj] with t ha hb hc
    refine Subtype.ext ?_
    rw [Equiv.swap_apply_left, halfTurnMap_val, standardMeridian_val, ha, hb, hc,
      standardMeridian_val]
    refine congrFun (meridian_congr ?_) t
    rw [standardAngle_add_one]
    ring_nf
  by_cases h₂ : l = j + 1
  · subst h₂
    filter_upwards [eventually_pointCap_of_ne hne (-Real.pi), hflip (j + 1),
      halfTurn_meridian_aux hn hk] with t ha hb hc
    refine Subtype.ext ?_
    rw [Equiv.swap_apply_right, halfTurnMap_val, standardMeridian_val, ha, hb, hc,
      standardMeridian_val]
    refine congrFun (meridian_congr ?_) t
    rw [Real.Angle.coe_add, Real.Angle.coe_sub, two_mul, two_mul (standardAngle n (j + 1)),
      Real.Angle.coe_add, Real.Angle.coe_add (standardAngle n (j + 1)), standardAngle_add_one,
      ← Real.Angle.coe_add, ← Real.Angle.coe_add, ← Real.Angle.coe_sub, ← Real.Angle.coe_add]
    ring_nf
  · have hlt : Real.cos (standardAngle n j + Real.pi / n - standardAngle n l) <
        Real.cos (7 * Real.pi / (4 * n)) := by
      have hn3 : (3 : ℝ) ≤ n := by
        refine Nat.ofNat_le_cast.2 ?_
        by_contra! h
        obtain rfl : n = 2 := by omega
        fin_cases j <;> fin_cases l <;> simp_all
      refine (cos_middle_sub_le h₁ h₂).trans_lt
        (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
    filter_upwards [eventually_pointCap_of_ne (Ne.symm h₁) (-Real.pi),
      eventually_pointCap_of_ne (Ne.symm h₂) (-Real.pi), eventually_inner_meridian_le hlt]
      with t ha hb hc
    refine Subtype.ext ?_
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, halfTurnMap_val, standardMeridian_val, ha, hb,
      Surface.equatorTurn_of_cos_eq_one
        (by rw [capAngle_of_ge (cos_pairRadius hn) hc, Real.cos_zero])]

/-- **The half twist of the `j`-th and the next standard point**, counterclockwise, with rays
kept pointing north. -/
def halfTurn (n : ℕ) [NeZero n] (hn : 2 ≤ n) (j : Fin n) :
    Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) :=
  markedDiffeoOfMeridians (halfTurnMap n j)
    (((preserves_pointCap n j _).diffeomorph_trans (preserves_pointCap n (j + 1) _)).diffeomorph_trans
      (preserves_pairCap hn j _))
    (Equiv.swap j (j + 1)) fun l => eventually_halfTurnMap hn j l

/-- The half twist exchanges its two points and fixes the others. -/
theorem halfTurn_apply (n : ℕ) [NeZero n] (hn : 2 ≤ n) (j l : Fin n) :
    (halfTurn n hn j).1 (standardPoint n l) = standardPoint n (Equiv.swap j (j + 1) l) :=
  (eventually_halfTurnMap hn j l).eq_of_nhds

end MarkedSurface

end BordismB
