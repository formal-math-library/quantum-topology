/-
The relations between the moves of the standard marked spheres.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMoves

/-!
# Relations between the moves of standard spheres

The rotation by one step carries the moves at a point to those at the next, twists at points add
and commute, a half twist carries the twists at one of its points to those at the other, half
twists of pairs without a common point commute, and the square of a half twist is the full twist
of the pair with the twists at the two points taken back.  Each is an equality of
diffeomorphisms, so it holds of the isotopy classes.

## Main definitions and results

* `BordismB.MarkedSurface.pairTurn n hn j`: the full twist round two neighbouring points.
* `BordismB.MarkedSurface.pointTurn_trans_rigidStep`,
  `BordismB.MarkedSurface.halfTurn_trans_rigidStep`: the rotation.
* `BordismB.MarkedSurface.pointTurn_trans_pointTurn`, `BordismB.MarkedSurface.pointTurn_comm`:
  twists at points.
* `BordismB.MarkedSurface.pointTurn_trans_halfTurn`,
  `BordismB.MarkedSurface.pointTurn_comm_halfTurn`: twists at points and half twists.
* `BordismB.MarkedSurface.halfTurn_comm`, `BordismB.MarkedSurface.halfTurn_trans_halfTurn`: half
  twists.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace Surface

/-- Turns about points whose angles agree modulo a full turn agree. -/
theorem equatorTurn_congr_angle {α β : ℝ} (h : (α : Real.Angle) = β) (θ : ℝ → ℝ) :
    equatorTurn α θ = equatorTurn β θ := by
  have hc := congrArg Real.Angle.cos h
  have hs := congrArg Real.Angle.sin h
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
  have hF : equatorFrame α = equatorFrame β := by
    refine LinearIsometryEquiv.ext fun p => ?_
    simp only [equatorFrame_apply, hc, hs]
  funext p
  simp only [equatorTurn, hF]

end Surface

namespace BordismB

namespace MarkedSurface

/-- The rotation of a small cap on a point of three-space. -/
theorem pointCap_val (n : ℕ) (j : Fin n) (c : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (pointCap n j c x).1 = Surface.equatorTurn (standardAngle n j)
      (capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) c) x.1 := by
  unfold pointCap
  exact Manifold.sphereEquatorTurn_val _ _ _ x

/-- The rotation of the cap of a pair on a point of three-space. -/
theorem pairCap_val (n : ℕ) (j : Fin n) (c : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (pairCap n j c x).1 = Surface.equatorTurn (standardAngle n j + Real.pi / n)
      (capAngle (3 * Real.pi / (2 * n)) (7 * Real.pi / (4 * n)) c) x.1 := by
  unfold pairCap
  exact Manifold.sphereEquatorTurn_val _ _ _ x

/-- The rotation by one step on a point of three-space. -/
theorem stepTurn_val (n : ℕ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (stepTurn n x).1 = Surface.rotAxis (2 * Real.pi / n) x.1 :=
  rfl

/-- The points of the carrier are unit vectors. -/
theorem norm_sphere_val (x : (ClosedOrientedManifold.sphere 2).carrier) : ‖x.1‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

/-! ### The pieces -/

/-- Rotations of one small cap add their angles. -/
theorem pointCap_pointCap (n : ℕ) (j : Fin n) (c d : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pointCap n j c (pointCap n j d x) = pointCap n j (c + d) x := by
  refine Subtype.ext ?_
  rw [pointCap_val, pointCap_val, pointCap_val, Surface.equatorTurn_equatorTurn, capAngle_add]

/-- Rotations of the cap of one pair add their angles. -/
theorem pairCap_pairCap (n : ℕ) (j : Fin n) (c d : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pairCap n j c (pairCap n j d x) = pairCap n j (c + d) x := by
  refine Subtype.ext ?_
  rw [pairCap_val, pairCap_val, pairCap_val, Surface.equatorTurn_equatorTurn, capAngle_add]

/-- The rotation by one step carries the small cap of a point to that of the next. -/
theorem stepTurn_pointCap (n : ℕ) [NeZero n] (j : Fin n) (c : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    stepTurn n (pointCap n j c x) = pointCap n (j + 1) c (stepTurn n x) := by
  refine Subtype.ext ?_
  rw [stepTurn_val, pointCap_val, pointCap_val, stepTurn_val,
    Surface.equatorTurn_congr_angle (standardAngle_add_one n j)]
  exact (Surface.equatorTurn_rotAxis _ _ _ _).symm

/-- The rotation by one step carries the cap of a pair to that of the next. -/
theorem stepTurn_pairCap (n : ℕ) [NeZero n] (j : Fin n) (c : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    stepTurn n (pairCap n j c x) = pairCap n (j + 1) c (stepTurn n x) := by
  refine Subtype.ext ?_
  rw [stepTurn_val, pairCap_val, pairCap_val, stepTurn_val,
    Surface.equatorTurn_congr_angle
      (α := standardAngle n (j + 1) + Real.pi / n)
      (β := standardAngle n j + Real.pi / n + 2 * Real.pi / n)
      (by simp only [Real.Angle.coe_add, standardAngle_add_one]; abel)]
  exact (Surface.equatorTurn_rotAxis _ _ _ _).symm

/-- The small caps of different points commute. -/
theorem commute_pointCap {n : ℕ} [NeZero n] {i j : Fin n} (h : i ≠ j) (c d : ℝ) :
    Function.Commute (pointCap n i c) (pointCap n j d) := fun x => by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by have := Fin.val_ne_of_ne h; omega : 2 ≤ n)
  have hπ := Real.pi_pos
  refine Subtype.ext ?_
  rw [pointCap_val, pointCap_val, pointCap_val, pointCap_val]
  refine Surface.equatorTurn_comm (b := Real.cos (Real.pi / (2 * n)))
    (fun t ht => by rw [capAngle_of_ge (cos_pointRadius n) ht, Real.cos_zero])
    (fun q hq hlt => ?_) (norm_sphere_val x)
  have e : Real.pi / (2 * n) + Real.pi / (2 * n) = Real.pi / n := by field_simp; norm_num
  rw [capAngle_of_ge (cos_pointRadius n) (Surface.inner_le_of_add_le (A := Real.pi / (2 * n))
    (by positivity) (by positivity) (by rw [e, div_le_iff₀ hn]; nlinarith) ?_ hq hlt),
    Real.cos_zero]
  rw [e]
  refine (cos_standardAngle_sub_le h.symm).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
  · rw [div_le_iff₀ hn]
    nlinarith
  · rw [div_le_div_iff_of_pos_right hn]
    nlinarith

/-- The cap of a pair and the small cap of a point outside it commute. -/
theorem commute_pairCap_pointCap {n : ℕ} [NeZero n] (hn : 2 ≤ n) {j k : Fin n} (h₁ : k ≠ j)
    (h₂ : k ≠ j + 1) (c d : ℝ) : Function.Commute (pairCap n j c) (pointCap n k d) := fun x => by
  have hn3 : (3 : ℝ) ≤ n := by
    refine Nat.ofNat_le_cast.2 ?_
    by_contra! h
    obtain rfl : n = 2 := by omega
    fin_cases j <;> fin_cases k <;> simp_all
  have hπ := Real.pi_pos
  refine Subtype.ext ?_
  rw [pairCap_val, pointCap_val, pointCap_val, pairCap_val]
  refine Surface.equatorTurn_comm (b := Real.cos (Real.pi / (2 * n)))
    (fun t ht => by rw [capAngle_of_ge (cos_pointRadius n) ht, Real.cos_zero])
    (fun q hq hlt => ?_) (norm_sphere_val x)
  have e : Real.pi / (2 * n) + 7 * Real.pi / (4 * n) = 9 * Real.pi / (4 * n) := by
    field_simp
    norm_num
  rw [capAngle_of_ge (cos_pairRadius hn) (Surface.inner_le_of_add_le (A := Real.pi / (2 * n))
    (by positivity) (by positivity) (by rw [e, div_le_iff₀ (by positivity)]; nlinarith) ?_ hq
    hlt), Real.cos_zero]
  rw [e, ← Real.cos_neg, neg_sub]
  refine (cos_middle_sub_le h₁ h₂).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The small cap of either point of a pair lies inside the inner cap of the pair. -/
theorem le_inner_middle {n : ℕ} [NeZero n] (hn : 2 ≤ n) {j k : Fin n} (h : k = j ∨ k = j + 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1)
    (hlt : Real.cos (Real.pi / (2 * n)) < ⟪Surface.equatorPoint (standardAngle n k), q⟫) :
    Real.cos (3 * Real.pi / (2 * n)) ≤
      ⟪Surface.equatorPoint (standardAngle n j + Real.pi / n), q⟫ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  refine Surface.le_inner_of_le (A := Real.pi / (2 * n)) (by positivity) ?_ ?_ ?_ hq hlt
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have e : 3 * Real.pi / (2 * n) - Real.pi / (2 * n) = Real.pi / n := by field_simp; norm_num
    rw [e]
    rcases h with rfl | rfl
    · exact (cos_middle_sub k).1.ge
    · exact (cos_middle_sub j).2.ge

/-- A full turn of the cap of a pair commutes with the small caps of its two points. -/
theorem commute_pairCap_full {n : ℕ} [NeZero n] (hn : 2 ≤ n) {j k : Fin n}
    (h : k = j ∨ k = j + 1) (d : ℝ) :
    Function.Commute (pairCap n j (2 * Real.pi)) (pointCap n k d) := fun x => by
  refine Subtype.ext ?_
  rw [pairCap_val, pointCap_val, pointCap_val, pairCap_val]
  refine Surface.equatorTurn_comm (b := Real.cos (Real.pi / (2 * n)))
    (fun t ht => by rw [capAngle_of_ge (cos_pointRadius n) ht, Real.cos_zero])
    (fun q hq hlt => ?_) (norm_sphere_val x)
  rw [capAngle_of_le (cos_pairRadius hn) (le_inner_middle hn h hq hlt), Real.cos_two_pi]

/-- The half turn of the cap of a pair carries the small cap of either point to that of the
other. -/
theorem pairCap_pointCap {n : ℕ} [NeZero n] (hn : 2 ≤ n) {j k : Fin n}
    (h : k = j ∨ k = j + 1) (d : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pairCap n j Real.pi (pointCap n k d x) =
      pointCap n (_root_.Equiv.swap j (j + 1) k) d (pairCap n j Real.pi x) := by
  refine Subtype.ext ?_
  rw [pairCap_val, pointCap_val, pointCap_val, pairCap_val]
  refine (Surface.equatorTurn_conj (b := Real.cos (3 * Real.pi / (2 * n)))
    (c := Real.cos (Real.pi / (2 * n)))
    (fun t ht => by rw [capAngle_of_le (cos_pairRadius hn) ht, Real.cos_pi])
    (fun t ht => by rw [capAngle_of_ge (cos_pointRadius n) ht, Real.cos_zero])
    (fun q hq hlt => le_inner_middle hn h hq hlt) (norm_sphere_val x)).trans ?_
  refine congrFun (Surface.equatorTurn_congr_angle ?_ _) _
  rcases h with rfl | rfl
  · rw [_root_.Equiv.swap_apply_left, standardAngle_add_one]
    ring_nf
  · rw [_root_.Equiv.swap_apply_right, Real.Angle.coe_sub, standardAngle_add_one,
      ← Real.Angle.coe_sub]
    ring_nf

/-- Caps of pairs without a common point commute. -/
theorem commute_pairCap {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i j : Fin n} (h₁ : i ≠ j)
    (h₂ : i ≠ j + 1) (h₃ : i + 1 ≠ j) (c d : ℝ) :
    Function.Commute (pairCap n i c) (pairCap n j d) := fun x => by
  have hπ := Real.pi_pos
  have hv0 : ((i - j : Fin n) : ℕ) ≠ 0 := fun h0 =>
    h₁ (sub_eq_zero.1 (Fin.ext (by simpa using h0)))
  have hv1 : ((i - j : Fin n) : ℕ) ≠ 1 := fun h1 => by
    refine h₂ ?_
    rw [← sub_eq_iff_eq_add']
    apply Fin.ext
    rw [h1, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hv2 : ((i - j : Fin n) : ℕ) + 1 ≠ n := fun h2 => by
    refine h₃ ?_
    have e : i - j + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, h2, Nat.mod_self]
      simp
    rw [← sub_eq_zero, ← e]
    abel
  have hlt := (i - j).2
  have hd : (2 : ℝ) ≤ ((i - j : Fin n) : ℕ) := by exact_mod_cast (by omega :
    2 ≤ ((i - j : Fin n) : ℕ))
  have hd' : (((i - j : Fin n) : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (by omega :
    ((i - j : Fin n) : ℕ) + 2 ≤ n)
  refine Subtype.ext ?_
  rw [pairCap_val, pairCap_val, pairCap_val, pairCap_val]
  refine Surface.equatorTurn_comm (b := Real.cos (7 * Real.pi / (4 * n)))
    (fun t ht => by rw [capAngle_of_ge (cos_pairRadius hn) ht, Real.cos_zero])
    (fun q hq hlt' => ?_) (norm_sphere_val x)
  have hn0 : (0 : ℝ) < n := by linarith
  have e : 7 * Real.pi / (4 * n) + 7 * Real.pi / (4 * n) = 7 * Real.pi / (2 * n) := by
    field_simp
    norm_num
  rw [capAngle_of_ge (cos_pairRadius hn) (Surface.inner_le_of_add_le
    (A := 7 * Real.pi / (4 * n)) (by positivity) (by positivity)
    (by rw [e, div_le_iff₀ (by positivity)]; nlinarith) ?_ hq hlt'), Real.cos_zero]
  rw [e, ← Real.cos_neg, show -(standardAngle n j + Real.pi / n - (standardAngle n i + Real.pi / n))
    = standardAngle n i - standardAngle n j by ring, ← Real.Angle.cos_coe, Real.Angle.coe_sub,
    standardAngle_sub, Real.Angle.cos_coe, standardAngle]
  refine cos_le_cos_of_mem (by positivity) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith [mul_pos hπ hn0, mul_le_mul_of_nonneg_left hd (mul_pos hπ hn0).le]
  · rw [le_sub_iff_add_le, div_add_div _ _ hn0.ne' (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hπ hn0, mul_le_mul_of_nonneg_left hd' (mul_pos hπ hn0).le]

/-! ### The full twist of a pair -/

/-- Full turns of the cap of a pair fix every meridian near the equator. -/
theorem eventually_pairCap_full {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j l : Fin n) :
    (fun t => pairCap n j (2 * Real.pi) (standardMeridian n l t)) =ᶠ[𝓝 (0 : ℝ)]
      standardMeridian n l := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  suffices h : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (capAngle (3 * Real.pi / (2 * n))
      (7 * Real.pi / (4 * n)) (2 * Real.pi)
      ⟪Surface.equatorPoint (standardAngle n j + Real.pi / n),
        meridian (standardAngle n l) t⟫) = 1 by
    filter_upwards [h] with t ht
    refine Subtype.ext ((pairCap_val n j _ _).trans ?_)
    rw [standardMeridian_val, Surface.equatorTurn_of_cos_eq_one ht]
  by_cases h : l = j ∨ l = j + 1
  · have hlt : Real.cos (3 * Real.pi / (2 * n)) <
        Real.cos (standardAngle n j + Real.pi / n - standardAngle n l) := by
      have e : Real.cos (standardAngle n j + Real.pi / n - standardAngle n l) =
          Real.cos (Real.pi / n) := by
        rcases h with rfl | rfl
        · exact (cos_middle_sub l).1
        · exact (cos_middle_sub j).2
      rw [e]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    filter_upwards [eventually_le_inner_meridian hlt] with t ht
    rw [capAngle_of_le (cos_pairRadius hn) ht, Real.cos_two_pi]
  · push Not at h
    have hn3 : (3 : ℝ) ≤ n := by
      refine Nat.ofNat_le_cast.2 ?_
      by_contra! hlt
      obtain rfl : n = 2 := by omega
      fin_cases j <;> fin_cases l <;> simp_all
    have hlt : Real.cos (standardAngle n j + Real.pi / n - standardAngle n l) <
        Real.cos (7 * Real.pi / (4 * n)) := by
      refine (cos_middle_sub_le h.1 h.2).trans_lt
        (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    filter_upwards [eventually_inner_meridian_le hlt] with t ht
    rw [capAngle_of_ge (cos_pairRadius hn) ht, Real.cos_zero]

/-- **The full twist round the `j`-th and the next standard point**, counterclockwise: the
identity near every marked point. -/
def pairTurn (n : ℕ) [NeZero n] (hn : 2 ≤ n) (j : Fin n) :
    Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) :=
  markedDiffeoOfMeridians (pairCap n j (2 * Real.pi)) (preserves_pairCap hn j _)
    (_root_.Equiv.refl (Fin n)) fun l => eventually_pairCap_full hn j l

/-- The full twist of a pair fixes every marked point. -/
theorem pairTurn_apply (n : ℕ) [NeZero n] (hn : 2 ≤ n) (j l : Fin n) :
    (pairTurn n hn j).1 (standardPoint n l) = standardPoint n l :=
  (eventually_pairCap_full hn j l).eq_of_nhds

/-! ### The relations -/

/-- The half twist as the composite of its three pieces. -/
theorem halfTurnMap_apply (n : ℕ) [NeZero n] (j : Fin n) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfTurnMap n j x =
      pairCap n j Real.pi (pointCap n (j + 1) (-Real.pi) (pointCap n j (-Real.pi) x)) :=
  rfl

/-- Two diffeomorphisms of marked surfaces with the same values are equal. -/
theorem Morphism.MarkedDiffeo.ext_apply {S₁ S₂ : MarkedSurface}
    {φ ψ : Morphism.MarkedDiffeo S₁ S₂} (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ :=
  Subtype.ext (Diffeomorph.ext h)

variable {n : ℕ} [NeZero n]

/-- **The rotation carries the twist at a point to the twist at the next.** -/
theorem pointTurn_trans_rigidStep (j : Fin n) (k : ℤ) :
    (pointTurn n j k).trans (rigidStep n) = (rigidStep n).trans (pointTurn n (j + 1) k) :=
  Morphism.MarkedDiffeo.ext_apply fun x => stepTurn_pointCap n j _ x

/-- **The rotation carries a half twist to the next.** -/
theorem halfTurn_trans_rigidStep (hn : 2 ≤ n) (j : Fin n) :
    (halfTurn n hn j).trans (rigidStep n) = (rigidStep n).trans (halfTurn n hn (j + 1)) :=
  Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => by
    show stepTurn n (halfTurnMap n j x) = halfTurnMap n (j + 1) (stepTurn n x)
    rw [halfTurnMap_apply, halfTurnMap_apply, stepTurn_pairCap, stepTurn_pointCap, stepTurn_pointCap]

/-- **Twists at one point add.** -/
theorem pointTurn_trans_pointTurn (j : Fin n) (a b : ℤ) :
    (pointTurn n j a).trans (pointTurn n j b) = pointTurn n j (a + b) :=
  Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => by
    show pointCap n j (2 * Real.pi * b) (pointCap n j (2 * Real.pi * a) x) =
      pointCap n j (2 * Real.pi * (a + b : ℤ)) x
    rw [pointCap_pointCap]
    push_cast
    ring_nf

/-- The twist by no turns is the identity. -/
theorem pointTurn_zero (j : Fin n) :
    pointTurn n j 0 = ⟨Diffeomorph.refl (𝓡 2) _ ∞, Morphism.isMarkedDiffeo_refl _⟩ :=
  Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => by
    show pointCap n j (2 * Real.pi * (0 : ℤ)) x = x
    refine Subtype.ext ?_
    rw [pointCap_val]
    exact Surface.equatorTurn_of_cos_eq_one (by simp [capAngle])

/-- **Twists at points commute.** -/
theorem pointTurn_comm (i j : Fin n) (a b : ℤ) :
    (pointTurn n i a).trans (pointTurn n j b) = (pointTurn n j b).trans (pointTurn n i a) := by
  by_cases h : i = j
  · subst h
    rw [pointTurn_trans_pointTurn, pointTurn_trans_pointTurn, add_comm]
  · refine Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => ?_
    show pointCap n j (2 * Real.pi * b) (pointCap n i (2 * Real.pi * a) x) =
      pointCap n i (2 * Real.pi * a) (pointCap n j (2 * Real.pi * b) x)
    exact (commute_pointCap h _ _ x).symm

/-- **A half twist carries the twist at either of its points to the twist at the other.** -/
theorem pointTurn_trans_halfTurn (hn : 2 ≤ n) {i j : Fin n} (h : i = j ∨ i = j + 1) (k : ℤ) :
    (pointTurn n i k).trans (halfTurn n hn j) =
      (halfTurn n hn j).trans (pointTurn n (_root_.Equiv.swap j (j + 1) i) k) :=
  Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => by
    show halfTurnMap n j (pointCap n i (2 * Real.pi * k) x) =
      pointCap n (_root_.Equiv.swap j (j + 1) i) (2 * Real.pi * k) (halfTurnMap n j x)
    rw [halfTurnMap_apply, halfTurnMap_apply, ← pairCap_pointCap hn h]
    refine congrArg (pairCap n j Real.pi) ?_
    have key : ∀ a b : Fin n, ∀ c d y, pointCap n a c (pointCap n b d y) =
        pointCap n b d (pointCap n a c y) := fun a b c d y => by
      by_cases hab : a = b
      · subst hab
        rw [pointCap_pointCap, pointCap_pointCap, add_comm]
      · exact commute_pointCap hab c d y
    rw [key j i, key (j + 1) i]

/-- **A half twist commutes with the twists at the other points.** -/
theorem pointTurn_comm_halfTurn (hn : 2 ≤ n) {i j : Fin n} (h₁ : i ≠ j) (h₂ : i ≠ j + 1) (k : ℤ) :
    (pointTurn n i k).trans (halfTurn n hn j) = (halfTurn n hn j).trans (pointTurn n i k) :=
  Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => by
    show halfTurnMap n j (pointCap n i (2 * Real.pi * k) x) =
      pointCap n i (2 * Real.pi * k) (halfTurnMap n j x)
    rw [halfTurnMap_apply, halfTurnMap_apply, commute_pointCap h₁.symm _ _ x, commute_pointCap h₂.symm _ _ _,
      commute_pairCap_pointCap hn h₁ h₂ _ _ _]

/-- **Half twists of pairs without a common point commute.** -/
theorem halfTurn_comm (hn : 2 ≤ n) {i j : Fin n} (h₁ : i ≠ j) (h₂ : i ≠ j + 1) (h₃ : i + 1 ≠ j) :
    (halfTurn n hn i).trans (halfTurn n hn j) = (halfTurn n hn j).trans (halfTurn n hn i) :=
  Morphism.MarkedDiffeo.ext_apply fun x => by
    have h₄ : i + 1 ≠ j + 1 := fun h => h₁ (add_right_cancel h)
    have c : Function.Commute
        (pairCap n i Real.pi ∘ pointCap n (i + 1) (-Real.pi) ∘ pointCap n i (-Real.pi))
        (pairCap n j Real.pi ∘ pointCap n (j + 1) (-Real.pi) ∘ pointCap n j (-Real.pi)) :=
      (((commute_pairCap hn h₁ h₂ h₃ _ _).comp_right
        ((commute_pairCap_pointCap hn h₂.symm h₄.symm _ _).comp_right
          (commute_pairCap_pointCap hn h₁.symm h₃.symm _ _))).comp_left
      (((commute_pairCap_pointCap hn h₃ h₄ _ _).symm.comp_right
        ((commute_pointCap h₄ _ _).comp_right (commute_pointCap h₃ _ _))).comp_left
      ((commute_pairCap_pointCap hn h₁ h₂ _ _).symm.comp_right
        ((commute_pointCap h₂ _ _).comp_right (commute_pointCap h₁ _ _)))))
    exact (c x).symm

/-- **The square of a half twist** is the full twist of the pair with the twists at its two
points taken back. -/
theorem halfTurn_trans_halfTurn (hn : 2 ≤ n) (j : Fin n) :
    (halfTurn n hn j).trans (halfTurn n hn j) =
      ((pointTurn n (j + 1) (-1)).trans (pointTurn n j (-1))).trans (pairTurn n hn j) :=
  Morphism.MarkedDiffeo.ext_apply fun (x : (ClosedOrientedManifold.sphere 2).carrier) => by
    have hne : j ≠ j + 1 := fun h => by
      have h1 := congrArg Fin.val (left_eq_add.1 h)
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h1
      simp at h1
    show halfTurnMap n j (halfTurnMap n j x) =
      pairCap n j (2 * Real.pi) (pointCap n j (2 * Real.pi * ((-1 : ℤ) : ℝ))
        (pointCap n (j + 1) (2 * Real.pi * ((-1 : ℤ) : ℝ)) x))
    have e₁ : ∀ y, pointCap n j (-Real.pi) (pairCap n j Real.pi y) =
        pairCap n j Real.pi (pointCap n (j + 1) (-Real.pi) y) := fun y => by
      rw [pairCap_pointCap hn (Or.inr rfl), _root_.Equiv.swap_apply_right]
    have e₂ : ∀ y, pointCap n (j + 1) (-Real.pi) (pairCap n j Real.pi y) =
        pairCap n j Real.pi (pointCap n j (-Real.pi) y) := fun y => by
      rw [pairCap_pointCap hn (Or.inl rfl), _root_.Equiv.swap_apply_left]
    rw [halfTurnMap_apply, halfTurnMap_apply, e₁, e₂, pairCap_pairCap,
      pointCap_pointCap n (j + 1), commute_pointCap hne _ _, pointCap_pointCap,
      ← commute_pointCap hne _ _, ← two_mul Real.pi]
    congr 1
    push_cast
    ring_nf

end MarkedSurface

end BordismB
