/-
Periodic families of rotations of a torus, deformed to rotations about one axis.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Maps of a torus to the rotations

A smooth family of rotations of three-space, periodic under a lattice of the plane, lifts to the
unit quaternions up to signs of the periods.  The signs are those of a linear angle about the
third axis, and a smooth map of the torus to the unit quaternions misses a point.  So the family
is smoothly homotopic through periodic families to the rotations about the third axis by a
linear angle.

## Main definitions

* `SeibergWitten.Cylinder.axisQuat`, `SeibergWitten.Cylinder.axisRotation`: rotations about the
  third axis.

## Main results

* `SeibergWitten.Cylinder.exists_smooth_spinLift`: smooth lifts to the unit quaternions.
* `SeibergWitten.Cylinder.exists_axisRotation_homotopy`: the homotopy.
-/

open scoped ContDiff Quaternion Topology
open Set Filter Gauge Metric Module

noncomputable section

namespace SeibergWitten.Cylinder

/-- A rotation by the angle `t` about the third axis, as a unit quaternion. -/
def axisQuat (t : ℝ) : ℍ[ℝ] := ⟨Real.cos (t / 2), 0, 0, Real.sin (t / 2)⟩

/-- The rotation matrix of the angle `t` about the third axis. -/
def axisRotation (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotationMatrix (axisQuat t)

@[simp] theorem re_axisQuat (t : ℝ) : (axisQuat t).re = Real.cos (t / 2) := rfl

@[simp] theorem imI_axisQuat (t : ℝ) : (axisQuat t).imI = 0 := rfl

@[simp] theorem imJ_axisQuat (t : ℝ) : (axisQuat t).imJ = 0 := rfl

@[simp] theorem imK_axisQuat (t : ℝ) : (axisQuat t).imK = Real.sin (t / 2) := rfl

/-- The unit along the third axis. -/
def axisUnit : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem axisQuat_eq (t : ℝ) :
    axisQuat t = Real.cos (t / 2) • (1 : ℍ[ℝ]) + Real.sin (t / 2) • axisUnit := by
  have h0 : axisUnit.re = 0 ∧ axisUnit.imI = 0 ∧ axisUnit.imJ = 0 ∧ axisUnit.imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [h0]

theorem axisRotation_eq (t : ℝ) :
    axisRotation t = !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1] := by
  have hc : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ t two_ne_zero]
  have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ t two_ne_zero]
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation, rotationMatrix, hc, hs] <;>
    linarith

theorem norm_axisQuat (t : ℝ) : ‖axisQuat t‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (by
    rw [Quaternion.normSq_def']
    simp [axisQuat])

theorem axisQuat_add (a b : ℝ) : axisQuat (a + b) = axisQuat a * axisQuat b := by
  ext <;> simp [add_div, Real.cos_add, Real.sin_add]
  all_goals ring

theorem axisQuat_int_mul_two_pi (n : ℤ) :
    axisQuat (n * (2 * Real.pi)) = ((-1 : ℝ) ^ n : ℝ) := by
  have h : (n : ℝ) * (2 * Real.pi) / 2 = n * Real.pi := by ring
  ext <;> simp [axisQuat, h, Real.cos_int_mul_pi, Real.sin_int_mul_pi, -Quaternion.coe_zpow]

/-- The four coordinates of a quaternion. -/
def quatCoord (q : ℍ[ℝ]) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

theorem contDiff_quatCoord (k : Fin 4) : ContDiff ℝ ∞ fun q : ℍ[ℝ] => quatCoord q k := by
  fin_cases k
  · exact (LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff
  · exact (LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)) :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff
  · exact (LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ (-1 : ℝ) 0 (-1)) :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff
  · exact (LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ (-1 : ℝ) 0 (-1)) :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff

theorem contDiff_rotationMatrix (i j : Fin 3) :
    ContDiff ℝ ∞ fun q : ℍ[ℝ] => rotationMatrix q i j := by
  have h0 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re := contDiff_quatCoord 0
  have h1 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imI := contDiff_quatCoord 1
  have h2 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imJ := contDiff_quatCoord 2
  have h3 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imK := contDiff_quatCoord 3
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix] <;> fun_prop

/-- Four times the products of two coordinates of a unit quaternion, from its rotation. -/
def spinProduct (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + A 0 0 + A 1 1 + A 2 2, A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1;
     A 2 1 - A 1 2, 1 + A 0 0 - A 1 1 - A 2 2, A 1 0 + A 0 1, A 0 2 + A 2 0;
     A 0 2 - A 2 0, A 1 0 + A 0 1, 1 - A 0 0 + A 1 1 - A 2 2, A 2 1 + A 1 2;
     A 1 0 - A 0 1, A 0 2 + A 2 0, A 2 1 + A 1 2, 1 - A 0 0 - A 1 1 + A 2 2]

theorem spinProduct_rotationMatrix {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (k l : Fin 4) :
    spinProduct (rotationMatrix q) k l = 4 * (quatCoord q k * quatCoord q l) := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  fin_cases k <;> fin_cases l <;> simp [spinProduct, rotationMatrix, quatCoord] <;> linarith

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Continuous lifts to the unit quaternions. -/
theorem exists_continuous_spinLift {Q : P → Matrix (Fin 3) (Fin 3) ℝ} (hQ : Continuous Q)
    (hQ' : ∀ y, Q y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : P → ℍ[ℝ], Continuous q ∧ (∀ y, ‖q y‖ = 1) ∧ ∀ y, rotationMatrix (q y) = Q y := by
  let S := Manifold3.SphereQuotient Quaternion.signSubgroup
  let π : C(sphere (0 : ℍ[ℝ]) 1, S) :=
    ⟨Manifold3.SphereQuotient.mk Quaternion.signSubgroup,
      Manifold3.SphereQuotient.continuous_mk Quaternion.signSubgroup⟩
  have hπ : Topology.IsQuotientMap π :=
    Manifold3.SphereQuotient.isQuotientMap_mk Quaternion.signSubgroup
  let F : C(sphere (0 : ℍ[ℝ]) 1, Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨fun p => rotationMatrix p.1, continuous_rotationMatrix.comp continuous_subtype_val⟩
  have hn : ∀ p : sphere (0 : ℍ[ℝ]) 1, ‖(p : ℍ[ℝ])‖ = 1 := fun p => norm_eq_of_mem_sphere p
  have hfib : ∀ p p' : sphere (0 : ℍ[ℝ]) 1, F p = F p' ↔ p' = p ∨ p' = -p := fun p p' => by
    show rotationMatrix _ = rotationMatrix _ ↔ _
    rw [rotationMatrix_eq_iff (hn p) (hn p'), Subtype.ext_iff, Subtype.ext_iff]
    rfl
  have hfac : Function.FactorsThrough F π := fun a b h =>
    (hfib a b).2 (Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff.1 h)
  set G := hπ.lift F hfac
  have hG : ∀ a, G (π a) = F a := fun a =>
    congrArg (fun k : C(sphere (0 : ℍ[ℝ]) 1, _) => k a) (hπ.lift_comp F hfac)
  have hGi : Function.Injective G := fun a b h => by
    obtain ⟨a, rfl⟩ := Manifold3.SphereQuotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Manifold3.SphereQuotient.mk_surjective _ b
    rw [show Manifold3.SphereQuotient.mk _ a = π a from rfl,
      show Manifold3.SphereQuotient.mk _ b = π b from rfl, hG, hG] at h
    exact Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff.2 ((hfib a b).1 h)
  have hmem : ∀ y, ∃ s, G s = Q y := fun y => by
    obtain ⟨p, hp, hpQ⟩ := exists_rotationMatrix_eq (hQ' y)
    exact ⟨π ⟨p, by simp [hp]⟩, (hG _).trans hpQ⟩
  choose f hf using hmem
  have hfc : Continuous f := by
    rw [(G.continuous.isClosedEmbedding hGi).isEmbedding.continuous_iff]
    exact hQ.congr fun y => (hf y).symm
  obtain ⟨a, ha⟩ := Manifold3.SphereQuotient.mk_surjective Quaternion.signSubgroup (f 0)
  obtain ⟨u, ⟨-, hu⟩, -⟩ := (Manifold3.SphereQuotient.isCoveringMap_mk
    Quaternion.signSubgroup).existsUnique_continuousMap_lifts (⟨f, hfc⟩ : C(P, S)) 0 a ha
  refine ⟨fun y => u y, continuous_subtype_val.comp u.continuous, fun y => hn _, fun y => ?_⟩
  have h : π (u y) = f y := congrFun hu y
  show F (u y) = Q y
  rw [← hG, h, hf]

/-- **Smooth lifts to the unit quaternions.** -/
theorem exists_smooth_spinLift {Q : P → Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : ∀ i j, ContDiff ℝ ∞ fun y => Q y i j)
    (hQ' : ∀ y, Q y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : P → ℍ[ℝ], ContDiff ℝ ∞ q ∧ (∀ y, ‖q y‖ = 1) ∧ ∀ y, rotationMatrix (q y) = Q y := by
  obtain ⟨q, hq, hn, hr⟩ := exists_continuous_spinLift
    (continuous_matrix fun i j => (hQ i j).continuous) hQ'
  refine ⟨q, ?_, hn, hr⟩
  have hN : ∀ k l, ContDiff ℝ ∞ fun y => spinProduct (Q y) k l := fun k l => by
    fin_cases k <;> fin_cases l <;> simp [spinProduct] <;> fun_prop
  have hc : ∀ l, ContDiff ℝ ∞ fun y => quatCoord (q y) l := fun l => by
    refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
    obtain ⟨k, hk⟩ : ∃ k, quatCoord (q y₀) k ≠ 0 := by
      by_contra h
      push Not at h
      have hq0 : q y₀ = 0 := by
        ext
        · exact h 0
        · exact h 1
        · exact h 2
        · exact h 3
      simpa [hq0] using hn y₀
    set c : P → ℝ := fun y => quatCoord (q y) k
    have hcc : Continuous c := (contDiff_quatCoord k).continuous.comp hq
    set σ : ℝ := if 0 < c y₀ then 1 else -1 with hσ
    have hev : ∀ᶠ y in 𝓝 y₀, 0 < σ * c y := by
      have h0 : 0 < σ * c y₀ := by
        rcases lt_or_gt_of_ne hk with h | h
        · rw [hσ, if_neg (not_lt.2 h.le)]
          linarith
        · rw [hσ, if_pos h]
          linarith
      exact (continuous_const.mul hcc).continuousAt.eventually (lt_mem_nhds h0)
    have hpos : 0 < spinProduct (Q y₀) k k := by
      rw [← hr y₀, spinProduct_rotationMatrix (hn y₀)]
      exact mul_pos (by norm_num) (mul_self_pos.2 hk)
    refine ((contDiffAt_const (c := σ / 2)).mul ((hN l k).contDiffAt.div
      ((hN k k).contDiffAt.sqrt hpos.ne') (Real.sqrt_ne_zero'.2 hpos))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    have hsq : Real.sqrt (spinProduct (Q y) k k) = 2 * (σ * c y) := by
      have hs : σ * σ = 1 := by
        rw [hσ]
        split_ifs <;> norm_num
      rw [← hr y, spinProduct_rotationMatrix (hn y),
        show 4 * (quatCoord (q y) k * quatCoord (q y) k) = (2 * (σ * c y)) ^ 2 by
          linear_combination (-4 * (c y * c y)) * hs]
      exact Real.sqrt_sq (by linarith)
    simp only [Pi.div_apply]
    rw [hsq, ← hr y, spinProduct_rotationMatrix (hn y)]
    have hc0 : c y ≠ 0 := fun h => by
      rw [h, mul_zero] at hy
      exact lt_irrefl _ hy
    have hσ0 : σ ≠ 0 := fun h => by
      rw [h, zero_mul] at hy
      exact lt_irrefl _ hy
    show quatCoord (q y) l = σ / 2 * (4 * (quatCoord (q y) l * c y) / (2 * (σ * c y)))
    field_simp
    ring
  have hsplit : q = fun y => quatCoord (q y) 0 • (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) +
      quatCoord (q y) 1 • ⟨0, 1, 0, 0⟩ + quatCoord (q y) 2 • ⟨0, 0, 1, 0⟩ +
      quatCoord (q y) 3 • ⟨0, 0, 0, 1⟩ := funext fun y => by
    ext <;> simp [quatCoord]
  rw [hsplit]
  exact (((hc 0).smul contDiff_const).add ((hc 1).smul contDiff_const)).add
    ((hc 2).smul contDiff_const) |>.add ((hc 3).smul contDiff_const)

/-- The segment from a unit quaternion other than `-1` to `1` avoids zero. -/
theorem segment_ne_zero {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hx1 : x ≠ -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • x + t • (1 : ℍ[ℝ]) ≠ 0 := fun h => by
  have h' : (1 - t) • x = -(t • (1 : ℍ[ℝ])) := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm h'
  rw [norm_smul, norm_neg, norm_smul, hx, norm_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1, mul_one, mul_one] at hn
  obtain rfl : t = 1 / 2 := by linarith
  refine hx1 (smul_right_injective ℍ[ℝ] (one_div_ne_zero (two_ne_zero' ℝ)) ?_)
  show (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • -1
  rw [smul_neg, ← h']
  norm_num

/-- **A periodic family of rotations is homotopic to rotations about the third axis by a linear
angle.**  The family is independent of the third coordinate and the lattice is horizontal, with
a basis `b`. -/
theorem exists_axisRotation_homotopy {L : AddSubgroup (Fin 3 → ℝ)} {b : Fin 2 → Fin 3 → ℝ}
    (hb : b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0)
    (hL : ∀ l, l ∈ L ↔ ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1)
    {Q : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hQ : ∀ i j, ContDiff ℝ ∞ fun y => Q y i j)
    (hQso : ∀ y, Q y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQper : ∀ l ∈ L, ∀ y, Q (y + l) = Q y)
    (hQeq : ∀ y z : Fin 3 → ℝ, y 0 = z 0 → y 1 = z 1 → Q y = Q z) :
    ∃ (φ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
      φ (Pi.single 2 1) = 0 ∧ (∀ l ∈ L, ∃ n : ℤ, φ l = n * (2 * Real.pi)) ∧
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => H p.1 p.2 i j) ∧
      (∀ t, ∀ l ∈ L, ∀ y, H t (y + l) = H t y) ∧
      (∀ t y, H t y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ y, H 0 y = Q y) ∧ ∀ y, H 1 y = axisRotation (φ y) := by
  obtain ⟨q₀, hq₀, hn₀, hr₀⟩ := exists_smooth_spinLift hQ hQso
  let mid : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![y 0, y 1, 0]
  have hmid : ContDiff ℝ ∞ mid := contDiff_pi.2 fun i => by
    fin_cases i <;> simp [mid] <;> fun_prop
  set q : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => q₀ (mid y) with hq
  have hr : ∀ y, rotationMatrix (q y) = Q y := fun y =>
    (hr₀ _).trans (hQeq _ _ (by simp [mid]) (by simp [mid]))
  have hsign : ∀ l ∈ L, ∃ m : ℤ, ∀ y, q (y + l) = ((-1 : ℝ) ^ m : ℝ) * q y := by
    intro l hl
    let g : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => q (y + l) * star (q y)
    have hpm : ∀ y, q (y + l) = q y ∨ q (y + l) = -q y := fun y =>
      (rotationMatrix_eq_iff (hn₀ _) (hn₀ _)).1 (by rw [hr, hr, hQper l hl])
    have hg : ∀ y, g y = 1 ∨ g y = -1 := fun y => by
      have h1 : q y * star (q y) = 1 := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn₀]
        simp
      rcases hpm y with h | h
      · left; simp only [g, h, h1]
      · right; simp only [g, h, neg_mul, h1]
    have hgc : Continuous fun y => (g y).re := by
      have hqc : Continuous q := hq₀.continuous.comp hmid.continuous
      exact Quaternion.continuous_re.comp ((hqc.comp (continuous_id.add continuous_const)).mul
        (continuous_star.comp hqc))
    have hval : ∀ y, (g y).re = 1 ∨ (g y).re = -1 := fun y => by
      rcases hg y with h | h <;> simp [h]
    have hconst : ∀ y, (g y).re = (g 0).re := fun y => by
      by_contra hne
      have h0 : (0 : ℝ) ∈ range fun y => (g y).re := by
        rcases hval y with h | h <;> rcases hval 0 with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · exact mem_range_of_exists_le_of_exists_ge hgc ⟨0, by rw [h']; norm_num⟩
            ⟨y, by rw [h]; norm_num⟩
        · exact mem_range_of_exists_le_of_exists_ge hgc ⟨y, by rw [h]; norm_num⟩
            ⟨0, by rw [h']; norm_num⟩
        · exact absurd (h.trans h'.symm) hne
      obtain ⟨z, hz⟩ := h0
      rcases hval z with h | h <;> simp [hz] at h
    refine ⟨if (g 0).re = 1 then 0 else 1, fun y => ?_⟩
    have h1 : star (q y) * q y = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn₀]
      simp
    have hgy : g y = (((g 0).re : ℝ) : ℍ[ℝ]) := by
      rcases hg y with h | h <;> rw [← hconst y, h] <;> simp
    have hq' : q (y + l) = g y * q y := by simp only [g, mul_assoc, h1, mul_one]
    rw [hq', hgy]
    rcases hval 0 with h | h <;> rw [h] <;> norm_num
  obtain ⟨m₀, hm₀⟩ := hsign (b 0) ((hL _).2 ⟨![1, 0], by simp⟩)
  obtain ⟨m₁, hm₁⟩ := hsign (b 1) ((hL _).2 ⟨![0, 1], by simp⟩)
  set D := b 0 0 * b 1 1 - b 0 1 * b 1 0 with hD
  let φ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (2 * Real.pi * (m₀ * b 1 1 - m₁ * b 0 1) / D) • ContinuousLinearMap.proj 0 +
      (2 * Real.pi * (m₁ * b 0 0 - m₀ * b 1 0) / D) • ContinuousLinearMap.proj 1
  have hφb : φ (b 0) = m₀ * (2 * Real.pi) ∧ φ (b 1) = m₁ * (2 * Real.pi) := by
    constructor <;> simp [φ] <;> field_simp <;> rw [hD] <;> ring
  set p : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => q y * star (axisQuat (φ y)) with hp
  have hpn : ∀ y, ‖p y‖ = 1 := fun y => by
    rw [hp, norm_mul, norm_star, norm_axisQuat, hn₀, mul_one]
  have hpq : ∀ y, p y * axisQuat (φ y) = q y := fun y => by
    rw [hp, mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_axisQuat]
    simp
  have hpmid : ∀ y, p (mid y) = p y := fun y => by
    simp only [hp, hq]
    rw [show mid (mid y) = mid y by simp [mid]]
    congr 3
  have hpgen : ∀ (l : Fin 3 → ℝ) (m : ℤ), φ l = m * (2 * Real.pi) →
      (∀ y, q (y + l) = ((-1 : ℝ) ^ m : ℝ) * q y) → ∀ y, p (y + l) = p y := by
    intro l m hφl hql y
    simp only [hp, map_add, hφl, axisQuat_add, axisQuat_int_mul_two_pi, hql, star_mul,
      Quaternion.star_coe]
    rw [mul_assoc, ← mul_assoc (q y), ← Quaternion.coe_commutes, mul_assoc, ← mul_assoc,
      ← Quaternion.coe_mul, ← mul_zpow]
    simp
  have hp0 := hpgen _ _ hφb.1 hm₀
  have hp1 := hpgen _ _ hφb.2 hm₁
  have hpper : ∀ l ∈ L, ∀ y, p (y + l) = p y := by
    intro l hl y
    obtain ⟨n, rfl⟩ := (hL l).1 hl
    have h0 : Function.Periodic p (b 0) := hp0
    have h1 : Function.Periodic p (b 1) := hp1
    rw [← add_assoc, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, (h1.zsmul _) _,
      (h0.zsmul _) _]
  have hstar : ContDiff ℝ ∞ fun q : ℍ[ℝ] => star q := by
    have h : (fun q : ℍ[ℝ] => star q) = fun q => (2 * quatCoord q 0) • (1 : ℍ[ℝ]) - q :=
      funext fun q => by ext <;> simp [quatCoord]; ring
    rw [h]
    exact ((contDiff_const.mul (contDiff_quatCoord 0)).smul contDiff_const).sub contDiff_id
  have hps : ContDiff ℝ ∞ p := by
    refine (hq₀.comp hmid).mul (hstar.comp ?_)
    simp only [axisQuat_eq]
    fun_prop
  -- a point missed by `p`
  obtain ⟨c, hc, hcp⟩ : ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ ∀ y, p y ≠ c := by
    let f : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => y 2 • p (mid y)
    have hf : ContDiff ℝ 1 f :=
      ((contDiff_apply ℝ ℝ 2).smul (hps.comp hmid)).of_le (by simp)
    obtain ⟨v, hv⟩ := (hf.dense_compl_range_of_finrank_lt_finrank
      (by simp [Quaternion.finrank_eq_four])).nonempty
    have hv0 : v ≠ 0 := fun h => hv ⟨0, by simp [f, h]⟩
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)], fun y hy => hv ⟨![y 0, y 1, ‖v‖], ?_⟩⟩
    simp only [f]
    rw [show mid ![y 0, y 1, ‖v‖] = mid y by simp [mid], hpmid, hy, smul_smul]
    simp [norm_ne_zero_iff.2 hv0]
  obtain ⟨w, hw, hw1, hwc⟩ : ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ w ≠ -1 ∧
      rotationMatrix w = rotationMatrix (-c) := by
    by_cases h : -c = -1
    · refine ⟨c, hc, fun h' => ?_, (rotationMatrix_eq_iff hc (by rw [norm_neg, hc])).2 (Or.inr rfl)⟩
      rw [neg_inj.1 h] at h'
      have := congrArg QuaternionAlgebra.re h'
      norm_num at this
    · exact ⟨-c, by rw [norm_neg, hc], h, rfl⟩
  have hcs : -c * star (-c) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_neg, hc]
    simp
  set p' : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => star (-c) * p y with hp'
  have hp'n : ∀ y, ‖p' y‖ = 1 := fun y => by
    rw [hp', norm_mul, norm_star, norm_neg, hc, hpn, one_mul]
  have hp'1 : ∀ y, p' y ≠ -1 := fun y h => hcp y (by
    have h2 := congrArg (fun z => -c * z) h
    simp only [hp', ← mul_assoc, hcs, one_mul] at h2
    simpa using h2)
  let nz : ℍ[ℝ] → ℍ[ℝ] := fun z => ‖z‖⁻¹ • z
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let seg : ℍ[ℝ] → ℝ → ℍ[ℝ] := fun x t => nz ((1 - τ t) • x + τ t • (1 : ℍ[ℝ]))
  have hseg : ∀ x, ‖x‖ = 1 → x ≠ -1 → ∀ t, ‖seg x t‖ = 1 := fun x hx hx1 t => by
    simp only [seg, nz, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (segment_ne_zero hx hx1 (hτ t)))
  let H : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun t y =>
    rotationMatrix (seg w t * seg (p' y) t * axisQuat (φ y))
  refine ⟨φ, H, ?_, fun l hl => ?_, fun i j => ?_, fun t l hl y => ?_, fun t y => ?_,
    fun y => ?_, fun y => ?_⟩
  · simp [φ]
  · obtain ⟨n, rfl⟩ := (hL l).1 hl
    exact ⟨n 0 * m₀ + n 1 * m₁, by
      simp only [map_add, map_smul, hφb, smul_eq_mul]
      push_cast
      ring⟩
  · have hsegs : ∀ {f : ℝ × (Fin 3 → ℝ) → ℍ[ℝ]}, ContDiff ℝ ∞ f → (∀ z, ‖f z‖ = 1) →
        (∀ z, f z ≠ -1) → ContDiff ℝ ∞ fun z => seg (f z) z.1 := fun {f} hf hfn hf1 => by
      have ht : ContDiff ℝ ∞ fun z : ℝ × (Fin 3 → ℝ) => τ z.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have hu : ContDiff ℝ ∞ fun z : ℝ × (Fin 3 → ℝ) => (1 - τ z.1) • f z + τ z.1 • (1 : ℍ[ℝ]) :=
        ((contDiff_const.sub ht).smul hf).add (ht.smul contDiff_const)
      have h0 : ∀ z, (1 - τ z.1) • f z + τ z.1 • (1 : ℍ[ℝ]) ≠ 0 := fun z =>
        segment_ne_zero (hfn z) (hf1 z) (hτ _)
      exact ((hu.norm ℝ h0).inv fun z => norm_ne_zero_iff.2 (h0 z)).smul hu
    have hax : ContDiff ℝ ∞ fun z : ℝ × (Fin 3 → ℝ) => axisQuat (φ z.2) := by
      simp only [axisQuat_eq]
      fun_prop
    exact (contDiff_rotationMatrix i j).comp (((hsegs contDiff_const (fun _ => hw) fun _ => hw1).mul
      (hsegs ((contDiff_const.mul hps).comp contDiff_snd) (fun _ => hp'n _) fun _ => hp'1 _)).mul
        hax)
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, φ l = n * (2 * Real.pi) := by
      obtain ⟨k, rfl⟩ := (hL l).1 hl
      exact ⟨k 0 * m₀ + k 1 * m₁, by
        simp only [map_add, map_smul, hφb, smul_eq_mul]
        push_cast
        ring⟩
    simp only [H, hp', hpper l hl y, map_add, axisQuat_add, rotationMatrix_mul, hn,
      axisQuat_int_mul_two_pi, rotationMatrix_coe]
    rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul]
    simp
  · exact rotationMatrix_mem_specialOrthogonalGroup (by
      rw [norm_mul, norm_mul, hseg w hw hw1, hseg _ (hp'n y) (hp'1 y), norm_axisQuat, mul_one,
        mul_one])
  · have h0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [H, seg, nz, h0, sub_zero, one_smul, zero_smul, add_zero, hw, hp'n, inv_one,
      rotationMatrix_mul, hwc]
    rw [hp', ← rotationMatrix_mul (-c), ← mul_assoc, hcs, one_mul, ← rotationMatrix_mul, hpq, hr]
  · have h1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    simp only [H, seg, nz, h1, sub_self, zero_smul, one_smul, zero_add, norm_one, inv_one,
      one_mul]
    rfl

end SeibergWitten.Cylinder
