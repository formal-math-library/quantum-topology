/-
Double covers of the ball by the solid torus with a prescribed map of the boundary torus.
-/
import Canon.Lemmas.TwoBridgeCover.Isotopy
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Double covers of the ball with prescribed boundary values

A ball cover is a map of the solid torus onto the ball with the same fibres, and the same image of
the fixed arcs, as `ballMap`, and with a given map of the boundary torus onto the sphere.  The map
`ballMap` is a ball cover of the pillowcase map; translations by points of order two and end
isotopies of the sphere give others.

## Main definitions and results

* `Knot.TwoBridgeCover.IsBallCover`.
* `Knot.TwoBridgeCover.isBallCover_ballMap_translate`: the translated map `ballMap`.
* `Knot.TwoBridgeCover.exists_isBallCover`: a map isotopic to the identity relative to the
  corners may be put on the boundary.
-/

open Metric Set Function
open scoped ComplexConjugate

noncomputable section

namespace Knot.TwoBridgeCover

/-- The map `Φ` of the solid torus onto the ball has the fibres of `ballMap`, carries the fixed
arcs onto the two chords and is `h` on the boundary torus. -/
structure IsBallCover (Φ : closedBall (0 : ℂ) 1 × Circle → EuclideanSpace ℝ (Fin 3))
    (h : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop where
  continuous : Continuous Φ
  eq_iff : ∀ x y, Φ x = Φ y ↔ y = x ∨ y = flip x
  norm_le : ∀ x, ‖Φ x‖ ≤ 1
  exists_eq : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ ≤ 1 → ∃ x, Φ x = q
  norm_eq_one_iff : ∀ x, ‖Φ x‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1
  apply_boundary : ∀ a b, Φ (boundary a b) = (h (a, b) : EuclideanSpace ℝ (Fin 3))
  image_fixed : Φ '' {x | flip x = x} = chords

/-- The translation of the solid torus by the point `(s, s')` of the boundary torus. -/
def translate (s s' : Circle) (x : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨(s : ℂ) * (x.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, s' * x.2)

/-- The map `ballMap`, after a translation by a point of order two, is a ball cover. -/
theorem isBallCover_ballMap_translate {s s' : Circle} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) :
    IsBallCover (ballMap ∘ translate s s') (fun x => pillow (s * x.1, s' * x.2)) := by
  have hconj : conj (s : ℂ) = (s : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, inv_eq_self_of_sq hs]
  have hflip : ∀ x, flip (translate s s' x) = translate s s' (flip x) := fun x =>
    Prod.ext (Subtype.ext (by simp [translate, hconj]))
      (by simp [translate, inv_eq_self_of_sq hs', mul_comm])
  have hinvol : Involutive (translate s s') := fun x =>
    Prod.ext (Subtype.ext (by simp [translate, ← mul_assoc, ← sq, ← Circle.coe_pow, hs]))
      (by simp [translate, ← mul_assoc, ← sq, hs'])
  refine ⟨continuous_ballMap.comp ?_, fun x y => ?_, fun x => norm_ballMap_le _, fun q hq => ?_,
    fun x => ?_, fun a b => ?_, ?_⟩
  · unfold translate
    fun_prop
  · rw [comp_apply, comp_apply, ballMap_eq_iff, hflip, hinvol.injective.eq_iff,
      hinvol.injective.eq_iff]
  · obtain ⟨x, hx⟩ := exists_ballMap_eq hq
    exact ⟨translate s s' x, by rw [comp_apply, hinvol x, hx]⟩
  · rw [comp_apply, norm_ballMap_eq_one_iff]
    simp only [translate, norm_mul, Circle.norm_coe, one_mul]
  · rw [comp_apply, ← ballMap_boundary]
    rfl
  · rw [image_comp]
    convert ballMap_image_fixed using 2
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hflip y).trans (congrArg _ hy)
    · intro hx
      refine ⟨translate s s' x, ?_, hinvol x⟩
      exact (hflip x).trans (congrArg _ hx)

/-- The point of the solid torus at the radius `r`, clamped to the unit interval, over the point
`x` of the boundary torus. -/
def radialPoint (r : ℝ) (x : Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨((projIcc 0 1 zero_le_one r : ℝ) : ℂ) * (x.1 : ℂ), by
    have h := (projIcc (0 : ℝ) 1 zero_le_one r).2
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h.1]
    exact h.2⟩, x.2)

theorem continuous_radialPoint : Continuous (uncurry radialPoint) := by
  unfold radialPoint uncurry
  fun_prop

theorem flip_radialPoint (r : ℝ) (x : Circle × Circle) :
    flip (radialPoint r x) = radialPoint r (x.1⁻¹, x.2⁻¹) :=
  Prod.ext (Subtype.ext (by
    rw [flip_fst]
    simp only [radialPoint, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj])) rfl

/-- The angle of the disc coordinate of a point of the solid torus. -/
def radialAngle (x : closedBall (0 : ℂ) 1 × Circle) : Circle × Circle :=
  (Circle.exp (Complex.arg (x.1 : ℂ)), x.2)

theorem radialPoint_radialAngle (x : closedBall (0 : ℂ) 1 × Circle) :
    radialPoint ‖(x.1 : ℂ)‖ (radialAngle x) = x := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change ((projIcc (0 : ℝ) 1 zero_le_one ‖(x.1 : ℂ)‖ : ℝ) : ℂ) * _ = _
  rw [projIcc_of_mem _ ⟨norm_nonneg _, mem_closedBall_zero_iff.1 x.1.2⟩]
  simp [radialAngle, Complex.norm_mul_exp_arg_mul_I]

theorem norm_radialPoint {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : Circle × Circle) :
    ‖((radialPoint r x).1 : ℂ)‖ = r := by
  simp only [radialPoint, projIcc_of_mem _ hr]
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]

theorem radialPoint_zero (x : Circle × Circle) : radialPoint 0 x = radialPoint 0 (1, x.2) :=
  Prod.ext (Subtype.ext (by simp [radialPoint])) rfl

theorem radialPoint_injective {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h0 : r ≠ 0) :
    Injective (radialPoint r) := by
  intro x y h
  have h1 : ((radialPoint r x).1 : ℂ) = ((radialPoint r y).1 : ℂ) := by rw [h]
  simp only [radialPoint, projIcc_of_mem _ hr] at h1
  exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h1))
    (congrArg Prod.snd h :)

/-- The map `ballMap` in the coordinates radius and point of the pillowcase. -/
def shell (r : ℝ) (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3) :=
  ballMap (radialPoint r (surjInv pillow_surjective q))

theorem shell_pillow (r : ℝ) (x : Circle × Circle) :
    shell r (pillow x) = ballMap (radialPoint r x) := by
  rw [shell]
  rcases (pillow_eq_iff _ _).1 (surjInv_eq pillow_surjective (pillow x)).symm with h | h
  · rw [h]
  · rw [h, ← flip_radialPoint]
    exact ((ballMap_eq_iff _ _).2 (Or.inr rfl)).symm

theorem continuous_shell : Continuous (uncurry shell) := by
  refine isQuotientMap_prod_pillow.continuous_iff.2 ?_
  exact (continuous_ballMap.comp continuous_radialPoint).congr fun x =>
    (shell_pillow x.1 x.2).symm

theorem shell_one (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    shell 1 q = (q : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨x, rfl⟩ := pillow_surjective q
  rw [shell_pillow, ← ballMap_boundary]
  congr 1
  exact Prod.ext (Subtype.ext (by simp [radialPoint, boundary])) rfl

theorem shell_eq_shell {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    {q q' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : shell r q = shell r' q') :
    r = r' ∧ (r ≠ 0 → q = q') := by
  obtain ⟨x, rfl⟩ := pillow_surjective q
  obtain ⟨y, rfl⟩ := pillow_surjective q'
  rw [shell_pillow, shell_pillow, ballMap_eq_iff] at h
  have hrr : r = r' := by
    rcases h with h | h <;>
      simpa [flip_radialPoint, norm_radialPoint hr, norm_radialPoint hr', eq_comm] using
        congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => ‖(z.1 : ℂ)‖) h
  subst hrr
  refine ⟨rfl, fun h0 => (pillow_eq_iff _ _).2 ?_⟩
  rw [flip_radialPoint] at h
  exact h.imp (fun h => radialPoint_injective hr h0 h) fun h => radialPoint_injective hr h0 h

theorem exists_radialPoint_eq (x : closedBall (0 : ℂ) 1 × Circle) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ t, radialPoint r t = x :=
  ⟨_, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 x.1.2⟩, _, radialPoint_radialAngle x⟩

theorem isQuotientMap_radialPoint : Topology.IsQuotientMap
    fun p : Icc (0 : ℝ) 1 × (Circle × Circle) => radialPoint p.1 p.2 := by
  have hcont := continuous_radialPoint.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
      Continuous fun p : Icc (0 : ℝ) 1 × (Circle × Circle) => ((p.1 : ℝ), p.2))
  refine hcont.isClosedMap.isQuotientMap hcont fun x => ?_
  obtain ⟨r, hr, t, rfl⟩ := exists_radialPoint_eq x
  exact ⟨(⟨r, hr⟩, t), rfl⟩

/-- The map `ballMap` with the pillowcase turned by `K r` at the radius `r`. -/
def turned
    (K : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : closedBall (0 : ℂ) 1 × Circle) : EuclideanSpace ℝ (Fin 3) :=
  shell ‖(x.1 : ℂ)‖ (K ‖(x.1 : ℂ)‖ (pillow (radialAngle x)))

section Turned

variable
  {K : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  (h0 : K 0 = id)
include h0

theorem turned_radialPoint {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : Circle × Circle) :
    turned K (radialPoint r x) = shell r (K r (pillow x)) := by
  simp only [turned, norm_radialPoint hr]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [h0, id_eq, shell_pillow]
    rw [radialPoint_zero x, radialPoint_zero (radialAngle _)]
    rfl
  · have hx := radialPoint_radialAngle (radialPoint r x)
    rw [norm_radialPoint hr] at hx
    rw [radialPoint_injective hr hr0 hx]

theorem continuous_turned (hK : Continuous (uncurry K)) : Continuous (turned K) := by
  refine isQuotientMap_radialPoint.continuous_iff.2 ?_
  refine (continuous_shell.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_pillow.comp continuous_snd))))).congr fun p => ?_
  exact (turned_radialPoint h0 p.1.2 p.2).symm

theorem turned_eq_iff (hb : ∀ r, Bijective (K r)) (x y : closedBall (0 : ℂ) 1 × Circle) :
    turned K x = turned K y ↔ y = x ∨ y = flip x := by
  obtain ⟨r, hr, s, rfl⟩ := exists_radialPoint_eq x
  obtain ⟨r', hr', t, rfl⟩ := exists_radialPoint_eq y
  constructor
  · intro h
    rw [turned_radialPoint h0 hr, turned_radialPoint h0 hr'] at h
    obtain ⟨hrr, hq⟩ := shell_eq_shell hr hr' h
    subst hrr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [h0, id_eq, shell_pillow] at h
      exact (ballMap_eq_iff _ _).1 h
    · rw [flip_radialPoint]
      exact ((pillow_eq_iff _ _).1 ((hb _).1 (hq hr0))).imp (congrArg _) (congrArg _)
  · rintro (h | h)
    · rw [h]
    · rw [h, flip_radialPoint, turned_radialPoint h0 hr, turned_radialPoint h0 hr,
        (pillow_eq_iff s _).2 (Or.inr rfl)]

theorem exists_turned_eq (hb : ∀ r, Bijective (K r)) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ ≤ 1) : ∃ x, turned K x = q := by
  obtain ⟨x, rfl⟩ := exists_ballMap_eq hq
  obtain ⟨r, hr, t, rfl⟩ := exists_radialPoint_eq x
  obtain ⟨p, hp⟩ := (hb r).2 (pillow t)
  obtain ⟨u, rfl⟩ := pillow_surjective p
  exact ⟨radialPoint r u, by rw [turned_radialPoint h0 hr, hp, shell_pillow]⟩

omit h0 in
theorem norm_turned_eq_one_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖turned K x‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1 := by
  rw [turned, shell, norm_ballMap_eq_one_iff,
    norm_radialPoint ⟨norm_nonneg _, mem_closedBall_zero_iff.1 x.1.2⟩]

theorem turned_eq_ballMap (hc : ∀ r, ∀ e ∈ corners, K r e = e)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : flip x = x) : turned K x = ballMap x := by
  obtain ⟨r, hr, t, rfl⟩ := exists_radialPoint_eq x
  rw [turned_radialPoint h0 hr, ← shell_pillow]
  by_cases hr0 : r = 0
  · subst hr0
    rw [h0, id_eq]
  · rw [flip_radialPoint] at hx
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (radialPoint_injective hr hr0 hx)
    rw [hc _ _ ((pillow_mem_corners_iff t).2
      ⟨by rw [sq]; exact inv_eq_iff_mul_eq_one.1 h1, by rw [sq]; exact inv_eq_iff_mul_eq_one.1 h2⟩)]

end Turned

/-- A map of the sphere isotopic to the identity relative to the corners is the boundary value of
a ball cover, after the pillowcase map. -/
theorem exists_isBallCover
    {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hg : IsEndIsotopic id g) : ∃ Φ, IsBallCover Φ (g ∘ pillow) := by
  obtain ⟨H, hH, hb, h0, h1, hc⟩ := hg
  -- the isotopy takes place in the outer half of the radius
  set K : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun r => H (max 0 (2 * r - 1)) with hK
  have hK0 : K 0 = id := by rw [hK]; norm_num [h0]
  have hKc : Continuous (uncurry K) :=
    hH.comp ((Continuous.comp (by fun_prop : Continuous fun r : ℝ => max 0 (2 * r - 1))
      continuous_fst).prodMk continuous_snd)
  have hKb : ∀ r, Bijective (K r) := fun r => hb _
  refine ⟨turned K, continuous_turned hK0 hKc, turned_eq_iff hK0 hKb, fun x => norm_ballMap_le _,
    fun q hq => exists_turned_eq hK0 hKb hq, norm_turned_eq_one_iff, fun a b => ?_, ?_⟩
  · have hb' : boundary a b = radialPoint 1 (a, b) :=
      Prod.ext (Subtype.ext (by simp [radialPoint, boundary])) rfl
    rw [hb', turned_radialPoint hK0 (right_mem_Icc.2 zero_le_one), shell_one, hK]
    norm_num [h1]
  · rw [← ballMap_image_fixed]
    exact image_congr fun x hx => turned_eq_ballMap hK0 (fun r => hc _) hx

end Knot.TwoBridgeCover
