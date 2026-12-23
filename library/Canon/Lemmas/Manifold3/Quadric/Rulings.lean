/-
The two rulings of the affine quadric, and a product parametrisation at a point of the zero
section.
-/
import Canon.Lemmas.Manifold3.Quadric.RulingDeriv
import Canon.Lemmas.Manifold3.Quadric.RulingBound
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.TorusCubeCycle

/-!
# The two rulings of the quadric

The complex affine quadric `z₀² + z₁² + z₂² = 1` contains two families of complex lines, and
the directions of the two lines through the point `a + i b` are the unit vectors
`(± a - a × b) / |a|²` of `ℝ³`. This gives an injective continuous map `ψ` of the part
`|b| < 1/4` of the quadric (`Manifold3.Quadric.Space`) into the product of two spheres, under
which the zero section `b = 0` is the antidiagonal. Near the point `(e₃, 0)` the inverse of `ψ`,
composed with parametrisations of neighbourhoods of the two poles, is a parametrisation of the
quadric by a neighbourhood of the barycentre `(4/5, 3/5, 2/5, 1/5)` of a simplex of the unit
cube of `ℝ⁴`, whose derivative in the chart of the quadric reverses orientation.  Of the two
parametrisations of the sphere the northern one preserves the standard orientation and the
southern one reverses it.

## Main results

* `Manifold3.Quadric.rulings`: the map `ψ` of the two rulings, with
  `Manifold3.Quadric.rulings_injective`, `Manifold3.Quadric.rulings_snd_eq_neg_iff` and
  `Manifold3.Quadric.rulings_basePoint`.
* `Manifold3.Quadric.rulingPoint`: the point of the quadric with rulings `northParam (q₀, q₁)`
  and `southParam (q₂, q₃)`, on the ball of radius `2` around the barycentre.
* `Manifold3.Quadric.preservesAt_northParam`, `Manifold3.Quadric.preservesAt_southParam`: the
  orientation behaviour of the two parametrisations at their centres.
* `Manifold3.Quadric.exists_rulings`: the statement that collects these properties.
-/

open Metric
open scoped Manifold Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-- The point `(e₃, 0)` of the zero section of the quadric. -/
def basePoint : Space :=
  Space.mk (EuclideanSpace.single 2 1, 0) (by
    refine ⟨by simp, ?_, by simp⟩
    simp)

/-! ### The map of the two rulings -/

/-- A map to `ℝ³` whose three coordinates are continuous on a set is continuous on it. -/
theorem continuousOn_vec_three {X : Type*} [TopologicalSpace X] {f0 f1 f2 : X → ℝ} {s : Set X}
    (h0 : ContinuousOn f0 s) (h1 : ContinuousOn f1 s) (h2 : ContinuousOn f2 s) :
    ContinuousOn (fun x => (!₂[f0 x, f1 x, f2 x] : EuclideanSpace ℝ (Fin 3))) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  exacts [h0, h1, h2]

/-- The first ruling is continuous on the quadric. -/
theorem continuous_rulingFst_val : Continuous fun x : Space => rulingFst x.val := by
  have h0 : ∀ i : Fin 3, Continuous fun x : Space => x.val.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp Space.continuous_val)
  have h1 : ∀ i : Fin 3, Continuous fun x : Space => x.val.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp Space.continuous_val)
  have hn : Continuous fun x : Space => x.val.1 0 ^ 2 + x.val.1 1 ^ 2 + x.val.1 2 ^ 2 :=
    (((h0 0).pow 2).add ((h0 1).pow 2)).add ((h0 2).pow 2)
  have hd : ∀ x : Space, x.val.1 0 ^ 2 + x.val.1 1 ^ 2 + x.val.1 2 ^ 2 ≠ 0 := fun x =>
    sq_add_ne_zero x.val_mem
  rw [← continuousOn_univ]
  exact continuousOn_vec_three
    (((h0 0).sub (((h0 1).mul (h1 2)).sub ((h0 2).mul (h1 1)))).div hn hd).continuousOn
    (((h0 1).sub (((h0 2).mul (h1 0)).sub ((h0 0).mul (h1 2)))).div hn hd).continuousOn
    (((h0 2).sub (((h0 0).mul (h1 1)).sub ((h0 1).mul (h1 0)))).div hn hd).continuousOn

/-- The second ruling is continuous on the quadric. -/
theorem continuous_rulingSnd_val : Continuous fun x : Space => rulingSnd x.val := by
  have h0 : ∀ i : Fin 3, Continuous fun x : Space => x.val.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp Space.continuous_val)
  have h1 : ∀ i : Fin 3, Continuous fun x : Space => x.val.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp Space.continuous_val)
  have hn : Continuous fun x : Space => x.val.1 0 ^ 2 + x.val.1 1 ^ 2 + x.val.1 2 ^ 2 :=
    (((h0 0).pow 2).add ((h0 1).pow 2)).add ((h0 2).pow 2)
  have hd : ∀ x : Space, x.val.1 0 ^ 2 + x.val.1 1 ^ 2 + x.val.1 2 ^ 2 ≠ 0 := fun x =>
    sq_add_ne_zero x.val_mem
  rw [← continuousOn_univ]
  exact continuousOn_vec_three
    (((h0 0).neg.sub (((h0 1).mul (h1 2)).sub ((h0 2).mul (h1 1)))).div hn hd).continuousOn
    (((h0 1).neg.sub (((h0 2).mul (h1 0)).sub ((h0 0).mul (h1 2)))).div hn hd).continuousOn
    (((h0 2).neg.sub (((h0 0).mul (h1 1)).sub ((h0 1).mul (h1 0)))).div hn hd).continuousOn

/-- The two rulings of the quadric: the point `(a, b)` goes to the pair of the unit vectors
`(a - a × b) / |a|²` and `(-a - a × b) / |a|²`. -/
def rulings : C(Space, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := (⟨rulingFst x.val, rulingFst_mem_sphere x.val_mem⟩,
    ⟨rulingSnd x.val, rulingSnd_mem_sphere x.val_mem⟩)
  continuous_toFun := (continuous_rulingFst_val.subtype_mk _).prodMk
    (continuous_rulingSnd_val.subtype_mk _)

/-- The first component of the map of the rulings. -/
theorem rulings_fst (x : Space) :
    ((rulings x).1 : EuclideanSpace ℝ (Fin 3)) = rulingFst x.val := rfl

/-- The second component of the map of the rulings. -/
theorem rulings_snd (x : Space) :
    ((rulings x).2 : EuclideanSpace ℝ (Fin 3)) = rulingSnd x.val := rfl

/-- The map of the two rulings is injective. -/
theorem rulings_injective : Function.Injective rulings := by
  intro x x' h
  apply Space.val_injective
  rw [← rulingInv_rulingFst_rulingSnd x.val_mem, ← rulingInv_rulingFst_rulingSnd x'.val_mem,
    ← rulings_fst, ← rulings_snd, ← rulings_fst, ← rulings_snd, h]

/-- The two rulings of a point are opposite exactly on the zero section. -/
theorem rulings_snd_eq_neg_iff (x : Space) :
    ((rulings x).2 : EuclideanSpace ℝ (Fin 3)) = -((rulings x).1 : EuclideanSpace ℝ (Fin 3)) ↔
      x.val.2 = 0 := by
  have hn := sq_add_ne_zero x.val_mem
  obtain ⟨h1, -, -⟩ := x.val_mem
  rw [rulings_fst, rulings_snd]
  constructor
  · intro h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [PiLp.neg_apply] at e0 e1 e2
    rw [(rulingSnd_apply _).1, (rulingFst_apply _).1, ← neg_div, div_left_inj' hn] at e0
    rw [(rulingSnd_apply _).2.1, (rulingFst_apply _).2.1, ← neg_div, div_left_inj' hn] at e1
    rw [(rulingSnd_apply _).2.2, (rulingFst_apply _).2.2, ← neg_div, div_left_inj' hn] at e2
    have c0 : x.val.1 1 * x.val.2 2 - x.val.1 2 * x.val.2 1 = 0 := by linarith
    have c1 : x.val.1 2 * x.val.2 0 - x.val.1 0 * x.val.2 2 = 0 := by linarith
    have c2 : x.val.1 0 * x.val.2 1 - x.val.1 1 * x.val.2 0 = 0 := by linarith
    have hb : (x.val.1 0 ^ 2 + x.val.1 1 ^ 2 + x.val.1 2 ^ 2) *
        (x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2) = 0 := by
      linear_combination (x.val.1 1 * x.val.2 2 - x.val.1 2 * x.val.2 1) * c0 +
        (x.val.1 2 * x.val.2 0 - x.val.1 0 * x.val.2 2) * c1 +
        (x.val.1 0 * x.val.2 1 - x.val.1 1 * x.val.2 0) * c2 +
        (x.val.1 0 * x.val.2 0 + x.val.1 1 * x.val.2 1 + x.val.1 2 * x.val.2 2) * h1
    have hb' := (mul_eq_zero.1 hb).resolve_left hn
    refine ext_three ?_ ?_ ?_
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by
        nlinarith [sq_nonneg (x.val.2 0), sq_nonneg (x.val.2 1), sq_nonneg (x.val.2 2)])
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by
        nlinarith [sq_nonneg (x.val.2 0), sq_nonneg (x.val.2 1), sq_nonneg (x.val.2 2)])
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by
        nlinarith [sq_nonneg (x.val.2 0), sq_nonneg (x.val.2 1), sq_nonneg (x.val.2 2)])
  · intro h
    have b0 : x.val.2 0 = 0 := by rw [h]; rfl
    have b1 : x.val.2 1 = 0 := by rw [h]; rfl
    have b2 : x.val.2 2 = 0 := by rw [h]; rfl
    refine ext_three ?_ ?_ ?_
    · rw [PiLp.neg_apply, (rulingSnd_apply _).1, (rulingFst_apply _).1, b1, b2]
      ring
    · rw [PiLp.neg_apply, (rulingSnd_apply _).2.1, (rulingFst_apply _).2.1, b0, b2]
      ring
    · rw [PiLp.neg_apply, (rulingSnd_apply _).2.2, (rulingFst_apply _).2.2, b0, b1]
      ring

/-- On the zero section the first ruling is the point of the sphere. -/
theorem rulings_fst_of_eq_zero {x : Space} (h : x.val.2 = 0) :
    ((rulings x).1 : EuclideanSpace ℝ (Fin 3)) = x.val.1 := by
  have b : ∀ i, x.val.2 i = 0 := fun i => by rw [h]; rfl
  obtain ⟨-, ha, -⟩ := x.val_mem
  rw [b, b, b] at ha
  norm_num at ha
  rw [rulings_fst]
  refine ext_three ?_ ?_ ?_
  · rw [(rulingFst_apply _).1, b, b, ha]
    ring
  · rw [(rulingFst_apply _).2.1, b, b, ha]
    ring
  · rw [(rulingFst_apply _).2.2, b, b, ha]
    ring

/-- The pair of the base point. -/
theorem basePoint_val : basePoint.val = (EuclideanSpace.single 2 1, 0) := rfl

/-- The rulings of the base point are the north pole and the south pole. -/
theorem rulings_basePoint : rulings basePoint = (northPole, southPole) := by
  refine Prod.ext (Subtype.ext (ext_three ?_ ?_ ?_)) (Subtype.ext (ext_three ?_ ?_ ?_))
  · simp [rulings_fst, (rulingFst_apply _).1, basePoint_val, northPole]
  · simp [rulings_fst, (rulingFst_apply _).2.1, basePoint_val, northPole]
  · simp [rulings_fst, (rulingFst_apply _).2.2, basePoint_val, northPole]
  · simp [rulings_snd, (rulingSnd_apply _).1, basePoint_val, southPole]
  · simp [rulings_snd, (rulingSnd_apply _).2.1, basePoint_val, southPole]
  · simp [rulings_snd, (rulingSnd_apply _).2.2, basePoint_val, southPole]

/-! ### The product parametrisation at the base point -/

/-- The inverse of the rulings is continuous where the scalar product of the two vectors is not
one. -/
theorem continuousOn_rulingInv :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => rulingInv p.1 p.2)
      {p | 1 - (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) ≠ 0} := by
  have h0 : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  have h1 : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hs : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      1 - (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) :=
    continuous_const.sub ((((h0 0).mul (h1 0)).add ((h0 1).mul (h1 1))).add ((h0 2).mul (h1 2)))
  have hd : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      1 - (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) ≠ 0},
      1 - (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) ≠ 0 := fun p hp => hp
  exact (continuousOn_vec_three
      (((h0 0).sub (h1 0)).continuousOn.div hs.continuousOn hd)
      (((h0 1).sub (h1 1)).continuousOn.div hs.continuousOn hd)
      (((h0 2).sub (h1 2)).continuousOn.div hs.continuousOn hd)).prodMk
    (continuousOn_vec_three
      ((((h0 1).mul (h1 2)).sub ((h0 2).mul (h1 1))).continuousOn.div hs.continuousOn hd)
      ((((h0 2).mul (h1 0)).sub ((h0 0).mul (h1 2))).continuousOn.div hs.continuousOn hd)
      ((((h0 0).mul (h1 1)).sub ((h0 1).mul (h1 0))).continuousOn.div hs.continuousOn hd))

/-- The pair of the unit vectors `northParam (q 0, q 1)` and `southParam (q 2, q 3)` depends
continuously on the point `q` of `ℝ⁴`. -/
theorem continuous_poleParam_pair :
    Continuous fun q : EuclideanSpace ℝ (Fin 4) =>
      (((northParam !₂[q 0, q 1] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)),
        ((southParam !₂[q 2, q 3] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))) := by
  have h : ∀ i j : Fin 4, Continuous fun q : EuclideanSpace ℝ (Fin 4) =>
      (!₂[q i, q j] : EuclideanSpace ℝ (Fin 2)) := fun i j => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    exacts [(EuclideanSpace.proj i).continuous, (EuclideanSpace.proj j).continuous]
  exact (continuous_subtype_val.comp (northParam.continuous.comp (h 0 1))).prodMk
    (continuous_subtype_val.comp (southParam.continuous.comp (h 2 3)))

/-- The coordinates of the barycentre of the simplex of the identity of the cube of `ℝ⁴`. -/
theorem cubeCentre_four_apply :
    Manifold.FlatTorus.cubeCentre 4 0 = 4 / 5 ∧ Manifold.FlatTorus.cubeCentre 4 1 = 3 / 5 ∧
      Manifold.FlatTorus.cubeCentre 4 2 = 2 / 5 ∧ Manifold.FlatTorus.cubeCentre 4 3 = 1 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Manifold.FlatTorus.cubeCentre_apply] <;> norm_num

/-- The points of the ball of radius `2` around the barycentre, in coordinates. -/
theorem sq_add_lt_of_mem_ball {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ ball (Manifold.FlatTorus.cubeCentre 4) 2) :
    (q 0 - 4 / 5) ^ 2 + (q 1 - 3 / 5) ^ 2 + (q 2 - 2 / 5) ^ 2 + (q 3 - 1 / 5) ^ 2 < 4 := by
  have h := mem_ball.1 hq
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' two_pos, Fin.sum_univ_four,
    cubeCentre_four_apply.1, cubeCentre_four_apply.2.1, cubeCentre_four_apply.2.2.1,
    cubeCentre_four_apply.2.2.2] at h
  simp only [Real.dist_eq, sq_abs] at h
  linarith

/-- On the ball of radius `2` around the barycentre, the pair with rulings
`northParam (q 0, q 1)` and `southParam (q 2, q 3)` lies in the region. -/
theorem rulingInv_poleParam_mem_region {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ ball (Manifold.FlatTorus.cubeCentre 4) 2) :
    rulingInv (northParam !₂[q 0, q 1] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (southParam !₂[q 2, q 3] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ region :=
  rulingInv_mem_region (sq_add_of_mem_sphere _) (sq_add_of_mem_sphere _)
    (northParam_mul_southParam_lt (sq_add_lt_of_mem_ball hq))

open scoped Classical in
/-- The point of the quadric whose two rulings are `northParam (q 0, q 1)` and
`southParam (q 2, q 3)`, where the pair with these rulings lies in the region, and the base point
elsewhere. -/
def rulingPoint (q : EuclideanSpace ℝ (Fin 4)) : Space :=
  if h : rulingInv (northParam !₂[q 0, q 1] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (southParam !₂[q 2, q 3] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ region then
    Space.mk _ h
  else basePoint

/-- The pair of `rulingPoint q` on the ball of radius `2` around the barycentre. -/
theorem rulingPoint_val {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ ball (Manifold.FlatTorus.cubeCentre 4) 2) :
    (rulingPoint q).val =
      rulingInv (northParam !₂[q 0, q 1] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (southParam !₂[q 2, q 3] : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [rulingPoint, dif_pos (rulingInv_poleParam_mem_region hq), Space.val_mk]

/-- The rulings of `rulingPoint q` on the ball of radius `2` around the barycentre. -/
theorem rulings_rulingPoint {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ ball (Manifold.FlatTorus.cubeCentre 4) 2) :
    rulings (rulingPoint q) = (northParam !₂[q 0, q 1], southParam !₂[q 2, q 3]) := by
  have hs := (northParam_mul_southParam_lt (sq_add_lt_of_mem_ball hq)).trans (by norm_num :
    (-(15 / 17) : ℝ) < 1)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [rulings_fst, rulingPoint_val hq]
    exact rulingFst_rulingInv (sq_add_of_mem_sphere _) (sq_add_of_mem_sphere _)
      (sub_pos.2 hs).ne'
  · rw [rulings_snd, rulingPoint_val hq]
    exact rulingSnd_rulingInv (sq_add_of_mem_sphere _) (sq_add_of_mem_sphere _)
      (sub_pos.2 hs).ne'

/-- `rulingPoint` is continuous on the ball of radius `2` around the barycentre. -/
theorem continuousOn_rulingPoint :
    ContinuousOn rulingPoint (ball (Manifold.FlatTorus.cubeCentre 4) 2) := by
  refine Space.isEmbedding_val.continuousOn_iff.2
    ((continuousOn_rulingInv.comp continuous_poleParam_pair.continuousOn fun q hq => ?_).congr
      fun q hq => rulingPoint_val hq)
  exact (sub_pos.2 ((northParam_mul_southParam_lt (sq_add_lt_of_mem_ball hq)).trans
    (by norm_num : (-(15 / 17) : ℝ) < 1))).ne'

/-- `rulingPoint` takes the barycentre to the base point. -/
theorem rulingPoint_cubeCentre : rulingPoint (Manifold.FlatTorus.cubeCentre 4) = basePoint := by
  apply rulings_injective
  rw [rulings_rulingPoint (mem_ball_self two_pos), rulings_basePoint, cubeCentre_four_apply.1,
    cubeCentre_four_apply.2.1, cubeCentre_four_apply.2.2.1, cubeCentre_four_apply.2.2.2,
    northParam_centre, southParam_centre]

/-- On the ball of radius `2` around the barycentre, `rulingPoint` takes the base point as a
value at the barycentre only. -/
theorem eq_cubeCentre_of_rulingPoint_eq {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ ball (Manifold.FlatTorus.cubeCentre 4) 2) (h : rulingPoint q = basePoint) :
    q = Manifold.FlatTorus.cubeCentre 4 := by
  have h1 := rulings_rulingPoint hq
  rw [h, rulings_basePoint] at h1
  have hu := eq_of_northParam_eq_northPole (congrArg Prod.fst h1).symm
  have hv := eq_of_southParam_eq_southPole (congrArg Prod.snd h1).symm
  have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hu
  have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hu
  have e2 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hv
  have e3 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hv
  ext i
  fin_cases i
  · exact e0.trans cubeCentre_four_apply.1.symm
  · exact e1.trans cubeCentre_four_apply.2.1.symm
  · exact e2.trans cubeCentre_four_apply.2.2.1.symm
  · exact e3.trans cubeCentre_four_apply.2.2.2.symm

/-- The simplices of the unit cube of `ℝ⁴` lie in the ball of radius `2` around the
barycentre. -/
theorem affine_cubeVertex_mem_ball (π : Equiv.Perm (Fin 4)) (t : stdSimplex ℝ (Fin 5)) :
    SingularSimplex.affine (Manifold.FlatTorus.cubeVertex π) t ∈
      ball (Manifold.FlatTorus.cubeCentre 4) 2 := by
  have h : ∀ j : Fin 4, (SingularSimplex.affine (Manifold.FlatTorus.cubeVertex π) t j -
      Manifold.FlatTorus.cubeCentre 4 j) ^ 2 < 1 := fun j => by
    have h0 : 0 ≤ SingularSimplex.affine (Manifold.FlatTorus.cubeVertex π) t j := by
      rw [Manifold.FlatTorus.affine_cubeVertex_apply]
      exact Manifold.FlatTorus.tailSum_nonneg t.2.1 _
    have h1 : SingularSimplex.affine (Manifold.FlatTorus.cubeVertex π) t j ≤ 1 := by
      rw [Manifold.FlatTorus.affine_cubeVertex_apply]
      exact (Manifold.FlatTorus.tailSum_le_sum t.2.1 _).trans_eq t.2.2
    have h2 := Manifold.FlatTorus.cubeCentre_pos (d := 4) j
    have h3 := Manifold.FlatTorus.cubeCentre_lt_one (d := 4) j
    nlinarith
  rw [mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' two_pos, Fin.sum_univ_four]
  simp only [Real.dist_eq, sq_abs]
  linarith [h 0, h 1, h 2, h 3]

/-- The parametrisation near a pole is differentiable as a map to the sphere. -/
theorem mdifferentiableAt_poleParam (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    (u : EuclideanSpace ℝ (Fin 2)) : MDifferentiableAt (𝓡 2) (𝓡 2) (poleParam c s hs) u := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv : ContDiff ℝ 1 (poleVec c s) := by
    unfold poleVec
    fun_prop
  have h : ContDiff ℝ 1 fun u => (poleParam c s hs u : EuclideanSpace ℝ (Fin 3)) :=
    ((hv.norm ℝ fun u => norm_pos_iff.1 (norm_poleVec_pos c hs u)).inv
      fun u => (norm_poleVec_pos c hs u).ne').smul hv
  exact ((ContMDiff.codRestrict_sphere h.contMDiff fun u => (poleParam c s hs u).2) u
    ).mdifferentiableAt one_ne_zero

/-- The parametrisation near the pole `(0, 0, s)` preserves the standard orientations at its
centre exactly when `s` is positive: its partial derivatives there are `e₀ / 16` and
`e₁ / 16`. -/
theorem preservesAt_poleParam_iff (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
      (poleParam c s hs) c ↔ 0 < s := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => (u i - c i) / 16)
      ((1 / 16 : ℝ) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) c := fun i => by
    have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := c)
      |>.sub_const (c i)).mul_const (1 / 16 : ℝ)
    simpa [div_eq_mul_inv] using h
  have hr := hasFDerivAt_inv_sqrt_one_add (hp 0) (hp 1) (by simp) (by simp)
  have hval : HasFDerivAt (fun u => (poleParam c s hs u : EuclideanSpace ℝ (Fin 3)))
      ((1 / 16 : ℝ) • equatorIncl) c := by
    have hv : HasFDerivAt (poleVec c s) ((1 / 16 : ℝ) • equatorIncl) c := by
      unfold poleVec
      exact (((equatorIncl.hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)).const_smul
        (1 / 16 : ℝ)).add_const _).congr_fderiv (by simp)
    have he : (fun u => (poleParam c s hs u : EuclideanSpace ℝ (Fin 3))) = fun u =>
        (Real.sqrt (1 + ((u 0 - c 0) / 16) ^ 2 + ((u 1 - c 1) / 16) ^ 2))⁻¹ • poleVec c s u := by
      funext u
      rw [poleParam_val, norm_poleVec, hs]
    rw [he]
    exact (hr.fun_smul hv).congr_fderiv (by simp)
  have hcons : ∀ (x : EuclideanSpace ℝ (Fin 3)) (f : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      (Fin.cons x f : Fin 3 → EuclideanSpace ℝ (Fin 3)) = ![x, f 0, f 1] := fun x f => by
    funext i
    fin_cases i <;> rfl
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2 (mdifferentiableAt_poleParam c hs c),
    hval.fderiv, poleParam_self, hcons, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, equatorIncl_apply]

/-- The parametrisation near the north pole preserves orientation at its centre. -/
theorem preservesAt_northParam :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
      northParam !₂[4 / 5, 3 / 5] :=
  (preservesAt_poleParam_iff _ (one_pow 2)).2 one_pos

/-- The parametrisation near the south pole reverses orientation at its centre. -/
theorem preservesAt_southParam :
    (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.sphereOrientation 2)
      southParam !₂[2 / 5, 1 / 5] := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_extChartAt_southParam
  have hd : HasMFDerivAt (𝓡 2) (𝓡 2) southParam !₂[2 / 5, 1 / 5]
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨southParam.continuous.continuousAt, ?_⟩
    rw [writtenInExtChartAt, southParam_centre]
    simp [Function.comp_def, chartAt_self_eq] at hL ⊢
    exact hL.hasFDerivWithinAt
  refine (Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2)
    (Manifold.sphereOrientation 2) ?_).resolve_left fun h => ?_
  · rw [hd.mfderiv]
    exact L.bijective
  · have := (preservesAt_poleParam_iff _ _).1 h
    linarith

/-- The derivative at the barycentre of the chart map of the quadric composed with `rulingPoint`
is `rulingDerivEquiv`. -/
theorem hasFDerivAt_chartMap_rulingPoint :
    HasFDerivAt (fun q => (chartMap (rulingPoint q)).val)
      (rulingDerivEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (Manifold.FlatTorus.cubeCentre 4) := by
  have hL := hasFDerivAt_flatMap_rulingInv
  have hc : Manifold.FlatTorus.cubeCentre 4 = !₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] := by
    ext i
    fin_cases i
    exacts [cubeCentre_four_apply.1, cubeCentre_four_apply.2.1, cubeCentre_four_apply.2.2.1,
      cubeCentre_four_apply.2.2.2]
  rw [← hc] at hL
  refine (hL.add_const (EuclideanSpace.single 0 4)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds _ two_pos] with q hq
  rw [chartMap_val, rulingPoint_val hq]

/-- **The two rulings of the quadric.** -/
theorem exists_rulings :
    ∃ ψ : C(Space, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Function.Injective ψ ∧
      (∀ x : Space, ((ψ x).2 : EuclideanSpace ℝ (Fin 3)) = -((ψ x).1 : EuclideanSpace ℝ (Fin 3)) ↔
        x.val.2 = 0) ∧
      (∀ x : Space, x.val.2 = 0 → ((ψ x).1 : EuclideanSpace ℝ (Fin 3)) = x.val.1) ∧
      ψ basePoint = (northPole, southPole) ∧
      ∃ (g₁ g₂ : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (gX : EuclideanSpace ℝ (Fin 4) → Space) (D : Set (EuclideanSpace ℝ (Fin 4)))
        (L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
        (L₁ L₂ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
        D ∈ 𝓝 (Manifold.FlatTorus.cubeCentre 4) ∧
        (∀ (π : Equiv.Perm (Fin 4)) (t : stdSimplex ℝ (Fin 5)),
          SingularSimplex.affine (Manifold.FlatTorus.cubeVertex π) t ∈ D) ∧
        ContinuousOn gX D ∧
        gX (Manifold.FlatTorus.cubeCentre 4) = basePoint ∧
        (∀ q ∈ D, gX q = basePoint → q = Manifold.FlatTorus.cubeCentre 4) ∧
        (∀ q ∈ D, ψ (gX q) = (g₁ !₂[q 0, q 1], g₂ !₂[q 2, q 3])) ∧
        HasFDerivAt (fun q => (chartMap (gX q)).val)
          (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
          (Manifold.FlatTorus.cubeCentre 4) ∧
        LinearMap.det (L.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 ∧
        (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
          g₁ !₂[4 / 5, 3 / 5] ∧
        (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.sphereOrientation 2)
          g₂ !₂[2 / 5, 1 / 5] ∧
        g₁ !₂[4 / 5, 3 / 5] = northPole ∧ (∀ u, g₁ u = northPole → u = !₂[4 / 5, 3 / 5]) ∧
        g₂ !₂[2 / 5, 1 / 5] = southPole ∧ (∀ u, g₂ u = southPole → u = !₂[2 / 5, 1 / 5]) ∧
        HasFDerivAt (fun u => extChartAt (𝓡 2) northPole (g₁ u))
          (L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[4 / 5, 3 / 5] ∧
        HasFDerivAt (fun u => extChartAt (𝓡 2) southPole (g₂ u))
          (L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[2 / 5, 1 / 5] := by
  obtain ⟨L₁, hL₁⟩ := exists_hasFDerivAt_extChartAt_northParam
  obtain ⟨L₂, hL₂⟩ := exists_hasFDerivAt_extChartAt_southParam
  exact ⟨rulings, rulings_injective, rulings_snd_eq_neg_iff,
    fun _ h => rulings_fst_of_eq_zero h, rulings_basePoint, northParam, southParam, rulingPoint,
    ball (Manifold.FlatTorus.cubeCentre 4) 2, rulingDerivEquiv, L₁, L₂,
    ball_mem_nhds _ two_pos, affine_cubeVertex_mem_ball, continuousOn_rulingPoint,
    rulingPoint_cubeCentre, fun _ hq h => eq_cubeCentre_of_rulingPoint_eq hq h,
    fun _ hq => rulings_rulingPoint hq, hasFDerivAt_chartMap_rulingPoint, det_rulingDerivEquiv_neg,
    preservesAt_northParam, preservesAt_southParam, northParam_centre,
    fun _ h => eq_of_northParam_eq_northPole h, southParam_centre,
    fun _ h => eq_of_southParam_eq_southPole h, hL₁, hL₂⟩

end Quadric

end Manifold3
