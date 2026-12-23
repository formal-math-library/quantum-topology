import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.PairCorner
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Placing cancelling pairs in the four-ball

The coordinates `(y, z, v)` of a pair are placed in `ℝ⁴` by a logarithm of the radius and by
stereographic projection, scaled so that the rim of the bowl lies over the unit circle about
`(3m, 0, 0)`. Pairs over different circles then move disjoint sets of points.

## Main definitions

* `Canon.DottedModel.pairRadius`: the radius of the plateau;
* `Canon.DottedModel.place m`, `Canon.DottedModel.unplace m`: the coordinates of the `m`-th pair;
* `Canon.DottedModel.column`: the points the pair can move.

## Main results

* `Canon.DottedModel.place_unplace`, `Canon.DottedModel.unplace_place`: they are inverse;
* `Canon.DottedModel.eq_of_place_mem_column`: different pairs have disjoint columns.
-/

noncomputable section

open Set Filter Real Metric
open scoped ContDiff Topology

namespace Canon.DottedModel

open DottedBirth (Space rimRadius shiftWidth)

/-- The radius of the plateau, large against the width of the shift at its edge. -/
def pairRadius : ℝ := 8 * shiftWidth + 64

theorem shiftWidth_pos : 0 < shiftWidth := sqrt_pos.2 (exp_pos _)

theorem pairRadius_pos : 0 < pairRadius := by
  have := shiftWidth_pos
  unfold pairRadius; linarith

theorem shiftWidth_le : shiftWidth + 8 ≤ pairRadius := by
  have := shiftWidth_pos
  unfold pairRadius; linarith

/-- The radius of the rim. -/
def rim : ℝ := rimRadius pairRadius

theorem pairRadius_le_rim : pairRadius ≤ rim := DottedBirth.le_rimRadius _ pairRadius_pos

theorem rim_pos : 0 < rim := pairRadius_pos.trans_le pairRadius_le_rim

/-- The radial position of a pair: radius `1` at height `3`. -/
def spherePart (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) := (toSphereThree w).1

theorem norm_spherePart (w : EuclideanSpace ℝ (Fin 3)) : ‖spherePart w‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (toSphereThree w).2

theorem contDiff_spherePart : ContDiff ℝ ∞ spherePart := by
  refine contDiff_euclidean.2 fun i => ?_
  have hs : ∀ p : EuclideanSpace ℝ (Fin 3), sqLength p + 1 ≠ 0 := fun p =>
    (sqLength_add_one_pos p).ne'
  fin_cases i <;> simp [spherePart, toSphereThree, SphereThree.mk'] <;>
    refine ContDiff.div ?_ ?_ hs <;> (try simp only [sqLength]) <;> fun_prop

/-- The point of `ℝ³` over the normal and plane coordinates of the `m`-th pair. -/
def plane (m : ℕ) (z : ℝ) (v : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * (m : ℝ) + v.re / rim, v.im / rim, z / rim]

/-- The point of `ℝ⁴` with given coordinates in the `m`-th pair. -/
def place (m : ℕ) (p : Space) : EuclideanSpace ℝ (Fin 4) :=
  exp (p.1 - 3) • spherePart (plane m p.2.1 p.2.2)

/-- The coordinates in the `m`-th pair. -/
def unplace (m : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : Space :=
  (log ‖x‖ + 3, rim * (x 2 / (‖x‖ - x 3)),
    ⟨rim * (x 0 / (‖x‖ - x 3) - 3 * m), rim * (x 1 / (‖x‖ - x 3))⟩)

/-- The points with coordinates: all but the origin and the ray to the north pole. -/
def chartSet : Set (EuclideanSpace ℝ (Fin 4)) := {x | x 3 < ‖x‖}

theorem isOpen_chartSet : IsOpen chartSet := isOpen_lt (by fun_prop) continuous_norm

theorem norm_place (m : ℕ) (p : Space) : ‖place m p‖ = exp (p.1 - 3) := by
  rw [place, norm_smul, norm_spherePart, mul_one, norm_of_nonneg (exp_pos _).le]

theorem place_ne_zero (m : ℕ) (p : Space) : place m p ≠ 0 :=
  norm_pos_iff.1 ((norm_place m p).symm ▸ exp_pos _)

theorem spherePart_three_lt (w : EuclideanSpace ℝ (Fin 3)) : spherePart w 3 < 1 := by
  have := sqLength_add_one_pos w
  simp only [spherePart, toSphereThree, SphereThree.mk', PiLp.toLp_apply, Matrix.cons_val]
  rw [div_lt_one this]
  linarith

theorem place_mem_chartSet (m : ℕ) (p : Space) : place m p ∈ chartSet := by
  change place m p 3 < ‖place m p‖
  rw [norm_place, place, PiLp.smul_apply, smul_eq_mul]
  exact mul_lt_of_lt_one_right (exp_pos _) (spherePart_three_lt _)

theorem unplace_place (m : ℕ) (p : Space) : unplace m (place m p) = p := by
  have h := exp_pos (p.1 - 3)
  have hs : ∀ i, place m p i / (‖place m p‖ - place m p 3) =
      spherePart (plane m p.2.1 p.2.2) i / (1 - spherePart (plane m p.2.1 p.2.2) 3) := fun i => by
    rw [norm_place, place, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
  have ho : ofSphereThree (toSphereThree (plane m p.2.1 p.2.2)) = plane m p.2.1 p.2.2 :=
    ofSphereThree_toSphereThree _
  have he : ∀ i, ofSphereThree (toSphereThree (plane m p.2.1 p.2.2)) i = plane m p.2.1 p.2.2 i :=
    fun i => by rw [ho]
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have hr := rim_pos.ne'
  simp only [ofSphereThree, plane, PiLp.toLp_apply, Matrix.cons_val] at e0 e1 e2
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_))
  · simp [unplace, norm_place]
  · simp only [unplace, hs, spherePart, plane]
    rw [e2]
    field_simp
  · simp only [unplace, hs, spherePart, plane]
    rw [e0]
    field_simp
    ring
  · simp only [unplace, hs, spherePart, plane]
    rw [e1]
    field_simp

theorem place_unplace (m : ℕ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ chartSet) :
    place m (unplace m x) = x := by
  have hx0 : x ≠ 0 := fun h => by simp [chartSet, h] at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set u : SphereThree := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩ with hu
  have hu3 : u ≠ SphereThree.northPole := by
    rw [Ne, SphereThree.eq_northPole_iff]
    simp only [hu, PiLp.smul_apply, smul_eq_mul]
    intro h
    field_simp at h
    exact absurd h (ne_of_lt hx)
  have hpl : plane m (unplace m x).2.1 (unplace m x).2.2 = ofSphereThree u := by
    have hd : ‖x‖ - x 3 ≠ 0 := (sub_pos.2 hx).ne'
    have hr := rim_pos.ne'
    ext i
    fin_cases i <;>
      simp [plane, unplace, ofSphereThree, hu] <;> field_simp <;> ring
  rw [place, hpl, spherePart, toSphereThree_ofSphereThree hu3]
  simp [unplace, hu, exp_log hn, smul_smul, mul_inv_cancel₀ hn.ne']

theorem contDiff_place (m : ℕ) : ContDiff ℝ ∞ (place m) := by
  refine (contDiff_exp.comp (contDiff_fst.sub contDiff_const)).smul
    (contDiff_spherePart.comp (contDiff_euclidean.2 fun i => ?_))
  fin_cases i <;> simp [plane]
  · exact contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_snd.snd).div_const _)
  · exact (Complex.imCLM.contDiff.comp contDiff_snd.snd).div_const _
  · exact contDiff_snd.fst.div_const _

theorem contDiffAt_unplace (m : ℕ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ chartSet) :
    ContDiffAt ℝ ∞ (unplace m) x := by
  have hx0 : x ≠ 0 := fun h => by simp [chartSet, h] at hx
  have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖) x := contDiffAt_norm ℝ hx0
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) x :=
    fun i => by fun_prop
  have hq : ∀ i : Fin 4,
      ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i / (‖y‖ - y 3)) x :=
    fun i => (hc i).div (hn.sub (hc 3)) (sub_pos.2 hx).ne'
  exact ((hn.log (norm_ne_zero_iff.2 hx0)).add contDiffAt_const).prodMk
    ((contDiffAt_const.mul (hq 2)).prodMk
      ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
        (((contDiffAt_const (c := rim)).mul
            ((hq 0).sub (contDiffAt_const (c := 3 * (m : ℝ))))).prodMk
          ((contDiffAt_const (c := rim)).mul (hq 1)))).congr_of_eventuallyEq
        (.of_forall fun y => Complex.ext (by simp) (by simp))))

/-- The coordinates `(z, v)` of the points a pair can move. -/
def column : Set Space := {p | p.2.1 ^ 2 ≤ (shiftWidth + 3) ^ 2 ∧ ‖p.2.2‖ ≤ rim + shiftWidth + 8}

/-- Different pairs move different points. -/
theorem eq_of_place_mem_column {m n : ℕ} {p q : Space} (hp : p ∈ column) (hq : q ∈ column)
    (h : place m p = place n q) : m = n := by
  by_contra hne
  have hn : exp (p.1 - 3) = exp (q.1 - 3) := by rw [← norm_place m, ← norm_place n, h]
  have hw : plane m p.2.1 p.2.2 = plane n q.2.1 q.2.2 := by
    rw [place, place, hn] at h
    exact toSphereThree_injective (Subtype.ext (smul_right_injective _ (exp_pos _).ne' h))
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hw
  simp [plane] at h0
  have hr := rim_pos
  have hlt : ∀ u : Space, u ∈ column → |u.2.2.re / rim| < 3 / 2 := fun u hu => by
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    refine ((Complex.abs_re_le_norm _).trans hu.2).trans_lt ?_
    have := pairRadius_le_rim
    simp only [pairRadius] at this
    linarith [shiftWidth_pos]
  obtain ⟨h1, h2⟩ := abs_lt.1 (hlt p hp)
  obtain ⟨h3, h4⟩ := abs_lt.1 (hlt q hq)
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt' <;>
  · have : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne : (m : ℤ) ≠ n))
    rcases abs_cases ((m : ℝ) - n) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

end Canon.DottedModel

end
