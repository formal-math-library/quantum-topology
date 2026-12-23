/-
Isotopies of the closed triangle with straight boundary values.
-/
import Canon.Lemmas.Topology.BallBoundaryIsotopy
import Canon.Lemmas.Topology.SimplexToClosedBallBijective
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases

/-!
# Isotopies of the closed triangle with straight boundary values

A homeomorphism `ψ` of the closed triangle `stdSimplex ℝ (Fin 3)` that maps every side into
itself is isotopic to the identity through homeomorphisms which, on the boundary of the triangle,
are the straight-line interpolations `x ↦ (1 - s) x + s ψ x`.

On a side the homeomorphism is an increasing bijection of a segment fixing its two ends, so the
interpolations are increasing bijections of the side as well; the family they form on the
boundary is extended to the triangle by `Homeomorph.exists_isotopy_of_boundary_family`.

The point of the prescribed boundary values is that they depend only on the affine structure of
each side: isotopies of this kind on several triangles can be glued along affine identifications
of their sides.

## Main statement

* `Homeomorph.exists_isotopy_stdSimplex_of_side`
-/

open Set Topology unitInterval

namespace Homeomorph

namespace TriangleBoundary

/-- The three coordinates of a point of the triangle add up to one, in cyclic form. -/
theorem sum_cyclic (x : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    x.1 i + x.1 (i + 1) + x.1 (i + 2) = 1 := by
  have h := x.2.2
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp <;> linarith

/-- Every index is one of `i`, `i + 1`, `i + 2`. -/
theorem eq_or_eq_or_eq (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Two points of the triangle with the same coordinates at `i` and `i + 2` are equal. -/
theorem ext_of_eq {x y : stdSimplex ℝ (Fin 3)} (i : Fin 3) (h0 : x.1 i = y.1 i)
    (h2 : x.1 (i + 2) = y.1 (i + 2)) : x = y := by
  have hx := sum_cyclic x i
  have hy := sum_cyclic y i
  apply Subtype.ext
  funext j
  rcases eq_or_eq_or_eq i j with rfl | rfl | rfl
  · exact h0
  · linarith
  · exact h2

/-- The point at parameter `t` of the side of the triangle opposite to the vertex `i`: its
coordinates at `i`, `i + 1`, `i + 2` are `0`, `1 - t`, `t`. -/
def sidePoint (i : Fin 3) (t : I) : stdSimplex ℝ (Fin 3) :=
  ⟨fun j => if j = i then 0 else if j = i + 1 then 1 - (t : ℝ) else t, by
    refine ⟨fun j => ?_, ?_⟩
    · change 0 ≤ if j = i then (0 : ℝ) else if j = i + 1 then 1 - (t : ℝ) else t
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 t.2.2
      · exact t.2.1
    · rw [Fin.sum_univ_three]
      fin_cases i <;> simp⟩

/-- The coordinate at `i` of a point of the side opposite to the vertex `i`. -/
@[simp]
theorem sidePoint_self (i : Fin 3) (t : I) : (sidePoint i t).1 i = 0 := by
  simp [sidePoint]

/-- The coordinate at `i + 2` of the point at parameter `t` of the side opposite to the
vertex `i`. -/
@[simp]
theorem sidePoint_add_two (i : Fin 3) (t : I) : (sidePoint i t).1 (i + 2) = t := by
  have h1 : i + 2 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  simp [sidePoint, h1, h2]

/-- The parametrisation of a side is continuous. -/
theorem continuous_sidePoint (i : Fin 3) : Continuous (sidePoint i) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

/-- A point of the side opposite to the vertex `i` is the point of that side at the parameter
given by its coordinate at `i + 2`. -/
theorem sidePoint_eq {x : stdSimplex ℝ (Fin 3)} {i : Fin 3} (h : x.1 i = 0) :
    sidePoint i ⟨x.1 (i + 2), x.2.1 _, stdSimplex.le_one x _⟩ = x :=
  ext_of_eq i ((sidePoint_self i _).trans h.symm) (sidePoint_add_two i _)

/-- The straight-line interpolation between a point of the triangle and its image under a
self-map `ψ`: the pair `(s, x)` goes to `(1 - s) x + s ψ x`. -/
def interp (ψ : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3)) (p : I × stdSimplex ℝ (Fin 3)) :
    stdSimplex ℝ (Fin 3) :=
  ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • (ψ p.2).1,
    convex_stdSimplex ℝ (Fin 3) p.2.2 (ψ p.2).2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)⟩

/-- The coordinates of the interpolation. -/
theorem interp_apply (ψ : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3)) (s : I)
    (x : stdSimplex ℝ (Fin 3)) (j : Fin 3) :
    (interp ψ (s, x)).1 j = (1 - (s : ℝ)) * x.1 j + s * (ψ x).1 j :=
  rfl

/-- The interpolation is jointly continuous. -/
theorem continuous_interp {ψ : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3)} (hψ : Continuous ψ) :
    Continuous (interp ψ) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun p : I × stdSimplex ℝ (Fin 3) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : I × stdSimplex ℝ (Fin 3) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h3 : Continuous fun p : I × stdSimplex ℝ (Fin 3) => (ψ p.2).1 :=
    continuous_subtype_val.comp (hψ.comp continuous_snd)
  exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)

/-- At time `0` the interpolation is the identity. -/
theorem interp_zero (ψ : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3))
    (x : stdSimplex ℝ (Fin 3)) : interp ψ (0, x) = x := by
  apply Subtype.ext
  simp [interp]

/-- At time `1` the interpolation is the map `ψ`. -/
theorem interp_one (ψ : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3))
    (x : stdSimplex ℝ (Fin 3)) : interp ψ (1, x) = ψ x := by
  apply Subtype.ext
  simp [interp]

section Side

variable (ψ : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3))
  (hside : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 3)), x.1 i = 0 → (ψ x).1 i = 0)

/-- The map induced by `ψ` on the parameters of the side opposite to the vertex `i`. -/
def sideFun (i : Fin 3) (t : I) : I :=
  ⟨(ψ (sidePoint i t)).1 (i + 2), (ψ _).2.1 _, stdSimplex.le_one (ψ _) _⟩

/-- The map induced on the parameters of a side is continuous. -/
theorem continuous_sideFun (i : Fin 3) : Continuous (sideFun ψ i) :=
  Continuous.subtype_mk ((continuous_apply (i + 2)).comp
    (continuous_subtype_val.comp (ψ.continuous.comp (continuous_sidePoint i)))) _

include hside

/-- The map induced on the parameters of a side is injective. -/
theorem injective_sideFun (i : Fin 3) : Function.Injective (sideFun ψ i) := by
  intro t t' h
  have h2 : (ψ (sidePoint i t)).1 (i + 2) = (ψ (sidePoint i t')).1 (i + 2) :=
    congrArg Subtype.val h
  have h0 : (ψ (sidePoint i t)).1 i = (ψ (sidePoint i t')).1 i := by
    rw [hside i _ (sidePoint_self i t), hside i _ (sidePoint_self i t')]
  have h3 := ψ.injective (ext_of_eq i h0 h2)
  apply Subtype.ext
  rw [← sidePoint_add_two i t, ← sidePoint_add_two i t', h3]

/-- The map induced on the parameters of a side fixes the first end. -/
theorem sideFun_zero (i : Fin 3) : sideFun ψ i 0 = 0 := by
  apply Subtype.ext
  refine hside (i + 2) _ ?_
  rw [sidePoint_add_two]
  rfl

/-- The map induced on the parameters of a side fixes the second end. -/
theorem sideFun_one (i : Fin 3) : sideFun ψ i 1 = 1 := by
  apply Subtype.ext
  have h0 := hside i _ (sidePoint_self i 1)
  have h1 : (sidePoint i 1).1 (i + 1) = 0 := by
    have h := sum_cyclic (sidePoint i 1) i
    rw [sidePoint_self, sidePoint_add_two] at h
    simpa using h
  have h1' := hside (i + 1) _ h1
  have h := sum_cyclic (ψ (sidePoint i 1)) i
  change (ψ (sidePoint i 1)).1 (i + 2) = 1
  linarith

/-- On a side the homeomorphism is increasing in the parameter. -/
theorem strictMono_sideFun (i : Fin 3) : StrictMono (sideFun ψ i) := by
  refine (continuous_sideFun ψ i).strictMono_of_inj_boundedOrder ?_ (injective_sideFun ψ hside i)
  change sideFun ψ i 0 ≤ sideFun ψ i 1
  rw [sideFun_zero ψ hside, sideFun_one ψ hside]
  exact zero_le_one

/-- The interpolation between the identity and `ψ` on the parameters of a side is strictly
increasing. -/
theorem strictMono_interp_sideFun (i : Fin 3) (s : I) :
    StrictMono fun t : I => (1 - (s : ℝ)) * t + s * sideFun ψ i t := by
  intro t t' h
  have h1 : (t : ℝ) < t' := h
  have h2 : (sideFun ψ i t : ℝ) < sideFun ψ i t' := strictMono_sideFun ψ hside i h
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 s.2.2
  change (1 - (s : ℝ)) * t + s * sideFun ψ i t < (1 - (s : ℝ)) * t' + s * sideFun ψ i t'
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le)]
  · nlinarith [mul_nonneg hs1 (sub_nonneg.2 h1.le)]

omit hside in
/-- The coordinate at `i + 2` of the interpolation at a point of the side opposite to `i`. -/
theorem interp_add_two {i : Fin 3} (s : I) {x : stdSimplex ℝ (Fin 3)} (h : x.1 i = 0) :
    (interp ψ (s, x)).1 (i + 2) = (1 - (s : ℝ)) * (⟨x.1 (i + 2), x.2.1 _,
      stdSimplex.le_one x _⟩ : I) + s * sideFun ψ i ⟨x.1 (i + 2), x.2.1 _,
      stdSimplex.le_one x _⟩ := by
  rw [interp_apply]
  change _ = (1 - (s : ℝ)) * x.1 (i + 2) + s * (ψ (sidePoint i _)).1 (i + 2)
  rw [sidePoint_eq h]

/-- The interpolation maps every side into itself. -/
theorem interp_eq_zero {i : Fin 3} (s : I) {x : stdSimplex ℝ (Fin 3)} (h : x.1 i = 0) :
    (interp ψ (s, x)).1 i = 0 := by
  rw [interp_apply, h, hside i x h]
  ring

/-- The interpolation is injective on every side. -/
theorem interp_injOn_side {i : Fin 3} (s : I) {x y : stdSimplex ℝ (Fin 3)} (hx : x.1 i = 0)
    (hy : y.1 i = 0) (h : interp ψ (s, x) = interp ψ (s, y)) : x = y := by
  have h2 : (interp ψ (s, x)).1 (i + 2) = (interp ψ (s, y)).1 (i + 2) := by rw [h]
  rw [interp_add_two ψ s hx, interp_add_two ψ s hy] at h2
  have h3 := (strictMono_interp_sideFun ψ hside i s).injective h2
  exact ext_of_eq i (hx.trans hy.symm) (congrArg Subtype.val h3)

/-- The interpolation maps every side onto itself. -/
theorem exists_interp_eq {i : Fin 3} (s : I) {z : stdSimplex ℝ (Fin 3)} (hz : z.1 i = 0) :
    ∃ x : stdSimplex ℝ (Fin 3), x.1 i = 0 ∧ interp ψ (s, x) = z := by
  have hc : Continuous fun t : I => (1 - (s : ℝ)) * t + s * sideFun ψ i t :=
    (continuous_const.mul continuous_subtype_val).add
      (continuous_const.mul (continuous_subtype_val.comp (continuous_sideFun ψ i)))
  have hmem : z.1 (i + 2) ∈ Icc ((1 - (s : ℝ)) * (0 : I) + s * sideFun ψ i 0)
      ((1 - (s : ℝ)) * (1 : I) + s * sideFun ψ i 1) := by
    have e0 : (1 - (s : ℝ)) * ((0 : I) : ℝ) + s * ((0 : I) : ℝ) = 0 := by simp
    have e1 : (1 - (s : ℝ)) * ((1 : I) : ℝ) + s * ((1 : I) : ℝ) = 1 := by simp
    rw [sideFun_zero ψ hside, sideFun_one ψ hside, e0, e1]
    exact ⟨z.2.1 (i + 2), stdSimplex.le_one z (i + 2)⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc hmem
  refine ⟨sidePoint i t, sidePoint_self i t, ext_of_eq i ?_ ?_⟩
  · rw [interp_eq_zero ψ hside s (sidePoint_self i t), hz]
  · rw [interp_apply, sidePoint_add_two]
    exact ht

/-- A point whose image under `ψ` lies on a side lies on that side. -/
theorem eq_zero_of_apply_eq_zero {i : Fin 3} {x : stdSimplex ℝ (Fin 3)} (h : (ψ x).1 i = 0) :
    x.1 i = 0 := by
  obtain ⟨x', hx', hxx⟩ := exists_interp_eq ψ hside 1 h
  rw [interp_one] at hxx
  rw [← ψ.injective hxx]
  exact hx'

/-- A point whose image under the interpolation lies on a side lies on that side. -/
theorem eq_zero_of_interp_eq_zero {i : Fin 3} (s : I) {x : stdSimplex ℝ (Fin 3)}
    (h : (interp ψ (s, x)).1 i = 0) : x.1 i = 0 := by
  rw [interp_apply] at h
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 s.2.2
  have hx : 0 ≤ x.1 i := x.2.1 i
  have hy : 0 ≤ (ψ x).1 i := (ψ x).2.1 i
  have ha : (1 - (s : ℝ)) * x.1 i = 0 := by nlinarith [mul_nonneg hs1 hx, mul_nonneg hs0 hy]
  have hb : (s : ℝ) * (ψ x).1 i = 0 := by nlinarith [mul_nonneg hs1 hx, mul_nonneg hs0 hy]
  rcases mul_eq_zero.1 hb with h0 | h0
  · rw [h0] at ha
    simpa using ha
  · exact eq_zero_of_apply_eq_zero ψ hside h0

/-- The interpolation is a bijection of the boundary of the triangle. -/
theorem bijOn_interp (s : I) :
    BijOn (fun x => interp ψ (s, x)) {x : stdSimplex ℝ (Fin 3) | ∃ i, x.1 i = 0}
      {x : stdSimplex ℝ (Fin 3) | ∃ i, x.1 i = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    exact ⟨i, interp_eq_zero ψ hside s hi⟩
  · rintro x ⟨i, hi⟩ y - hxy
    have hxy' : interp ψ (s, x) = interp ψ (s, y) := hxy
    have hy : y.1 i = 0 := by
      refine eq_zero_of_interp_eq_zero ψ hside s ?_
      rw [← hxy']
      exact interp_eq_zero ψ hside s hi
    exact interp_injOn_side ψ hside s hi hy hxy'
  · rintro z ⟨i, hi⟩
    obtain ⟨x, hx, hxz⟩ := exists_interp_eq ψ hside s hi
    exact ⟨x, ⟨i, hx⟩, hxz⟩

end Side

end TriangleBoundary

open TriangleBoundary in
/-- **Isotopy of the triangle with straight boundary values.**  A homeomorphism `ψ` of the closed
triangle that maps every side into itself is joined to the identity by a continuous family `G` of
homeomorphisms of the triangle which are given on the boundary by the straight-line interpolation
`x ↦ (1 - s) x + s ψ x`; a point is on a side exactly when its image under a stage is. -/
theorem exists_isotopy_stdSimplex_of_side (ψ : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3))
    (hside : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 3)), x.1 i = 0 → (ψ x).1 i = 0) :
    ∃ G : C(I × stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)),
      (∀ x, G (0, x) = x) ∧ (∀ x, G (1, x) = ψ x) ∧ (∀ s, IsHomeomorph fun x => G (s, x)) ∧
      (∀ (s : I) (x : stdSimplex ℝ (Fin 3)), (∃ i, x.1 i = 0) →
        (G (s, x)).1 = (1 - (s : ℝ)) • x.1 + (s : ℝ) • (ψ x).1) ∧
      ∀ (s : I) (i : Fin 3) (x : stdSimplex ℝ (Fin 3)), (G (s, x)).1 i = 0 → x.1 i = 0 := by
  have hset : {x : stdSimplex ℝ (Fin 3) | ‖(stdSimplex.toClosedBallHomeomorph 2 x : Fin 2 → ℝ)‖ = 1}
      = {x | ∃ i, x.1 i = 0} := by
    ext x
    exact stdSimplex.norm_toClosedBall_eq_one_iff 2 x
  obtain ⟨G, hG0, hG1, hGhom, hGb⟩ := exists_isotopy_of_boundary_family
    (stdSimplex.toClosedBallHomeomorph 2) ψ ⟨interp ψ, continuous_interp ψ.continuous⟩
    (fun s => by
      rw [hset]
      exact bijOn_interp ψ hside s)
    (fun x _ => interp_zero ψ x) (fun x _ => interp_one ψ x)
  have hGb' : ∀ (s : I) (x : stdSimplex ℝ (Fin 3)), (∃ i, x.1 i = 0) →
      G (s, x) = interp ψ (s, x) := fun s x hx =>
    hGb s x ((stdSimplex.norm_toClosedBall_eq_one_iff 2 x).2 hx)
  refine ⟨G, hG0, hG1, hGhom, fun s x hx => ?_, fun s i x hx => ?_⟩
  · rw [hGb' s x hx]
    rfl
  · obtain ⟨x', hx', hxx⟩ := exists_interp_eq ψ hside s hx
    rw [← hGb' s x' ⟨i, hx'⟩] at hxx
    rw [← (hGhom s).injective hxx]
    exact hx'

end Homeomorph
