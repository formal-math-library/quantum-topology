import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The doubled tetrahedron with one corner cut off

Two tetrahedra glued along all four faces by the identity of the vertex labels, both truncated at
the corner `0` along `x₀ = 2/3`.  The space of this gluing is a closed 3-ball.  It is identified
here with the closed hemisphere `{w ∈ S³ | 0 ≤ w₀}`, which is charted over the half-space by the
two stereographic projections from the points `(0, 0, 0, ±1)` of its boundary sphere.  The two
truncation triangles `x₀ = 2/3` go onto the boundary sphere `w₀ = 0`.

The truncated tetrahedron and the gluing relation enter through a set `S` with `S = Trunc` and a
relation `r` with the property `GluesFaces`, so that the model applies to every description of
them.

## Main definitions

* `faceSwap`, `fold`, `twist`, `mirror`, `klein`: five face pairings of tetrahedra (two tetrahedra
  doubled, one tetrahedron folded onto itself, one tetrahedron twisted onto itself by a vertex map
  that is not its own inverse, infinitely many tetrahedra doubled in pairs, four tetrahedra with
  the three faces at a corner glued to three different tetrahedra).
* `Trunc`: the tetrahedron truncated at the corner `0`.
* `GluesFaces r`: the relation `r` on two copies of the truncated tetrahedron glues each point of
  a face `xⱼ = 0` to the same point of the other copy, and nothing else.
* `Hemisphere`: the closed hemisphere, with its charts over `EuclideanHalfSpace 3`.
* `spaceHomeo`: the homeomorphism from the quotient by `r` onto the hemisphere.

## Main statements

* `boundary_hemisphere`: the boundary of the hemisphere is the great sphere `w₀ = 0`.
* `spaceHomeo_zero_eq_zero_iff`: the points going to the boundary are those of the truncation
  triangles.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace TruncatedDouble

/-- The face pairing of the doubled tetrahedron: the face `j` of each of the two tetrahedra is
glued to the face `j` of the other one by the identity of the vertex labels. -/
def faceSwap : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f := by
    obtain ⟨t, j⟩ := f
    intro h
    have := congrArg Prod.fst h
    fin_cases t <;> simp at this
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The face pairing of one tetrahedron folded onto itself: the face `0` is glued to the face `1`
and the face `2` to the face `3`, each time by the permutation `(0 1)(2 3)` of the vertex labels.
The corners `0` and `1` become one point of the space, and so do the corners `2` and `3`. -/
def fold : TetrahedralGluing Unit where
  partner f := (f.1, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) f.2)
  vertexMap _ := Equiv.swap 0 1 * Equiv.swap 2 3
  partner_partner f := by
    obtain ⟨⟨⟩, j⟩ := f
    fin_cases j <;> decide
  partner_ne f := by
    obtain ⟨⟨⟩, j⟩ := f
    fin_cases j <;> decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by decide

/-- A face pairing of infinitely many tetrahedra, indexed by the integers: the face `j` of the
tetrahedron `n` is glued to the face `j` of the tetrahedron `-n - 1` by the identity of the
vertex labels. -/
def mirror : TetrahedralGluing ℤ where
  partner f := (-f.1 - 1, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f := by
    intro h
    have := congrArg Prod.fst h
    simp only at this
    omega
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- A face pairing of four tetrahedra, indexed by `Fin 2 × Fin 2`: the faces `0` and `1` are
glued to the same faces of the tetrahedron with the first index changed, the face `2` to that of
the tetrahedron with the second index changed and the face `3` to that of the tetrahedron with
both indices changed, always by the identity of the vertex labels.  The three faces that meet at
the corner `0` of a tetrahedron are glued to three different tetrahedra. -/
def klein : TetrahedralGluing (Fin 2 × Fin 2) where
  partner f :=
    ((if f.2 = 2 then f.1.1 else f.1.1.rev, if f.2 ≤ 1 then f.1.2 else f.1.2.rev), f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The face pairing of one tetrahedron twisted onto itself: the face `0` is glued to the face `2`
by the cyclic permutation `0 ↦ 2 ↦ 1 ↦ 0` of the vertex labels, the face `2` to the face `0` by
its inverse, and the faces `1` and `3` to each other by the transposition of `1` and `3`.  The
vertex map of the face `0` is not its own inverse. -/
def twist : TetrahedralGluing Unit where
  partner f := (f.1, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) f.2)
  vertexMap f :=
    if f.2 = 0 then Equiv.swap 0 1 * Equiv.swap 0 2
    else if f.2 = 2 then Equiv.swap 0 2 * Equiv.swap 0 1 else Equiv.swap 1 3
  partner_partner f := by
    obtain ⟨⟨⟩, j⟩ := f
    fin_cases j <;> decide
  partner_ne f := by
    obtain ⟨⟨⟩, j⟩ := f
    fin_cases j <;> decide
  vertexMap_self f := by
    obtain ⟨⟨⟩, j⟩ := f
    fin_cases j <;> decide
  vertexMap_partner f := by
    obtain ⟨⟨⟩, j⟩ := f
    fin_cases j <;> decide

/-- The sign of the side of a tetrahedron: `1` for the first one and `-1` for the second. -/
def sgn (t : Fin 2) : ℝ := if t = 0 then 1 else -1

/-- The coordinates of a point of the simplex sum to `1`. -/
lemma sum_four {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : x 0 + x 1 + x 2 + x 3 = 1 := by
  have := hx.2; rwa [Fin.sum_univ_four] at this

/-- The tetrahedron truncated at the corner `0`: the points of the standard simplex with
`x₀ ≤ 2/3`. -/
def Trunc : Set (Fin 4 → ℝ) := {x | x ∈ stdSimplex ℝ (Fin 4) ∧ x 0 ≤ 2 / 3}

/-- The relation `r` on two copies of a set `S` of points of `ℝ⁴` glues each point with a
vanishing coordinate to the same point of the other copy, and nothing else. -/
def GluesFaces {S : Set (Fin 4 → ℝ)} (r : (Σ _ : Fin 2, S) → (Σ _ : Fin 2, S) → Prop) : Prop :=
  ∀ p q, r p q ↔ p.2.1 = q.2.1 ∧ p.1 ≠ q.1 ∧ ∃ j, p.2.1 j = 0

/-- The centre `(2/3, 1/9, 1/9, 1/9)` of the truncation triangle `x₀ = 2/3`. -/
def centre : Fin 4 → ℝ := ![2 / 3, 1 / 9, 1 / 9, 1 / 9]

/-- The centre of the truncation triangle is a point of the truncated tetrahedron. -/
lemma centre_mem_trunc : centre ∈ Trunc := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [centre]
  · have h0 : centre 0 = 2 / 3 := rfl
    have h1 : centre 1 = 1 / 9 := rfl
    have h2 : centre 2 = 1 / 9 := rfl
    have h3 : centre 3 = 1 / 9 := rfl
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
  · exact le_of_eq rfl

/-- The smallest of the coordinates `x₀, x₁, x₂, x₃` weighted by the inverses `3/2, 9, 9, 9` of
the coordinates of `centre`: it is `1` at `centre` and `0` on the four faces. -/
def wMin (x : Fin 4 → ℝ) : ℝ := min (min (3 / 2 * x 0) (9 * x 1)) (min (9 * x 2) (9 * x 3))

/-- The weighted minimum is at most the weighted coordinate `0`. -/
lemma wMin_le_zero (x : Fin 4 → ℝ) : wMin x ≤ 3 / 2 * x 0 := by simp [wMin]

/-- The weighted minimum is at most each of the weighted coordinates `1`, `2`, `3`. -/
lemma wMin_le_succ (x : Fin 4 → ℝ) (j : Fin 3) : wMin x ≤ 9 * x j.succ := by
  fin_cases j <;> simp [wMin]

/-- The weighted minimum along the ray from `centre`: it is affine there. -/
lemma wMin_affine (u : Fin 4 → ℝ) (a l : ℝ) (hl : 0 < l) :
    wMin (fun i => a * centre i + l * u i) = a + l * wMin u := by
  have hm : Monotone fun s : ℝ => a + l * s := fun s s' h => by
    simp only; nlinarith
  have e0 : 3 / 2 * (a * centre 0 + l * u 0) = a + l * (3 / 2 * u 0) := by
    simp [centre]; ring
  have e1 : 9 * (a * centre 1 + l * u 1) = a + l * (9 * u 1) := by simp [centre]; ring
  have e2 : 9 * (a * centre 2 + l * u 2) = a + l * (9 * u 2) := by simp [centre]; ring
  have e3 : 9 * (a * centre 3 + l * u 3) = a + l * (9 * u 3) := by simp [centre]; ring
  simp only [wMin, e0, e1, e2, e3, hm.map_min]

/-- On the simplex the weighted minimum is nonnegative. -/
lemma wMin_nonneg {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : 0 ≤ wMin x := by
  simp only [wMin, le_min_iff]
  exact ⟨⟨by linarith [hx.1 0], by linarith [hx.1 1]⟩, by linarith [hx.1 2], by linarith [hx.1 3]⟩

/-- On a face of the simplex the weighted minimum vanishes. -/
lemma wMin_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) (ha : x a = 0) :
    wMin x = 0 := by
  refine le_antisymm ?_ (wMin_nonneg hx)
  fin_cases a
  · have := wMin_le_zero x; simp only [Fin.zero_eta] at ha; rw [ha] at this; linarith
  · have := wMin_le_succ x 0; simp only [Fin.mk_one, Fin.succ_zero_eq_one] at ha this
    rw [ha] at this; linarith
  · have := wMin_le_succ x 1
    simp only [Fin.reduceFinMk, Fin.succ_one_eq_two] at ha this; rw [ha] at this; linarith
  · have := wMin_le_succ x 2
    have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    simp only [Fin.reduceFinMk, h3] at ha this; rw [ha] at this; linarith

/-- The weighted minimum is attained at a coordinate; if it is `0`, that coordinate is `0`. -/
lemma exists_eq_zero_of_wMin_eq_zero {x : Fin 4 → ℝ} (h : wMin x = 0) : ∃ a, x a = 0 := by
  unfold wMin at h
  rcases min_choice (3 / 2 * x 0) (9 * x 1) with h1 | h1 <;>
    rcases min_choice (9 * x 2) (9 * x 3) with h2 | h2 <;>
    rcases min_choice (min (3 / 2 * x 0) (9 * x 1)) (min (9 * x 2) (9 * x 3)) with h3 | h3 <;>
    rw [h3] at h <;> simp only [h1, h2] at h
  exacts [⟨0, by linarith⟩, ⟨2, by linarith⟩, ⟨0, by linarith⟩, ⟨3, by linarith⟩,
    ⟨1, by linarith⟩, ⟨2, by linarith⟩, ⟨1, by linarith⟩, ⟨3, by linarith⟩]

/-- The unnormalised image in `ℝ⁴` of a point of a tetrahedron: the first three coordinates are
affine coordinates centred at `centre`, the first one vanishing exactly on the truncation triangle
and positive elsewhere; the last one is the weighted minimum, with the sign of the tetrahedron. -/
def lift (t : Fin 2) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 / 3 - x 0, x 1 - 1 / 9, x 2 - 1 / 9, sgn t * wMin x]

/-- The coordinate `0` of the unnormalised image. -/
lemma lift_zero (t : Fin 2) (x : Fin 4 → ℝ) : lift t x 0 = 2 / 3 - x 0 := rfl

/-- The coordinate `1` of the unnormalised image. -/
lemma lift_one (t : Fin 2) (x : Fin 4 → ℝ) : lift t x 1 = x 1 - 1 / 9 := rfl

/-- The coordinate `2` of the unnormalised image. -/
lemma lift_two (t : Fin 2) (x : Fin 4 → ℝ) : lift t x 2 = x 2 - 1 / 9 := rfl

/-- The coordinate `3` of the unnormalised image. -/
lemma lift_three (t : Fin 2) (x : Fin 4 → ℝ) : lift t x 3 = sgn t * wMin x := rfl

/-- The sum of the squares of the coordinates. -/
def sqNorm (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

/-- The squared norm is nonnegative. -/
lemma sqNorm_nonneg (v : Fin 4 → ℝ) : 0 ≤ sqNorm v := by unfold sqNorm; positivity

/-- A vector of squared norm `0` has all its coordinates `0`. -/
lemma eq_zero_of_sqNorm_eq_zero {v : Fin 4 → ℝ} (h : sqNorm v = 0) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  unfold sqNorm at h
  have h0 := sq_nonneg (v 0)
  have h1 := sq_nonneg (v 1)
  have h2 := sq_nonneg (v 2)
  have h3 := sq_nonneg (v 3)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- The sign of a tetrahedron is not `0`. -/
lemma sgn_ne_zero (t : Fin 2) : sgn t ≠ 0 := by fin_cases t <;> simp [sgn]

/-- The square of the sign of a tetrahedron is `1`. -/
lemma sgn_sq (t : Fin 2) : sgn t ^ 2 = 1 := by fin_cases t <;> simp [sgn]

/-- The unnormalised image of a point of the simplex is never the origin. -/
lemma sqNorm_lift_pos (t : Fin 2) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    0 < sqNorm (lift t x) := by
  rcases (sqNorm_nonneg (lift t x)).lt_or_eq with h | h
  · exact h
  exfalso
  have hs := sum_four hx
  obtain ⟨h0, h1, h2, h3⟩ := eq_zero_of_sqNorm_eq_zero h.symm
  rw [lift_zero] at h0; rw [lift_one] at h1; rw [lift_two] at h2; rw [lift_three] at h3
  have e0 : x 0 = 2 / 3 := by linarith
  have e1 : x 1 = 1 / 9 := by linarith
  have e2 : x 2 = 1 / 9 := by linarith
  have e3 : x 3 = 1 / 9 := by linarith
  have hw : wMin x = 1 := by simp [wMin, e0, e1, e2, e3]
  rw [hw, mul_one] at h3
  exact sgn_ne_zero t h3

/-- Dividing a nonzero vector by its length gives a unit vector. -/
lemma sqNorm_div_sqrt {v : Fin 4 → ℝ} (hv : 0 < sqNorm v) :
    sqNorm (fun i => v i / Real.sqrt (sqNorm v)) = 1 := by
  have hs : Real.sqrt (sqNorm v) ^ 2 = sqNorm v := Real.sq_sqrt hv.le
  have e : sqNorm (fun i => v i / Real.sqrt (sqNorm v)) = sqNorm v / Real.sqrt (sqNorm v) ^ 2 := by
    simp only [sqNorm, div_pow]; ring
  rw [e, hs, div_self hv.ne']

/-- The closed hemisphere `{w ∈ S³ | 0 ≤ w₀}` of the unit sphere of `ℝ⁴`. -/
def Hemisphere : Type := {w : Fin 4 → ℝ // sqNorm w = 1 ∧ 0 ≤ w 0}

/-- The hemisphere has the topology of a subset of `ℝ⁴`. -/
instance : TopologicalSpace Hemisphere := inferInstanceAs (TopologicalSpace (Subtype _))

/-- The hemisphere is a Hausdorff space. -/
instance : T2Space Hemisphere := inferInstanceAs (T2Space (Subtype _))

/-- The weighted minimum is continuous. -/
lemma continuous_wMin : Continuous wMin := by unfold wMin; fun_prop

/-- Each coordinate of the unnormalised image is continuous. -/
lemma continuous_lift (t : Fin 2) (i : Fin 4) : Continuous fun x : Fin 4 → ℝ => lift t x i := by
  fin_cases i
  · exact (continuous_const.sub (continuous_apply 0) : Continuous fun x : Fin 4 → ℝ => 2 / 3 - x 0)
  · exact ((continuous_apply 1).sub continuous_const :
      Continuous fun x : Fin 4 → ℝ => x 1 - 1 / 9)
  · exact ((continuous_apply 2).sub continuous_const :
      Continuous fun x : Fin 4 → ℝ => x 2 - 1 / 9)
  · exact (continuous_const.mul continuous_wMin : Continuous fun x : Fin 4 → ℝ => sgn t * wMin x)

/-- The squared norm of the unnormalised image is continuous. -/
lemma continuous_sqNorm_lift (t : Fin 2) : Continuous fun x : Fin 4 → ℝ => sqNorm (lift t x) := by
  unfold sqNorm
  exact ((((continuous_lift t 0).pow 2).add ((continuous_lift t 1).pow 2)).add
    ((continuous_lift t 2).pow 2)).add ((continuous_lift t 3).pow 2)

/-- The tetrahedron truncated at the corner `0` is compact. -/
theorem isCompact_trunc : IsCompact Trunc := by
  refine (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_ fun x hx => hx.1
  have : Trunc = stdSimplex ℝ (Fin 4) ∩ {x : Fin 4 → ℝ | x 0 ≤ 2 / 3} := rfl
  rw [this]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_le (continuous_apply 0) continuous_const)

section Gluing

variable {S : Set (Fin 4 → ℝ)} (hS : S = Trunc)

include hS

/-- A point of a copy of `S` is a point of the truncated tetrahedron. -/
lemma mem_trunc (p : Σ _ : Fin 2, S) : p.2.1 ∈ Trunc := hS ▸ p.2.2

/-- The point of the hemisphere of a point of a truncated tetrahedron. -/
def toHemi (p : Σ _ : Fin 2, S) : Hemisphere :=
  ⟨fun i => lift p.1 p.2.1 i / Real.sqrt (sqNorm (lift p.1 p.2.1)),
    sqNorm_div_sqrt (sqNorm_lift_pos p.1 (mem_trunc hS p).1), by
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    have := (mem_trunc hS p).2
    rw [lift_zero]; linarith⟩

/-- The coordinates of the image of a point in the hemisphere: those of the unnormalised image
divided by its norm. -/
lemma toHemi_apply (p : Σ _ : Fin 2, S) (i : Fin 4) :
    (toHemi hS p).1 i = lift p.1 p.2.1 i / Real.sqrt (sqNorm (lift p.1 p.2.1)) := rfl

/-- The map of the disjoint union of the two truncated tetrahedra to the hemisphere is
continuous. -/
lemma continuous_toHemi : Continuous (toHemi hS) := by
  refine continuous_sigma fun t => Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine ((continuous_lift t i).comp continuous_subtype_val).div
    (Real.continuous_sqrt.comp ((continuous_sqNorm_lift t).comp continuous_subtype_val))
    fun x => (Real.sqrt_pos.2 (sqNorm_lift_pos t (mem_trunc hS ⟨t, x⟩).1)).ne'

/-- The two copies of the truncated tetrahedron form a compact space. -/
lemma compactSpace_pieces : CompactSpace (Σ _ : Fin 2, S) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 (hS ▸ isCompact_trunc)
  infer_instance

variable {r : (Σ _ : Fin 2, S) → (Σ _ : Fin 2, S) → Prop} (hr : GluesFaces r)

include hr

/-- Points glued by a face identification have the same image in the hemisphere. -/
lemma toHemi_rel (p q : Σ _ : Fin 2, S) (h : r p q) : toHemi hS p = toHemi hS q := by
  have hxT := (mem_trunc hS q).1
  obtain ⟨t, y, hx⟩ := p
  obtain ⟨t', y', hy⟩ := q
  obtain ⟨hxy, -, j, hj⟩ := (hr _ _).1 h
  change y = y' at hxy
  subst hxy
  have hm := wMin_eq_zero hxT j hj
  have hl : lift t y = lift t' y := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change sgn t * wMin y = sgn t' * wMin y
      rw [hm, mul_zero, mul_zero]
  apply Subtype.ext
  change (fun i => lift t y i / Real.sqrt (sqNorm (lift t y))) =
    fun i => lift t' y i / Real.sqrt (sqNorm (lift t' y))
  rw [hl]

/-- The map from the space of the gluing to the hemisphere. -/
def spaceToHemi : Quot r → Hemisphere := Quot.lift (toHemi hS) (toHemi_rel hS hr)

/-- The map from the quotient to the hemisphere is continuous. -/
lemma continuous_spaceToHemi : Continuous (spaceToHemi hS hr) :=
  continuous_quot_lift _ (continuous_toHemi hS)

/-- The map to the hemisphere is injective: only points of the common faces of the two truncated
tetrahedra, which the gluing identifies, have the same image. -/
lemma spaceToHemi_injective : Function.Injective (spaceToHemi hS hr) := by
  rintro ⟨⟨t, x, hx'⟩⟩ ⟨⟨t', y, hy'⟩⟩ h
  have hx : x ∈ Trunc := mem_trunc hS ⟨t, x, hx'⟩
  have hy : y ∈ Trunc := mem_trunc hS ⟨t', y, hy'⟩
  change toHemi hS ⟨t, x, hx'⟩ = toHemi hS ⟨t', y, hy'⟩ at h
  have h' := congrArg Subtype.val h
  change (fun i => lift t x i / Real.sqrt (sqNorm (lift t x))) =
    fun i => lift t' y i / Real.sqrt (sqNorm (lift t' y)) at h'
  have hNpos : 0 < Real.sqrt (sqNorm (lift t x)) := Real.sqrt_pos.2 (sqNorm_lift_pos t hx.1)
  have hN'pos : 0 < Real.sqrt (sqNorm (lift t' y)) := Real.sqrt_pos.2 (sqNorm_lift_pos t' hy.1)
  set l := Real.sqrt (sqNorm (lift t x)) / Real.sqrt (sqNorm (lift t' y)) with hl_def
  have hl : 0 < l := div_pos hNpos hN'pos
  have hG : ∀ i, lift t x i = l * lift t' y i := by
    intro i
    have hi := congrFun h' i
    rw [div_eq_div_iff hNpos.ne' hN'pos.ne'] at hi
    rw [hl_def]
    field_simp
    linarith
  have c0 := hG 0
  have c1 := hG 1
  have c2 := hG 2
  have c3 := hG 3
  rw [lift_zero, lift_zero] at c0
  rw [lift_one, lift_one] at c1
  rw [lift_two, lift_two] at c2
  rw [lift_three, lift_three] at c3
  have sx := sum_four hx.1
  have sy := sum_four hy.1
  have hxy : x = fun i => (1 - l) * centre i + l * y i := by
    funext i
    fin_cases i
    · simp [centre]; linear_combination -c0
    · simp [centre]; linear_combination c1
    · simp [centre]; linear_combination c2
    · simp [centre]; linear_combination sx + c0 - c1 - c2 - l * sy
  have hmx : wMin x = (1 - l) + l * wMin y := by
    rw [hxy]; exact wMin_affine y _ l hl
  have mx := wMin_nonneg hx.1
  have my := wMin_nonneg hy.1
  have hl1 : l = 1 := by
    fin_cases t <;> fin_cases t' <;> simp [sgn] at c3 <;> nlinarith
  have hxy' : x = y := by rw [hxy, hl1]; funext i; simp
  subst hxy'
  by_cases htt : t = t'
  · subst htt; rfl
  · apply Quot.sound
    have hm0 : wMin x = 0 := by
      fin_cases t <;> fin_cases t' <;> simp [sgn] at c3 htt <;> nlinarith
    obtain ⟨a, ha⟩ := exists_eq_zero_of_wMin_eq_zero hm0
    exact (hr _ _).2 ⟨rfl, htt, a, ha⟩

/-- The map to the hemisphere is surjective. -/
lemma spaceToHemi_surjective : Function.Surjective (spaceToHemi hS hr) := by
  rintro ⟨p, hp, hp0⟩
  set u : Fin 4 → ℝ := ![-p 0, p 1, p 2, p 0 - p 1 - p 2] with hu
  have u0 : u 0 = -p 0 := rfl
  have u1 : u 1 = p 1 := rfl
  have u2 : u 2 = p 2 := rfl
  have u3 : u 3 = p 0 - p 1 - p 2 := rfl
  have v0 := wMin_le_zero u
  have v1 := wMin_le_succ u 0
  have v2 := wMin_le_succ u 1
  have v3 := wMin_le_succ u 2
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3] at v1 v2 v3
  rw [u0] at v0; rw [u1] at v1; rw [u2] at v2; rw [u3] at v3
  have hm0 : 0 ≤ -wMin u := by linarith
  have hD : 0 < -wMin u + |p 3| := by
    rcases (add_nonneg hm0 (abs_nonneg (p 3))).lt_or_eq with h | h
    · exact h
    exfalso
    have hs : p 3 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (p 3)])
    have hm : wMin u = 0 := by rw [hs, abs_zero] at h; linarith
    rw [hm] at v0 v1 v2 v3
    have e0 : p 0 = 0 := by linarith
    have e1 : p 1 = 0 := by linarith
    have e2 : p 2 = 0 := by linarith
    simp only [sqNorm, e0, e1, e2, hs] at hp
    norm_num at hp
  set l := 1 / (-wMin u + |p 3|) with hl_def
  have hl : 0 < l := by positivity
  have hlD : l * (-wMin u + |p 3|) = 1 := by rw [hl_def]; field_simp
  set x : Fin 4 → ℝ := fun i => 1 * centre i + l * u i with hx_def
  have hmx : wMin x = l * |p 3| := by
    rw [hx_def, wMin_affine u 1 l hl]; linarith
  have hmx0 : 0 ≤ wMin x := by rw [hmx]; positivity
  have x0 : x 0 = 2 / 3 - l * p 0 := by simp [hx_def, centre, u0]; ring
  have x1 : x 1 = 1 / 9 + l * p 1 := by simp [hx_def, centre, u1]
  have x2 : x 2 = 1 / 9 + l * p 2 := by simp [hx_def, centre, u2]
  have x3 : x 3 = 1 / 9 + l * (p 0 - p 1 - p 2) := by simp [hx_def, centre, u3]
  have w0 := wMin_le_zero x
  have w1 := wMin_le_succ x 0
  have w2 := wMin_le_succ x 1
  have w3 := wMin_le_succ x 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3] at w1 w2 w3
  have hxs : x ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ x 0; linarith
      · change 0 ≤ x 1; linarith
      · change 0 ≤ x 2; linarith
      · change 0 ≤ x 3; linarith
    · rw [Fin.sum_univ_four, x0, x1, x2, x3]; ring
  have hx0 : x 0 ≤ 2 / 3 := by rw [x0]; nlinarith
  set t : Fin 2 := if 0 ≤ p 3 then 0 else 1 with ht
  have hxT : x ∈ S := hS ▸ (⟨hxs, hx0⟩ : x ∈ Trunc)
  have hG : ∀ i, lift t x i = l * p i := by
    intro i
    fin_cases i
    · change 2 / 3 - x 0 = l * p 0; rw [x0]; ring
    · change x 1 - 1 / 9 = l * p 1; rw [x1]; ring
    · change x 2 - 1 / 9 = l * p 2; rw [x2]; ring
    · change sgn t * wMin x = l * p 3
      rw [hmx]
      by_cases h0 : 0 ≤ p 3
      · simp [ht, h0, sgn, abs_of_nonneg h0]
      · simp [ht, h0, sgn, abs_of_neg (not_le.1 h0)]
  have hS : sqNorm (lift t x) = l ^ 2 := by
    have : sqNorm (lift t x) = l ^ 2 * sqNorm p := by
      simp only [sqNorm, hG]; ring
    rw [this, hp, mul_one]
  have hsqrt : Real.sqrt (sqNorm (lift t x)) = l := by
    rw [hS, Real.sqrt_sq hl.le]
  refine ⟨Quot.mk _ ⟨t, x, hxT⟩, Subtype.ext (funext fun i => ?_)⟩
  change lift t x i / Real.sqrt (sqNorm (lift t x)) = p i
  rw [hsqrt, hG i]
  field_simp

/-- The quotient of the two truncated tetrahedra by the gluing of their faces is homeomorphic to
the closed hemisphere. -/
def spaceHomeo : Quot r ≃ₜ Hemisphere :=
  have := compactSpace_pieces hS
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (spaceToHemi hS hr)
      ⟨spaceToHemi_injective hS hr, spaceToHemi_surjective hS hr⟩)
    (continuous_spaceToHemi hS hr)

/-- The homeomorphism sends the class of a point to its image in the hemisphere. -/
lemma spaceHomeo_mk (p : Σ _ : Fin 2, S) : spaceHomeo hS hr (Quot.mk r p) = toHemi hS p := rfl

/-- A point goes to the boundary sphere `w₀ = 0` exactly when it lies on a truncation triangle
`x₀ = 2/3`. -/
theorem spaceHomeo_zero_eq_zero_iff (p : Σ _ : Fin 2, S) :
    (spaceHomeo hS hr (Quot.mk r p)).1 0 = 0 ↔ p.2.1 0 = 2 / 3 := by
  rw [spaceHomeo_mk, toHemi_apply, lift_zero, div_eq_zero_iff]
  have hpos := Real.sqrt_pos.2 (sqNorm_lift_pos p.1 (mem_trunc hS p).1)
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hpos.ne'
  · intro h; left; linarith

omit hS in
/-- Points identified by the gluing are the same point of the tetrahedron. -/
theorem val_eq_of_mk_eq {p q : Σ _ : Fin 2, S} (h : Quot.mk r p = Quot.mk r q) :
    p.2.1 = q.2.1 := by
  have key : ∀ a b, Relation.EqvGen r a b → a.2.1 = b.2.1 := by
    intro a b hab
    induction hab with
    | rel a b hab => exact ((hr _ _).1 hab).1
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact key _ _ (Quot.eqvGen_exact h)

/-- The centre of the truncation triangle of the tetrahedron `t` goes to the pole
`(0, 0, 0, ±1)` of the boundary sphere, with the sign of `t`. -/
theorem spaceHomeo_centre (p : Σ _ : Fin 2, S) (hp : p.2.1 = centre) :
    (spaceHomeo hS hr (Quot.mk r p)).1 = ![0, 0, 0, sgn p.1] := by
  have hw : wMin centre = 1 := by simp [wMin, centre]
  have hl : lift p.1 p.2.1 = ![0, 0, 0, sgn p.1] := by
    rw [hp]
    funext i
    fin_cases i
    · change 2 / 3 - centre 0 = 0; simp [centre]
    · change centre 1 - 1 / 9 = 0; simp [centre]
    · change centre 2 - 1 / 9 = 0; simp [centre]
    · change sgn p.1 * wMin centre = sgn p.1; rw [hw, mul_one]
  have hn : sqNorm (lift p.1 p.2.1) = 1 := by
    rw [hl]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + sgn p.1 ^ 2 = 1
    rw [sgn_sq]; norm_num
  funext i
  rw [spaceHomeo_mk, toHemi_apply, hn, Real.sqrt_one, div_one, hl]

end Gluing

/-- On the unit sphere the last coordinate lies in `[-1, 1]`. -/
lemma Hemisphere.sq_three_le (w : Hemisphere) : w.1 3 ^ 2 ≤ 1 := by
  have h := w.2.1
  unfold sqNorm at h
  nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1), sq_nonneg (w.1 2)]

/-- The point `(a, b, c)` of the half-space, for `0 ≤ a`. -/
def halfSpacePoint (a b c : ℝ) (h : 0 ≤ a) : EuclideanHalfSpace 3 :=
  ⟨WithLp.toLp 2 ![a, b, c], by simpa using h⟩

/-- The coordinate `0` of a point of the half-space given by its coordinates. -/
lemma halfSpacePoint_zero (a b c : ℝ) (h : 0 ≤ a) : (halfSpacePoint a b c h).1 0 = a := rfl

/-- The coordinate `1` of a point of the half-space given by its coordinates. -/
lemma halfSpacePoint_one (a b c : ℝ) (h : 0 ≤ a) : (halfSpacePoint a b c h).1 1 = b := rfl

/-- The coordinate `2` of a point of the half-space given by its coordinates. -/
lemma halfSpacePoint_two (a b c : ℝ) (h : 0 ≤ a) : (halfSpacePoint a b c h).1 2 = c := rfl

/-- A point of the half-space is the point given by its three coordinates. -/
lemma halfSpacePoint_eq (x : EuclideanHalfSpace 3) {a b c : ℝ} (h : 0 ≤ a) (h0 : a = x.1 0)
    (h1 : b = x.1 1) (h2 : c = x.1 2) : halfSpacePoint a b c h = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A point of the half-space depends continuously on its three coordinates. -/
lemma continuous_halfSpacePoint {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (h : ∀ x, 0 ≤ a x) :
    Continuous fun x => halfSpacePoint (a x) (b x) (c x) (h x) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- The sum of the squares of the coordinates of a point of the half-space. -/
def sqNorm₃ (x : EuclideanHalfSpace 3) : ℝ := x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2

/-- The squared norm of a point of the half-space is nonnegative. -/
lemma sqNorm₃_nonneg (x : EuclideanHalfSpace 3) : 0 ≤ sqNorm₃ x := by unfold sqNorm₃; positivity

/-- Each coordinate is continuous on the half-space. -/
lemma continuous_coord (i : Fin 3) : Continuous fun x : EuclideanHalfSpace 3 => x.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The squared norm is continuous on the half-space. -/
lemma continuous_sqNorm₃ : Continuous sqNorm₃ := by
  unfold sqNorm₃
  exact (((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2)).add
    ((continuous_coord 2).pow 2)

/-- For `ε = ±1` the denominator `1 - ε w₃` of the stereographic projection is nonnegative. -/
lemma Hemisphere.denom_nonneg (w : Hemisphere) {ε : ℝ} (hε : ε * ε = 1) :
    0 ≤ 1 - ε * w.1 3 := by
  have h := w.sq_three_le
  have h2 : (ε * w.1 3) ^ 2 ≤ 1 := by rw [mul_pow, sq ε, hε, one_mul]; exact h
  nlinarith [sq_nonneg (1 - ε * w.1 3), sq_nonneg (1 + ε * w.1 3)]

/-- The stereographic projection of the hemisphere from the point `(0, 0, 0, ε)` of its boundary
sphere, `ε = ±1`: it sends `w` to `(w₀, w₁, w₂) / (1 - ε w₃)`, and the hemisphere without that
point onto the half-space `0 ≤ x₀`. -/
def stereo (ε : ℝ) (hε : ε * ε = 1) : OpenPartialHomeomorph Hemisphere (EuclideanHalfSpace 3) where
  toFun w := halfSpacePoint (w.1 0 / (1 - ε * w.1 3)) (w.1 1 / (1 - ε * w.1 3))
    (w.1 2 / (1 - ε * w.1 3)) (div_nonneg w.2.2 (w.denom_nonneg hε))
  invFun x := ⟨![2 * x.1 0 / (sqNorm₃ x + 1), 2 * x.1 1 / (sqNorm₃ x + 1),
      2 * x.1 2 / (sqNorm₃ x + 1), ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1)], by
    have hn := sqNorm₃_nonneg x
    have hx0 : 0 ≤ x.1 0 := x.2
    refine ⟨?_, by
      change 0 ≤ 2 * x.1 0 / (sqNorm₃ x + 1)
      positivity⟩
    change (2 * x.1 0 / (sqNorm₃ x + 1)) ^ 2 + (2 * x.1 1 / (sqNorm₃ x + 1)) ^ 2 +
      (2 * x.1 2 / (sqNorm₃ x + 1)) ^ 2 + (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1)) ^ 2 = 1
    have hne : sqNorm₃ x + 1 ≠ 0 := by positivity
    have hε2 : ε ^ 2 = 1 := by rw [sq, hε]
    field_simp
    rw [hε2]
    unfold sqNorm₃
    ring⟩
  source := {w | 1 - ε * w.1 3 ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := by
    have hn := sqNorm₃_nonneg x
    have hne : sqNorm₃ x + 1 ≠ 0 := by positivity
    change 1 - ε * (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1)) ≠ 0
    have : 1 - ε * (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1)) = 2 / (sqNorm₃ x + 1) := by
      field_simp
      linear_combination (1 - sqNorm₃ x) * hε
    rw [this]
    positivity
  left_inv' w hw := by
    have hd : 1 - ε * w.1 3 ≠ 0 := hw
    have hs := w.2.1
    unfold sqNorm at hs
    have hε2 : ε ^ 2 = 1 := by rw [sq, hε]
    have hn : sqNorm₃ (halfSpacePoint (w.1 0 / (1 - ε * w.1 3)) (w.1 1 / (1 - ε * w.1 3))
        (w.1 2 / (1 - ε * w.1 3)) (div_nonneg w.2.2 (w.denom_nonneg hε))) =
        (1 + ε * w.1 3) / (1 - ε * w.1 3) := by
      simp only [sqNorm₃, halfSpacePoint_zero, halfSpacePoint_one, halfSpacePoint_two]
      field_simp
      linear_combination hs + w.1 3 ^ 2 * hε2
    have hn1 : (1 + ε * w.1 3) / (1 - ε * w.1 3) + 1 = 2 / (1 - ε * w.1 3) := by
      field_simp; ring
    apply Subtype.ext
    funext i
    fin_cases i
    · change 2 * (halfSpacePoint _ _ _ _).1 0 / (sqNorm₃ (halfSpacePoint _ _ _ _) + 1) = w.1 0
      rw [hn, hn1, halfSpacePoint_zero]; field_simp
    · change 2 * (halfSpacePoint _ _ _ _).1 1 / (sqNorm₃ (halfSpacePoint _ _ _ _) + 1) = w.1 1
      rw [hn, hn1, halfSpacePoint_one]; field_simp
    · change 2 * (halfSpacePoint _ _ _ _).1 2 / (sqNorm₃ (halfSpacePoint _ _ _ _) + 1) = w.1 2
      rw [hn, hn1, halfSpacePoint_two]; field_simp
    · change ε * (sqNorm₃ (halfSpacePoint _ _ _ _) - 1) / (sqNorm₃ (halfSpacePoint _ _ _ _) + 1)
        = w.1 3
      rw [hn, hn1]; field_simp
      linear_combination 2 * w.1 3 * hε
  right_inv' x _ := by
    have hn := sqNorm₃_nonneg x
    have hne : sqNorm₃ x + 1 ≠ 0 := by positivity
    have hd : 1 - ε * (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1)) = 2 / (sqNorm₃ x + 1) := by
      field_simp
      linear_combination (1 - sqNorm₃ x) * hε
    refine halfSpacePoint_eq x _ ?_ ?_ ?_
    · change 2 * x.1 0 / (sqNorm₃ x + 1) / (1 - ε * (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1))) = _
      rw [hd]; field_simp
    · change 2 * x.1 1 / (sqNorm₃ x + 1) / (1 - ε * (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1))) = _
      rw [hd]; field_simp
    · change 2 * x.1 2 / (sqNorm₃ x + 1) / (1 - ε * (ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1))) = _
      rw [hd]; field_simp
  open_source := by
    have hc : Continuous fun w : Hemisphere => 1 - ε * w.1 3 :=
      continuous_const.sub (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val))
    exact isOpen_ne_fun hc continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : ∀ j : Fin 4, Continuous fun w : {w : Hemisphere | 1 - ε * w.1 3 ≠ 0} => w.1.1 j :=
      fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hd : Continuous fun w : {w : Hemisphere | 1 - ε * w.1 3 ≠ 0} => 1 - ε * w.1.1 3 :=
      continuous_const.sub (continuous_const.mul (hc 3))
    exact continuous_halfSpacePoint (X := {w : Hemisphere | 1 - ε * w.1 3 ≠ 0})
      (a := fun w => w.1.1 0 / (1 - ε * w.1.1 3)) (b := fun w => w.1.1 1 / (1 - ε * w.1.1 3))
      (c := fun w => w.1.1 2 / (1 - ε * w.1.1 3))
      ((hc 0).div hd fun w => w.2) ((hc 1).div hd fun w => w.2) ((hc 2).div hd fun w => w.2)
      fun w => div_nonneg w.1.2.2 (w.1.denom_nonneg hε)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    have hden : Continuous fun x : EuclideanHalfSpace 3 => sqNorm₃ x + 1 :=
      continuous_sqNorm₃.add continuous_const
    have hne : ∀ x : EuclideanHalfSpace 3, sqNorm₃ x + 1 ≠ 0 := fun x => by
      have := sqNorm₃_nonneg x; positivity
    fin_cases i
    · exact ((continuous_const.mul (continuous_coord 0)).div hden hne :
        Continuous fun x : EuclideanHalfSpace 3 => 2 * x.1 0 / (sqNorm₃ x + 1))
    · exact ((continuous_const.mul (continuous_coord 1)).div hden hne :
        Continuous fun x : EuclideanHalfSpace 3 => 2 * x.1 1 / (sqNorm₃ x + 1))
    · exact ((continuous_const.mul (continuous_coord 2)).div hden hne :
        Continuous fun x : EuclideanHalfSpace 3 => 2 * x.1 2 / (sqNorm₃ x + 1))
    · exact ((continuous_const.mul (continuous_sqNorm₃.sub continuous_const)).div hden hne :
        Continuous fun x : EuclideanHalfSpace 3 => ε * (sqNorm₃ x - 1) / (sqNorm₃ x + 1))

/-- The coordinate `0` of a stereographic chart: `w₀ / (1 - ε w₃)`. -/
lemma stereo_apply_zero (ε : ℝ) (hε : ε * ε = 1) (w : Hemisphere) :
    (stereo ε hε w).1 0 = w.1 0 / (1 - ε * w.1 3) := rfl

/-- The hemisphere is charted over the half-space by the stereographic projections from the two
points `(0, 0, 0, ±1)`; the preferred chart at `w` is the projection from `(0, 0, 0, 1)` when
`w₃ ≤ 0` and from `(0, 0, 0, -1)` otherwise. -/
instance chartedSpaceHemisphere : ChartedSpace (EuclideanHalfSpace 3) Hemisphere where
  atlas := {stereo 1 (by norm_num), stereo (-1) (by norm_num)}
  chartAt w := if w.1 3 ≤ 0 then stereo 1 (by norm_num) else stereo (-1) (by norm_num)
  mem_chart_source w := by
    split_ifs with h
    · change 1 - 1 * w.1 3 ≠ 0; linarith
    · change 1 - -1 * w.1 3 ≠ 0; have := not_le.1 h; linarith
  chart_mem_atlas w := by
    split_ifs <;> simp

/-- The boundary of the hemisphere is the great sphere `w₀ = 0`. -/
theorem boundary_hemisphere : (𝓡∂ 3).boundary Hemisphere = {w | w.1 0 = 0} := by
  ext w
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, mem_ofPred_eq, extChartAt_coe,
    Function.comp_apply, modelWithCornersEuclideanHalfSpace_toFun]
  change 0 = ((if w.1 3 ≤ 0 then stereo 1 (by norm_num) else stereo (-1) (by norm_num)) w).1 0 ↔ _
  split_ifs with h
  · rw [stereo_apply_zero]
    have hd : 1 - 1 * w.1 3 ≠ 0 := by linarith
    constructor
    · intro h0; exact (div_eq_zero_iff.1 h0.symm).resolve_right hd
    · intro h0; rw [h0, zero_div]
  · rw [stereo_apply_zero]
    have hd : 1 - -1 * w.1 3 ≠ 0 := by have := not_le.1 h; linarith
    constructor
    · intro h0; exact (div_eq_zero_iff.1 h0.symm).resolve_right hd
    · intro h0; rw [h0, zero_div]

/-- The truncation triangles `x₀ = 2/3` of the two tetrahedra go exactly onto the boundary of the
hemisphere. -/
theorem image_spaceHomeo_triangles {S : Set (Fin 4 → ℝ)} (hS : S = Trunc)
    {r : (Σ _ : Fin 2, S) → (Σ _ : Fin 2, S) → Prop} (hr : GluesFaces r) :
    (spaceHomeo hS hr ∘ Quot.mk r) '' {p | p.2.1 0 = 2 / 3} = (𝓡∂ 3).boundary Hemisphere := by
  rw [boundary_hemisphere]
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (spaceHomeo_zero_eq_zero_iff hS hr p).2 hp
  · intro hw
    obtain ⟨x, rfl⟩ := (spaceHomeo hS hr).surjective w
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    exact ⟨p, (spaceHomeo_zero_eq_zero_iff hS hr p).1 hw, rfl⟩

/-- The point of the hemisphere with the coordinates `(a, 0, 0, b)`, where `a² + b² = 1` and
`0 ≤ a`. -/
def meridianPoint (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (ha : 0 ≤ a) : Hemisphere :=
  ⟨![a, 0, 0, b], by simpa [sqNorm] using h, ha⟩

/-- The pole `(0, 0, 0, 1)` lies on the boundary of the hemisphere. -/
theorem meridianPoint_mem_boundary :
    meridianPoint 0 1 (by norm_num) le_rfl ∈ (𝓡∂ 3).boundary Hemisphere := by
  rw [boundary_hemisphere]
  rfl

/-- The hemisphere has three different points: the two poles `(0, 0, 0, ±1)` of its boundary
sphere and its centre `(1, 0, 0, 0)`. -/
theorem exists_three_points : ∃ a b c : Hemisphere, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨meridianPoint 0 1 (by norm_num) le_rfl, meridianPoint 0 (-1) (by norm_num) le_rfl,
    meridianPoint 1 0 (by norm_num) zero_le_one, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h3 : (1 : ℝ) = -1 := congrFun (congrArg Subtype.val h) 3
    norm_num at h3
  · have h0 : (0 : ℝ) = 1 := congrFun (congrArg Subtype.val h) 0
    norm_num at h0
  · have h0 : (0 : ℝ) = 1 := congrFun (congrArg Subtype.val h) 0
    norm_num at h0

/-- The boundary sphere `w₀ = 0` of the hemisphere has infinitely many points: the points
`(0, (1 - n²)/(1 + n²), 2n/(1 + n²), 0)` for the natural numbers `n` are different. -/
theorem infinite_setOf_zero_eq_zero : {w : Hemisphere | w.1 0 = 0}.Infinite := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 + (n : ℝ) ^ 2 := fun n => by positivity
  have hsq : ∀ n : ℕ, sqNorm ![0, (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2),
      2 * (n : ℝ) / (1 + (n : ℝ) ^ 2), 0] = 1 := fun n => by
    have h := (hpos n).ne'
    have hval : sqNorm ![0, (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2),
        2 * (n : ℝ) / (1 + (n : ℝ) ^ 2), 0] =
        ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ^ 2 + (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) ^ 2 := by
      simp [sqNorm]
    rw [hval]
    field_simp
    ring
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (⟨_, hsq n, le_rfl⟩ : Hemisphere)) (fun n m h => ?_) fun n => rfl
  have h1 : (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2) = (1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) :=
    congrFun (congrArg Subtype.val h) 1
  rw [div_eq_div_iff (hpos n).ne' (hpos m).ne'] at h1
  have h2 : (n : ℝ) ^ 2 = (m : ℝ) ^ 2 := by linarith
  have h3 : (n : ℝ) = (m : ℝ) := (sq_eq_sq₀ (Nat.cast_nonneg n) (Nat.cast_nonneg m)).1 h2
  exact_mod_cast h3

end TruncatedDouble
