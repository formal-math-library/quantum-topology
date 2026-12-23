/-
Lens spaces as double covers of the 3-sphere glued from two ball covers.
-/
import Canon.Manifold3.BranchedCover
import Canon.Lemmas.BranchedCover.Involution
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.TwoBridgeCover.LensTubes
import Canon.Lemmas.TwoBridgeCover.Shell

/-!
# The lens space double covers the sphere along a plat

The lens space is two solid tori and the sphere is two balls with a common boundary sphere.  If
the map that glues the two pairs of chords is isotopic, relative to their four ends, to the map
induced by a unimodular matrix `(a, b; n, d)` of the torus, then `L(n, -d)` is a double covering
of the sphere branched along the union of the four arcs.

## Main definitions and results

* `Knot.TwoBridgeCover.equator`, `Knot.TwoBridgeCover.cupCircles`.
* `Knot.TwoBridgeCover.exists_isDoubleBranchedCover`.
-/

open Metric Set Topology Function
open scoped ComplexConjugate Real
open Manifold3

noncomputable section

namespace Knot.TwoBridgeCover

/-! ### The two hemispheres -/

/-- The squared norm in four dimensions is the sum of the squares. -/
theorem norm_sq_vec_four (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [sq_abs]

/-- The squares of the coordinates of a point of the three-sphere add up to one. -/
theorem sum_sq_eq_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  rw [← norm_sq_vec_four, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- Four numbers whose squares add up to one give a point of the three-sphere. -/
theorem mem_sphere_four {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    !₂[a, b, c, d] ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_vec_four]
  simpa using h

/-- The equator `x₂ = 0` of the 3-sphere, parametrised by the 2-sphere. -/
def equator (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    :=
  ⟨!₂[q.1 0, q.1 1, 0, q.1 2], mem_sphere_four (by
    have h := norm_sq_eq q.1
    rw [mem_sphere_zero_iff_norm.1 q.2] at h
    linarith)⟩

/-- A point with vanishing third coordinate lies on the equator. -/
theorem exists_equator_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 2 = 0) : ∃ q,
    equator q = x := by
  have h := sum_sq_eq_one x
  refine ⟨⟨vec (x.1 0) (x.1 1) (x.1 3), ?_⟩, Subtype.ext ?_⟩
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, one_pow]
    rw [hx] at h
    linarith
  · ext i
    fin_cases i <;> simp [equator, hx]

/-- A point of the sphere above or below a point of the ball, as `e` is `1` or `-1`. -/
def hemisphere (e : ℝ) (he : e ^ 2 = 1) (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : sphere
    (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[q.1 0, q.1 1, e * √(1 - ‖q.1‖ ^ 2), q.1 2], mem_sphere_four (by
    have h := norm_sq_eq q.1
    have h1 := mem_closedBall_zero_iff.1 q.2
    rw [mul_pow, he, Real.sq_sqrt (by nlinarith [norm_nonneg q.1])]
    linarith)⟩

/-- The map of the ball onto a hemisphere is continuous. -/
theorem continuous_hemisphere {e : ℝ} (he : e ^ 2 = 1) : Continuous (hemisphere e he) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The map of the ball onto a hemisphere is injective. -/
theorem hemisphere_injective {e : ℝ} (he : e ^ 2 = 1) : Injective (hemisphere e he) := by
  intro q q' h
  have h' : ∀ i, (hemisphere e he q).1 i = (hemisphere e he q').1 i := fun i => by rw [h]
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · simpa [hemisphere] using h' 0
  · simpa [hemisphere] using h' 1
  · simpa [hemisphere] using h' 3

/-- A boundary point of the ball goes to the equator. -/
theorem hemisphere_of_norm_eq_one {e : ℝ} (he : e ^ 2 = 1)
    {q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hqp : q.1 = p.1) : hemisphere e he q = equator p := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [hemisphere, equator, hqp, mem_sphere_zero_iff_norm.1 p.2]

/-- The third coordinate of a hemisphere point is its signed height. -/
theorem hemisphere_apply_two {e : ℝ} (he : e ^ 2 = 1)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (hemisphere e he q).1 2 = e * √(1 - ‖q.1‖ ^ 2) := rfl

/-- Every point on the side of `e` lies in that hemisphere. -/
theorem exists_hemisphere_eq {e : ℝ} (he : e ^ 2 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : 0 ≤ e * x.1 2) :
    ∃ q, hemisphere e he q = x := by
  have h := sum_sq_eq_one x
  have hq : ‖vec (x.1 0) (x.1 1) (x.1 3)‖ ^ 2 = 1 - x.1 2 ^ 2 := by
    rw [norm_sq_eq]
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
    linarith
  refine ⟨⟨vec (x.1 0) (x.1 1) (x.1 3), ?_⟩, Subtype.ext ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), hq]
    nlinarith [sq_nonneg (x.1 2)]
  · have h2 : e * √(x.1 2 ^ 2) = x.1 2 := by
      rw [Real.sqrt_sq_eq_abs]
      rcases sq_eq_one_iff.1 he with h | h <;> subst h
      · rw [one_mul, abs_of_nonneg (by simpa using hx)]
      · rw [abs_of_nonpos (by simpa using hx), neg_one_mul, neg_neg]
    ext i
    fin_cases i <;> simp [hemisphere, hq, h2]

/-- The two great circles through the chords: `x₁ = ± 1 / √2`, `x₃ = 0`. -/
def cupCircles : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {x | x.1 1 ^ 2 = 1 / 2 ∧ x.1 3 = 0}

/-- A hemisphere point lies on the circles exactly when the point of the ball is on the chords. -/
theorem hemisphere_mem_cupCircles_iff {e : ℝ} (he : e ^ 2 = 1)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    hemisphere e he q ∈ cupCircles ↔ q.1 ∈ chords := by
  have h := sum_sq_eq_one (hemisphere e he q)
  simp only [cupCircles, chords, Set.mem_ofPred_eq, hemisphere] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, h1, ?_⟩
    rw [h2] at h
    nlinarith [sq_nonneg (e * √(1 - ‖q.1‖ ^ 2))]
  · exact fun h' => ⟨h'.2.1, h'.1⟩

/-! ### The two solid tori -/

/-- Conjugating both coordinates inverts the direction. -/
theorem direction_conjBoth
    (x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
    (h : ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 1‖) :
    ComplexSphere.direction ⟨conjBoth x.1, h⟩ = (ComplexSphere.direction x)⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj]
  change conj _ / ((‖conj _‖ : ℝ) : ℂ) = conj (_ / _)
  rw [map_div₀, RCLike.norm_conj, Complex.conj_ofReal]

/-- Conjugating both coordinates is the flip of the solid torus. -/
theorem toSolidTorus_conjBoth (n : ℕ) (r : ℤ)
    (x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
    (h : ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 1‖) :
    ComplexSphere.toSolidTorus n r ⟨conjBoth x.1, h⟩ = flip (ComplexSphere.toSolidTorus n r x) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [flip_fst, ComplexSphere.coe_toSolidTorus_fst, ComplexSphere.coe_toSolidTorus_fst,
      direction_conjBoth x h, conjBoth_zero, map_mul, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, inv_zpow]
  · rw [flip_snd, ComplexSphere.toSolidTorus_snd, ComplexSphere.toSolidTorus_snd,
      direction_conjBoth x h, inv_pow]

/-- Swapping commutes with conjugating both coordinates. -/
theorem swap_conjBoth (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ComplexSphere.swap (conjBoth x) = conjBoth (ComplexSphere.swap x) := by
  apply ComplexSphere.ext <;> simp

/-- The coordinates of the second solid torus, with the orientation of the circle reversed. -/
def lowerCoord (n : ℕ) (r : ℤ)
    (x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :
    closedBall (0 : ℂ) 1 × Circle :=
  ((ComplexSphere.toSolidTorus n r ⟨ComplexSphere.swap x.1, by simpa using x.2⟩).1,
    (ComplexSphere.toSolidTorus n r ⟨ComplexSphere.swap x.1, by simpa using x.2⟩).2⁻¹)

/-- The coordinates on the lower solid torus are continuous. -/
theorem continuous_lowerCoord (n : ℕ) (r : ℤ) : Continuous (lowerCoord n r) := by
  have h := (ComplexSphere.continuous_toSolidTorus n r).comp
    (Continuous.subtype_mk (ComplexSphere.swap.continuous.comp continuous_subtype_val) fun x => by
      simpa using x.2 : Continuous fun x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) //
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} =>
      (⟨ComplexSphere.swap x.1, by simpa using x.2⟩ :
          {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) //
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}))
  exact h.fst.prodMk h.snd.inv

/-- The coordinates on the lower solid torus are surjective. -/
theorem surjective_lowerCoord {n : ℕ} (hn : n ≠ 0) (r : ℤ) : Surjective (lowerCoord n r) := by
  rintro ⟨w, c⟩
  obtain ⟨⟨y, hy⟩, h⟩ := ComplexSphere.surjective_toSolidTorus hn r (w, c⁻¹)
  refine ⟨⟨ComplexSphere.swap y, by simpa using hy⟩, ?_⟩
  simp only [lowerCoord, ComplexSphere.swap_swap, h, inv_inv]

/-- In lower coordinates conjugating both coordinates is the flip. -/
theorem lowerCoord_conjBoth (n : ℕ) (r : ℤ)
    (x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖})
    (h : ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 0‖) :
    lowerCoord n r ⟨conjBoth x.1, h⟩ = flip (lowerCoord n r x) := by
  simp only [lowerCoord, swap_conjBoth]
  rw [toSolidTorus_conjBoth n r ⟨ComplexSphere.swap x.1, by simpa using x.2⟩]
  exact Prod.ext rfl rfl

/-- The two solid tori on the torus between them. -/
theorem coords_of_norm_eq (n : ℕ) (r r' : ℤ) {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖) :
    ∃ u v : Circle,
      ComplexSphere.toSolidTorus n r ⟨x, h.le⟩ = boundary (v * u ^ (-r)) (u ^ n) ∧
        lowerCoord n r' ⟨x, h.ge⟩ = boundary (u * v ^ (-r')) (v ^ n)⁻¹ := by
  set y : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} :=
    ⟨x, h.le⟩
  set z : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} :=
    ⟨ComplexSphere.swap x, by simp [h]⟩
  have h1 : (√2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℝ) = 1 :=
    (ComplexSphere.sqrt_two_mul_norm_eq_one_iff x).2 h
  have hy : ((√2 : ℝ) : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1 = ComplexSphere.direction y := by
    rw [← ComplexSphere.norm_mul_direction y, ← mul_assoc, ← Complex.ofReal_mul, ← h, h1,
      Complex.ofReal_one, one_mul]
  have hz : ((√2 : ℝ) : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 0 = ComplexSphere.direction z := by
    have hd := ComplexSphere.norm_mul_direction z
    simp only [z, ComplexSphere.swap_one] at hd
    rw [← hd, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]
  refine ⟨ComplexSphere.direction y, ComplexSphere.direction z, ?_, ?_⟩
  · refine Prod.ext (Subtype.ext ?_) rfl
    rw [ComplexSphere.coe_toSolidTorus_fst]
    simp only [boundary, Circle.coe_mul, y, hz]
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((ComplexSphere.toSolidTorus n r' z).1 : ℂ) = _
    rw [ComplexSphere.coe_toSolidTorus_fst]
    simp only [boundary, Circle.coe_mul, z, ComplexSphere.swap_zero, hy]

/-! ### The covering map -/

section Cover

variable (n : ℕ) (a d : ℤ)
    (F G : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  {ΦA ΦB : closedBall (0 : ℂ) 1 × Circle → EuclideanSpace ℝ (Fin 3)}
  {hA hB : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  (cA : IsBallCover ΦA hA) (cB : IsBallCover ΦB hB)

/-- The covering map on the piece `‖z‖ ≤ ‖w‖`. -/
def upperMap
    (x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  F (hemisphere 1 (one_pow 2) ⟨ΦA (ComplexSphere.toSolidTorus n (-a) x),
    mem_closedBall_zero_iff.2 (cA.norm_le _)⟩)

/-- The covering map on the piece `‖w‖ ≤ ‖z‖`. -/
def lowerPart
    (x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  G (hemisphere (-1) (by norm_num) ⟨ΦB (lowerCoord n (-d) x),
    mem_closedBall_zero_iff.2 (cB.norm_le _)⟩)

/-- The covering map of the sphere of `ℂ²`. -/
def coverMap (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4))
    1 :=
  if h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ then
    upperMap n a F cA ⟨x, h⟩
  else lowerPart n d G cB ⟨x, (not_le.1 h).le⟩

variable {n a d F G} {cA cB}
  (hn : n ≠ 0) (hadn : (n : ℤ) ∣ a * d - 1)
  (hF : ∀ x, 0 ≤ (F x).1 2 ↔ 0 ≤ x.1 2) (hG : ∀ x, (G x).1 2 ≤ 0 ↔ x.1 2 ≤ 0)
  (hFeq : ∀ q, F (equator q) = equator q)
  (hglue : ∀ u v : Circle,
    G (equator (hB (u * v ^ d, (v ^ n)⁻¹))) = equator (hA (v * u ^ a, u ^ n)))

include hFeq hglue in
/-- On the lower solid torus the cover is given by its lower part. -/
theorem coverMap_of_ge {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖) :
    coverMap n a d F G cA cB x = lowerPart n d G cB ⟨x, h⟩ := by
  unfold coverMap
  by_cases h' : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖
  · rw [dif_pos h']
    obtain ⟨u, v, h1, h2⟩ := coords_of_norm_eq n (-a) (-d) (le_antisymm h' h)
    rw [upperMap, lowerPart, hemisphere_of_norm_eq_one (p := hA (v * u ^ a, u ^ n)),
      hemisphere_of_norm_eq_one (p := hB (u * v ^ d, (v ^ n)⁻¹)), hFeq, hglue]
    · simp only [h2, neg_neg, cB.apply_boundary]
    · simp only [h1, neg_neg, cA.apply_boundary]
  · rw [dif_neg h']

include hFeq hglue in
/-- The covering map is continuous. -/
theorem continuous_coverMap : Continuous (coverMap n a d F G cA cB) := by
  have hcA : Continuous (upperMap n a F cA) := F.continuous.comp ((continuous_hemisphere _).comp
    (Continuous.subtype_mk (cA.continuous.comp (ComplexSphere.continuous_toSolidTorus n (-a))) _))
  have hcB : Continuous (lowerPart n d G cB) := G.continuous.comp ((continuous_hemisphere _).comp
    (Continuous.subtype_mk (cB.continuous.comp (continuous_lowerCoord n (-d))) _))
  have huniv : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖
      ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ∪
      {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} = univ :=
    eq_univ_of_forall fun x => by simp [le_total]
  rw [← continuousOn_univ, ← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ComplexSphere.isClosed_setOf_norm_le
    (isClosed_le (ComplexSphere.continuous_coord 1).norm (ComplexSphere.continuous_coord 0).norm)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcA.congr fun x => ?_
    rw [Set.domRestrict_apply, coverMap, dif_pos x.2]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcB.congr fun x => ?_
    rw [Set.domRestrict_apply, coverMap_of_ge hFeq hglue x.2]

include hn hF hG hFeq hglue in
/-- The covering map is surjective. -/
theorem surjective_coverMap : Surjective (coverMap n a d F G cA cB) := by
  intro p
  obtain ⟨y, rfl⟩ := F.surjective p
  by_cases hy : 0 ≤ y.1 2
  · obtain ⟨q, rfl⟩ := exists_hemisphere_eq (e := 1) (one_pow 2) (by simpa using hy)
    obtain ⟨t, ht⟩ := cA.exists_eq q.1 (mem_closedBall_zero_iff.1 q.2)
    obtain ⟨⟨x, hx⟩, rfl⟩ := ComplexSphere.surjective_toSolidTorus hn (-a) t
    refine ⟨x, ?_⟩
    rw [coverMap, dif_pos hx, upperMap]
    simp only [ht]
  · obtain ⟨z, hz⟩ := G.surjective (F y)
    have hz2 : z.1 2 ≤ 0 := by
      rw [← hG, hz]
      by_contra hc
      exact hy ((hF y).1 (not_le.1 hc).le)
    obtain ⟨q, rfl⟩ := exists_hemisphere_eq (e := -1) (by norm_num) (by linarith : 0 ≤ -1 * z.1 2)
    obtain ⟨t, ht⟩ := cB.exists_eq q.1 (mem_closedBall_zero_iff.1 q.2)
    obtain ⟨⟨x, hx⟩, rfl⟩ := surjective_lowerCoord hn (-d) t
    refine ⟨x, ?_⟩
    rw [coverMap_of_ge hFeq hglue hx, lowerPart, ← hz]
    simp only [ht]

include hn hadn in
/-- Equal upper coordinates mean equal points of the lens space. -/
theorem upperCoord_eq_iff
    (x y : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    ComplexSphere.toSolidTorus n (-a) x = ComplexSphere.toSolidTorus n (-a) y ↔
      (lensSetoid n (-d)).r x.1 y.1 := by
  have hr : -d * -a ≡ 1 [ZMOD n] := by
    rw [neg_mul_neg, mul_comm]
    exact (Int.modEq_iff_dvd.2 hadn).symm
  exact ComplexSphere.toSolidTorus_eq_iff (Circle.isPrimitiveRoot_exp_two_pi_div n hn) hn hr x y

include hn hadn in
/-- Equal lower coordinates mean equal points of the lens space. -/
theorem lowerCoord_eq_iff
    (x y : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :
    lowerCoord n (-d) x = lowerCoord n (-d) y ↔ (lensSetoid n (-d)).r x.1 y.1 := by
  have hr : -a * -d ≡ 1 [ZMOD n] := by
    rw [neg_mul_neg]
    exact (Int.modEq_iff_dvd.2 hadn).symm
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div n hn
  simp only [lowerCoord, Prod.ext_iff, inv_inj]
  rw [← Prod.ext_iff, ComplexSphere.toSolidTorus_eq_iff hζ hn hr]
  simp only [ComplexSphere.swap_zero, ComplexSphere.swap_one]
  have hpow : ∀ (i j : ℤ) (k : ℤ), i * j ≡ 1 [ZMOD n] →
      Circle.exp (2 * π / n) ^ k = Circle.exp (2 * π / n) ^ (i * (j * k)) := fun i j k h =>
    ComplexSphere.zpow_eq_zpow_of_modEq hζ.pow_eq_one
      (by simpa [mul_assoc] using (h.mul_right k).symm)
  constructor
  · rintro ⟨k, h1, h0⟩
    exact ⟨-a * k, h0, by rw [h1, ← hpow (-d) (-a) k (mul_comm (-a) (-d) ▸ hr)]⟩
  · rintro ⟨k, h0, h1⟩
    exact ⟨-d * k, h1, by rw [h0, ← hpow (-a) (-d) k hr]⟩

include hn hadn in
/-- The upper map identifies a point of the lens space with its conjugate only. -/
theorem upperMap_eq_iff
    (x y : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    upperMap n a F cA x = upperMap n a F cA y ↔
      (lensSetoid n (-d)).r x.1 y.1 ∨ (lensSetoid n (-d)).r (conjBoth x.1) y.1 := by
  have hx : ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ := by simpa using x.2
  rw [upperMap, upperMap, F.injective.eq_iff, (hemisphere_injective _).eq_iff, Subtype.mk.injEq,
    cA.eq_iff, ← toSolidTorus_conjBoth n (-a) x hx, eq_comm, upperCoord_eq_iff hn hadn,
    eq_comm (a := ComplexSphere.toSolidTorus n (-a) y), upperCoord_eq_iff hn hadn]

include hn hadn in
/-- The lower part identifies a point of the lens space with its conjugate only. -/
theorem lowerPart_eq_iff
    (x y : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :
    lowerPart n d G cB x = lowerPart n d G cB y ↔
      (lensSetoid n (-d)).r x.1 y.1 ∨ (lensSetoid n (-d)).r (conjBoth x.1) y.1 := by
  have hx : ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(conjBoth x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ := by simpa using x.2
  rw [lowerPart, lowerPart, G.injective.eq_iff, (hemisphere_injective _).eq_iff, Subtype.mk.injEq,
    cB.eq_iff, ← lowerCoord_conjBoth n (-d) x hx, eq_comm, lowerCoord_eq_iff hn hadn,
    eq_comm (a := lowerCoord n (-d) y), lowerCoord_eq_iff hn hadn]

/-- Related points have coordinates of equal absolute values. -/
theorem norm_eq_of_rel {m : ℤ} {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : (lensSetoid n m).r x y ∨ (lensSetoid n m).r (conjBoth x) y) (i : Fin 2) :
    ‖(y : EuclideanSpace ℂ (Fin 2)) i‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) i‖ := by
  rcases h with ⟨k, h₀, h₁⟩ | ⟨k, h₀, h₁⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, h₀, h₁, norm_mul, Circle.norm_coe, one_mul, conjBoth_zero,
      conjBoth_one, RCLike.norm_conj]

include hF hFeq hG hglue in
/-- Points with one image lie in a common piece. -/
theorem mem_piece_of_coverMap_eq {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : coverMap n a d F G cA cB x = coverMap n a d F G cA cB y) :
    (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ∧
        ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖) ∨
      (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ∧
        ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖) := by
  have key : ∀ u w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ‖(u : EuclideanSpace ℂ (Fin 2)) 0‖ < ‖(u : EuclideanSpace ℂ (Fin 2)) 1‖ →
      ‖(w : EuclideanSpace ℂ (Fin 2)) 1‖ < ‖(w : EuclideanSpace ℂ (Fin 2)) 0‖ →
      coverMap n a d F G cA cB u ≠ coverMap n a d F G cA cB w := by
    intro u w hu hw he
    rw [coverMap_of_ge hFeq hglue hw.le, coverMap, dif_pos hu.le, upperMap] at he
    set q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨ΦA (ComplexSphere.toSolidTorus n (-a) ⟨u, hu.le⟩), mem_closedBall_zero_iff.2 (cA.norm_le _)⟩
    have hq : ‖q.1‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2) fun hq => hu.ne ?_
      rw [← ComplexSphere.sqrt_two_mul_norm_eq_one_iff,
        ← ComplexSphere.norm_toSolidTorus_fst n (-a) ⟨u, hu.le⟩]
      exact (cA.norm_eq_one_iff _).1 hq
    have hpos : 0 < (hemisphere 1 (one_pow 2) q).1 2 := by
      rw [hemisphere_apply_two, one_mul]
      exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg q.1])
    have hle : (F (hemisphere 1 (one_pow 2) q)).1 2 ≤ 0 := by
      rw [he, lowerPart, hG, hemisphere_apply_two, neg_one_mul]
      exact neg_nonpos.2 (Real.sqrt_nonneg _)
    obtain ⟨p, hp⟩ := exists_equator_eq (le_antisymm hle ((hF _).2 hpos.le))
    rw [← hFeq p] at hp
    rw [← F.injective hp] at hpos
    exact lt_irrefl _ hpos
  by_contra hc
  rw [not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at hc
  obtain ⟨h1 | h1, h2 | h2⟩ := hc
  · exact lt_asymm h1 h2
  · exact key y x h2 h1 h.symm
  · exact key x y h2 h1 h
  · exact lt_asymm h1 h2

include hn hadn hF hG hFeq hglue in
/-- The covering map identifies exactly the conjugate points of the lens space. -/
theorem coverMap_eq_iff (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    coverMap n a d F G cA cB x = coverMap n a d F G cA cB y ↔
      (lensSetoid n (-d)).r x y ∨ (lensSetoid n (-d)).r (conjBoth x) y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases mem_piece_of_coverMap_eq hF hG hFeq hglue h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [coverMap, coverMap, dif_pos hx, dif_pos hy] at h
      exact (upperMap_eq_iff hn hadn ⟨x, hx⟩ ⟨y, hy⟩).1 h
    · rw [coverMap_of_ge hFeq hglue hx, coverMap_of_ge hFeq hglue hy] at h
      exact (lowerPart_eq_iff hn hadn ⟨x, hx⟩ ⟨y, hy⟩).1 h
  · rcases le_total ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ with
      hx | hx
    · have hy : ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ := by
        rwa [norm_eq_of_rel h 0, norm_eq_of_rel h 1]
      rw [coverMap, coverMap, dif_pos hx, dif_pos hy]
      exact (upperMap_eq_iff hn hadn ⟨x, hx⟩ ⟨y, hy⟩).2 h
    · have hy : ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ := by
        rwa [norm_eq_of_rel h 0, norm_eq_of_rel h 1]
      rw [coverMap_of_ge hFeq hglue hx, coverMap_of_ge hFeq hglue hy]
      exact (lowerPart_eq_iff hn hadn ⟨x, hx⟩ ⟨y, hy⟩).2 h

include hn hadn hFeq hglue in
/-- The image of the fixed points is the image of the circles in the two halves. -/
theorem coverMap_image_fixed :
    coverMap n a d F G cA cB '' {x | (lensSetoid n (-d)).r x (conjBoth x)} =
      F '' (cupCircles ∩ {x | 0 ≤ x.1 2}) ∪ G '' (cupCircles ∩ {x | x.1 2 ≤ 0}) := by
  have hup : ∀ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
      (h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖),
      (lensSetoid n (-d)).r x (conjBoth x) ↔
        flip (ComplexSphere.toSolidTorus n (-a) ⟨x, h⟩) =
          ComplexSphere.toSolidTorus n (-a) ⟨x, h⟩ := fun {x} h => by
    rw [← toSolidTorus_conjBoth n (-a) ⟨x, h⟩ (by simpa using h), eq_comm,
      upperCoord_eq_iff hn hadn]
  have hlow : ∀ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
      (h : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖),
      (lensSetoid n (-d)).r x (conjBoth x) ↔
        flip (lowerCoord n (-d) ⟨x, h⟩) = lowerCoord n (-d) ⟨x, h⟩ := fun {x} h => by
    rw [← lowerCoord_conjBoth n (-d) ⟨x, h⟩ (by simpa using h), eq_comm,
      lowerCoord_eq_iff hn hadn]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases le_total ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ with
      h | h
    · refine Or.inl ?_
      rw [coverMap, dif_pos h]
      refine ⟨_, ⟨(hemisphere_mem_cupCircles_iff _ _).2
        (cA.image_fixed ▸ ⟨_, (hup h).1 hx, rfl⟩), ?_⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, hemisphere_apply_two, one_mul]
      exact Real.sqrt_nonneg _
    · refine Or.inr ?_
      rw [coverMap_of_ge hFeq hglue h]
      refine ⟨_, ⟨(hemisphere_mem_cupCircles_iff _ _).2
        (cB.image_fixed ▸ ⟨_, (hlow h).1 hx, rfl⟩), ?_⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, hemisphere_apply_two, neg_one_mul]
      exact neg_nonpos.2 (Real.sqrt_nonneg _)
  · rintro (⟨y, ⟨hy, hy2⟩, rfl⟩ | ⟨y, ⟨hy, hy2⟩, rfl⟩) <;> simp only [Set.mem_ofPred_eq] at hy2
    · obtain ⟨q, rfl⟩ := exists_hemisphere_eq (e := 1) (one_pow 2) (by simpa using hy2)
      obtain ⟨t, ht, htq⟩ := cA.image_fixed.symm ▸ (hemisphere_mem_cupCircles_iff _ q).1 hy
      obtain ⟨⟨x, hx⟩, rfl⟩ := ComplexSphere.surjective_toSolidTorus hn (-a) t
      refine ⟨x, (hup hx).2 ht, ?_⟩
      rw [coverMap, dif_pos hx, upperMap]
      simp only [htq]
    · obtain ⟨q, rfl⟩ := exists_hemisphere_eq (e := -1) (by norm_num)
        (show 0 ≤ -1 * y.1 2 by linarith)
      obtain ⟨t, ht, htq⟩ := cB.image_fixed.symm ▸ (hemisphere_mem_cupCircles_iff _ q).1 hy
      obtain ⟨⟨x, hx⟩, rfl⟩ := surjective_lowerCoord hn (-d) t
      refine ⟨x, (hlow hx).2 ht, ?_⟩
      rw [coverMap_of_ge hFeq hglue hx, lowerPart]
      simp only [htq]

end Cover

/-- If `f` is end isotopic to the torus map with the matrix `(a, b; n, d)`, `n` positive, and two
homeomorphisms of the sphere keep a hemisphere each and are the identity and `f` on the equator,
then `L(n, -d)` is a double covering of the sphere branched along the images of the four arcs.
The covering carries the classes of the two solid tori into the two hemispheres, and on the torus
between them it is the pillowcase map after `(v, u) ↦ (v u ^ a, u ^ n)` and a translation.  Its
fibres are the orbits of the conjugation, whose fixed points lie over the branch set. -/
theorem exists_isDoubleBranchedCover {n : ℕ} (hn : 0 < n) {a b d : ℤ}
    {f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hfg : IsEndIsotopic f g) (hg : IsTorusMap g a b n d)
    (F G : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hF : ∀ x, 0 ≤ (F x).1 2 ↔ 0 ≤ x.1 2) (hG : ∀ x, (G x).1 2 ≤ 0 ↔ x.1 2 ≤ 0)
    (hFeq : ∀ q, F (equator q) = equator q) (hGeq : ∀ q, G (equator q) = equator (f q)) :
    ∃ Ψ : LensSpace n (-d) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsDoubleBranchedCover Ψ
        (F '' (cupCircles ∩ {x | 0 ≤ x.1 2}) ∪ G '' (cupCircles ∩ {x | x.1 2 ≤ 0})) ∧
      Continuous Ψ ∧
      (∀ e e', Ψ e = Ψ e' ↔ e' = e ∨ e' = lensConj n (-d) e) ∧
      Ψ '' {e | lensConj n (-d) e = e} =
        F '' (cupCircles ∩ {x | 0 ≤ x.1 2}) ∪ G '' (cupCircles ∩ {x | x.1 2 ≤ 0}) ∧
      (∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
          0 ≤ (Ψ (LensSpace.mk n (-d) x)).1 2) ∧
      (∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ →
          (Ψ (LensSpace.mk n (-d) x)).1 2 ≤ 0) ∧
      ∃ s s' : Circle, ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (u v : Circle),
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
        (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) * v = (x : EuclideanSpace ℂ (Fin 2)) 0 →
        (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * u = (x : EuclideanSpace ℂ (Fin 2)) 1 →
          Ψ (LensSpace.mk n (-d) x) = equator (pillow (s * (v * u ^ a), s' * u ^ n)) := by
  obtain ⟨hdet, s, s', hs, hs', hgx⟩ := hg
  -- the isotopy from the identity to `f⁻¹ g`
  obtain ⟨H, hH, hHb, h0, h1, hc⟩ := hfg
  have hfb : Bijective f := h0 ▸ hHb 0
  set fh : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
      (h0 ▸ hH.comp (Continuous.prodMk_right 0))
  have hsymm : ∀ q, fh.symm (f q) = q := fh.symm_apply_apply
  have hiso : IsEndIsotopic id (fh.symm ∘ g) :=
    ⟨fun t => fh.symm ∘ H t, fh.symm.continuous.comp hH, fun t => fh.symm.bijective.comp (hHb t),
      funext fun q => by simp only [comp_apply, h0, hsymm, id_eq], by simp only [h1],
      fun t e he => by simp only [comp_apply, hc t e he, hsymm, id_eq]⟩
  obtain ⟨ΦB, cB⟩ := exists_isBallCover hiso
  have cA := isBallCover_ballMap_translate hs hs'
  have hn' : n ≠ 0 := hn.ne'
  have hadn : (n : ℤ) ∣ a * d - 1 := ⟨b, by linarith⟩
  have hglue : ∀ u v : Circle,
      G (equator ((fh.symm ∘ g ∘ pillow) (u * v ^ d, (v ^ n)⁻¹))) =
        equator ((fun x => pillow (s * x.1, s' * x.2)) (v * u ^ a, u ^ n)) := by
    intro u v
    rw [hGeq, comp_apply, comp_apply, show f (fh.symm _) = _ from fh.apply_symm_apply _, hgx]
    have e : d * a - n * b = 1 := by linarith
    simp only [torusFun, mul_zpow, ← zpow_natCast, ← zpow_neg, ← zpow_mul]
    rw [mul_assoc (u ^ a), mul_assoc (u ^ (n : ℤ)), ← zpow_add, ← zpow_add,
      show d * a + -↑n * b = 1 by linarith, show d * ↑n + -↑n * d = (0 : ℤ) by ring, zpow_one,
      zpow_zero, mul_one, mul_comm (u ^ a) v]
  set Ψ₀ := coverMap n a d F G cA cB
  have hiff := coverMap_eq_iff (cA := cA) (cB := cB) hn' hadn hF hG hFeq hglue
  set Ψ : LensSpace n (-d) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Quotient.lift Ψ₀ fun x y h
      => (hiff x y).2 (Or.inl h)
  have hΨc : Continuous Ψ := Continuous.quotient_lift (continuous_coverMap hFeq hglue) _
  have hfib : ∀ e e', Ψ e = Ψ e' ↔ e' = e ∨ e' = lensConj n (-d) e := by
    intro e e'
    obtain ⟨x, rfl⟩ : ∃ x, LensSpace.mk n (-d) x = e := Quotient.exists_rep e
    obtain ⟨y, rfl⟩ : ∃ y, LensSpace.mk n (-d) y = e' := Quotient.exists_rep e'
    rw [lensConj_mk]
    refine (hiff x y).trans (or_congr ?_ ?_) <;>
    · rw [eq_comm]
      exact (Quotient.eq (r := lensSetoid n (-d))).symm
  have hq : IsQuotientMap (LensSpace.mk n (-d)) := isQuotientMap_quotient_mk'
  have hlens : ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, LensSpace.mk n (-d) x =
      LensSpace.mk n (-d) y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / n) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / n) ^ (-d * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun x y => Quotient.eq (r := lensSetoid n (-d))
  have := ComplexSphere.compactSpace_of_isQuotientMap hq
  have := ComplexSphere.t2Space_of_cyclic hq (Circle.exp_two_pi_div_pow_self n) hn hlens
  have hΨq : IsQuotientMap Ψ := hΨc.isClosedMap.isQuotientMap hΨc fun p => by
    obtain ⟨x, hx⟩ := surjective_coverMap (cA := cA) (cB := cB) hn' hF hG hFeq hglue p
    exact ⟨LensSpace.mk n (-d) x, hx⟩
  have himg : Ψ '' {e | lensConj n (-d) e = e} =
      F '' (cupCircles ∩ {x | 0 ≤ x.1 2}) ∪ G '' (cupCircles ∩ {x | x.1 2 ≤ 0}) := by
    rw [← coverMap_image_fixed (cA := cA) (cB := cB) hn' hadn hFeq hglue]
    ext p
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ x, LensSpace.mk n (-d) x = e := Quotient.exists_rep e
      exact ⟨x, Quotient.exact (Eq.symm he), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨LensSpace.mk n (-d) x, (Quotient.sound hx).symm, rfl⟩
  have hm : IsCoprime (n : ℤ) (-d) := ⟨-b, -a, by linarith⟩
  obtain ⟨Y, _, Φ, hY, hΦ, hΦτ, hfix⟩ := exists_lensTubes hn hm
  refine ⟨Ψ, ⟨fun p hp => ?_, fun p hp => ?_⟩, hΨc, hfib, himg, fun x hx => ?_, fun x hx => ?_,
    s, s',
    fun x u v h hv hu => ?_⟩
  · exact BranchedCover.isEvenlyCovered_of_involution hΨq (continuous_lensConj _ _)
      (lensConj_lensConj _ _) hfib (himg.symm ▸ hp)
  · have h := BranchedCover.exists_charts_sq_of_involution_prod hY hΨq (continuous_lensConj _ _)
      (lensConj_lensConj _ _) hfib hΦ hΦτ hfix (himg.symm ▸ hp)
    rw [himg] at h
    exact (BranchedCover.exists_charts_sq_iff_polarDouble Ψ _ p).1 h
  · change 0 ≤ (coverMap n a d F G cA cB x).1 2
    rw [coverMap, dif_pos hx, upperMap, hF, hemisphere_apply_two, one_mul]
    exact Real.sqrt_nonneg _
  · change (coverMap n a d F G cA cB x).1 2 ≤ 0
    rw [coverMap_of_ge hFeq hglue hx, lowerPart, hG, hemisphere_apply_two, neg_one_mul]
    exact neg_nonpos.2 (Real.sqrt_nonneg _)
  · have hw : (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ComplexSphere.coord_one_ne_zero_of_le h.le))
    have hdir : ComplexSphere.direction ⟨x, h.le⟩ = u :=
      Circle.ext (mul_left_cancel₀ hw ((ComplexSphere.norm_mul_direction ⟨x, h.le⟩).trans hu.symm))
    have hbd : ComplexSphere.toSolidTorus n (-a) ⟨x, h.le⟩ = boundary (v * u ^ a) (u ^ n) := by
      refine Prod.ext (Subtype.ext ?_) (by rw [ComplexSphere.toSolidTorus_snd, hdir]; rfl)
      rw [ComplexSphere.coe_toSolidTorus_fst, hdir, neg_neg]
      simp only [boundary, Circle.coe_mul]
      rw [← hv, ← mul_assoc, ← Complex.ofReal_mul,
        (ComplexSphere.sqrt_two_mul_norm_eq_one_iff x).2 h, Complex.ofReal_one, one_mul]
    change coverMap n a d F G cA cB x = _
    rw [coverMap, dif_pos h.le, upperMap,
      hemisphere_of_norm_eq_one (p := pillow (s * (v * u ^ a), s' * u ^ n)), hFeq]
    simp only [hbd, cA.apply_boundary]

end Knot.TwoBridgeCover
