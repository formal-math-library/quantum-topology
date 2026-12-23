/-
The interior pictures of strands as ribbon diagrams in the cube: crossings and positive braids.
-/
import Canon.Skein.SLn.Pictures
import Canon.Lemmas.Garside.Inversion
import Canon.Lemmas.Skein.SLnCounit.BraidLanes

/-!
# The interior pictures as ribbon diagrams

The standard ball `[-3, 3]³` is sent onto the cube by `(x, y, z) ↦ ((z + 3)/6, (3 - y)/6,
(x + 3)/6)`, so that the strands of the pictures run upwards. The pictures of strands over graphs
become the figures of lanes, whose values are the braidings.

## Main definitions and results

* `Skein.SLnCounit.ballCube`, `Skein.SLnCounit.ballCubeFigure`: the ball as the cube.
* `Skein.SLnCounit.exists_crossing_diagrams`: the crossing relation.
* `Skein.SLnCounit.exists_braid_diagrams`: the values of the positive braids, in a sum with the
  coefficients of the relation of a sink next to a source.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff
open HeckeAlgebraB.TensorRep (posL posR)

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The linear part of the map of the standard ball onto the cube. -/
def ballCubeLin : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (6 : ℝ)⁻¹ • (EuclideanSpace.proj (2 : Fin 3)).prod
    ((-EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (0 : Fin 3)))

/-- The standard ball as the cube: `(x, y, z) ↦ ((z + 3)/6, (3 - y)/6, (x + 3)/6)`. -/
def ballCube (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  ballCubeLin p + (1 / 2, 1 / 2, 1 / 2)

/-- The linear part in coordinates. -/
theorem ballCubeLin_apply (p : EuclideanSpace ℝ (Fin 3)) :
    ballCubeLin p = (p 2 / 6, -p 1 / 6, p 0 / 6) := by
  simp [ballCubeLin, div_eq_inv_mul]

/-- The map in coordinates. -/
theorem ballCube_apply (p : EuclideanSpace ℝ (Fin 3)) :
    ballCube p = ((p 2 + 3) / 6, (3 - p 1) / 6, (p 0 + 3) / 6) := by
  rw [ballCube, ballCubeLin_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The points of a picture in the standard ball, in the cube and coloured by the vector
representation. -/
def ballCubeFigure (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v) :=
  (fun z => (ballCube z.1, ballCubeLin z.2.1, ballCubeLin z.2.2, colour v)) ''
    (A ∩ pairsOver standardBall)

/-- The empty picture gives the empty figure. -/
theorem ballCubeFigure_empty : ballCubeFigure (R := R) (n := n) v ∅ = ∅ := by
  simp [ballCubeFigure]

/-- A union of pictures gives the union of their figures. -/
theorem ballCubeFigure_iUnion {ι : Sort*}
    (A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    ballCubeFigure (R := R) (n := n) v (⋃ i, A i) = ⋃ i, ballCubeFigure v (A i) := by
  simp [ballCubeFigure, iUnion_inter, image_iUnion]

/-- The velocity of a curve of space. -/
theorem curveVelocity_univ (F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    curveVelocity F univ t = deriv (fun s => (F s).proj) t := by
  rw [curveVelocity, mfderivWithin_univ, mfderiv_eq_fderiv]
  rfl

/-- **A curve that runs in the first direction through the ball** becomes the ribbon along its
image. -/
theorem ballCubeFigure_framedPoints (γ N : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : Differentiable ℝ γ)
    (h0 : ∀ t, γ t 0 = t) (h1 : ∀ t, |γ t 1| ≤ 3) (h2 : ∀ t, |γ t 2| ≤ 3) :
    ballCubeFigure (R := R) (n := n) v (framedPoints (fun t => ⟨γ t, N t⟩) univ) =
      (curveFigure (fun s => ballCube (γ (6 * s - 3))) (fun s => ballCubeLin (N (6 * s - 3))) 1
        (colour v : VectorCat R n v)).1 := by
  have hd : ∀ s, deriv (fun s => ballCube (γ (6 * s - 3))) s =
      (6 : ℝ) • ballCubeLin (deriv γ (6 * s - 3)) := fun s => by
    have h := (hγ (6 * s - 3)).hasDerivAt.scomp s
      (((hasDerivAt_id s).const_mul (6 : ℝ)).sub_const 3)
    have h' := (ballCubeLin.hasFDerivAt.comp_hasDerivAt s h).add_const
      ((1 : ℝ) / 2, (1 : ℝ) / 2, (1 : ℝ) / 2)
    simpa [ballCube, Function.comp_def] using h'.deriv
  have hball : ∀ t, γ t ∈ standardBall ↔ t ∈ Icc (-3 : ℝ) 3 := fun t => by
    refine ⟨fun h => ?_, fun h k => ?_⟩
    · have := h 0
      rw [h0] at this
      exact abs_le.1 this
    · fin_cases k
      · simpa [h0] using abs_le.2 h
      · exact h1 t
      · exact h2 t
  ext z
  constructor
  · rintro ⟨_, ⟨⟨t, -, a, b, c, ha, hb, rfl⟩, ht⟩, rfl⟩
    have ht' := (hball t).1 ht
    refine ⟨(t + 3) / 6, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, a / 6, by positivity, b, hb,
      c / 6, ?_⟩
    have e : 6 * ((t + 3) / 6) - 3 = t := by ring
    simp only [hd, e, curveVelocity_univ, mul_one, smul_smul,
      show ∀ r : ℝ, r / 6 * 6 = r from fun r => by ring]
    exact Prod.ext rfl (Prod.ext (map_smul ballCubeLin _ _) (Prod.ext
      ((map_add ballCubeLin _ _).trans
        (congrArg₂ (· + ·) (map_smul ballCubeLin _ _) (map_smul ballCubeLin _ _))) rfl))
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨⟨6 * s - 3, mem_univ _, x * 6, y, w * 6, by positivity, hy, rfl⟩,
      (hball _).2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, ?_⟩
    simp only [hd, curveVelocity_univ, mul_one, smul_smul]
    exact Prod.ext rfl (Prod.ext (map_smul ballCubeLin _ _) (Prod.ext
      ((map_add ballCubeLin _ _).trans
        (congrArg₂ (· + ·) (map_smul ballCubeLin _ _) (map_smul ballCubeLin _ _))) rfl))

/-! ### Strands over graphs as lanes -/

/-- The second coordinate in the cube of a strand from `a` to `b` at a height. -/
def strandY (a b t : ℝ) : ℝ :=
  (3 - (a + (b - a) * Real.smoothTransition (3 * t - 1))) / 6

/-- The first coordinate in the cube of a strand of height `h` at a height. -/
def strandX (h t : ℝ) : ℝ :=
  (h * hill (6 * t - 3) + 3) / 6

/-- The strands over graphs from the places `a` to the places `b` with the heights `h`, as
lanes. -/
def pictureLanes {k : ℕ} (a b h : Fin k → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hh : ∀ i, |h i| ≤ 1) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hsep : ∀ i j, a i < a j → b j < b i → h i ≠ h j) : Lanes k where
  pos i t := (strandX (h i) t, strandY (a i) (b i) t)
  contDiff_pos i := by
    have h1 : ContDiff ℝ ∞ hill :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    exact (((contDiff_const.mul (h1.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const))).add contDiff_const).div_const _).prodMk
      ((contDiff_const.sub (contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
          contDiff_const))))).div_const _)
  pos_mem i t := by
    have h1 : 0 ≤ hill (6 * t - 3) := Real.smoothTransition.nonneg _
    have h2 : hill (6 * t - 3) ≤ 1 := Real.smoothTransition.le_one _
    have h3 := Real.smoothTransition.nonneg (3 * t - 1)
    have h4 := Real.smoothTransition.le_one (3 * t - 1)
    obtain ⟨ha1, ha2⟩ := abs_le.1 (ha i)
    obtain ⟨hb1, hb2⟩ := abs_le.1 (hb i)
    obtain ⟨hh1, hh2⟩ := abs_le.1 (hh i)
    simp only [openSquare, mem_prod, mem_Ioo, strandX, strandY]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  pos_injective i j t he := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have key : ∀ i j, a i < a j → strandX (h i) t = strandX (h j) t →
        strandY (a i) (b i) t = strandY (a j) (b j) t → False := by
      intro i j hij h1 h2
      have hs0 := Real.smoothTransition.nonneg (3 * t - 1)
      have hs1 := Real.smoothTransition.le_one (3 * t - 1)
      simp only [strandX, strandY] at h1 h2
      rcases lt_or_gt_of_ne (hbi.ne (show i ≠ j from fun e => hij.ne (congrArg a e))) with hb | hb
      · nlinarith [mul_nonneg hs0 (sub_nonneg.2 hb.le),
          mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hij.le)]
      · by_cases hz : hill (6 * t - 3) = 0
        · have hz' : 1 ≤ (6 * t - 3) * (6 * t - 3) :=
            sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 hz)
          rcases le_total (6 * t - 3) 0 with hn | hp
          · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)] at h2
            linarith
          · rw [Real.smoothTransition.one_of_one_le (by nlinarith)] at h2
            linarith
        · exact hsep i j hij hb (mul_right_cancel₀ hz (by linarith))
    by_contra hne
    rcases lt_or_gt_of_ne (hai.ne hne) with h | h
    · exact key i j h h1 h2
    · exact key j i h h1.symm h2.symm
  const_near := by
    refine ⟨1 / 3, by norm_num, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have h1 : 3 * t - 1 ≤ 0 := by linarith
      have h2 : 1 - (6 * t - 3) * (6 * t - 3) ≤ 0 := by nlinarith
      simp only [strandX, strandY, hill, Real.smoothTransition.zero_of_nonpos h1,
        Real.smoothTransition.zero_of_nonpos h2]
      norm_num [Real.smoothTransition.zero_of_nonpos]
    · have h1 : 1 ≤ 3 * t - 1 := by linarith
      have h2 : 1 - (6 * t - 3) * (6 * t - 3) ≤ 0 := by nlinarith
      simp only [strandX, strandY, hill, Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.zero_of_nonpos h2]
      norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
  fst_zero i := by
    norm_num [strandX, hill, Real.smoothTransition.zero_of_nonpos]
  fst_one i := by
    norm_num [strandX, hill, Real.smoothTransition.zero_of_nonpos]

section PictureLanes

variable {k : ℕ} {a b h : Fin k → ℝ} (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
  (hh : ∀ i, |h i| ≤ 1) (hai : Function.Injective a) (hbi : Function.Injective b)
  (hsep : ∀ i j, a i < a j → b j < b i → h i ≠ h j)

/-- The start of strands over graphs. -/
theorem pictureLanes_pos_zero (i : Fin k) :
    (pictureLanes a b h ha hb hh hai hbi hsep).pos i 0 = (1 / 2, (3 - a i) / 6) := by
  norm_num [pictureLanes, strandX, strandY, hill, Real.smoothTransition.zero_of_nonpos]

/-- The end of strands over graphs. -/
theorem pictureLanes_pos_one (i : Fin k) :
    (pictureLanes a b h ha hb hh hai hbi hsep).pos i 1 = (1 / 2, (3 - b i) / 6) := by
  norm_num [pictureLanes, strandX, strandY, hill, Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.one_of_one_le]

/-- Strands over graphs are layered by a rank that orders the strands that are exchanged as their
heights do. -/
theorem layered_pictureLanes (rank : Fin k → ℝ)
    (hr : ∀ i j, a i < a j → b j < b i → (rank i < rank j ↔ h i < h j)) :
    (pictureLanes a b h ha hb hh hai hbi hsep).Layered rank := by
  intro t i j hy hij
  have hs0 := Real.smoothTransition.nonneg (3 * t - 1)
  have hs1 := Real.smoothTransition.le_one (3 * t - 1)
  change strandY (a i) (b i) t = strandY (a j) (b j) t at hy
  show strandX (h i) t < strandX (h j) t
  simp only [strandY] at hy
  have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  have hcases : (a i < a j ∧ b j < b i) ∨ (a j < a i ∧ b i < b j) := by
    rcases lt_or_gt_of_ne (hai.ne hne) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hbi.ne hne) with h2 | h2
    · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le),
        mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h1.le)]
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le),
        mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h1.le)]
  have hh' : h i < h j := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hr i j h1 h2).1 hij
    · rcases lt_trichotomy (h i) (h j) with h3 | h3 | h3
      · exact h3
      · exact absurd h3.symm (hsep j i h1 h2)
      · exact absurd ((hr j i h1 h2).2 h3) hij.not_gt
  have hpos : 0 < hill (6 * t - 3) := by
    refine Real.smoothTransition.pos_of_pos ?_
    by_contra hle
    rcases le_total (6 * t - 3) 0 with hn | hp
    · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)] at hy
      rcases hcases with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    · rw [Real.smoothTransition.one_of_one_le (by nlinarith)] at hy
      rcases hcases with ⟨-, h2⟩ | ⟨-, h2⟩ <;> linarith
  simp only [strandX]
  have := mul_lt_mul_of_pos_right hh' hpos
  linarith

/-- **The figure of strands over graphs.** -/
theorem ballCubeFigure_strands :
    ballCubeFigure v (⋃ i, WebPicture.strand (a i) (b i) (h i)) =
      (((pictureLanes a b h ha hb hh hai hbi hsep).points
        (colour v : VectorCat R n v)).figure).1 := by
  rw [ballCubeFigure_iUnion, MovingPoints.figure_eq_iSup_curveFigure, Prod.fst_iSup,
    iSup_eq_iUnion]
  refine iUnion_congr fun i => ?_
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    !₂[t, a i + (b i - a i) * Real.smoothTransition ((t + 1) / 2), h i * hill t]
  have hγ : Differentiable ℝ γ := by
    have h1 : Differentiable ℝ hill := ((Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.sub (contDiff_id.mul contDiff_id))).differentiable (by simp)
    have h2 : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    refine differentiable_euclidean.2 fun j => ?_
    fin_cases j
    · exact differentiable_id
    · exact (differentiable_const _).add ((differentiable_const _).mul
        (h2.comp ((differentiable_id.add_const 1).div_const 2)))
    · exact (differentiable_const _).mul h1
  have hb1 : ∀ t, |γ t 1| ≤ 3 := fun t => by
    have h3 := Real.smoothTransition.nonneg ((t + 1) / 2)
    have h4 := Real.smoothTransition.le_one ((t + 1) / 2)
    obtain ⟨ha1, ha2⟩ := abs_le.1 (ha i)
    obtain ⟨hb1, hb2⟩ := abs_le.1 (hb i)
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp [γ] <;> nlinarith
  have hb2 : ∀ t, |γ t 2| ≤ 3 := fun t => by
    have h3 : 0 ≤ hill t := Real.smoothTransition.nonneg _
    have h4 : hill t ≤ 1 := Real.smoothTransition.le_one _
    obtain ⟨hh1, hh2⟩ := abs_le.1 (hh i)
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp [γ] <;> nlinarith
  refine (ballCubeFigure_framedPoints v γ (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    hγ (fun t => by simp [γ]) hb1 hb2).trans ?_
  have hN : ballCubeLin (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      (6 : ℝ)⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp [ballCubeLin_apply]
  have hc : (fun s => ballCube (γ (6 * s - 3))) =
      ((pictureLanes a b h ha hb hh hai hbi hsep).points (colour v : VectorCat R n v)).curve i := by
    funext s
    simp [γ, ballCube_apply, MovingPoints.curve, Lanes.points, Lanes.tracks, pictureLanes, strandX,
      strandY,
      show (6 * s - 3 + 1) / 2 = 3 * s - 1 by ring]
  rw [hc]
  ext z
  simp only [curveFigure, curveFigureOn, mem_ofPred_eq, hN, smul_smul, MovingPoints.normal,
    Lanes.points, Lanes.tracks, outward, if_true]
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * 6⁻¹, by positivity, e, rfl⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * 6, by positivity, e,
      by rw [show y * 6 * (6 : ℝ)⁻¹ = y by ring]⟩

end PictureLanes

/-! ### The crossing -/

/-- The value of the crossing of the first two of two factors. -/
theorem neighbourHom_two {V : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V]
    [RightRigidCategory V] (c : V) :
    Lanes.neighbourHom c 2 (0 : Fin 1) = (β_ c c).hom := by
  show (tensorListAppend [c, c] []).inv ≫ ((β_ c c).hom ▷ (𝟙_ V)) ≫
    (tensorListAppend [c, c] []).hom = (β_ c c).hom
  refine (Iso.inv_comp_eq _).2 ?_
  rw [tensorListAppend_nil_right]
  erw [Category.comp_id]
  exact rightUnitor_naturality _

/-- The places `1/2`, `-1/2` of two strands are in the ball. -/
theorem abs_places_le (i : Fin 2) : |(![1 / 2, -1 / 2] : Fin 2 → ℝ) i| ≤ 1 := by
  fin_cases i <;> simp [abs_le] <;> norm_num

/-- The places `-1/2`, `1/2` of two strands are in the ball. -/
theorem abs_places_le' (i : Fin 2) : |(![-1 / 2, 1 / 2] : Fin 2 → ℝ) i| ≤ 1 := by
  fin_cases i <;> simp [abs_le] <;> norm_num

/-- The places `1/2`, `-1/2` differ. -/
theorem places_injective : Function.Injective (![1 / 2, -1 / 2] : Fin 2 → ℝ) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at e)

/-- The places `-1/2`, `1/2` differ. -/
theorem places_injective' : Function.Injective (![-1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at e)

/-- Heights `h` and `-h` are in the ball. -/
theorem abs_heights_le {h : ℝ} (hh : |h| ≤ 1) (i : Fin 2) :
    |(![h, -h] : Fin 2 → ℝ) i| ≤ 1 := by
  fin_cases i
  · exact hh
  · exact (abs_neg h).trans_le hh

/-- Opposite nonzero heights differ. -/
theorem heights_ne {h : ℝ} (h0 : h ≠ 0) (i j : Fin 2)
    (hij : (![1 / 2, -1 / 2] : Fin 2 → ℝ) i < (![1 / 2, -1 / 2] : Fin 2 → ℝ) j) :
    (![h, -h] : Fin 2 → ℝ) i ≠ (![h, -h] : Fin 2 → ℝ) j := by
  intro e
  fin_cases i <;> fin_cases j <;> simp at hij e <;>
    first | linarith | exact h0 (by linarith)

/-- Two lanes in the places of the crossing pictures, of heights `h` and `-h`. -/
def crossingLanes (h : ℝ) (hh : |h| ≤ 1) (h0 : h ≠ 0) : Lanes 2 :=
  pictureLanes ![1 / 2, -1 / 2] ![-1 / 2, 1 / 2] ![h, -h] abs_places_le abs_places_le'
    (abs_heights_le hh) places_injective places_injective' fun i j hij _ => heights_ne h0 i j hij

/-- Two lanes in the places of the parallel picture. -/
def parallelLanes : Lanes 2 :=
  pictureLanes ![1 / 2, -1 / 2] ![1 / 2, -1 / 2] ![0, 0] abs_places_le abs_places_le
    (fun i => by fin_cases i <;> simp) places_injective places_injective
    fun _ _ h1 h2 => absurd h1 h2.not_gt

/-- A relation between morphisms stays one between their conjugates. -/
theorem eq_zero_of_comp {V : Type*} [Category V] [Preadditive V] [Linear R V] {A B A' : V}
    (a : A ⟶ B) (b : B ⟶ A') (f g e : B ⟶ B) (x y z : R) (h : x • f + y • g + z • e = 0) :
    x • (a ≫ f ≫ b) + y • (a ≫ g ≫ b) + z • (a ≫ e ≫ b) = 0 := by
  have := congrArg (fun k => a ≫ k ≫ b) h
  simpa only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Limits.zero_comp, Limits.comp_zero] using this

/-- **The crossing relation**: the pictures of the two crossings and of two parallel strands are
the figures of diagrams between the same centred objects, whose values satisfy the relation of
the crossings at `p = v ^ 2`. -/
theorem exists_crossing_diagrams (hθ : TensorCat.IsRibbon (VectorCat.twist R n v)) :
    ∃ (X Y : Boundary (VectorCat R n v)) (hX : X.IsCentred) (hY : Y.IsCentred)
      (E : Fin 3 → Diagram X Y),
      (∀ i, (E i).strandFigure = ballCubeFigure v
          (![WebPicture.crossing 1, WebPicture.crossing (-1), WebPicture.parallel] i) ∧
        (E i).couponFigure = ∅) ∧
      ∑ i, ![((v ^ 2 : Rˣ) : R), -(((v ^ 2)⁻¹ : Rˣ) : R),
        -(((((v ^ 2) ^ n : Rˣ) : R)) - ((((v ^ 2) ^ n)⁻¹ : Rˣ) : R))] i •
          (E i).presentedVal hθ hX hY = 0 := by
  set c : VectorCat R n v := colour v
  let P := crossingLanes 1 (by norm_num) one_ne_zero
  let M := crossingLanes (-1) (by norm_num) (by norm_num)
  let T := parallelLanes
  have hT0 : StrictMono fun p => (T.pos p 0).2 := fun p q h => by
    simp only [T, parallelLanes, pictureLanes_pos_zero]
    revert h
    fin_cases p <;> fin_cases q <;> norm_num
  have hP0 : StrictMono fun p => (P.pos p 0).2 := fun p q h => by
    simp only [P, crossingLanes, pictureLanes_pos_zero]
    revert h
    fin_cases p <;> fin_cases q <;> norm_num
  have hP1 : StrictMono fun p => (P.pos (Equiv.swap 0 1 p) 1).2 := fun p q h => by
    simp only [P, crossingLanes, pictureLanes_pos_one]
    revert h
    fin_cases p <;> fin_cases q <;> norm_num
  have hinj : Function.Injective ![(1 : ℝ), -1] := fun i j e => by
    revert e; fin_cases i <;> fin_cases j <;> norm_num
  have hPl : P.Layered ![1, -1] := layered_pictureLanes _ _ _ _ _ _ _ fun i j _ _ => Iff.rfl
  have hPv : P.value hθ c = (β_ c c).hom := by
    rw [← neighbourHom_two]
    exact Lanes.value_swap hθ c 2 P (0 : Fin 1) ![1, -1] hinj (by norm_num) hPl hP0 hP1
  have hTv : T.value hθ c = 𝟙 _ := by
    rw [← Lanes.value_straight hθ c 2]
    refine Lanes.value_eq_of_perm hθ c T _ hinj (layered_pictureLanes _ _ _ _ _ _ _
      fun i j h1 h2 => absurd h1 h2.not_gt) (Lanes.layered_slide _ _ _ _ _) 1 hT0
      (fun p q h => by simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos 2 h)
      (fun p q h => by
        simp only [T, parallelLanes, pictureLanes_pos_one]
        revert h
        fin_cases p <;> fin_cases q <;> norm_num)
      (fun p q h => by simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos 2 h)
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hPM : ∀ p, P.pos p 1 = (M.reindex s).pos p 0 := fun p => by
    simp only [P, M, crossingLanes, Lanes.reindex, pictureLanes_pos_zero, pictureLanes_pos_one, s]
    fin_cases p <;> norm_num
  have hMv : M.value hθ c = (β_ c c).inv := by
    have hMl : (M.reindex s).Layered ![1, -1] := by
      have h := layered_pictureLanes (a := ![1 / 2, -1 / 2]) (b := ![-1 / 2, 1 / 2])
        (h := ![-1, -(-1)]) (fun i => by fin_cases i <;> norm_num [abs_of_neg])
        (fun i => by fin_cases i <;> norm_num [abs_of_neg])
        (fun i => by fin_cases i <;> norm_num)
        (fun i j e => by revert e; fin_cases i <;> fin_cases j <;> norm_num)
        (fun i j e => by revert e; fin_cases i <;> fin_cases j <;> norm_num)
        (fun i j h1 _ => by revert h1; fin_cases i <;> fin_cases j <;> norm_num)
        (fun i => ![(1 : ℝ), -1] (s i)) fun i j _ _ => by
          fin_cases i <;> fin_cases j <;> norm_num [s]
      intro t p q hy hpq
      exact h t (s p) (s q) hy (by simpa [s] using hpq)
    have h := Lanes.value_eq_of_perm hθ c (P.concat (M.reindex s) hPM) (Lanes.straight 2) hinj
      (hPl.concat hMl hPM) (Lanes.layered_slide _ _ _ _ _) 1
      (fun p q h => by
        simp only [Lanes.concat_pos_zero]
        exact hP0 h)
      (fun p q h => by simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos 2 h)
      (fun p q h => by
        simp only [Lanes.concat_pos_one, Lanes.reindex, M, crossingLanes, pictureLanes_pos_one,
          Equiv.Perm.one_apply, s]
        revert h
        fin_cases p <;> fin_cases q <;> norm_num)
      (fun p q h => by simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos 2 h)
    rw [Lanes.value_concat, Lanes.value_reindex, hPv, Lanes.value_straight] at h
    exact (Iso.hom_comp_eq_id _).1 h
  set X := (T.points c).boundary 0
  have hsame : ∀ (L : Lanes 2) (t : ℝ), range (fun i => (L.pos i t).2) =
      range (fun i => (T.pos i 0).2) → (∀ i, (L.pos i t).1 = 1 / 2) →
      X.pts = ((L.points c).boundary t).pts := by
    intro L t hr h1
    have e : ∀ (L : Lanes 2) (t : ℝ), (∀ i, (L.pos i t).1 = 1 / 2) →
        ((L.points c).boundary t).pts =
          (fun y => (((1 : ℝ) / 2, y), ((1 : ℝ), (0 : ℝ)), c, true)) ''
            range fun i => (L.pos i t).2 := fun L t h => by
      rw [← range_comp]
      exact congrArg range (funext fun i => Prod.ext (Prod.ext (h i) rfl) rfl)
    rw [e L t h1, hr, ← e T 0 T.fst_zero]
  have hrange : ∀ (L : Lanes 2) (t : ℝ) (e : Equiv.Perm (Fin 2)),
      (∀ i, (L.pos (e i) t).2 = (T.pos i 0).2) →
      range (fun i => (L.pos i t).2) = range (fun i => (T.pos i 0).2) := fun L t e he => by
    rw [← e.surjective.range_comp]
    exact congrArg range (funext he)
  have hends : ∀ i : Fin 3, X.pts = (((![P, M, T] i).points c).boundary 0).pts ∧
      X.pts = (((![P, M, T] i).points c).boundary 1).pts := by
    intro i
    refine ⟨hsame _ _ (hrange _ _ 1 ?_) (Lanes.fst_zero _),
      hsame _ _ (hrange _ _ (if i = 2 then 1 else s) ?_) (Lanes.fst_one _)⟩ <;>
    · intro p
      fin_cases i <;> fin_cases p <;>
        simp [P, M, T, s, crossingLanes, parallelLanes, pictureLanes_pos_zero,
          pictureLanes_pos_one]
  choose E hE using fun i : Fin 3 =>
    ((![P, M, T] i).points c).exists_diagram X X (hends i).1 (hends i).2
  refine ⟨X, X, T.isCentred_zero c, T.isCentred_zero c, E, fun i => ⟨?_, ?_⟩, ?_⟩
  · refine (congrArg Prod.fst (hE i)).trans ?_
    have hu : ∀ A : Fin 2 → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        (⋃ j, A j) = A 0 ∪ A 1 := fun A => by
      ext z
      simp [Fin.exists_fin_two]
    fin_cases i <;>
      simp only [P, M, T, c, crossingLanes, parallelLanes, ← ballCubeFigure_strands, hu,
        WebPicture.crossing, WebPicture.parallel, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceFinMk, neg_neg]
  · exact congrArg Prod.snd (hE i)
  · simp only [fun i => Lanes.presentedVal_eq hθ c (![P, M, T] i) (T.isCentred_zero c)
      (T.isCentred_zero c) (hends i).1 (hends i).2 (hE i), Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hPv, hMv, hTv]
    have h := VectorCat.braiding_skein (R := R) (n := n) v false
    rw [← sub_eq_zero, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul] at h
    exact eq_zero_of_comp _ _ _ _ _ _ _ _ h

/-! ### Positive braids -/

/-- The exchange of the order of the places on both sides, and the inverse. -/
def revConjInv (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * σ⁻¹ * Fin.revPerm

/-- `Skein.SLnCounit.revConjInv` is an involution. -/
theorem revConjInv_revConjInv (σ : Equiv.Perm (Fin n)) : revConjInv (revConjInv σ) = σ := by
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 :=
    Equiv.ext fun i => Fin.rev_rev i
  have h' : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := inv_eq_of_mul_eq_one_right h
  simp only [revConjInv, mul_inv_rev, inv_inv, h', ← mul_assoc, h, one_mul]
  rw [mul_assoc, h, mul_one]

/-- The exchange keeps the number of inversions. -/
theorem invCount_revConjInv (σ : Equiv.Perm (Fin n)) :
    Garside.Perm.invCount (revConjInv σ) = Garside.Perm.invCount σ := by
  have hmem : ∀ p : Fin n × Fin n, p ∈ Garside.Perm.inversions (revConjInv σ) ↔
      p.1 < p.2 ∧ σ⁻¹ p.1.rev < σ⁻¹ p.2.rev := fun p => by
    rw [Garside.Perm.mem_inversions]
    simp [revConjInv, Fin.rev_lt_rev]
  refine Finset.card_nbij' (fun p => (σ⁻¹ p.1.rev, σ⁻¹ p.2.rev))
    (fun p => ((σ p.1).rev, (σ p.2).rev)) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => by simp)
    fun p _ => by simp
  · obtain ⟨h1, h2⟩ := (hmem p).1 hp
    exact Garside.Perm.mem_inversions.2 ⟨h2, by simpa [Fin.rev_lt_rev] using h1⟩
  · obtain ⟨h1, h2⟩ := Garside.Perm.mem_inversions.1 hp
    exact (hmem _).2 ⟨by simpa [Fin.rev_lt_rev] using h2, by simpa using h1⟩

/-- Conjugating a combination of morphisms by morphisms. -/
theorem conj_sum_smul {V : Type*} [Category V] [Preadditive V] [Linear R V] {ι : Type*}
    [Fintype ι] {A₀ A A₁ B₀ B : V} (a : A₀ ⟶ A) (a' : A ⟶ A₁) (f : ι → (A₁ ⟶ B₀)) (d : B₀ ⟶ B)
    {B₁ : V} (d' : B ⟶ B₁) (x : ι → R) :
    a ≫ a' ≫ (∑ i, x i • f i) ≫ d ≫ d' = ∑ i, x i • (a ≫ (a' ≫ f i ≫ d) ≫ d') := by
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]

/-- The places of the strands increase. -/
theorem strictMono_strandPos : StrictMono (WebPicture.strandPos n) := fun i j h => by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h' : (i : ℝ) < j := Nat.cast_lt.2 h
  simp only [WebPicture.strandPos]
  exact div_lt_div_of_pos_right (by linarith) hn

/-- The places of the strands are in the ball. -/
theorem abs_strandPos_le_one (i : Fin n) : |WebPicture.strandPos n i| ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [WebPicture.strandPos, abs_le, le_div_iff₀ hn, div_le_iff₀ hn]
  exact ⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], by linarith⟩

/-- The height of the strand at a place, counted from above. -/
def braidHeight (p : Fin n) : ℝ :=
  (((Fin.rev p : Fin n) : ℝ) + 1) / n

/-- The heights of the strands decrease. -/
theorem strictAnti_braidHeight : StrictAnti (braidHeight (n := n)) := fun p q h => by
  have h' : ((Fin.rev q : Fin n) : ℝ) < (Fin.rev p : Fin n) :=
    Nat.cast_lt.2 (Fin.rev_lt_rev.2 h)
  simp only [braidHeight]
  exact div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.2 p.pos)

/-- The lanes of a positive braid: the strands are numbered from the top. -/
def braidLanes (σ : Equiv.Perm (Fin n)) : Lanes n :=
  pictureLanes (fun p => WebPicture.strandPos n p.rev)
    (fun p => WebPicture.strandPos n (σ p.rev)) braidHeight
    (fun _ => abs_strandPos_le_one _) (fun _ => abs_strandPos_le_one _)
    (fun p => by
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 p.pos
      have h1 : ((Fin.rev p : Fin n) : ℝ) + 1 ≤ n := by exact_mod_cast (Fin.rev p).isLt
      rw [braidHeight, abs_of_pos (by positivity), div_le_one hn]
      exact h1)
    (strictMono_strandPos.injective.comp Fin.rev_injective)
    (strictMono_strandPos.injective.comp (σ.injective.comp Fin.rev_injective))
    fun _ _ hij _ => strictAnti_braidHeight.injective.ne fun e => hij.ne (by rw [e])

/-- The starts of the lanes of a positive braid. -/
theorem braidLanes_pos_zero (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    (braidLanes σ).pos p 0 = (1 / 2, (3 - WebPicture.strandPos n p.rev) / 6) :=
  pictureLanes_pos_zero _ _ _ _ _ _ p

/-- The ends of the lanes of a positive braid. -/
theorem braidLanes_pos_one (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    (braidLanes σ).pos p 1 = (1 / 2, (3 - WebPicture.strandPos n (σ p.rev)) / 6) :=
  pictureLanes_pos_one _ _ _ _ _ _ p

/-- **The positive braids**: their pictures are the figures of diagrams between the same two
centred objects, and the sum of their values with the coefficients of the relation of a sink next
to a source at `p = v ^ 2` is the value of the vertices, compared with the ends by isomorphisms
that rebracket. -/
theorem exists_braid_diagrams (hθ : TensorCat.IsRibbon (VectorCat.twist R n v)) :
    ∃ (X : Boundary (VectorCat R n v)) (hX : X.IsCentred)
      (_ : X.pts = range fun i : Fin n =>
        (((1 : ℝ) / 2, (3 - WebPicture.strandPos n i) / 6), ((1 : ℝ), (0 : ℝ)), colour v, true))
      (e : X.evalObj = tensorList (List.replicate n (colour v)))
      (E : Equiv.Perm (Fin n) → Diagram X X),
      (∀ σ, (E σ).strandFigure = ballCubeFigure v (WebPicture.braid σ) ∧
        (E σ).couponFigure = ∅) ∧
      ∑ σ : Equiv.Perm (Fin n), ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
          (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
            (E σ).presentedVal hθ hX hX =
        eqToHom e ≫ (listPowIso n v false n).hom ≫
          (VectorCat.vertexInHom v false ≫ VectorCat.vertexOutHom v false) ≫
            (listPowIso n v false n).inv ≫ eqToHom e.symm := by
  set c : VectorCat R n v := colour v
  choose w hw hlen hval using fun π : Equiv.Perm (Fin n) => exists_word_value false hθ π
  let L : Equiv.Perm (Fin n) → List (Fin (n - 1)) := fun τ => w τ⁻¹
  have hperm : ∀ τ, adjPerm (L τ) = τ := fun τ => by rw [hw, inv_inv]
  have hLlen : ∀ τ : Equiv.Perm (Fin n), (L τ).length = QuantumGroup.inversions τ := fun τ =>
    (hlen _).trans (Garside.Perm.invCount_inv τ)
  have hvalue : ∀ σ, (braidLanes σ).value hθ c = (listPowIso n v false n).hom ≫
      VectorCat.braidWordHom v false n (L (revConjInv σ)) ≫ (listPowIso n v false n).inv :=
    fun σ => hval (revConjInv σ)⁻¹ (braidLanes σ) braidHeight strictAnti_braidHeight
      (layered_pictureLanes _ _ _ _ _ _ _ fun _ _ _ _ => Iff.rfl)
      (fun p q h => by
        have := strictMono_strandPos (Fin.rev_lt_rev.2 h)
        simp only [braidLanes_pos_zero]
        linarith)
      (fun p q h => by
        have := strictMono_strandPos (Fin.rev_lt_rev.2 h)
        simp only [inv_inv]
        simp only [braidLanes_pos_one, revConjInv, Equiv.Perm.mul_apply,
          Fin.revPerm_apply, Fin.rev_rev, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        linarith)
  set X := ((braidLanes 1).points c).boundary 0
  have hXp : X.pts = range fun i : Fin n =>
      (((1 : ℝ) / 2, (3 - WebPicture.strandPos n i) / 6), ((1 : ℝ), (0 : ℝ)), c, true) := by
    refine Eq.trans ?_ (Fin.rev_surjective.range_comp _)
    exact congrArg range (funext fun p => Prod.ext (braidLanes_pos_zero 1 p) rfl)
  have hends : ∀ σ, X.pts = (((braidLanes σ).points c).boundary 0).pts ∧
      X.pts = (((braidLanes σ).points c).boundary 1).pts := fun σ => by
    refine ⟨congrArg range (funext fun p => Prod.ext ?_ rfl), hXp.trans ?_⟩
    · exact (braidLanes_pos_zero 1 p).trans (braidLanes_pos_zero σ p).symm
    · refine ((σ.surjective.comp Fin.rev_surjective).range_comp _).symm.trans ?_
      exact congrArg range (funext fun p => Prod.ext (braidLanes_pos_one σ p).symm rfl)
  choose E hE using fun σ =>
    ((braidLanes σ).points c).exists_diagram X X (hends σ).1 (hends σ).2
  refine ⟨X, (braidLanes 1).isCentred_zero c, hXp, Lanes.evalObj_eq c (hends 1).1, E,
    fun σ => ⟨?_, congrArg Prod.snd (hE σ)⟩, ?_⟩
  · refine (congrArg Prod.fst (hE σ)).trans ((ballCubeFigure_strands v _ _ _ _ _ _).symm.trans ?_)
    exact congrArg _ (Fin.rev_surjective.iUnion_comp fun i : Fin n =>
      WebPicture.strand (WebPicture.strandPos n i) (WebPicture.strandPos n (σ i))
        (((i : ℝ) + 1) / n))
  · rw [VectorCat.vertexInHom_comp_vertexOutHom v false hperm hLlen]
    let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
      Function.Involutive.toPerm revConjInv revConjInv_revConjInv
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Eq.trans ?_ (conj_sum_smul _ _ _ _ _ _).symm
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Lanes.presentedVal_eq hθ c (braidLanes σ) _ _ (hends σ).1 (hends σ).2 (hE σ), hvalue,
      show QuantumGroup.inversions ⇑(e σ) = Garside.Perm.invCount σ from invCount_revConjInv σ]
    rfl

end Skein.SLnCounit

end
