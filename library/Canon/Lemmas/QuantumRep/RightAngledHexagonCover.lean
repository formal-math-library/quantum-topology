/-
The surface group of the right-angled hexagon has a compact set that meets every orbit.
-/
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# A compact set that meets every orbit of the genus two group

The reflection group of the hexagon is covered by four cosets of the surface group, as the four
elements `1, s₀, s₁, s₀ s₁` show.  In an orbit of the reflection group the distance to a point
inside the hexagon has a minimum, and a point where it is minimal lies on the inner side of every
line.  So four translates of the closed hexagon meet every orbit of the surface group.
-/

open UpperHalfPlane FlatConnection
open scoped MatrixGroups

noncomputable section

namespace QuantumRep.SUn.Hexagon

/-- The representatives `1, s₀, s₁, s₀ s₁` of the cosets of the surface group. -/
def sheetWord : Bool × Bool → List (Fin 6)
  | (false, false) => []
  | (true, false) => [0]
  | (false, true) => [1]
  | (true, true) => [0, 1]

/-- The element of the reflection group of a word in the sides. -/
def wordProd (L : List (Fin 6)) : matrix.Group :=
  (L.map system.simple).prod

/-- The word in the sides of a word in the generators of the surface group. -/
def lettersWord (L : List ((Fin 2 × Fin 2) × Bool)) : List (Fin 6) :=
  L.flatMap fun p => cond p.2 (genWord p.1) (genWord p.1).reverse

/-- The reversed word gives the inverse element. -/
theorem wordProd_reverse (W : List (Fin 6)) : wordProd W.reverse = (wordProd W)⁻¹ := by
  induction W with
  | nil => simp [wordProd]
  | cons a W ih =>
    simp only [wordProd] at ih ⊢
    simp only [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.prod_cons, mul_inv_rev, system.inv_simple, List.map_nil, List.prod_nil, mul_one]

/-- The word of a product of generators and inverses gives their image in the reflection group. -/
theorem wordProd_lettersWord (L : List ((Fin 2 × Fin 2) × Bool)) :
    wordProd (lettersWord L) = embedding (PresentedGroup.mk _ (FreeGroup.mk L)) := by
  have hmk : embedding (PresentedGroup.mk _ (FreeGroup.mk L)) =
      (L.map fun p => cond p.2 (wordProd (genWord p.1)) (wordProd (genWord p.1))⁻¹).prod := by
    change FreeGroup.lift (fun x => ((genWord x).map system.simple).prod) (FreeGroup.mk L) = _
    rw [FreeGroup.lift_mk]
    rfl
  rw [hmk]
  clear hmk
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x, _ | _⟩ := p <;>
      simp only [lettersWord, List.flatMap_cons, wordProd, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, Bool.cond_true, Bool.cond_false] at ih ⊢ <;>
      rw [ih]
    exact congrArg (· * _) (wordProd_reverse _)

/-- `2 · 65520` times the inversive products of the lines, which are integers. -/
def scaledKappa : Fin 6 → Fin 6 → ℤ :=
  ![![131040, 0, -218400, -161460, -218400, 0], ![0, 131040, 0, -178425, -1414224, -1068732],
    ![-218400, 0, 131040, 0, -1535968, -1414224], ![-161460, -178425, 0, 131040, 0, -178425],
    ![-218400, -1414224, -1535968, 0, 131040, 0], ![0, -1068732, -1414224, -178425, 0, 131040]]

/-- How a reflection changes a vector of values of the six side functions, up to a positive
factor. -/
def scaledStep (j : Fin 6) (s : List ℤ) : List ℤ :=
  (List.finRange 6).map fun i => 65520 * s.getD i.val 0 - scaledKappa i j * s.getD j.val 0

/-- The values of the side functions at the translate of the inner point by a word, up to a
positive factor. -/
def scaledSides (L : List (Fin 6)) : List ℤ :=
  L.foldr scaledStep [3360, 42000, 54880, 8535, 34384, 24612]

/-- The scaled values have the signs of the side functions. -/
theorem exists_pos_side_eq (L : List (Fin 6)) : ∃ c : ℝ, 0 < c ∧
    ∀ i : Fin 6, side i (action (wordProd L) centrePoint) = c * ((scaledSides L).getD i.val 0 : ℤ) := by
  induction L with
  | nil =>
    refine ⟨1 / 1680, by norm_num, fun i => ?_⟩
    have hre : centrePoint.re = 1 := by simp [centrePoint, UpperHalfPlane.re]
    have him : centrePoint.im = 5 := by simp [centrePoint, UpperHalfPlane.im]
    simp only [wordProd, List.map_nil, List.prod_nil, map_one, Equiv.Perm.one_apply, side, hre, him]
    fin_cases i <;> norm_num [coeff, scaledSides]
  | cons j L ih =>
    obtain ⟨c, hc, h⟩ := ih
    set z := action (wordProd L) centrePoint with hz
    have hD := denominator_pos j z
    set D := ((coeff j).2.2 * z.re - (coeff j).1) * ((coeff j).2.2 * z.re - (coeff j).1) +
      (coeff j).2.2 * z.im * ((coeff j).2.2 * z.im)
    refine ⟨c / (65520 * D), by positivity, fun i => ?_⟩
    have he : action (wordProd (j :: L)) centrePoint = refl j • z := action_simple_mul j _ _
    have hs := side_refl_smul i j z
    have hget : (scaledSides (j :: L)).getD i.val 0 =
        65520 * (scaledSides L).getD i.val 0 - scaledKappa i j * (scaledSides L).getD j.val 0 := by
      show (scaledStep j (scaledSides L)).getD i.val 0 = _
      simp [scaledStep, List.getD_eq_getElem?_getD]
    have hk : 2 * kappa i j * 65520 = (scaledKappa i j : ℝ) := by
      fin_cases i <;> fin_cases j <;> norm_num [kappa, coeff, scaledKappa]
    rw [he, hget, eq_div_iff hD.ne' |>.2 hs, h i, h j]
    push_cast
    rw [← hk]
    field_simp

/-- For a sheet and a side, the element of the surface group that the crossing of the side brings, as
a word in the generators. -/
def sheetLetters : Bool × Bool → Fin 6 → List ((Fin 2 × Fin 2) × Bool) :=
  let a := ((0, 0), true); let b := ((0, 1), true); let c := ((1, 0), true); let d := ((1, 1), true)
  let A := ((0, 0), false); let B := ((0, 1), false); let C := ((1, 0), false)
  let D := ((1, 1), false)
  fun q => match q with
  | (false, false) => ![[], [], [A, B, D], [d, b, a, B], [A, B, D, b, a], [a, b, A, B, c, d, b, a]]
  | (false, true) => ![[], [], [A, B, D], [b, A, B, D],
      [a, b, A, B, c, D, C, b, a, B, A], [A, B, D, C, b, a, B, A]]
  | (true, false) => ![[], [], [d, b, a], [B, d, b, a], [A, B, d, b, a], [a, b, A, B, c, d, b, a]]
  | (true, true) => ![[], [], [d, b, a], [A, B, D, b],
      [a, b, A, B, c, d, C, b, a, B, A], [A, B, D, C, b, a, B, A]]

/-- Across the side `j` the coset of the sheet `q` goes to that of the flipped sheet. -/
theorem simple_mul_sheetWord (q : Bool × Bool) (j : Fin 6) : ∃ x : SurfaceTwo,
    system.simple j * wordProd (sheetWord q) = wordProd (sheetWord (flip j q)) * embedding x := by
  refine ⟨PresentedGroup.mk _ (FreeGroup.mk (sheetLetters q j)), ?_⟩
  have key : ∀ q j i, 0 < (scaledSides ((sheetWord (flip j q)).reverse ++ j :: sheetWord q ++
      (lettersWord (sheetLetters q j)).reverse)).getD (Fin.val (i : Fin 6)) 0 := by
    decide +kernel
  have hone : wordProd ((sheetWord (flip j q)).reverse ++ j :: sheetWord q ++
      (lettersWord (sheetLetters q j)).reverse) = 1 := by
    obtain ⟨c, hc, h⟩ := exists_pos_side_eq ((sheetWord (flip j q)).reverse ++ j :: sheetWord q ++
      (lettersWord (sheetLetters q j)).reverse)
    exact eq_one_of_smul_mem_interior fun i => (h i).symm ▸ mul_pos hc (Int.cast_pos.2 (key q j i))
  rw [← wordProd_lettersWord]
  have e : ∀ A B : List (Fin 6), wordProd (A ++ B) = wordProd A * wordProd B := fun A B => by
    simp [wordProd]
  rw [e, e, wordProd_reverse, wordProd_reverse] at hone
  have e' : wordProd (j :: sheetWord q) = system.simple j * wordProd (sheetWord q) := by
    simp [wordProd]
  rw [e', mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at hone
  exact hone

/-- The four cosets of the surface group cover the reflection group. -/
theorem exists_sheetWord_mul_embedding (w : matrix.Group) :
    ∃ q x, w = wordProd (sheetWord q) * embedding x := by
  induction w using system.simple_induction_left with
  | one => exact ⟨(false, false), 1, by simp [sheetWord, wordProd]⟩
  | mul_simple_left u j ih => ?_
  obtain ⟨q, x, rfl⟩ := ih
  obtain ⟨y, hy⟩ := simple_mul_sheetWord q j
  exact ⟨flip j q, y * x, by rw [map_mul, ← mul_assoc, hy, mul_assoc]⟩

/-- Every element of the reflection group acts continuously. -/
theorem continuous_action (w : matrix.Group) : Continuous (action w) := by
  induction w using system.simple_induction_left with
  | one => simpa using continuous_id
  | mul_simple_left u j hu => ?_
  have e : ⇑(action (system.simple j * u)) = fun z => refl j • action u z :=
    funext fun z => action_simple_mul j u z
  rw [e]
  exact (continuous_const_smul (refl j)).comp hu

/-- The hyperbolic cosine of the distance to the inner point. -/
def height (z : ℍ) : ℝ :=
  Real.cosh (dist z centrePoint)

/-- A reflection brings a point of the outer side of its line nearer to the inner point. -/
theorem height_refl_smul_lt (j : Fin 6) (z : ℍ) (hz : side j z < 0) :
    height (refl j • z) < height z := by
  have hn := coeff_normalized j
  have hdet : ¬ (0 : ℝ) < (refl j).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, coe_refl, Matrix.det_fin_two_of]
    nlinarith [hn]
  have hD := denominator_pos j z
  set D := ((coeff j).2.2 * z.re - (coeff j).1) * ((coeff j).2.2 * z.re - (coeff j).1) +
    (coeff j).2.2 * z.im * ((coeff j).2.2 * z.im) with hDdef
  have hw : (↑(refl j • z) : ℂ) = starRingEnd ℂ
      ((((coeff j).1 : ℂ) * z + (coeff j).2.1) / (((coeff j).2.2 : ℂ) * z - (coeff j).1)) := by
    rw [coe_smul, σ, if_neg hdet]
    simp [num, denom, coe_refl, sub_eq_add_neg]
  have hnsq : Complex.normSq (((coeff j).2.2 : ℂ) * z - (coeff j).1) = D := by
    simp [hDdef, Complex.normSq_apply]
  have hre : (refl j • z).re = (((coeff j).1 * z.re + (coeff j).2.1) *
      ((coeff j).2.2 * z.re - (coeff j).1) + (coeff j).1 * z.im * ((coeff j).2.2 * z.im)) / D := by
    rw [← coe_re, hw, Complex.conj_re, Complex.div_re, hnsq, ← add_div]; simp
  have him : (refl j • z).im = z.im / D := by
    rw [← coe_im, hw, Complex.conj_im, Complex.div_im, hnsq, ← sub_div, neg_div']
    simp
    field_simp
    linear_combination hn
  have hc : centrePoint.re = 1 ∧ centrePoint.im = 5 := by
    simp [centrePoint, UpperHalfPlane.re, UpperHalfPlane.im]
  have key : height (refl j • z) - height z =
      side j centrePoint * side j z / (10 * z.im) := by
    simp only [height, cosh_dist', hre, him, hc.1, hc.2, side]
    set a := (coeff j).1
    set b := (coeff j).2.1
    set c := (coeff j).2.2
    set x := z.re
    set y := z.im
    set N := (a * x + b) * (c * x - a) + a * y * (c * y) with hN
    have hy : y ≠ 0 := z.im_pos.ne'
    have hquot : N ^ 2 + y ^ 2 = D * ((a * x + b) ^ 2 + a * y * (a * y)) := by
      rw [hN, hDdef]
      linear_combination -(y ^ 2 * ((a * a + b * c) + 1)) * hn
    have hlin : (a * x + b) ^ 2 + a * y * (a * y) - 2 * N + 26 * D =
        x * x + y * y - 2 * x + 26 +
          (c * (1 * 1 + 5 * 5) - 2 * a * 1 - b) * (c * (x * x + y * y) - 2 * a * x - b) := by
      rw [hN, hDdef]
      linear_combination (x * x + y * y - 2 * x + 26) * hn
    have hR : ((N / D - 1) ^ 2 + (y / D) ^ 2 + 5 ^ 2) / (2 * (y / D) * 5) =
        ((a * x + b) ^ 2 + a * y * (a * y) - 2 * N + 26 * D) / (10 * y) := by
      have := hD.ne'
      field_simp
      linear_combination 10 * hquot
    rw [hR, hlin]
    field_simp
    ring
  have : side j centrePoint * side j z / (10 * z.im) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (side_centrePoint j) hz) (by linarith [z.im_pos])
  linarith

/-- The points within a given height lie in a compact set. -/
theorem isCompact_setOf_height_le (c : ℝ) : IsCompact {z : ℍ | height z ≤ c} := by
  refine (isCompact_closedBall centrePoint c).of_isClosed_subset
    (isClosed_le (Real.continuous_cosh.comp (continuous_id.dist continuous_const))
      continuous_const) fun z hz => ?_
  have h := (Real.self_le_sinh_iff.2 (dist_nonneg (x := z) (y := centrePoint))).trans
    (Real.sinh_lt_cosh (dist z centrePoint)).le
  have hz' : Real.cosh (dist z centrePoint) ≤ c := hz
  rw [Metric.mem_closedBall]
  exact h.trans hz'

/-- The closed hexagon lies within a bounded height. -/
theorem height_le_of_forall_side_nonneg (z : ℍ) (hz : ∀ i, 0 ≤ side i z) : height z ≤ 1000 := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4
  have h5 := hz 5
  norm_num [side, coeff] at h0 h1 h2 h3 h4 h5
  have hy := z.im_pos
  have hx : z.re ≤ 65 / 4 := by nlinarith
  have hy0 : 1 / 10 ≤ z.im := by
    by_contra hcon
    push Not at hcon
    have hy2 : z.im * z.im < 1 / 100 := by nlinarith
    have x1 : 98 / 100 ≤ z.re := by nlinarith
    have x2 : 19 / 10 ≤ z.re := by nlinarith [mul_nonneg (sub_nonneg.2 x1) hy.le]
    have x3 : 12 ≤ z.re := by nlinarith
    nlinarith
  have hc : centrePoint.re = 1 ∧ centrePoint.im = 5 := by
    simp [centrePoint, UpperHalfPlane.re, UpperHalfPlane.im]
  rw [height, cosh_dist', hc.1, hc.2, div_le_iff₀ (by positivity)]
  nlinarith

/-- A compact set meets every orbit of the surface group of genus two. -/
theorem exists_isCompact_cover : ∃ K : Set ℍ, IsCompact K ∧
    ∀ z : ℍ, ∃ y : SurfaceGroupExtension 2, extensionRep y • z ∈ K := by
  refine ⟨⋃ q : Bool × Bool, action (wordProd (sheetWord q))⁻¹ '' {z | height z ≤ 1000},
    isCompact_iUnion fun q => (isCompact_setOf_height_le 1000).image (continuous_action _),
    fun z => ?_⟩
  have hlift : ∀ x : SurfaceTwo, ∃ y : SurfaceGroupExtension 2, extensionRep y = surfaceRep x := by
    intro x
    induction x using PresentedGroup.induction_on with
    | _ v =>
      refine ⟨PresentedGroup.mk _ (FreeGroup.map some v), ?_⟩
      have e : ((extensionRep.comp (PresentedGroup.mk (surfaceExtensionRels 2))).comp
          (FreeGroup.map some)) = surfaceRep.comp (PresentedGroup.mk _) :=
        FreeGroup.ext_hom _ _ fun x => by
          exact (extensionRep_of x).trans (PresentedGroup.toGroup.of genMatrix_relation).symm
      exact DFunLike.congr_fun e v
  have : DiscreteTopology extensionRep.range := discreteTopology_range_extensionRep
  let O : Set ℍ := Set.range fun w : matrix.Group => action w z
  have hfin : (O ∩ {p | height p ≤ height z}).Finite := by
    have hq : ∀ q : Bool × Bool, {a : extensionRep.range | a • z ∈
        action (wordProd (sheetWord q))⁻¹ '' {p | height p ≤ height z}}.Finite := fun q => by
      refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := extensionRep.range)
        (isCompact_singleton (x := z))
        ((isCompact_setOf_height_le (height z)).image
          (continuous_action (wordProd (sheetWord q))⁻¹))).subset fun a ha => ?_
      exact ⟨a • z, ⟨z, rfl, rfl⟩, ha⟩
    refine (Set.finite_iUnion fun q => (hq q).image
      fun a => action (wordProd (sheetWord q)) (a • z)).subset ?_
    rintro p ⟨⟨w, rfl⟩, hp⟩
    obtain ⟨q, x, rfl⟩ := exists_sheetWord_mul_embedding w
    obtain ⟨y, hy⟩ := hlift x
    have e : action (wordProd (sheetWord q) * embedding x) z =
        action (wordProd (sheetWord q)) (extensionRep y • z) := by
      rw [map_mul, Equiv.Perm.mul_apply, action_embedding, hy]
    refine Set.mem_iUnion.2 ⟨q, ⟨extensionRep y, y, rfl⟩, ⟨_, hp, ?_⟩, e.symm⟩
    simp only [map_inv, Equiv.Perm.inv_def]
    exact (congrArg _ e).trans (Equiv.symm_apply_apply _ _)
  obtain ⟨p, ⟨⟨w, rfl⟩, hp⟩, hmin⟩ := hfin.exists_minimalFor height _
    ⟨z, ⟨1, by simp⟩, le_refl (height z)⟩
  have hside : ∀ i, 0 ≤ side i (action w z) := fun i => by
    by_contra hcon
    have hlt := height_refl_smul_lt i _ (not_le.1 hcon)
    have hmem : refl i • action w z ∈ O ∩ {p | height p ≤ height z} :=
      ⟨⟨system.simple i * w, action_simple_mul i w z⟩, le_trans hlt.le hp⟩
    exact absurd (hmin hmem hlt.le) hlt.not_ge
  obtain ⟨q, x, rfl⟩ := exists_sheetWord_mul_embedding w
  obtain ⟨y, hy⟩ := hlift x
  refine ⟨y, Set.mem_iUnion.2 ⟨q, action (wordProd (sheetWord q) * embedding x) z,
    height_le_of_forall_side_nonneg _ hside, ?_⟩⟩
  rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    action_embedding, hy]

end QuantumRep.SUn.Hexagon

end
