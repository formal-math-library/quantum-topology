import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStereo

/-!
# The arcs of the stereographic picture

The picture of the chord between the directions of the centres of two facets, in the plane of the
two nodes and the centroid, and the apex of the triangle that holds it when neither of them is the
facet opposite to `0`.

## Main definitions

* `Canon.CraneYetter.baseNodes`: the tetrahedron of the layout;
* `Canon.CraneYetter.chordDir`: the widened chord;
* `Canon.CraneYetter.chordWidth`, `chordApex`.

## Main results

* `Canon.CraneYetter.stereoSphere_tubePoint`, `stereoSphere_nodePoint`;
* `Canon.CraneYetter.stereoMap_chordDir_zero`.
-/

open Filter Set Finset
open scoped Topology ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The nodes of the layout opposite to `1`, `2`, `3`, `4`. -/
def baseNodePoints : Fin 4 → E := ![!₂[16, 6, 1], !₂[144, 0, 0], !₂[32, 30, 60], !₂[0, 0, -20]]

theorem affineIndependent_baseNodePoints : AffineIndependent ℝ baseNodePoints := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
  simp only [Fin.sum_univ_four] at hw h
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  have h2 := congrArg (fun v : E => v 2) h
  simp [baseNodePoints] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

/-- The tetrahedron of the layout. -/
def baseNodes : AffineBasis (Fin 4) ℝ E :=
  ⟨baseNodePoints, affineIndependent_baseNodePoints,
    affineIndependent_baseNodePoints.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

/-- The widened chord between two centres. -/
def chordDir (a b : Fin 5) (q : Fin 3 → Fin 5) (p : ℝ × ℂ) (u : Fin 5) : ℝ :=
  (1 - p.1) * centreDir a u + p.1 * centreDir b u + triangleShift q p.2 u

variable {a b k : Fin 5} {q : Fin 3 → Fin 5}

theorem triangleShift_zero (u : Fin 5) : triangleShift q 0 u = 0 := by
  simp [triangleShift]

theorem sum_triangleShift (hq : Function.Injective q) (w : ℂ) :
    ∑ u, triangleShift q w u = 0 := by
  rw [← sum_subset (subset_univ (Finset.univ.image q)) fun u _ hu =>
    triangleShift_eq_zero (fun ⟨i, hi⟩ => hu (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)) w,
    sum_image fun i _ j _ h => hq h, Fin.sum_univ_three]
  exact (triangleVector_triangleShift hq w).2

theorem sum_chordDir (hq : Function.Injective q) (p : ℝ × ℂ) : ∑ u, chordDir a b q p u = 0 := by
  simp only [chordDir, sum_add_distrib, ← mul_sum, sum_centreDir, sum_triangleShift hq, mul_zero,
    add_zero]

variable (a b q) in
/-- The derivative of the widened chord. -/
def chordDeriv : ℝ × ℂ →L[ℝ] Fin 5 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h u => h.1 * (centreDir b u - centreDir a u) + triangleShift q h.2 u
      map_add' := fun h h' => funext fun u => by
        simp only [triangleShift, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im,
          Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c h => funext fun u => by
        simp only [triangleShift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.smul_re,
          Complex.smul_im, RingHom.id_apply, Pi.smul_apply]
        split_ifs <;> ring }

theorem hasFDerivAt_chordDir (p : ℝ × ℂ) :
    HasFDerivAt (chordDir a b q) (chordDeriv a b q) p := by
  have e : chordDir a b q = fun p => centreDir a + chordDeriv a b q p := funext fun p =>
    funext fun u => by
      simp only [chordDir, chordDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.add_apply]
      ring
  rw [e]
  exact (chordDeriv a b q).hasFDerivAt.const_add _

/-- Near its middle line the widened chord is off the direction of the pole. -/
theorem stereoDepth_chordDir_pos (hab : a ≠ b) (ha : a ∉ Set.range q) (hb : b ∉ Set.range q)
    (hq : Function.Injective q) (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 < stereoDepth (chordDir a b q (s, w)) := by
  refine stereoDepth_pos (sum_chordDir hq _) fun ⟨h0, h⟩ => ?_
  set z := chordDir a b q (s, w)
  have hza : z a = 5 * s - 4 := by
    simp only [z, chordDir, triangleShift_eq_zero ha, centreDir, ↓reduceIte, if_neg hab]; ring
  have hzb : z b = 1 - 5 * s := by
    simp only [z, chordDir, triangleShift_eq_zero hb, centreDir, ↓reduceIte, if_neg hab.symm]; ring
  have he : ∀ u, u ≠ 0 → z u = -(z 0 / 4) := fun u hu => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hu
    exact h i
  rcases eq_or_ne a 0 with rfl | ha0
  · have := he b hab.symm
    linarith
  rcases eq_or_ne b 0 with rfl | hb0
  · have := he a hab
    linarith
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra! h'
    exact absurd (hq ((h' 0).trans (h' 1).symm)) (by decide)
  have hzi : z (q i) = 1 + triangleShift q w (q i) := by
    simp only [z, chordDir, centreDir, if_neg fun e => ha ⟨i, e⟩, if_neg fun e => hb ⟨i, e⟩]; ring
  have := abs_le.1 (abs_triangleShift_le q w (q i))
  linarith [he a ha0, he b hb0, he (q i) hi]

/-- The picture of the tube chart. -/
theorem stereoSphere_tubePoint (B : AffineBasis (Fin 4) ℝ E) (hq : Function.Injective q)
    {p : ℝ × ℂ} (hd : 0 < stereoDepth (chordDir a b q p)) :
    stereoSphere B (tubePoint a b q p) = toSphereThree (stereoMap B (chordDir a b q p)) :=
  stereoSphere_simplexProj (sum_chordDir hq p) hd

theorem sum_nodePoint_sub (k : Fin 5) (x : E) : ∑ u, (nodePoint k x u - 1 / 5) = 0 := by
  simp [sum_sub_distrib, sum_nodePoint]

/-- The node charts are off the direction of the pole near their centres. -/
theorem stereoDepth_nodePoint_pos (k : Fin 5) {x : E} (hx : ‖x‖ < 1 / 4) :
    0 < stereoDepth fun u => nodePoint k x u - 1 / 5 := by
  refine stereoDepth_pos (sum_nodePoint_sub k x) fun ⟨h0, h⟩ => ?_
  have hsmall : ∀ m, 0 < nodePoint k x (k.succAbove m) := fun m => by
    have h1 := single_le_sum (f := fun m => nodeCoord x m ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ m)
    rw [sum_sq_nodeCoord] at h1
    have := abs_lt.1 ((abs_le_of_sq_le_sq h1 (norm_nonneg x)).trans_lt hx)
    rw [nodePoint_succAbove]
    linarith
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rw [nodePoint_self] at h0
    linarith
  · obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq fun e => hj (Fin.succ_injective _ e)
    have h1 := h i
    have h2 := h j
    rw [nodePoint_self] at h1
    have := hsmall m
    rw [hm] at this
    linarith

/-- The picture of a node chart. -/
theorem stereoSphere_nodePoint (B : AffineBasis (Fin 4) ℝ E) {x : E}
    (hd : 0 < stereoDepth fun u => nodePoint k x u - 1 / 5) :
    stereoSphere B (nodePoint k x) =
      toSphereThree (stereoMap B fun u => nodePoint k x u - 1 / 5) := by
  rw [stereoSphere, if_neg hd.ne']

/-- The root that occurs on the chords. -/
def chordWidth (s : ℝ) : ℝ := √(20 * (20 - 50 * s + 50 * s ^ 2))

theorem chordWidth_arg_pos (s : ℝ) : 0 < 20 * (20 - 50 * s + 50 * s ^ 2) := by
  nlinarith [sq_nonneg (2 * s - 1)]

theorem sq_chordWidth (s : ℝ) : chordWidth s ^ 2 = 20 * (20 - 50 * s + 50 * s ^ 2) :=
  Real.sq_sqrt (chordWidth_arg_pos s).le

theorem chordWidth_pos (s : ℝ) : 0 < chordWidth s := Real.sqrt_pos.2 (chordWidth_arg_pos s)

theorem twelve_le_chordWidth (s : ℝ) : 12 ≤ chordWidth s :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (2 * s - 1)])

theorem chordWidth_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : chordWidth s ≤ 20 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hs.2)]⟩

theorem le_chordWidth (s : ℝ) : 20 - 25 * s ≤ chordWidth s ∧ 25 * s - 5 ≤ chordWidth s :=
  ⟨(le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg s])),
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (1 - s)]))⟩

theorem hasDerivAt_chordWidth (s : ℝ) :
    HasDerivAt chordWidth (500 * (2 * s - 1) / chordWidth s) s := by
  have h := (((((hasDerivAt_id s).const_mul (50 : ℝ)).const_sub 20).fun_add
    ((hasDerivAt_pow 2 s).const_mul (50 : ℝ))).const_mul (20 : ℝ)).sqrt (chordWidth_arg_pos s).ne'
  refine h.congr_deriv ?_
  rw [id, chordWidth]
  field_simp
  ring

theorem sum_sq_chord (hab : a ≠ b) (s : ℝ) :
    ∑ u, ((1 - s) * centreDir a u + s * centreDir b u) ^ 2 = 20 - 50 * s + 50 * s ^ 2 := by
  have h : ∑ u, centreDir a u * centreDir b u = -5 := by
    revert hab
    revert a b
    simp [centreDir, Fin.sum_univ_five, Fin.forall_fin_succ]
    norm_num
  simp only [add_sq, mul_pow, sum_add_distrib, ← mul_sum, sum_sq_centreDir,
    show ∀ u, 2 * ((1 - s) * centreDir a u) * (s * centreDir b u) =
      2 * (1 - s) * s * (centreDir a u * centreDir b u) from fun u => by ring, h]
  ring

theorem chordDir_zero (s : ℝ) :
    chordDir a b q (s, 0) = fun u => (1 - s) * centreDir a u + s * centreDir b u :=
  funext fun u => by simp [chordDir, triangleShift_zero]

/-- The picture of the middle of a chord. -/
theorem stereoMap_chordDir_zero (B : AffineBasis (Fin 4) ℝ E) (hab : a ≠ b) (s : ℝ) :
    stereoMap B (chordDir a b q (s, 0)) = stereoNode B 0 +
      (15 / (chordWidth s - 5 * ((1 - s) * centreDir a 0 + s * centreDir b 0))) •
        ((1 - s) • (stereoNode B a - stereoNode B 0) + s • (stereoNode B b - stereoNode B 0)) := by
  rw [chordDir_zero, stereoMap, stereoDepth, sum_sq_chord hab,
    show (fun u => (1 - s) * centreDir a u + s * centreDir b u) =
      (1 - s) • centreDir a + s • centreDir b from rfl,
    map_add, map_smul, map_smul, stereoLinear_centreDir, stereoLinear_centreDir]
  simp only [chordWidth]
  module

/-- The apex of the triangle of a chord off the facet opposite to `0`. -/
def chordApex (B : AffineBasis (Fin 4) ℝ E) (a b : Fin 5) : E :=
  stereoNode B 0 + (3 : ℝ) • ((stereoNode B a - stereoNode B 0) + (stereoNode B b - stereoNode B 0))

end Canon.CraneYetter

end
