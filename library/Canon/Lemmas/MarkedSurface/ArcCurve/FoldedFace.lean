/-
A self-folded triangle is a once-punctured monogon.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.MarkedSurface.ArcCurve.FaceDisc
import Canon.Lemmas.Surface.OncePuncturedTriangulation
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The surface of one self-folded triangle

Gluing two sides of a triangle turns the closed triangle into a disc with the common corner at
the centre, bounded by the third side.  So in a triangulated compact surface without a finite set
`M` of points a self-folded triangle closes up to an embedded disc.  If it is the only triangle,
the surface is that disc and `M` consists of two points, one on the boundary circle and one inside.

## Main results

* `MarkedSurface.exists_isEmbedding_of_folded`: the disc of a self-folded triangle.
* `MarkedSurface.nonempty_homeomorph_closedBall_of_folded`: the surface is a disc.
* `MarkedSurface.exists_eq_pair_of_folded`: the two points.
-/

open Set Metric Topology Filter Surface Surface.TriangleDisc
open scoped Manifold

noncomputable section

namespace MarkedSurface

/-- The map which glues the sides `k`, `k + 1` of the triangle of barycentric coordinates to the
radius of the disc, the corner `k + 1` going to the centre. -/
def foldMap (k : Fin 3) (c : Fin 3 → ℝ) : ℂ :=
  (1 - c (k + 1) : ℝ) *
    Complex.exp ((2 * Real.pi * (c (k + 2) / (1 - c (k + 1))) : ℝ) * Complex.I)

/-- The folding map has absolute value `|1 - c (k + 1)|`. -/
theorem norm_foldMap (k : Fin 3) (c : Fin 3 → ℝ) : ‖foldMap k c‖ = |1 - c (k + 1)| := by
  rw [foldMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The folding map is continuous. -/
theorem continuous_foldMap (k : Fin 3) : Continuous (foldMap k) := by
  rw [continuous_iff_continuousAt]
  intro c
  by_cases hc : c (k + 1) = 1
  · have h0 : foldMap k c = 0 := by simp [foldMap, hc]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun d => (norm_foldMap k d).le) ?_
    have hcont : Continuous fun d : Fin 3 → ℝ => |1 - d (k + 1)| := by fun_prop
    simpa [hc] using hcont.tendsto c
  · have hne : 1 - c (k + 1) ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    have h1 : ContinuousAt (fun d : Fin 3 → ℝ => d (k + 2) / (1 - d (k + 1))) c :=
      ((continuous_apply _).continuousAt).div
        ((continuous_const.sub (continuous_apply _)).continuousAt) hne
    have h2 : ContinuousAt (fun d : Fin 3 → ℝ =>
        ((2 * Real.pi * (d (k + 2) / (1 - d (k + 1))) : ℝ) : ℂ) * Complex.I) c :=
      ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul h1)).mul
        continuousAt_const)
    exact ((Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_apply (k + 1)))).continuousAt).mul
        (Complex.continuous_exp.continuousAt.comp h2)

variable {k : Fin 3} {c d : Fin 3 → ℝ}

/-- The folding map sends the common corner to the centre. -/
theorem foldMap_of_eq_one (h : c (k + 1) = 1) : foldMap k c = 0 := by simp [foldMap, h]

/-- Points on the two glued sides at equal heights have the same image. -/
theorem foldMap_eq_of_glued (hc : c (k + 2) = 0) (hd : d k = 0)
    (hdsum : d k + d (k + 1) + d (k + 2) = 1) (he : c (k + 1) = d (k + 1)) :
    foldMap k c = foldMap k d := by
  by_cases h1 : d (k + 1) = 1
  · rw [foldMap_of_eq_one (he.trans h1), foldMap_of_eq_one h1]
  · have hd2 : d (k + 2) / (1 - d (k + 1)) = 1 := by
      rw [div_eq_one_iff_eq (sub_ne_zero.2 (Ne.symm h1))]
      linarith
    simp [foldMap, hc, he, hd2]

/-- Points with the same image are equal or lie on the two glued sides at equal heights. -/
theorem eq_or_glued_of_foldMap_eq (hc0 : ∀ i, 0 ≤ c i) (hd0 : ∀ i, 0 ≤ d i)
    (hcs : c k + c (k + 1) + c (k + 2) = 1) (hds : d k + d (k + 1) + d (k + 2) = 1)
    (h : foldMap k c = foldMap k d) :
    c = d ∨ c (k + 1) = d (k + 1) ∧
      (c (k + 2) = 0 ∧ d k = 0 ∨ c k = 0 ∧ d (k + 2) = 0) := by
  have hnorm := congrArg norm h
  rw [norm_foldMap, norm_foldMap,
    abs_of_nonneg (by linarith [hc0 k, hc0 (k + 2)] : (0 : ℝ) ≤ 1 - c (k + 1)),
    abs_of_nonneg (by linarith [hd0 k, hd0 (k + 2)] : (0 : ℝ) ≤ 1 - d (k + 1))] at hnorm
  have hv : c (k + 1) = d (k + 1) := by linarith
  have hext : c (k + 2) = d (k + 2) → c = d := fun h2 => funext fun i => by
    rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
    · linarith
    · exact hv
    · exact h2
  by_cases h1 : d (k + 1) = 1
  · exact Or.inl (hext (by linarith [hc0 k, hc0 (k + 2), hd0 k, hd0 (k + 2)]))
  have hr : (0 : ℝ) < 1 - d (k + 1) := lt_of_le_of_ne (by linarith [hd0 k, hd0 (k + 2)])
    (Ne.symm (sub_ne_zero.2 (Ne.symm h1)))
  rw [foldMap, foldMap, hv] at h
  have he := mul_left_cancel₀ (by exact_mod_cast hr.ne' : ((1 - d (k + 1) : ℝ) : ℂ) ≠ 0) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hn' : c (k + 2) / (1 - d (k + 1)) = d (k + 2) / (1 - d (k + 1)) + n := by
    have h' : ((2 * Real.pi * (c (k + 2) / (1 - d (k + 1))) : ℝ) : ℂ) =
        ((2 * Real.pi * (d (k + 2) / (1 - d (k + 1)) + n) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hn ⊢; linear_combination hn)
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (Complex.ofReal_inj.1 h')
  have hc1 : 0 ≤ c (k + 2) / (1 - d (k + 1)) ∧ c (k + 2) / (1 - d (k + 1)) ≤ 1 :=
    ⟨div_nonneg (hc0 _) hr.le, by rw [div_le_one hr]; linarith [hc0 k]⟩
  have hd1 : 0 ≤ d (k + 2) / (1 - d (k + 1)) ∧ d (k + 2) / (1 - d (k + 1)) ≤ 1 :=
    ⟨div_nonneg (hd0 _) hr.le, by rw [div_le_one hr]; linarith [hd0 k]⟩
  have hlo : (-1 : ℤ) ≤ n := by exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℝ) ≤ n)
  have hhi : n ≤ 1 := by exact_mod_cast (by push_cast; linarith : (n : ℝ) ≤ ((1 : ℤ) : ℝ))
  rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl | rfl | rfl
  · refine Or.inr ⟨hv, Or.inl ⟨?_, ?_⟩⟩ <;> push_cast at hn'
    · have : c (k + 2) / (1 - d (k + 1)) = 0 := by linarith
      rcases div_eq_zero_iff.1 this with h' | h'
      · exact h'
      · exact absurd h' hr.ne'
    · have : d (k + 2) / (1 - d (k + 1)) = 1 := by linarith
      rw [div_eq_one_iff_eq hr.ne'] at this
      linarith
  · push_cast at hn'
    rw [add_zero, div_left_inj' hr.ne'] at hn'
    exact Or.inl (hext hn')
  · refine Or.inr ⟨hv, Or.inr ⟨?_, ?_⟩⟩ <;> push_cast at hn'
    · have : c (k + 2) / (1 - d (k + 1)) = 1 := by linarith
      rw [div_eq_one_iff_eq hr.ne'] at this
      linarith
    · have : d (k + 2) / (1 - d (k + 1)) = 0 := by linarith
      rcases div_eq_zero_iff.1 this with h' | h'
      · exact h'
      · exact absurd h' hr.ne'

/-- Every point of the disc is the image of a point of the triangle. -/
theorem exists_foldMap_eq (k : Fin 3) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧ c 0 + c 1 + c 2 = 1 ∧ foldMap k c = u := by
  rw [mem_closedBall_zero_iff] at hu
  -- the angle, as a fraction of a full turn
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (‖u‖ : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) = u := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hu' := Complex.norm_mul_exp_arg_mul_I u
    by_cases ha : 0 ≤ u.arg
    · refine ⟨u.arg / (2 * Real.pi), by positivity, ?_, ?_⟩
      · rw [div_le_one hpi]
        linarith [Complex.arg_le_pi u, Real.pi_pos]
      · rw [mul_div_cancel₀ _ hpi.ne']
        exact hu'
    · refine ⟨u.arg / (2 * Real.pi) + 1, ?_, ?_, ?_⟩
      · have : -1 ≤ u.arg / (2 * Real.pi) := by
          rw [le_div_iff₀ hpi]
          linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
        linarith
      · have : u.arg / (2 * Real.pi) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (not_le.1 ha).le hpi.le
        linarith
      · rw [mul_add, mul_div_cancel₀ _ hpi.ne', mul_one, Complex.ofReal_add, add_mul,
          Complex.exp_add]
        push_cast
        rw [Complex.exp_two_pi_mul_I, mul_one]
        exact hu'
  refine ⟨fun i => if i = k + 1 then 1 - ‖u‖
    else if i = k + 2 then ‖u‖ * θ else ‖u‖ * (1 - θ), fun i => ?_, ?_, ?_⟩
  · have := norm_nonneg u
    dsimp only
    split_ifs <;> first | linarith | (apply mul_nonneg <;> linarith)
  · fin_cases k <;> simp <;> ring
  · have hne : (k + 2 : Fin 3) ≠ k + 1 := by fin_cases k <;> decide
    simp only [foldMap, if_true, if_neg hne, sub_sub_cancel]
    rcases eq_or_ne (‖u‖) 0 with h0 | h0
    · simp [norm_eq_zero.1 h0]
    · rw [mul_div_cancel_left₀ _ h0]
      exact hθ

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] {M : Set S} {F E : Type*}

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- The three corners of a folded triangle give two points: the corners of the third side agree
and the corner between the glued sides is another point. -/
theorem cornerPoint_of_folded (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)
    (hM : M.Finite) [Finite F] {f : F} {k : Fin 3} (hk : T.side f k = T.side f (k + 1)) :
    cornerPoint T f k = cornerPoint T f (k + 2) ∧
      cornerPoint T f k ≠ cornerPoint T f (k + 1) ∧
      ∀ i, cornerPoint T f i = cornerPoint T f k ∨ i = k + 1 := by
  have hkk : ∀ i : Fin 3, i + 1 + 1 = i + 2 := fun i => by fin_cases i <;> rfl
  have hsame : cornerPoint T f k = cornerPoint T f (k + 2) := by
    have h := cornerPoint_eq_of_side_eq T hM (f := f) (g := f) (k := k) (l := k + 1) (by simp) hk
    rwa [hkk] at h
  have hdiff : cornerPoint T f k ≠ cornerPoint T f (k + 1) := by
    rw [cornerPoint_eq_cornerLimit T hM, cornerPoint_eq_cornerLimit T hM]
    exact fun h => T.quot_ne_of_side_eq hk
      (IdealRealization.quot_eq_of_cornerLimit_eq T.side_le_two hM _ _ h)
  have hcorner : ∀ i, cornerPoint T f i = cornerPoint T f k ∨ i = k + 1 := fun i => by
    rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl hsame.symm
  exact ⟨hsame, hdiff, hcorner⟩

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- With a single triangle, every point of the surface comes from the closed triangle. -/
theorem exists_discMap_eq_of_subsingleton (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)
    (hM : M.Finite) [Finite F] [Subsingleton F] (f : F) (x : S) :
    ∃ z : closedBall (0 : ℂ) 1, discMap T f z = x := by
  by_cases hx : x ∈ M
  · have hd : Dense (range fun z => (T.toHomeomorph z).1) :=
      range_val_toHomeomorph T ▸ dense_compl_of_finite hM
    obtain ⟨⟨g, i⟩, hq⟩ := IdealRealization.exists_cornerLimit_eq hM
      (isOpenEmbedding_val_toHomeomorph T hM) (range_val_toHomeomorph T) hd hx
    refine ⟨⟨corner i, by rw [mem_closedBall_zero_iff, norm_corner]⟩, ?_⟩
    show discMap T f (corner i) = x
    rw [discMap_corner, cornerPoint_eq_cornerLimit T hM, Subsingleton.elim f g, hq]
  · obtain ⟨g, z, hz, -, hzx⟩ := exists_discMap_eq (T := T) hx
    exact ⟨⟨z, hz⟩, by rw [← hzx, Subsingleton.elim g f]⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] in
/-- The closure of an edge is the image of a closed side over it. -/
theorem closure_edgeSet_eq_image_sideArc (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)
    (hM : M.Finite) (f : F) (l : Fin 3) :
    closure (Subtype.val '' T.edgeSet (T.side f l)) =
      discMap T f '' (sideArc l '' Icc 0 1) := by
  have := T.finite_faces
  have hsub : sideArc l '' Icc 0 1 ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact sphere_subset_closedBall (sideArc_mem_sphere l ht)
  have hK : IsClosed (discMap T f '' (sideArc l '' Icc 0 1)) :=
    ((isCompact_Icc.image (continuous_sideArc l)).image_of_continuousOn
      ((continuousOn_discMap hM f).mono hsub)).isClosed
  have hedge : Subtype.val '' T.edgeSet (T.side f l) = discMap T f '' (sideArc l '' Ioo 0 1) := by
    rw [← FareySet.range_edgeArc, ← range_comp, image_image]
    ext x
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ht, discMap_sideArc f l ht.1 ht.2⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (discMap_sideArc f l ht.1 ht.2).symm⟩
  refine Subset.antisymm (closure_minimal (hedge ▸ image_mono (image_mono Ioo_subset_Icc_self)) hK)
    ?_
  rw [hedge, ← closure_Ioo (zero_ne_one' ℝ)]
  refine (image_mono (image_closure_subset_closure_image (continuous_sideArc l))).trans ?_
  refine ((continuousOn_discMap hM f).mono ?_).image_closure
  exact closure_minimal ((image_mono Ioo_subset_Icc_self).trans hsub) isClosed_closedBall

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- **A self-folded triangle closes up to a disc.**  If the sides `k` and `k + 1` of a face are
glued to each other, the closed face is an embedded closed disc, whose circle is the closed edge
under the side `k + 2` and which holds the closed edge under the glued sides; the corner between
the glued sides is its only point of `M` off the circle. -/
theorem exists_isEmbedding_of_folded (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)
    (hM : M.Finite) (f : F) (k : Fin 3) (hk : T.side f k = T.side f (k + 1)) :
    ∃ e : closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧
      range e = discMap T f '' closedBall (0 : ℂ) 1 ∧
      e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} =
        closure (Subtype.val '' T.edgeSet (T.side f (k + 2))) ∧
      closure (Subtype.val '' T.edgeSet (T.side f k)) ⊆ range e ∧
      (range e ∩ M) \ closure (Subtype.val '' T.edgeSet (T.side f (k + 2))) =
        {cornerPoint T f (k + 1)} := by
  have hF : Finite F := T.finite_faces
  set D := closedBall (0 : ℂ) 1
  let ψ : D → S := fun z => discMap T f z
  have hψc : Continuous ψ :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_discMap hM f)
  have hks : ∀ z : ℂ, coord z k + coord z (k + 1) + coord z (k + 2) = 1 := fun z => by
    have := coord_sum z
    fin_cases k <;> simp <;> linarith
  have hnn : ∀ z : D, ∀ i, 0 ≤ coord (z : ℂ) i := fun z => forall_coord_nonneg_iff.2 z.2
  have hnorm : ∀ z : D, ‖foldMap k (coord z)‖ = 1 - coord (z : ℂ) (k + 1) := fun z => by
    rw [norm_foldMap, abs_of_nonneg]
    linarith [hks z, hnn z k, hnn z (k + 2)]
  let φ : D → D := fun z => ⟨foldMap k (coord z), by
    rw [mem_closedBall_zero_iff, hnorm z]
    linarith [hnn z (k + 1)]⟩
  have hφc : Continuous φ :=
    ((continuous_foldMap k).comp (continuous_coord.comp continuous_subtype_val)).subtype_mk _
  have hφs : Function.Surjective φ := fun u => by
    obtain ⟨c, hc0, hcs, hcu⟩ := exists_foldMap_eq k u.2
    have hmem : point c ∈ closedBall (0 : ℂ) 1 :=
      forall_coord_nonneg_iff.1 fun i => by rw [coord_point hcs]; exact hc0 i
    refine ⟨⟨point c, hmem⟩, Subtype.ext ?_⟩
    show foldMap k (coord (point c)) = u
    rw [coord_point hcs, hcu]
  obtain ⟨hsame, hdiff, hcorner⟩ := cornerPoint_of_folded T hM hk
  have hkk : ∀ i : Fin 3, i + 1 + 1 = i + 2 := fun i => by fin_cases i <;> rfl
  have hk2 : ∀ m : Fin 3, m ≠ k + 2 → T.side f m ≠ T.side f (k + 2) := fun m hm he => by
    have he' : T.side f k = T.side f (k + 2) := by
      rcases eq_or_eq_add_one_or_eq_add_two k m with rfl | rfl | rfl
      · exact he
      · exact hk.trans he
      · exact absurd rfl hm
    rcases T.side_le_two (f, k + 1) (f, k) (f, k + 2) hk.symm he' with h | h | h <;> simp at h
  -- glued points have the same image
  have hglue : ∀ z w : D, coord (z : ℂ) (k + 2) = 0 → coord (w : ℂ) k = 0 →
      coord (z : ℂ) (k + 1) = coord (w : ℂ) (k + 1) → ψ z = ψ w := by
    intro z w hz hw he
    have hext : ∀ (x : ℂ) (c : Fin 3 → ℝ), coord x (k + 1) = c (k + 1) →
        coord x (k + 2) = c (k + 2) → c k + c (k + 1) + c (k + 2) = 1 → coord x = c := by
      intro x c h1 h2 h3
      funext i
      rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
      · linarith [hks x]
      · exact h1
      · exact h2
    set t := coord (z : ℂ) (k + 1) with ht
    have hside : ∀ (l : Fin 3) (s : ℝ),
        sideAt l s k + sideAt l s (k + 1) + sideAt l s (k + 2) = 1 := fun l s => by
      have := hks (sideArc l s)
      rwa [coord_sideArc] at this
    have e1 : (z : ℂ) = sideArc k t := coord_injective (by
      rw [coord_sideArc]
      exact hext _ _ (by rw [sideAt_add_one]) (by rw [hz, sideAt_add_two]) (hside k t))
    have e2 : (w : ℂ) = sideArc (k + 1) (1 - t) := coord_injective (by
      rw [coord_sideArc]
      refine hext _ _ ?_ ?_ (hside (k + 1) (1 - t))
      · rw [sideAt_self, ← he]
        ring
      · rw [show sideAt (k + 1) (1 - t) (k + 2) = 1 - t by rw [← hkk, sideAt_add_one]]
        linarith [hks (w : ℂ)])
    show discMap T f z = discMap T f w
    rcases lt_trichotomy t 0 with h | h | h
    · linarith [hnn z (k + 1)]
    · have hzc : (z : ℂ) = corner k := eq_corner z.2 (by linarith [hks (z : ℂ)])
      have hwc : (w : ℂ) = corner (k + 2) := eq_corner w.2 (by linarith [hks (w : ℂ)])
      rw [hzc, hwc, discMap_corner, discMap_corner, hsame]
    · rcases (show t ≤ 1 by linarith [hks (z : ℂ), hnn z k, hnn z (k + 2)]).lt_or_eq with h1 | h1
      · rw [e1, e2]
        exact (discMap_sideArc_eq_iff h h1 (by linarith) (by linarith)).2
          (Or.inr ⟨by simp, hk, rfl⟩)
      · rw [eq_corner z.2 (show coord (z : ℂ) (k + 1) = 1 from h1),
          eq_corner w.2 (show coord (w : ℂ) (k + 1) = 1 by linarith)]
  -- the two maps have the same fibres
  have hfib : ∀ z w : D, φ z = φ w ↔ ψ z = ψ w := by
    intro z w
    constructor
    · intro h
      rcases eq_or_glued_of_foldMap_eq (hnn z) (hnn w) (hks z) (hks w)
        (congrArg Subtype.val h :) with h | ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [Subtype.ext (coord_injective h)]
      · exact hglue z w h1 h2 he
      · exact (hglue w z h2 h1 he.symm).symm
    · intro h
      refine Subtype.ext ?_
      show foldMap k (coord z) = foldMap k (coord w)
      have h' : discMap T f z = discMap T f w := h
      by_cases hzc : (z : ℂ) ∈ range corner
      · obtain ⟨i, hi⟩ := hzc
        obtain ⟨j, hj⟩ := (discMap_mem_iff hM w.2).1
          (h' ▸ (discMap_mem_iff hM z.2).2 ⟨i, hi⟩)
        rw [← hi, ← hj, discMap_corner, discMap_corner] at h'
        rw [← hi, ← hj]
        rcases hcorner i with hi' | rfl
        · rcases hcorner j with hj' | rfl
          · rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
            · rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
              · rfl
              · exact absurd hj'.symm hdiff
              · exact foldMap_eq_of_glued (by simp [coord_corner]) (by simp [coord_corner])
                  (hks _) (by simp [coord_corner])
            · exact absurd hi'.symm hdiff
            · rcases eq_or_eq_add_one_or_eq_add_two k j with rfl | rfl | rfl
              · exact (foldMap_eq_of_glued (by simp [coord_corner]) (by simp [coord_corner])
                  (hks _) (by simp [coord_corner])).symm
              · exact absurd hj'.symm hdiff
              · rfl
          · exact absurd (hi'.symm.trans h') hdiff
        · rcases hcorner j with hj' | rfl
          · exact absurd (h'.trans hj').symm hdiff
          · rfl
      · have hwc : (w : ℂ) ∉ range corner := fun hw =>
          hzc ((discMap_mem_iff hM z.2).1 (h' ▸ (discMap_mem_iff hM w.2).2 hw))
        rw [discMap_eq (coord_mem_idealTriangle z.2 hzc),
          discMap_eq (coord_mem_idealTriangle w.2 hwc)] at h'
        rcases T.faceMap_eq_faceMap_iff.1 (Subtype.ext h') with
          ⟨-, hx⟩ | ⟨l, l', hne, hs, hl, hl', e1, e2⟩
        · exact congrArg (foldMap k) (congrArg Subtype.val hx :)
        · change coord (z : ℂ) (l + 2) = 0 at hl
          change coord (w : ℂ) (l' + 2) = 0 at hl'
          change coord (w : ℂ) l' = coord (z : ℂ) (l + 1) at e1
          change coord (w : ℂ) (l' + 1) = coord (z : ℂ) l at e2
          have hpair : l = k ∧ l' = k + 1 ∨ l = k + 1 ∧ l' = k := by
            have hll : l ≠ l' := fun e => hne (by rw [e])
            have h1 : l ≠ k + 2 := fun e =>
              hk2 l' (fun e' => hll (e.trans e'.symm)) (by rw [← e]; exact hs.symm)
            have h2 : l' ≠ k + 2 := fun e =>
              hk2 l (fun e' => hll (e'.trans e.symm)) (by rw [← e]; exact hs)
            rcases eq_or_eq_add_one_or_eq_add_two k l with hl₁ | hl₁ | hl₁ <;>
              rcases eq_or_eq_add_one_or_eq_add_two k l' with hl₂ | hl₂ | hl₂ <;>
              first
                | exact absurd hl₁ h1
                | exact absurd hl₂ h2
                | exact absurd (hl₁.trans hl₂.symm) hll
                | exact Or.inl ⟨hl₁, hl₂⟩
                | exact Or.inr ⟨hl₁, hl₂⟩
          have hkk' : k + 1 + 1 + 1 = k ∧ k + 1 + 2 = k := by fin_cases k <;> exact ⟨rfl, rfl⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hkk'.2] at hl'
            exact foldMap_eq_of_glued hl hl' (hks _) e1.symm
          · rw [hkk'.2] at hl
            exact (foldMap_eq_of_glued hl' hl (hks _) e2).symm
  let h : D → S := fun u => ψ (Function.surjInv hφs u)
  have hh : ∀ z, h (φ z) = ψ z := fun z => (hfib _ z).1 (Function.surjInv_eq hφs _)
  have hhc : Continuous h := by
    rw [(IsQuotientMap.of_surjective_continuous hφs hφc).continuous_iff,
      show h ∘ φ = ψ from funext hh]
    exact hψc
  have hinj : Function.Injective h := fun u v huv => by
    rw [← Function.surjInv_eq hφs u, ← Function.surjInv_eq hφs v]
    exact (hfib _ _).2 huv
  have hrange : range h = discMap T f '' D := by
    rw [← (hφs.range_comp h), show h ∘ φ = ψ from funext hh, image_eq_range]
  -- the circle is the far side
  have hcirc : h '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} =
      discMap T f '' (sideArc (k + 2) '' Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, rfl⟩ := hφs u
      have h0 : coord (z : ℂ) (k + 1) = 0 := by
        have h1 : ‖foldMap k (coord z)‖ = 1 := mem_sphere_zero_iff_norm.1 hu
        linarith [hnorm z]
      have hk3 : k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by fin_cases k <;> exact ⟨rfl, rfl⟩
      have hz : (z : ℂ) ∈ sideArc (k + 2) '' Icc 0 1 := by
        refine ⟨coord (z : ℂ) k, ⟨hnn z k, by linarith [hks z, hnn z (k + 2)]⟩,
          coord_injective (funext fun i => ?_)⟩
        rw [coord_sideArc]
        rcases eq_or_eq_add_one_or_eq_add_two (k + 2) i with rfl | rfl | rfl
        · rw [sideAt_self]; linarith [hks z]
        · rw [sideAt_add_one, hk3.1]
        · rw [sideAt_add_two, hk3.2, h0]
      exact ⟨z, hz, (hh z).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      let z : D := ⟨_, sphere_subset_closedBall (sideArc_mem_sphere (k + 2) ht)⟩
      refine ⟨φ z, ?_, hh z⟩
      show foldMap k (coord z) ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, hnorm z, show k + 1 = k + 2 + 2 by fin_cases k <;> rfl,
        coord_sideArc, sideAt_add_two, sub_zero]
  refine ⟨h, (hhc.isClosedEmbedding hinj).isEmbedding, hrange,
    hcirc.trans (closure_edgeSet_eq_image_sideArc T hM f _).symm, ?_, ?_⟩
  · rw [hrange, closure_edgeSet_eq_image_sideArc T hM f k]
    exact image_mono (image_subset_iff.2 fun t ht =>
      sphere_subset_closedBall (sideArc_mem_sphere k ht))
  rw [closure_edgeSet_eq_image_sideArc T hM f (k + 2), hrange]
  refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨⟨corner (k + 1), ?_, discMap_corner f _⟩,
    cornerPoint_mem T hM f _⟩, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_corner]
  · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    have hmem := sphere_subset_closedBall (sideArc_mem_sphere (k + 2) ht)
    obtain ⟨i, hi⟩ := (discMap_mem_iff hM hmem).1 (he ▸ cornerPoint_mem T hM f _)
    rw [← hi, discMap_corner] at he
    rcases hcorner i with hi' | rfl
    · exact hdiff (hi'.symm.trans he)
    · have h1 := congrArg (coord · (k + 1)) hi
      simp only [coord_corner, if_true] at h1
      rw [coord_sideArc, show k + 1 = k + 2 + 2 by fin_cases k <;> rfl, sideAt_add_two] at h1
      exact one_ne_zero h1
  · rintro _ ⟨⟨⟨z, hz, rfl⟩, hzM⟩, hnot⟩
    obtain ⟨i, rfl⟩ := (discMap_mem_iff hM hz).1 hzM
    rw [discMap_corner] at hnot ⊢
    rcases hcorner i with hi | rfl
    · refine absurd ⟨sideArc (k + 2) 1, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩, ?_⟩ hnot
      rw [hi, sideArc_one, show k + 2 + 1 = k by fin_cases k <;> rfl, discMap_corner]
    · rfl

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- **One self-folded triangle gives a disc.**  If two sides of the only triangle of a compact
surface without the points of `M` are glued to each other, the surface is a closed disc. -/
theorem nonempty_homeomorph_closedBall_of_folded
    (T : Surface.IdealTriangulation {x : S // x ∉ M} F E) (hM : M.Finite) [Subsingleton F] (f : F)
    (k : Fin 3) (hk : T.side f k = T.side f (k + 1)) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e, he, hrange, -⟩ := exists_isEmbedding_of_folded T hM f k hk
  have hsurj : Function.Surjective e := fun x => by
    obtain ⟨z, rfl⟩ := exists_discMap_eq_of_subsingleton T hM f x
    rw [← mem_range, hrange]
    exact mem_image_of_mem _ z.2
  exact ⟨(he.toHomeomorphOfSurjective hsurj).symm⟩

/-- **One self-folded triangle has one marked point on the boundary and one inside.**  In the
situation of `nonempty_homeomorph_closedBall_of_folded` the set `M` consists of two points, one
on the boundary and one off it. -/
theorem exists_eq_pair_of_folded
    (T : Surface.IdealTriangulation {x : S // x ∉ M} F E) (hM : M.Finite) [Subsingleton F] (f : F)
    (k : Fin 3) (hk : T.side f k = T.side f (k + 1))
    (hb : T.IsBoundaryEdge (T.side f (k + 2))) :
    ∃ a b : S, a ∈ (𝓡∂ 2).boundary S ∧ b ∉ (𝓡∂ 2).boundary S ∧ M = {a, b} := by
  have hF : Finite F := inferInstance
  set D := closedBall (0 : ℂ) 1
  let ψ : D → S := fun z => discMap T f z
  obtain ⟨hsame, hdiff, hcorner⟩ := cornerPoint_of_folded T hM hk
  have hrange : ∀ x, ∃ z : D, ψ z = x := exists_discMap_eq_of_subsingleton T hM f
  set a := cornerPoint T f k with ha
  set b := cornerPoint T f (k + 1) with hb'
  have hMeq : M = {a, b} := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨z, rfl⟩ := hrange x
      obtain ⟨i, hi⟩ := (discMap_mem_iff hM z.2).1 hx
      show discMap T f z ∈ ({a, b} : Set S)
      rw [← hi, discMap_corner]
      rcases hcorner i with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    · rintro x (rfl | rfl) <;> exact cornerPoint_mem T hM f _
  -- the closed far side carries the boundary, apart from the second point
  let side : Icc (0 : ℝ) 1 → S := fun t => discMap T f (sideArc (k + 2) t)
  have hmemD : ∀ t : Icc (0 : ℝ) 1, sideArc (k + 2) (t : ℝ) ∈ closedBall (0 : ℂ) 1 := fun t =>
    forall_coord_nonneg_iff.1 fun i => by
      rw [coord_sideArc]
      rcases eq_or_eq_add_one_or_eq_add_two (k + 2) i with rfl | rfl | rfl
      · rw [sideAt_self]; linarith [t.2.2]
      · rw [sideAt_add_one]; exact t.2.1
      · rw [sideAt_add_two]
  have hsidec : Continuous side := (continuousOn_discMap hM f).comp_continuous
    ((continuous_sideArc (k + 2)).comp continuous_subtype_val) hmemD
  have hend : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → side t = a := by
    intro t ht
    rcases ht with ht | ht
    · have h : sideArc (k + 2) (t : ℝ) = corner (k + 2) :=
        eq_corner (hmemD t) (by rw [coord_sideArc, sideAt_self, ht]; norm_num)
      show discMap T f _ = a
      rw [h, discMap_corner, ← hsame]
    · have h : sideArc (k + 2) (t : ℝ) = corner (k + 2 + 1) :=
        eq_corner (hmemD t) (by rw [coord_sideArc, sideAt_add_one, ht])
      have hk3 : k + 2 + 1 = k := by fin_cases k <;> rfl
      show discMap T f _ = a
      rw [h, hk3, discMap_corner]
  have hsideb : ∀ t : Icc (0 : ℝ) 1, 0 < (t : ℝ) → (t : ℝ) < 1 →
      side t ∈ (𝓡∂ 2).boundary S := fun t h0 h1 =>
    (discMap_sideArc_mem_boundary_iff hM f (k + 2) h0 h1).2 hb
  have hab : a ∈ (𝓡∂ 2).boundary S := by
    have hbclosed : IsClosed ((𝓡∂ 2).boundary S) := (𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero
    have hone : (⟨1, by norm_num, le_rfl⟩ : Icc (0 : ℝ) 1) ∈
        closure {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
      rw [closure_subtype]
      refine closure_mono (s := Ioo 0 1) ?_ (by rw [closure_Ioo zero_ne_one]; simp)
      exact fun t ht => ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩
    rw [← hend ⟨1, by norm_num, le_rfl⟩ (Or.inr rfl), ← hbclosed.closure_eq]
    exact closure_mono (by rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; exact hsideb t h0 h1)
      (mem_closure_image hsidec.continuousAt hone)
  refine ⟨a, b, hab, fun hbb => ?_, hMeq⟩
  -- otherwise the second point would be isolated in the boundary
  have hK : IsClosed (range side) := (isCompact_range hsidec).isClosed
  have hbK : b ∉ range side := by
    rintro ⟨t, ht⟩
    by_cases h : (t : ℝ) = 0 ∨ (t : ℝ) = 1
    · exact hdiff ((hend t h).symm.trans ht)
    · rw [not_or] at h
      have hmem : b ∈ M := cornerPoint_mem T hM f _
      rw [← ht, show side t = _ from
        discMap_sideArc f (k + 2) (lt_of_le_of_ne t.2.1 (Ne.symm h.1))
          (lt_of_le_of_ne t.2.2 h.2)] at hmem
      exact (T.faceMap f _).2 hmem
  obtain ⟨y, hyW, hyb, hybd⟩ :=
    exists_mem_ne_and_mem_boundary_iff b (hK.isOpen_compl.mem_nhds hbK)
  have hy : y ∈ (𝓡∂ 2).boundary S := hybd.2 hbb
  by_cases hyM : y ∈ M
  · rw [hMeq] at hyM
    rcases hyM with rfl | rfl
    · exact hyW ⟨⟨0, le_rfl, zero_le_one⟩, hend _ (Or.inl rfl)⟩
    · exact hyb rfl
  · let U : TopologicalSpace.Opens S := ⟨Mᶜ, hM.isClosed.isOpen_compl⟩
    obtain ⟨e, he, g, l, x, hle, hx, hxy⟩ :=
      (Surface.IdealTriangulation.coe_mem_boundary_iff (U := U) T ⟨y, hyM⟩).1 hy
    obtain rfl := Subsingleton.elim g f
    have hl : l = k + 2 := by
      obtain ⟨q, -, huniq⟩ := he
      rcases eq_or_eq_add_one_or_eq_add_two k l with h | h | h
      · subst h
        exact absurd ((huniq (g, l) hle).trans (huniq (g, l + 1) (hk.symm.trans hle)).symm)
          (by simp)
      · subst h
        exact absurd ((huniq (g, k) (hk.trans hle)).trans (huniq (g, k + 1) hle).symm) (by simp)
      · exact h
    subst hl
    obtain ⟨h0, h1⟩ : 0 < (x : Fin 3 → ℝ) (k + 2 + 1) ∧ (x : Fin 3 → ℝ) (k + 2 + 1) < 1 :=
      ⟨(idealTriangle_pos_of_side x.2 hx).2, idealTriangle_lt_one x.2 _⟩
    refine hyW ⟨⟨_, h0.le, h1.le⟩, ?_⟩
    show discMap T g (sideArc (k + 2) _) = y
    rw [discMap_sideArc g (k + 2) h0 h1]
    exact congrArg Subtype.val ((congrArg (T.faceMap g)
      (Subtype.ext (eq_sideAt x.2 hx).symm)).trans hxy)

end MarkedSurface
