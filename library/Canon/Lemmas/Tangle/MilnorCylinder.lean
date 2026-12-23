/-
Milnor invariants of string links in a box and of the string links in the cylinder.
-/
import Canon.Lemmas.GroupTheory.MagnusLowerCentral
import Canon.Lemmas.GroupTheory.MagnusOrder
import Canon.Lemmas.Kontsevich.MilnorFiniteType.IsotopyInvariance
import Canon.Lemmas.LinkHomotopy.Milnor.Exists
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.CylinderInvariant

/-!
# Milnor invariants in the box and in the cylinder, for all indices

A string link in the box `[0, 1] × [-1, 1] × [0, h]` is carried to the cylinder over the disc by an
affine map that turns it upside down.  The cylinder is pressed back onto the box by a map that
keeps the complements of the string links.  It carries meridians to meridians and longitudes to
longitudes, so that the two string links have the same words for their longitudes, and the same
Milnor invariants for all sequences of indices, repeated ones included.

## Main results

* `TangleB.IsStringLink.isZeroFramedLongitudeWord_cylinder_iff`: the words are the same.
* `TangleB.IsStringLink.isMilnorInvariant_cylinder_iff`: the invariants are the same.
-/

open Set Metric unitInterval
open DiscStringLink (centres IsArcSystem IsSmoothStringLink puncturedDisc)
open FurtherProofs.StringLinkSeparation
open scoped ContDiff

noncomputable section

/-- Two paths of a set are homotopic if the segments between their points lie in it. -/
theorem Path.Homotopic.of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {x y : S} {γ δ : Path x y} (h : ∀ t, segment ℝ (γ t : E) (δ t) ⊆ S) : γ.Homotopic δ :=
  (Path.HomotopicIn.of_segment (p := γ.map continuous_subtype_val)
    (q := δ.map continuous_subtype_val) h).2.2

namespace TangleB.IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {c : C(I, ℝ × ℝ × ℝ)}

/-- The box of height `h` mapped affinely to the cylinder, upside down. -/
def cylinderPoint (h : ℝ) (v : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (⟨(v.1 - 1 / 2) / 2, -(v.2.1 / 2)⟩, 1 - v.2.2 / h)

/-- **A string link of the box is carried to a smooth string link of the cylinder.** -/
theorem isSmoothStringLink_cylinderPoint (hL : L.IsStringLink p) :
    IsSmoothStringLink (centres (foot hL.point_injective hL.point_mem))
      fun i s => cylinderPoint L.height (L.arc i s) := by
  have hh := L.height_pos
  let A : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ := toCylinderCLM.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (L.height⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hA : Function.Injective A := fun v w h => by
    have h' := toCylinderCLM_injective h
    have h3 : L.height⁻¹ * v.2.2 = L.height⁻¹ * w.2.2 := congrArg (fun u => u.2.2) h'
    exact Prod.ext (congrArg Prod.fst h' :) (Prod.ext (congrArg (fun u => u.2.1) h' :)
      (mul_left_cancel₀ (inv_ne_zero hh.ne') h3))
  have heq (v : ℝ × ℝ × ℝ) : cylinderPoint L.height v = A v + toCylinder 0 := by
    refine Eq.trans ?_ (toCylinder_eq (v.1, v.2.1, L.height⁻¹ * v.2.2))
    exact Prod.ext rfl (congrArg (fun r => 1 - r) (div_eq_inv_mul _ _))
  have hfun (i : Fin n) : (fun s => cylinderPoint L.height (L.arc i s)) =
      fun s => A (L.arc i s) + toCylinder 0 := funext fun s => heq _
  have hder (i : Fin n) (s : ℝ) : HasDerivAt (fun s => cylinderPoint L.height (L.arc i s))
      (A (deriv (L.arc i) s)) s := by
    rw [hfun]
    exact (A.hasFDerivAt.comp_hasDerivAt s
      ((L.arc_contDiff i).differentiable (by simp) s).hasDerivAt).add_const _
  refine ⟨fun i => ?_, fun i s hs => ?_, fun i => ⟨?_, ?_⟩, fun i s hs => ⟨?_, ?_⟩,
    fun i j s hs s' hs' h => ?_⟩
  · show ContDiffOn ℝ ∞ (fun s => cylinderPoint L.height (L.arc i s)) _
    rw [hfun]
    exact ((A.contDiff.comp (L.arc_contDiff i)).add contDiff_const).contDiffOn
  · show derivWithin (fun s => cylinderPoint L.height (L.arc i s)) _ s ≠ 0
    rw [(hder i s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    exact fun h => L.arc_deriv_ne_zero i s hs (hA (h.trans (map_zero A).symm))
  · show cylinderPoint L.height (L.arc i 0) = _
    rw [(hL.2 i).1, centres_foot]
    exact Prod.ext (Complex.ext (by simp [cylinderPoint]) (by simp [cylinderPoint])) (by
      simp [cylinderPoint, hh.ne'])
  · show cylinderPoint L.height (L.arc i 1) = _
    rw [(hL.2 i).2, centres_foot]
    exact Prod.ext (Complex.ext (by simp [cylinderPoint]) (by simp [cylinderPoint])) (by
      simp [cylinderPoint])
  · have h := arc_mem hL i (Ioo_subset_Icc_self hs)
    have h1 := norm_pinch_lt (s := 0) ⟨le_rfl, zero_le_one⟩ h.1 h.2
    refine mem_ball_zero_iff.2 (lt_of_eq_of_lt (congrArg norm ?_) h1)
    exact Complex.ext (by simp [pinch, cylinderPoint]) (by simp [pinch, cylinderPoint])
  · obtain ⟨-, -, -, -, h5, h6⟩ := L.arc_mem_openBox i s hs
    exact ⟨sub_pos.2 ((div_lt_one hh).2 h6), sub_lt_self 1 (div_pos h5 hh)⟩
  · have h' : cylinderPoint L.height (L.arc i s) = cylinderPoint L.height (L.arc j s') := h
    rw [heq, heq, add_left_inj] at h'
    exact L.arc_injective i j s hs s' hs' (hA h')

/-- The cylinder pressed onto the box of height `h` in it. -/
def boxPoint (h : ℝ) (w : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (max 0 (min 1 (2 * w.1.re + 1 / 2)), max (-1) (min 1 (-(2 * w.1.im))), h * (1 - w.2))

/-- Pressing is continuous. -/
theorem continuous_boxPoint (h : ℝ) : Continuous (boxPoint h) := by
  have h1 : Continuous fun w : ℂ × ℝ => w.1.re := Complex.continuous_re.comp continuous_fst
  have h2 : Continuous fun w : ℂ × ℝ => w.1.im := Complex.continuous_im.comp continuous_fst
  unfold boxPoint
  fun_prop

/-- The pressed cylinder lies between the sides of the box. -/
theorem boxPoint_mem (h : ℝ) (w : ℂ × ℝ) :
    (boxPoint h w).1 ∈ Icc (0 : ℝ) 1 ∧ (boxPoint h w).2.1 ∈ Icc (-1 : ℝ) 1 :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Only the points of the box go to points off its sides. -/
theorem eq_cylinderPoint {h : ℝ} (hh : 0 < h) {w : ℂ × ℝ} {v : ℝ × ℝ × ℝ} (e : boxPoint h w = v)
    (h1 : v.1 ∈ Ioo (0 : ℝ) 1) (h2 : v.2.1 ∈ Ioo (-1 : ℝ) 1) : w = cylinderPoint h v := by
  subst e
  have key {a b x : ℝ} (hx : max a (min b x) ∈ Ioo a b) : max a (min b x) = x := by
    have h1 : a < min b x := (lt_max_iff.1 hx.1).resolve_left (lt_irrefl a)
    rw [max_eq_right h1.le] at hx ⊢
    exact min_eq_right ((min_lt_iff.1 hx.2).resolve_left (lt_irrefl b)).le
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · show w.1.re = ((boxPoint h w).1 - 1 / 2) / 2
    rw [show (boxPoint h w).1 = _ from key h1]
    ring
  · show w.1.im = -((boxPoint h w).2.1 / 2)
    rw [show (boxPoint h w).2.1 = _ from key h2]
    ring
  · show w.2 = 1 - h * (1 - w.2) / h
    rw [mul_div_cancel_left₀ _ hh.ne', sub_sub_cancel]

/-- The points of the box go back to themselves. -/
theorem boxPoint_cylinderPoint {h : ℝ} (hh : 0 < h) {v : ℝ × ℝ × ℝ} (h1 : v.1 ∈ Icc (0 : ℝ) 1)
    (h2 : v.2.1 ∈ Icc (-1 : ℝ) 1) : boxPoint h (cylinderPoint h v) = v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show max 0 (min 1 (2 * ((v.1 - 1 / 2) / 2) + 1 / 2)) = v.1
    rw [show 2 * ((v.1 - 1 / 2) / 2) + 1 / 2 = v.1 by ring, min_eq_right h1.2, max_eq_right h1.1]
  · show max (-1) (min 1 (-(2 * -(v.2.1 / 2)))) = v.2.1
    rw [show -(2 * -(v.2.1 / 2)) = v.2.1 by ring, min_eq_right h2.2, max_eq_right h2.1]
  · show h * (1 - (1 - v.2.2 / h)) = v.2.2
    rw [sub_sub_cancel, mul_div_cancel₀ _ hh.ne']

/-- The complement of the string link in the cylinder goes to that in the box. -/
theorem boxPoint_mem_complement (hL : L.IsStringLink p) {w : ℂ × ℝ}
    (hw : w ∈ DiscStringLink.complement fun i s => cylinderPoint L.height (L.arc i s)) :
    boxPoint L.height w ∈ L.complement := by
  refine ⟨⟨by rw [hL.1]; exact (boxPoint_mem _ w).1, (boxPoint_mem _ w).2, ?_⟩, ?_⟩
  · exact ⟨mul_nonneg L.height_pos.le (sub_nonneg.2 hw.1.2.2),
      mul_le_of_le_one_right L.height_pos.le (sub_le_self 1 hw.1.2.1)⟩
  rintro (hm | hm)
  · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hm
    have h1 := L.arc_fst_mem_Ioo i ht
    rw [hL.1] at h1
    exact hw.2 (mem_iUnion.2 ⟨i, t, ht,
      (eq_cylinderPoint L.height_pos e.symm h1 (arc_mem hL i ht).2).symm⟩)
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

/-- The front half of the face of height `h`. -/
def frontHalf (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ (Ico (-1 : ℝ) 0 ×ˢ {h})

/-- The front half of a face is convex. -/
theorem convex_frontHalf (h : ℝ) : Convex ℝ (frontHalf h) :=
  (convex_Icc _ _).prod ((convex_Ico _ _).prod (convex_singleton _))

/-- The front halves of the faces miss the string link. -/
theorem frontHalf_subset (hL : L.IsStringLink p) {h : ℝ} (h01 : h = 0 ∨ h = L.height) :
    frontHalf h ⊆ L.complement := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, rfl⟩
  refine L.mem_complement_of_face ⟨by rw [hL.1]; exact hx, ⟨hy.1, hy.2.le.trans zero_le_one⟩, ?_⟩
    (Or.inr ⟨h01, hy.2.ne⟩)
  rcases h01 with rfl | rfl
  · exact ⟨le_rfl, L.height_pos.le⟩
  · exact ⟨L.height_pos.le, le_rfl⟩

/-- The arcs without their ends go to the front halves of the faces. -/
theorem boxPoint_footArc_mem (x : ℝ) {v : I} (hv : v ≠ 1) (h s : ℝ) :
    boxPoint h (footArc x v, s) ∈ frontHalf (h * (1 - s)) := by
  refine ⟨(boxPoint_mem _ _).1, ⟨(boxPoint_mem _ _).2.1, ?_⟩, rfl⟩
  show max (-1) (min 1 (-(2 * (footArc x v).im))) < 0
  have hv1 : (v : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hv
  rw [footArc_im]
  exact max_lt (by norm_num) (min_lt_of_right_lt (by linarith))

/-- **A parallel in the cylinder gives one in the box**, with straight pieces added at its ends. -/
theorem exists_isParallel_of_cylinder (hL : L.IsStringLink p) {τ : I} (hτ : τ ≠ 1)
    {K : C(I × I, ℂ × ℝ)} (hK : LinkHomotopy.IsParallel
      (fun i s => cylinderPoint L.height (L.arc i s)) (fun i => footArc (p i)) j τ K) :
    ∃ c : C(I, ℝ × ℝ × ℝ), L.IsParallel p j 1 c ∧
      (∀ t : I, (t : ℝ) ≤ 1 / 8 → c t ∈ frontHalf L.height) ∧
      (∀ t : I, 7 / 8 ≤ (t : ℝ) → c t ∈ frontHalf 0) ∧
      ∀ s t : I, (t : ℝ) = 1 / 8 + 3 / 4 * s → c t = boxPoint L.height (K (1, s)) := by
  have hh := L.height_pos
  let R : C(I × I, ℝ × ℝ × ℝ) :=
    ⟨fun z => boxPoint L.height (K z), (continuous_boxPoint _).comp K.continuous⟩
  have hR0 (t : I) : R (0, t) = L.arc j t := by
    have h1 := arc_mem hL j t.2
    exact (congrArg (boxPoint L.height) (hK.start t)).trans
      (boxPoint_cylinderPoint hh h1.1 ⟨h1.2.1.le, h1.2.2.le⟩)
  have hends (u : I) (hu : u ≠ 0) : R (u, 0) ∈ frontHalf L.height ∧ R (u, 1) ∈ frontHalf 0 := by
    obtain ⟨v, hv, h0, h1⟩ := hK.ends u
    have hv1 : v ≠ 1 := fun e => by
      have h2 : 0 < (u : ℝ) := unitInterval.pos_iff_ne_zero.2 hu
      have h3 : (τ : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hτ
      rw [e, Icc.coe_one] at hv
      linarith [mul_pos h2 (sub_pos.2 h3)]
    have e0 := boxPoint_footArc_mem (p j) hv1 L.height 0
    have e1 := boxPoint_footArc_mem (p j) hv1 L.height 1
    rw [sub_zero, mul_one, ← h0] at e0
    rw [sub_self, mul_zero, ← h1] at e1
    exact ⟨e0, e1⟩
  have hseg (h : ℝ) (u : I) (hu : u ≠ 0) : (p j, -(u : ℝ), h) ∈ frontHalf h :=
    ⟨Ioo_subset_Icc_self (hL.point_mem j),
      ⟨neg_le_neg u.2.2, neg_lt_zero.2 (unitInterval.pos_iff_ne_zero.2 hu)⟩, rfl⟩
  -- the straight pieces
  let B₀ : C(I × I, ℝ × ℝ × ℝ) :=
    ⟨fun z => (1 - (z.2 : ℝ)) • (p j, -(z.1 : ℝ), L.height) + (z.2 : ℝ) • R (z.1, 0), by fun_prop⟩
  let B₁ : C(I × I, ℝ × ℝ × ℝ) :=
    ⟨fun z => (1 - (z.2 : ℝ)) • (p j, -(z.1 : ℝ), (0 : ℝ)) + (z.2 : ℝ) • R (z.1, 1), by fun_prop⟩
  have hB₀ (s : I) : B₀ (0, s) = R (0, 0) := by
    have e : R (0, 0) = (p j, -((0 : I) : ℝ), L.height) := by
      rw [hR0, Icc.coe_zero, (hL.2 j).1, neg_zero]
    show (1 - (s : ℝ)) • (p j, -((0 : I) : ℝ), L.height) + (s : ℝ) • R (0, 0) = _
    rw [← e]
    exact Convex.combo_self (by ring) _
  have hB₁ (s : I) : B₁ (0, s) = R (0, 1) := by
    have e : R (0, 1) = (p j, -((0 : I) : ℝ), 0) := by
      rw [hR0, Icc.coe_one, (hL.2 j).2, Icc.coe_zero, neg_zero]
    show (1 - (s : ℝ)) • (p j, -((0 : I) : ℝ), (0 : ℝ)) + (s : ℝ) • R (0, 1) = _
    rw [← e]
    exact Convex.combo_self (by ring) _
  have hB₀1 (u : I) : B₀ (u, 1) = R (u, 0) := by
    show (1 - ((1 : I) : ℝ)) • (p j, -(u : ℝ), L.height) + ((1 : I) : ℝ) • R (u, 0) = _
    rw [Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
  have hB₁1 (u : I) : B₁ (u, 1) = R (u, 1) := by
    show (1 - ((1 : I) : ℝ)) • (p j, -(u : ℝ), (0 : ℝ)) + ((1 : I) : ℝ) • R (u, 1) = _
    rw [Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
  have hB₀m (u s : I) (hu : u ≠ 0) : B₀ (u, s) ∈ frontHalf L.height :=
    convex_frontHalf _ (hseg _ u hu) (hends u hu).1 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  have hB₁m (u s : I) (hu : u ≠ 0) : B₁ (u, s) ∈ frontHalf 0 :=
    convex_frontHalf _ (hseg _ u hu) (hends u hu).2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  -- the family of curves with these pieces
  let K' : C(I × I, ℝ × ℝ × ℝ) :=
    ⟨fun z => R (z.1, projIcc 0 1 zero_le_one (((z.2 : ℝ) - z.1 / 8) / (1 - z.1 / 4))) +
        (B₀ (z.1, projIcc 0 1 zero_le_one (8 * (z.2 : ℝ) / z.1)) - R (z.1, 0)) +
        (B₁ (z.1, projIcc 0 1 zero_le_one (8 * (1 - (z.2 : ℝ)) / z.1)) - R (z.1, 1)), by
      have h (z : I × I) : 1 - (z.1 : ℝ) / 4 ≠ 0 := by linarith [z.1.2.2]
      exact ((R.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp
        (Continuous.div (by fun_prop) (by fun_prop) h)))).add
        ((LinkHomotopy.continuous_scaled B₀ hB₀ (by fun_prop)).sub (by fun_prop))).add
        ((LinkHomotopy.continuous_scaled B₁ hB₁ (by fun_prop)).sub (by fun_prop))⟩
  have hone (x : ℝ) (hx : 1 ≤ x) : projIcc (0 : ℝ) 1 zero_le_one x = 1 := projIcc_of_right_le _ hx
  have hzero (x : ℝ) (hx : x ≤ 0) : projIcc (0 : ℝ) 1 zero_le_one x = 0 := projIcc_of_le_left _ hx
  have hK'0 (t : I) : K' (0, t) = R (0, t) := by
    show R (0, projIcc 0 1 zero_le_one (((t : ℝ) - ((0 : I) : ℝ) / 8) / (1 - ((0 : I) : ℝ) / 4))) +
      (B₀ (0, _) - R (0, 0)) + (B₁ (0, _) - R (0, 1)) = _
    rw [hB₀, hB₁, sub_self, sub_self, add_zero, add_zero, Icc.coe_zero, zero_div, zero_div,
      sub_zero, sub_zero, div_one, projIcc_val]
  have hlow (u t : I) (hu : u ≠ 0) (ht : (t : ℝ) ≤ u / 8) :
      K' (u, t) = B₀ (u, projIcc 0 1 zero_le_one (8 * (t : ℝ) / u)) := by
    have h2 : 0 < (u : ℝ) := unitInterval.pos_iff_ne_zero.2 hu
    have h3 : (u : ℝ) ≤ 1 := u.2.2
    show R (u, projIcc 0 1 zero_le_one (((t : ℝ) - u / 8) / (1 - u / 4))) + (_ - R (u, 0)) +
      (B₁ (u, projIcc 0 1 zero_le_one (8 * (1 - (t : ℝ)) / u)) - R (u, 1)) = _
    rw [hzero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      hone (8 * (1 - (t : ℝ)) / u) ((one_le_div h2).2 (by linarith)), hB₁1]
    abel
  have hhigh (u t : I) (hu : u ≠ 0) (ht : 1 - (u : ℝ) / 8 ≤ t) :
      K' (u, t) = B₁ (u, projIcc 0 1 zero_le_one (8 * (1 - (t : ℝ)) / u)) := by
    have h2 : 0 < (u : ℝ) := unitInterval.pos_iff_ne_zero.2 hu
    have h3 : (u : ℝ) ≤ 1 := u.2.2
    show R (u, projIcc 0 1 zero_le_one (((t : ℝ) - u / 8) / (1 - u / 4))) +
      (B₀ (u, projIcc 0 1 zero_le_one (8 * (t : ℝ) / u)) - R (u, 0)) + (_ - R (u, 1)) = _
    rw [hone (((t : ℝ) - u / 8) / (1 - u / 4)) ((one_le_div (by linarith)).2 (by linarith)),
      hone (8 * (t : ℝ) / u) ((one_le_div h2).2 (by linarith)), hB₀1]
    abel
  have hmid (u t : I) (hu : u ≠ 0) (h0 : (u : ℝ) / 8 ≤ t) (h1 : (t : ℝ) ≤ 1 - u / 8) :
      K' (u, t) = R (u, projIcc 0 1 zero_le_one (((t : ℝ) - u / 8) / (1 - u / 4))) := by
    have h2 : 0 < (u : ℝ) := unitInterval.pos_iff_ne_zero.2 hu
    show R (u, _) + (B₀ (u, projIcc 0 1 zero_le_one (8 * (t : ℝ) / u)) - R (u, 0)) +
      (B₁ (u, projIcc 0 1 zero_le_one (8 * (1 - (t : ℝ)) / u)) - R (u, 1)) = _
    rw [hone (8 * (t : ℝ) / u) ((one_le_div h2).2 (by linarith)),
      hone (8 * (1 - (t : ℝ)) / u) ((one_le_div h2).2 (by linarith)), hB₀1, hB₁1]
    abel
  refine ⟨⟨fun t => K' (1, t), by fun_prop⟩, ⟨zero_lt_one, le_rfl, K',
    fun t => (hK'0 t).trans (hR0 t), fun t => rfl, fun u => ?_, fun u t hu => ?_⟩, fun t ht => ?_,
    fun t ht => ?_, fun s t ht => ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · rw [hK'0, hK'0, hR0, hR0, Icc.coe_zero, Icc.coe_one, (hL.2 j).1, (hL.2 j).2, zero_mul,
        neg_zero]
      exact ⟨rfl, rfl⟩
    · have h2 : 0 ≤ (u : ℝ) := u.2.1
      rw [hlow u 0 hu (by rw [Icc.coe_zero]; linarith),
        hhigh u 1 hu (by rw [Icc.coe_one]; linarith), mul_one, Icc.coe_zero, Icc.coe_one,
        mul_zero, zero_div, sub_self, mul_zero, zero_div, hzero 0 le_rfl]
      constructor
      · show (1 - ((0 : I) : ℝ)) • (p j, -(u : ℝ), L.height) + ((0 : I) : ℝ) • R (u, 0) = _
        rw [Icc.coe_zero, sub_zero, zero_smul, one_smul, add_zero]
      · show (1 - ((0 : I) : ℝ)) • (p j, -(u : ℝ), (0 : ℝ)) + ((0 : I) : ℝ) • R (u, 1) = _
        rw [Icc.coe_zero, sub_zero, zero_smul, one_smul, add_zero]
  · rcases le_total (t : ℝ) (u / 8) with h | h
    · rw [hlow u t hu.ne' h]
      exact frontHalf_subset hL (Or.inr rfl) (hB₀m _ _ hu.ne')
    rcases le_total (1 - (u : ℝ) / 8) t with h' | h'
    · rw [hhigh u t hu.ne' h']
      exact frontHalf_subset hL (Or.inl rfl) (hB₁m _ _ hu.ne')
    rw [hmid u t hu.ne' h h']
    exact boxPoint_mem_complement hL (hK.mem _ _ hu.ne')
  · rw [ContinuousMap.coe_mk, hlow 1 t one_ne_zero (by rwa [Icc.coe_one])]
    exact hB₀m _ _ one_ne_zero
  · rw [ContinuousMap.coe_mk, hhigh 1 t one_ne_zero (by rw [Icc.coe_one]; linarith)]
    exact hB₁m _ _ one_ne_zero
  · have hs := s.2
    rw [ContinuousMap.coe_mk, hmid 1 t one_ne_zero (by rw [Icc.coe_one, ht]; linarith [hs.1])
      (by rw [Icc.coe_one, ht]; linarith [hs.2]), Icc.coe_one, ht,
      show (1 / 8 + 3 / 4 * (s : ℝ) - 1 / 8) / (1 - 1 / 4) = s by ring, projIcc_val]
    rfl

/-- A change of parameter that fits the quarters of a longitude in the cylinder to the pieces of
the loop of a parallel in the box. -/
theorem exists_parameter :
    ∃ φ : C(I, I), φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t : I, (t : ℝ) ≤ 1 / 4 → (φ t : ℝ) ≤ 17 / 32) ∧
      (∀ t : I, 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 / 2 → (φ t : ℝ) = 3 / 4 * t + 11 / 32) ∧
      (∀ t : I, 1 / 2 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 → 23 / 32 ≤ (φ t : ℝ) ∧ (φ t : ℝ) ≤ 7 / 8) ∧
      ∀ t : I, 3 / 4 ≤ (t : ℝ) → 7 / 8 ≤ (φ t : ℝ) := by
  refine ⟨⟨fun t => ⟨min (17 / 8 * t) (min (3 / 4 * t + 11 / 32)
    (min (5 / 8 * t + 13 / 32) (1 / 2 * t + 1 / 2))), ?_, ?_⟩, by fun_prop⟩, Subtype.ext ?_,
    Subtype.ext ?_, fun t ht => ?_, fun t h0 h1 => ?_, fun t h0 h1 => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · have h := t.2.1
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  · have h := t.2.2
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (by linarith)))
  · norm_num
  · norm_num
  · exact (min_le_left _ _).trans (by linarith)
  · exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
      (le_min (by linarith) (le_min le_rfl (le_min (by linarith) (by linarith))))
  · exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (by linarith)))
  · exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))

/-- The pieces of the loop of a parallel. -/
theorem exists_longitudeLoop_eq (hL : L.IsStringLink p) (hc : L.IsParallel p j 1 c) :
    ∃ (x y z : L.complement) (A : Path L.basePoint x) (C : Path x y) (B : Path y z)
      (V : Path z L.basePoint), hL.longitudeLoop hc = A.trans (C.trans (B.trans V)) ∧
      (∀ t, (A t : ℝ × ℝ × ℝ) ∈ frontHalf L.height) ∧ (∀ t, (C t : ℝ × ℝ × ℝ) = c t) ∧
      (∀ t, (B t : ℝ × ℝ × ℝ) ∈ frontHalf 0) ∧ ∀ t, (V t : ℝ × ℝ × ℝ).2.1 = -1 := by
  have hw : L.width = 1 := hL.1
  have hm (h : ℝ) : (L.width / 2, -1, h) ∈ frontHalf h :=
    ⟨by rw [hw]; norm_num, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hm' (h : ℝ) : (p j, -1, h) ∈ frontHalf h :=
    ⟨Ioo_subset_Icc_self (hL.point_mem j), ⟨le_rfl, by norm_num⟩, rfl⟩
  refine ⟨_, _, _, _, _, _, _, rfl, fun t => ?_, fun t => rfl, fun t => ?_, fun t => ?_⟩
  · exact convex_frontHalf _ (hm _) (hm' _) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  · exact convex_frontHalf _ (hm' _) (hm _) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  · show (1 - (t : ℝ)) * (-1) + t * (-1) = -1
    ring

/-- **A loop with the pieces of a longitude is homotopic to it.** -/
theorem homotopic_longitudeLoop (hL : L.IsStringLink p) (hc : L.IsParallel p j 1 c)
    (hc0 : ∀ t : I, (t : ℝ) ≤ 1 / 8 → c t ∈ frontHalf L.height)
    (hc1 : ∀ t : I, 7 / 8 ≤ (t : ℝ) → c t ∈ frontHalf 0) {δ : Path L.basePoint L.basePoint}
    (h0 : ∀ t : I, (t : ℝ) ≤ 1 / 4 → (δ t : ℝ × ℝ × ℝ) ∈ frontHalf L.height)
    (h1 : ∀ t s : I, 1 / 4 < (t : ℝ) → (t : ℝ) ≤ 1 / 2 → (s : ℝ) = 3 * t - 5 / 8 →
      (δ t : ℝ × ℝ × ℝ) = c s)
    (h2 : ∀ t : I, 1 / 2 < (t : ℝ) → (t : ℝ) ≤ 3 / 4 → (δ t : ℝ × ℝ × ℝ) ∈ frontHalf 0)
    (h3 : ∀ t : I, 3 / 4 < (t : ℝ) → (δ t : ℝ × ℝ × ℝ).2.1 = -1) :
    δ.Homotopic (hL.longitudeLoop hc) := by
  obtain ⟨φ, hφ0, hφ1, hφa, hφb, hφc, hφd⟩ := exists_parameter
  obtain ⟨x, y, z, A, C, B, V, e, hA, hC, hB, hV⟩ := exists_longitudeLoop_eq hL hc
  rw [e]
  set Q := A.trans (C.trans (B.trans V)) with hQ
  have hQA (s : ℝ) (hs : s ≤ 1 / 2) : (Q.extend s : ℝ × ℝ × ℝ) ∈ frontHalf L.height := by
    rw [hQ, Path.extend_trans_of_le_half _ _ hs]
    exact hA _
  have hQC (s : ℝ) (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 4) :
      (Q.extend s : ℝ × ℝ × ℝ) = c (projIcc 0 1 zero_le_one (4 * s - 2)) := by
    rw [hQ, Path.extend_trans_of_half_le _ _ hs, Path.extend_trans_of_le_half _ _ (by linarith),
      show 2 * (2 * s - 1) = 4 * s - 2 by ring]
    exact hC _
  have hQB (s : ℝ) (hs : 3 / 4 ≤ s) (hs' : s ≤ 7 / 8) :
      (Q.extend s : ℝ × ℝ × ℝ) ∈ frontHalf 0 := by
    rw [hQ, Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith)]
    exact hB _
  have hQV (s : ℝ) (hs : 7 / 8 ≤ s) : (Q.extend s : ℝ × ℝ × ℝ).2.1 = -1 := by
    rw [hQ, Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith)]
    exact hV _
  refine Path.Homotopic.trans (Path.Homotopic.of_segment
    (δ := Q.reparam φ φ.continuous hφ0 hφ1) fun t => ?_)
    ⟨(Path.Homotopy.reparam Q φ φ.continuous hφ0 hφ1).symm⟩
  have hv : Q.reparam φ φ.continuous hφ0 hφ1 t = Q.extend (φ t) :=
    (Path.extend_extends' Q (φ t)).symm
  rw [hv]
  rcases le_or_gt (t : ℝ) (1 / 4) with ht | ht
  · refine ((convex_frontHalf _).segment_subset (h0 t ht) ?_).trans
      (frontHalf_subset hL (Or.inr rfl))
    rcases le_total (φ t : ℝ) (1 / 2) with hs | hs
    · exact hQA _ hs
    · have h4 := hφa t ht
      rw [hQC _ hs (by linarith)]
      refine hc0 _ ?_
      rw [coe_projIcc]
      exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
  rcases le_or_gt (t : ℝ) (1 / 2) with ht' | ht'
  · have h4 := hφb t ht.le ht'
    rw [hQC _ (by linarith) (by linarith), h1 t (projIcc 0 1 zero_le_one (4 * φ t - 2)) ht ht' (by
      rw [coe_projIcc, h4, min_eq_right (by linarith), max_eq_right (by linarith)]; ring),
      segment_same, singleton_subset_iff]
    exact hc.mem_complement _
  rcases le_or_gt (t : ℝ) (3 / 4) with ht'' | ht''
  · refine ((convex_frontHalf 0).segment_subset (h2 t ht' ht'') ?_).trans
      (frontHalf_subset hL (Or.inl rfl))
    obtain ⟨h4, h5⟩ := hφc t ht'.le ht''
    rcases le_total (φ t : ℝ) (3 / 4) with hs | hs
    · rw [hQC _ (by linarith) hs]
      refine hc1 _ ?_
      rw [coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · exact hQB _ hs h5
  · have h4 := hφd t ht''.le
    rintro v ⟨r, s, hr, hs, hrs, rfl⟩
    refine L.mem_complement_of_face ?_ (Or.inl ?_)
    · exact ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))) (δ t).2.1
        (Q.extend (φ t)).2.1 hr hs hrs
    · show r * (δ t : ℝ × ℝ × ℝ).2.1 + s * (Q.extend (φ t) : ℝ × ℝ × ℝ).2.1 = -1
      rw [h3 t ht'', hQV _ h4]
      linarith

/-- A point of the top face and the point that it is carried to through the disc are joined by a
segment in the complement. -/
theorem segment_boxPoint_subset (hL : L.IsStringLink p) {v : ℝ × ℝ × ℝ} (hv : v ∈ L.complement)
    (hz : v.2.2 = L.height) :
    _root_.segment ℝ (boxPoint L.height (pinch 1 v.1 v.2.1, 0)) v ⊆ L.complement := by
  obtain ⟨x, y, z⟩ := v
  obtain rfl : z = L.height := hz
  have hx : x ∈ Icc (0 : ℝ) 1 := hL.1 ▸ hv.1.1
  have hy : y ∈ Icc (-1 : ℝ) 1 := hv.1.2.1
  have e : boxPoint L.height (pinch 1 x y, 0) =
      (max 0 (min 1 ((x - 1 / 2) * (1 - y ^ 2) + 1 / 2)), max (-1) (min 1 (2 * y)), L.height) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show max 0 (min 1 (2 * ((x - 1 / 2) * (1 - 1 * y ^ 2) / 2) + 1 / 2)) = _
      congr 2
      ring
    · show max (-1) (min 1 (-(2 * -(y * (1 + 1) / 2)))) = _
      congr 2
      ring
    · show L.height * (1 - 0) = L.height
      rw [sub_zero, mul_one]
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [e, show (x - 1 / 2) * (1 - (0 : ℝ) ^ 2) + 1 / 2 = x by ring, min_eq_right hx.2,
      max_eq_right hx.1, mul_zero, min_eq_right zero_le_one, max_eq_right (by norm_num),
      segment_same]
    exact singleton_subset_iff.2 hv
  · rw [e]
    rintro _ ⟨r, s, hr, hs, hrs, rfl⟩
    refine L.mem_complement_of_face ⟨?_, ?_, ?_⟩ (Or.inr ⟨Or.inr (Convex.combo_self hrs _), ?_⟩)
    · rw [hL.1]
      exact (convex_Icc (0 : ℝ) 1) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ hx hr hs
        hrs
    · exact (convex_Icc (-1 : ℝ) 1) ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ hy hr
        hs hrs
    · exact (convex_Icc (0 : ℝ) L.height) ⟨L.height_pos.le, le_rfl⟩ ⟨L.height_pos.le, le_rfl⟩ hr hs
        hrs
    · show r * max (-1) (min 1 (2 * y)) + s * y ≠ 0
      rcases hy0.lt_or_gt with h | h
      · have h1 : max (-1) (min 1 (2 * y)) < 0 :=
          max_lt (by norm_num) (min_lt_of_right_lt (by linarith))
        exact ((convex_Iio (0 : ℝ)) h1 h hr hs hrs).ne
      · have h1 : 0 < max (-1) (min 1 (2 * y)) :=
          lt_max_of_lt_right (lt_min zero_lt_one (by linarith))
        exact ((convex_Ioi (0 : ℝ)) h1 h hr hs hrs).ne'

/-- **A longitude word in the cylinder is one in the box.** -/
theorem isZeroFramedLongitudeWord_of_cylinder (hL : L.IsStringLink p) {k : ℕ}
    {w : FreeGroup (Fin n)}
    (h : DiscStringLink.IsZeroFramedLongitudeWord (centres (foot hL.point_injective hL.point_mem))
      (basePt hL.point_injective hL.point_mem) (fun i => footArc (p i))
      (fun i s => cylinderPoint L.height (L.arc i s)) k j w) :
    hL.IsZeroFramedLongitudeWord k j w := by
  obtain ⟨-, ha, -, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKm, hl, hw, hmem⟩ := h
  obtain ⟨c, hc, hc0, hc1, hcm⟩ := exists_isParallel_of_cylinder hL hτ ⟨hK0, hKe, hKm⟩
  refine ⟨hw, 1, c, hc, ?_⟩
  let F : C(DiscStringLink.complement fun i s => cylinderPoint L.height (L.arc i s),
      L.complement) :=
    ⟨fun w => ⟨boxPoint L.height w, boxPoint_mem_complement hL w.2⟩,
      ((continuous_boxPoint _).comp continuous_subtype_val).subtype_mk _⟩
  have hbase (s : ℝ) : boxPoint L.height (pinch 1 (1 / 2) (-1), s) =
      (L.width / 2, -1, L.height * (1 - s)) := by
    rw [pinch_base, hL.1]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show max 0 (min 1 (2 * Complex.I.re + 1 / 2)) = 1 / 2
      rw [Complex.I_re]
      norm_num
    · show max (-1) (min 1 (-(2 * Complex.I.im))) = -1
      rw [Complex.I_im]
      norm_num
  have hF : L.basePoint = F (ι (basePt hL.point_injective hL.point_mem)) := by
    refine Subtype.ext (Eq.trans ?_ ((congrArg (boxPoint L.height) (hι _)).trans (hbase 0)).symm)
    rw [sub_zero, mul_one]
    rfl
  obtain ⟨Λ, hΛ⟩ := exists_op_map F hF
  have hΛ' {γ : Path (ι (basePt hL.point_injective hL.point_mem))
      (ι (basePt hL.point_injective hL.point_mem))} {δ : Path L.basePoint L.basePoint}
      (h : ((γ.map F.continuous).cast hF hF).Homotopic δ) :
      Λ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) :=
    (hΛ γ _ fun t => rfl).trans (congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
      (Path.Homotopic.Quotient.eq.2 h))
  -- the meridians
  have hmer : Λ.comp ((FundamentalGroup.map ι (basePt hL.point_injective hL.point_mem)).op.comp e) =
      hL.meridianHom := by
    choose ρ hρ hrect using fun i => exists_meridian_homotopicIn i ha
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [hL.meridianHom_of, MonoidHom.comp_apply, MonoidHom.comp_apply,
      (LinkHomotopy.Plane.isMeridianHom_iff ha hρ).1 he i,
      LinkHomotopy.Plane.loopClass_eq (hrect i)]
    refine hΛ' (γ := ((rectLoop p i).subtypeMk (hrect i).mem_right).map ι.continuous)
      (Path.Homotopic.of_segment fun t => ?_)
    have h2 := segment_boxPoint_subset hL (hL.meridianLoop i t).2 (hL.meridianLoop_shape i t).1
    rwa [pinch_meridianLoop hL i t, ← hι ⟨rectLoop p i t, (hrect i).mem_right t⟩] at h2
  -- the longitude
  have hproj (x : ℝ) (hx : x ≤ τ) : projIcc 0 1 zero_le_one x ≠ 1 := fun e => by
    have e' := congrArg Subtype.val e
    rw [coe_projIcc] at e'
    exact (max_lt zero_lt_one (min_lt_of_right_lt
      (hx.trans_lt (unitInterval.lt_one_iff_ne_one.2 hτ)))).ne e'
  have h1 := Subgroup.map_top_lowerCentralSeries_le Λ k (Subgroup.mem_map_of_mem _ hmem)
  rw [map_mul, map_inv, hΛ' (homotopic_longitudeLoop hL hc hc0 hc1 (fun t ht => ?_)
    (fun t s ht ht' hs => ?_) (fun t ht ht' => ?_) fun t ht => ?_)] at h1
  · rw [← hmer]
    exact h1
  · show boxPoint L.height (l t) ∈ _
    rw [hl t, if_pos ht]
    have h2 := boxPoint_footArc_mem (p j) (hproj (4 * t * τ) (by nlinarith [τ.2.1])) L.height 0
    rwa [sub_zero, mul_one] at h2
  · show boxPoint L.height (l t) = _
    rw [hl t, if_neg ht.not_ge, if_pos ht']
    refine (hcm _ s ?_).symm
    rw [coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith), hs]
    ring
  · show boxPoint L.height (l t) ∈ _
    rw [hl t, if_neg (by linarith), if_neg ht.not_ge, if_pos ht']
    have h2 := boxPoint_footArc_mem (p j) (hproj ((3 - 4 * t) * τ) (by nlinarith [τ.2.1]))
      L.height 1
    rwa [sub_self, mul_zero] at h2
  · show (boxPoint L.height (l t)).2.1 = -1
    rw [hl t, if_neg (by linarith), if_neg (by linarith), if_neg ht.not_ge]
    exact congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) (hbase _)

/-- Two words for a longitude are congruent modulo the term of the lower central series of the free
group: their Magnus expansions agree up to the degree of the term. -/
theorem inv_mul_mem_of_isZeroFramedLongitudeWord {hL : L.IsStringLink p} {k : ℕ}
    {v w : FreeGroup (Fin n)} (hv : hL.IsZeroFramedLongitudeWord k j v)
    (hw : hL.IsZeroFramedLongitudeWord k j w) :
    v⁻¹ * w ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k := by
  refine Checks.StringLinkMeridians.mem_lowerCentralSeries_of_magnus ?_
  rw [map_mul, map_inv, Units.val_mul, ← Units.inv_mul (FreeGroup.magnus ℂ (Fin n) v), ← mul_sub,
    ← zero_add (k + 1)]
  refine GradedCompletion.mul_mem_degreeGE (by rw [GradedCompletion.degreeGE_zero]; trivial)
    (FreeAlgebra.mem_degreeGE_iff.2 fun x hx => ?_)
  rw [map_sub, sub_eq_zero, FreeGroup.wordCoeffL_magnus_intCast ℂ w,
    FreeGroup.wordCoeffL_magnus_intCast ℂ v]
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [FreeAlgebra.wordCoeffL_apply, FreeAlgebra.wordCoeffL_apply, FreeMonoid.length_one,
      FreeGroup.component_zero_magnus, FreeGroup.component_zero_magnus]
  · exact congrArg Int.cast (IsMilnorInvariant.eq (hL := hL) (J := FreeMonoid.toList x) (j := j)
      ⟨hx1, k, w, Nat.lt_succ_iff.1 hx, hw, rfl⟩ ⟨hx1, k, v, Nat.lt_succ_iff.1 hx, hv, rfl⟩)

/-- **The words for the longitudes of a string link in the box are those of the string link in the
cylinder** to which it is carried by an affine map: `DiscStringLink.IsZeroFramedLongitudeWord` for
the curves in the cylinder says the same as `TangleB.IsStringLink.IsZeroFramedLongitudeWord` for the
tangle, when the arcs to the end points are the images of the segments from the base point of the
box. -/
theorem isZeroFramedLongitudeWord_cylinder_iff (hL : L.IsStringLink p) {q : Fin n → ℂ}
    (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {b : puncturedDisc q} (hb : (b : ℂ) = Complex.I)
    {a : Fin n → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩)
    (k : ℕ) (j : Fin n) (w : FreeGroup (Fin n)) :
    DiscStringLink.IsZeroFramedLongitudeWord q b a (fun i s =>
        (⟨((L.arc i s).1 - 1 / 2) / 2, -((L.arc i s).2.1 / 2)⟩, 1 - (L.arc i s).2.2 / L.height))
        k j w ↔
      hL.IsZeroFramedLongitudeWord k j w := by
  obtain ⟨rfl, rfl⟩ := eq_centres_and_eq_footArc hL hq ha
  obtain rfl : b = basePt hL.point_injective hL.point_mem :=
    Subtype.ext (hb.trans pinch_base.symm)
  refine ⟨isZeroFramedLongitudeWord_of_cylinder hL, fun hw => ?_⟩
  obtain ⟨v, hv⟩ := LinkHomotopy.exists_isZeroFramedLongitudeWord
    (basePt hL.point_injective hL.point_mem) (by rw [hb, Complex.norm_I]) isArcSystem_footArc
    (isSmoothStringLink_cylinderPoint hL) j k
  have h := inv_mul_mem_of_isZeroFramedLongitudeWord
    (isZeroFramedLongitudeWord_of_cylinder hL hv) hw
  obtain ⟨h1, h2, h3, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKm, hl, -, hmem⟩ := hv
  refine ⟨h1, h2, h3, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKm, hl, hw.1, ?_⟩
  have h4 := Subgroup.map_top_lowerCentralSeries_le ((FundamentalGroup.map ι _).op.comp e) k
    (Subgroup.mem_map_of_mem _ h)
  rw [map_mul, map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply] at h4
  have h5 := Subgroup.mul_mem _ (Subgroup.inv_mem _ h4) hmem
  rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h5

/-- **Milnor's invariants of a string link in the box are those of the string link in the
cylinder** to which it is carried by an affine map: `DiscStringLink.IsMilnorInvariant` for the
curves in the cylinder says the same as `TangleB.IsStringLink.IsMilnorInvariant` for the tangle, for
all sequences of indices, when the arcs to the end points are the images of the segments from the
base point of the box. -/
theorem isMilnorInvariant_cylinder_iff (hL : L.IsStringLink p) {q : Fin n → ℂ}
    (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {b : puncturedDisc q} (hb : (b : ℂ) = Complex.I)
    {a : Fin n → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩)
    (J : List (Fin n)) (j : Fin n) (μ : ℤ) :
    DiscStringLink.IsMilnorInvariant q b a (fun i s =>
        (⟨((L.arc i s).1 - 1 / 2) / 2, -((L.arc i s).2.1 / 2)⟩, 1 - (L.arc i s).2.2 / L.height))
        J j μ ↔
      hL.IsMilnorInvariant J j μ := by
  constructor
  · rintro ⟨hJ, w, hw, e⟩
    exact ⟨hJ, J.length, w, le_rfl, (isZeroFramedLongitudeWord_cylinder_iff hL hq hb ha _ j w).1 hw,
      e⟩
  · rintro ⟨hJ, k, w, hk, ⟨hw, d, c, hc, hmem⟩, e⟩
    exact ⟨hJ, w, (isZeroFramedLongitudeWord_cylinder_iff hL hq hb ha _ j w).2
      ⟨hw, d, c, hc, Subgroup.lowerCentralSeries_antitone _ hk hmem⟩, e⟩

end TangleB.IsStringLink
