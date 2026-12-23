/-
A Y-clasper with twisted leaves, one of which is linked with another Y-clasper.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.HandleCalculus.KirbyMove.Crossing
import Canon.Lemmas.Manifold3.YBracketExists
import Canon.Lemmas.Published5.SpecialYGraph.TwistedLeaf

/-!
# A linked twisted leaf

A flat Y-clasper is turned upright and scaled, so that one of its leaves goes around a twisted leaf
of the standard Y-clasper with twisted leaves.  The two claspers are disjoint, and the two leaves
have linking number `1` or `-1`.

* `Published5.SpecialLeaf.linkedY`: the union of the two claspers.
* `Published5.SpecialLeaf.exists_linkingIntegral_ring`: the linking number.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper

/-- The only direction away from the band in the vertical plane through the band. -/
theorem eq_neg_one {e : ℂ} (he : ‖e‖ = 1) (him : e.im = 0) (hre : e.re < 0) : e = -1 := by
  refine Complex.ext ?_ (by simpa using him)
  have h := re_sq_add_im_sq he
  rw [him] at h
  have h2 : (e.re - 1) * (e.re + 1) = 0 := by linear_combination h
  simpa using eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h2).resolve_left (by linarith))

/-- The ray away from the band meets the circle at distance `1`. -/
theorem rayRadius_neg_one : rayRadius (-1) = 1 := by
  have h : Real.sqrt (4 - (-1 : ℂ).im ^ 2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [rayRadius, h]
  norm_num

/-- Over this point the core has height `0`. -/
theorem rayHeight_neg_one : rayHeight (-1) = 0 := by
  rw [rayHeight, rayRadius_neg_one]
  norm_num

/-- In the vertical plane through the band, the twisted leaf is near the band or near the point
`-1`. -/
theorem leafTwist_of_im_eq_zero {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) (h : (leafTwist a).2.im = 0) :
    1 / 2 ≤ (leafTwist a).2.re ∨
      ‖(⟨(leafTwist a).2.re + 1, (leafTwist a).1⟩ : ℂ)‖ < 1 / 4 := by
  rcases le_or_gt 0 a.2.re with hre | hre
  · rw [leafTwist_of_re_nonneg hre] at h ⊢
    have h1 : ‖a.2‖ = a.2.re := by
      rw [← Complex.re_add_im a.2, h]
      simp [abs_of_nonneg hre]
    exact Or.inl (h1 ▸ ha.2)
  · right
    have hd := stdAnnulus_union_stdBand_subset_leafDomain (Or.inl ha)
    have ha0 := snd_ne_zero_of_mem_leafDomain hd
    have hb := (twist_bounds hd hre).2.1
    set e := planeDirection a.2 with he
    have he1 : ‖e‖ = 1 := norm_planeDirection ha0
    have here : e.re < 0 := by
      rw [he, planeDirection_re]
      exact div_neg_of_neg_of_pos hre (norm_pos_iff.2 ha0)
    have hT : leafTwist a = fibrewiseMul twistMultiplier a := if_pos hre
    rw [hT, fibrewiseMul, ← he] at h ⊢
    have him : e.im = 0 := by
      rw [Complex.im_ofReal_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (by linarith)
    have hem := eq_neg_one he1 him here
    have hz : rayDisplacement a = ((‖a.2‖ - 1 : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [rayDisplacement, ← he, hem, rayRadius_neg_one]
      · simp [rayDisplacement, ← he, hem, rayHeight_neg_one, ha.1.1]
    have hn : ‖twistMultiplier (-1 : ℂ).im * rayDisplacement a‖ < 1 / 4 := by
      rw [norm_mul, norm_twistMultiplier, twistFactor_of_abs_le (by norm_num), hz,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖a.2‖ ≤ 29 / 10 := ha.1.2.1
      have h2 : 1 / 2 ≤ ‖a.2‖ := ha.2
      have h3 : |‖a.2‖ - 1| ≤ 19 / 10 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    rw [hem, rayRadius_neg_one, rayHeight_neg_one]
    refine lt_of_eq_of_lt ?_ hn
    rw [← norm_neg, ← Complex.norm_conj]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp

/-! ### The other clasper -/

/-- The linear part of `upright`. -/
def uprightLinear : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  ((1 / 2 : ℝ) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Complex.I / 2) -
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (1 / 2 : ℂ))

/-- The similarity which turns the plane of the flat Y-clasper upright and puts its leaf at slot `0`
around the twisted leaf at slot `0`. -/
def upright (p : ℝ × ℂ) : ℝ × ℂ := uprightLinear p + (0, 44 / 5)

/-- The coordinates of `upright`. -/
theorem upright_eq (p : ℝ × ℂ) :
    upright p = (p.2.im / 2, ⟨44 / 5 - p.2.re / 2, p.1 / 2⟩) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [upright, uprightLinear] <;> ring

/-- The similarity is smooth. -/
theorem contDiff_upright : ContDiff ℝ ∞ upright := uprightLinear.contDiff.add contDiff_const

/-- The similarity is injective. -/
theorem injective_upright : Function.Injective upright := fun p q h => by
  rw [upright_eq, upright_eq] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => x.2.re) h
  have h3 := congrArg (fun x => x.2.im) h
  simp only at h1 h2 h3
  exact Prod.ext (by linarith) (Complex.ext (by linarith) (by linarith))

/-- The similarity preserves orientation. -/
theorem preserves_upright :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      upright := fun p => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h : fderiv ℝ upright p = uprightLinear :=
    (uprightLinear.hasFDerivAt.add_const _).fderiv
  rw [h, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Manifold3.realComplexBasis,
    Matrix.det_fin_three]
  simp [uprightLinear, LinearMap.toMatrix_apply, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two]

/-- The similarity in the coordinates about the leaves at slot `0`. -/
theorem upright_leafPlace {q : ℝ × ℂ} (h0 : q.1 = 0) :
    upright (leafPlace 0 q) = leafPlace 0 (-q.2.im / 2, ((-1 - q.2.re / 2 : ℝ) : ℂ)) := by
  rw [upright_eq, leafPlace_zero, leafPlace_zero]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp [h0]

/-- The flat Y-clasper lies in a plane, outside the hole of its leaf at slot `0`. -/
theorem bounds_of_mem_pieces {q : ℝ × ℂ} (h : leafPlace 0 q ∈ pieces id) :
    q.1 = 0 ∧ 1 / 2 ≤ ‖q.2‖ ∧ -(29 / 10) ≤ q.2.re := by
  refine ⟨?_, ?_⟩
  · rw [leafPlace_zero] at h
    rcases h with (h | h) | h
    · obtain ⟨k, _, ⟨y, hy, rfl⟩, hk⟩ := mem_iUnion.1 h
      simpa [leafPlace, slotRot, stdFlip, hy.1.1] using (congrArg Prod.fst hk).symm
    · exact h.1
    · obtain ⟨k, y, hy, hk⟩ := mem_iUnion.1 h
      simpa [slotRot, hy.1] using (congrArg Prod.fst hk).symm
  · have h2 := Complex.re_le_norm q.2
    rcases lt_or_ge q.2.re 2 with h1 | h1
    · obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := mem_leaf_of_mem_pieces
        (fun p hp => stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp)) rfl h1.le
        (fun h => absurd h h1.ne) h
      obtain rfl : a = q := injective_leafPlace 0 he
      exact ⟨ha.2, by linarith [abs_le.1 ((Complex.abs_re_le_norm a.2).trans ha.1.2.1)]⟩
    · constructor <;> linarith

/-- The two claspers are disjoint. -/
theorem disjoint_pieces : Disjoint (pieces leafTwist) (upright '' pieces id) := by
  rw [disjoint_right]
  rintro _ ⟨p, hp, rfl⟩ hmem
  obtain ⟨q, rfl⟩ : ∃ q, leafPlace 0 q = p := ⟨(p.1, 26 / 5 - p.2), by simp [leafPlace_zero]⟩
  obtain ⟨h0, h1, h2⟩ := bounds_of_mem_pieces hp
  rw [upright_leafPlace h0] at hmem
  obtain ⟨_, ⟨a, ha, rfl⟩, h3⟩ := mem_leaf_of_mem_pieces
    (fun p hp => (leafTwist_mem (stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp))).1)
    (leafTwist_of_re_nonneg (by norm_num)) (by rw [Complex.ofReal_re]; linarith)
    (fun h => by rw [Complex.ofReal_re] at h; linarith) hmem
  have h4 := injective_leafPlace 0 h3
  rcases leafTwist_of_im_eq_zero ha (by rw [h4, Complex.ofReal_im]) with h5 | h5
  · rw [h4, Complex.ofReal_re] at h5
    linarith
  · have h6 : (⟨(leafTwist a).2.re + 1, (leafTwist a).1⟩ : ℂ) = -(q.2 / 2) := by
      rw [h4]
      refine Complex.ext ?_ ?_ <;> simp <;> ring
    rw [h6, norm_neg, norm_div, Complex.norm_ofNat] at h5
    linarith

/-- The similarity, in the coordinates of Euclidean space, preserves orientation. -/
theorem preserves_modelToEuclidean_upright :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) (modelToEuclidean ∘ upright) := fun p =>
  (preserves_modelToEuclidean _).comp (preserves_upright p)
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (contDiff_upright.contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- The flat Y-clasper, turned upright. -/
def ringY : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  (flatY ∅ (fun _ _ _ => id) fun _ _ => id).map _ ∅ (modelToEuclidean ∘ upright)
    (modelToEuclidean.contDiff.comp contDiff_upright).contMDiff
    (modelToEuclidean.injective.comp injective_upright) preserves_modelToEuclidean_upright
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ => Iff.rfl

/-- The two Y-claspers of space are disjoint. -/
theorem disjoint_ringY : Disjoint spaceY.carrier ringY.carrier := by
  have h : ringY.carrier = modelToEuclidean '' (upright '' pieces id) := by
    rw [ringY, GraphClasper.carrier_map, flatY_carrier, image_comp, pieces, image_id]
    rfl
  rw [h, spaceY, GraphClasper.carrier_map, carrier_twistedYModel]
  exact (disjoint_image_iff modelToEuclidean.injective).2 disjoint_pieces

/-- The union of the Y-clasper with twisted leaves and of the flat Y-clasper that is linked with its
first leaf. -/
def linkedY :
    GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  spaceY.sum ringY <| by
    obtain ⟨U, κ, hκ, hU, -⟩ := GraphClasper.exists_isSurgeryTube_disjoint
      (fun b : Bool => cond b spaceY ringY) fun a b hab => by
        match a, b with
        | true, false => exact disjoint_ringY
        | false, true => exact disjoint_ringY.symm
        | true, true => exact absurd rfl hab
        | false, false => exact absurd rfl hab
    exact ⟨U true, κ true, U false, κ false, hκ true, hκ false, hU (by decide)⟩

/-- The first leaf of the union is the first twisted leaf. -/
theorem linkedY_leaf_zero : linkedY.leaf (0 : Fin 6) = spaceY.leaf (0 : Fin 3) :=
  Fin.append_left (m := 3) (n := 3) spaceY.leaf ringY.leaf 0

/-- The first edge of the union is that of the first twisted leaf. -/
theorem linkedY_edge_zero : linkedY.edge (0 : Fin 6) = spaceY.edge (0 : Fin 3) :=
  Fin.append_left (m := 3) (n := 3) spaceY.edge ringY.edge 0

/-! ### The linking number -/

/-- The twisted circle meets the vertical plane on the far side in one point. -/
theorem leafTwist_neg_two : leafTwist (0, -2) = (0, -(7 / 8)) := by
  have h2 : planeDirection (-2) = -1 := by simp [planeDirection]
  have hm : twistMultiplier 0 = ((-(1 / 8) : ℝ) : ℂ) := by
    rw [twistMultiplier, twistFactor_of_abs_le (by norm_num), twistAngle,
      show ((1 : ℝ) / 4 - 0) * 2 = 1 / 2 by norm_num, Skein.smoothTransition_half,
      show -(2 * Real.pi) * (1 / 2) = -Real.pi by ring, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hz : rayDisplacement (0, -2) = 1 := by
    refine Complex.ext ?_ ?_
    · simp [rayDisplacement, h2, rayRadius_neg_one]
      norm_num
    · simp [rayDisplacement, h2, rayHeight_neg_one]
  rw [leafTwist, if_pos (by norm_num), fibrewiseMul]
  simp only [h2, rayRadius_neg_one, rayHeight_neg_one, hz, Complex.neg_im, Complex.one_im,
    neg_zero, hm, mul_one, Complex.ofReal_im, Complex.ofReal_re, add_zero]
  refine Prod.ext rfl ?_
  norm_num

/-- The disc of the vertical plane bounded by a core of the leaf of `ringY` at slot `0`. -/
def ringDisc (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  modelToEuclidean (upright (leafPlace 0 (0, w)))

/-- The linear part of the disc. -/
def ringLinear : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modelToEuclidean.toContinuousLinearMap.comp
    (uprightLinear.comp (-ContinuousLinearMap.inr ℝ ℝ ℂ))

/-- The disc is affine. -/
theorem ringDisc_eq (w : ℂ) : ringDisc w = ringLinear w + ringDisc 0 := by
  rw [ringDisc, ringDisc, leafPlace_zero, leafPlace_zero, upright, upright, ringLinear,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← map_add, ← add_assoc,
    ContinuousLinearMap.comp_apply, ← map_add]
  simp [sub_eq_neg_add]

/-- The disc is smooth. -/
theorem contDiff_ringDisc {n : WithTop ℕ∞} : ContDiff ℝ n ringDisc := by
  rw [funext ringDisc_eq]
  exact ringLinear.contDiff.add contDiff_const

/-- The boundary of the disc lies in the union of the two claspers, outside the first leaf. -/
theorem ringDisc_mem {e : ℂ} (he : ‖e‖ = 1) :
    ringDisc e ∈ linkedY.carrier \ linkedY.leaf (0 : Fin 6) := by
  have h : ringDisc e ∈ ringY.carrier := Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨(0 : Fin 3), _,
    ⟨(0, e), by simpa using mem_stdAnnulus_ray he (r := 1) ⟨le_rfl, one_le_two⟩, rfl⟩, rfl⟩)))
  refine ⟨?_, fun h' => disjoint_left.1 disjoint_ringY ?_ h⟩
  · rw [linkedY, GraphClasper.carrier_sum]
    exact Or.inr h
  · rw [linkedY_leaf_zero] at h'
    exact Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨_, h'⟩)))

/-- The linear part of the disc is injective. -/
theorem injective_ringLinear : Function.Injective ringLinear := by
  refine modelToEuclidean.injective.comp (Function.Injective.comp (g := uprightLinear)
    (fun p q h => injective_upright (congrArg (· + _) h)) fun w z h => ?_)
  simpa using congrArg Prod.snd h

/-- The disc is injective. -/
theorem injective_ringDisc : Function.Injective ringDisc := fun w z h => by
  rw [ringDisc_eq w, ringDisc_eq z, add_left_inj] at h
  exact injective_ringLinear h

/-- **The two claspers are linked.**  The twisted circle of the first one runs once through the disc
bounded by a core of the leaf of the second one. -/
theorem exists_linkingIntegral_ring {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K 0 t =
      modelToEuclidean (leafPlace 0 (leafTwist (0, 2 * Complex.exp (t * Complex.I))))) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Knot.linkingIntegral (K 0)
      (fun t => ringDisc (Complex.exp (t * Complex.I))) = 4 * Real.pi * σ := by
  have hring (w : ℂ) : ringDisc w =
      modelToEuclidean (leafPlace 0 (-w.im / 2, ((-1 - w.re / 2 : ℝ) : ℂ))) := by
    rw [ringDisc, upright_leafPlace rfl]
  have h0 : K 0 Real.pi = ringDisc (-(1 / 4)) := by
    rw [hK, hring, Complex.exp_pi_mul_I, show (2 : ℂ) * -1 = -2 by norm_num, leafTwist_neg_two]
    norm_num
  have hfd (z : ℂ) : HasFDerivAt ringDisc ringLinear z := by
    rw [funext ringDisc_eq]
    exact ringLinear.hasFDerivAt.add_const _
  refine HandleCalculus.DiscCrossing.exists_linkingIntegral_eq (z := -(1 / 4)) (s₀ := Real.pi)
    ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) (fun s t h => (K.injective h).2) ?_
    (by norm_num) h0 (fun w hw t h => ?_) ?_ ?_
  · exact contDiff_ringDisc
  · have he : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have h1 := hK t
    rw [h, hring, leafTwist_two he] at h1
    have h2 := congrArg Prod.snd (injective_leafPlace 0 (modelToEuclidean.injective h1))
    have h3 := (leafRadius_mem he).1
    have h4 := congrArg Complex.im h2
    have h5 := congrArg Complex.re h2
    rw [Complex.ofReal_im, Complex.im_ofReal_mul] at h4
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h5
    have h6 : (Complex.exp (t * Complex.I)).im = 0 :=
      (mul_eq_zero.1 h4.symm).resolve_left (by linarith)
    have h7 := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    have h8 := eq_neg_one he h6 (by nlinarith)
    refine injective_ringDisc ?_
    rw [← h, ← h0, hK, hK, h8, Complex.exp_pi_mul_I]
  · rw [(hfd _).fderiv]
    exact injective_ringLinear
  · rw [(hfd _).fderiv]
    rintro ⟨v, hv⟩
    -- the distance from the plane
    let g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (Complex.imCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).comp modelToEuclidean.symm.toContinuousLinearMap
    have hgm (p : ℝ × ℂ) : g (modelToEuclidean p) = p.2.im := by simp [g]
    have h1 : g (ringLinear v) = 0 := (hgm _).trans (by simp [uprightLinear])
    let R : ℝ → ℝ := fun t => leafRadius (Complex.exp (t * Complex.I))
    have h2 (t : ℝ) : g (K 0 t) = -(R t * Real.sin t) := by
      rw [hK, hgm, leafPlace_zero, leafTwist_two (Complex.norm_exp_ofReal_mul_I t),
        Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp [R]
    have hR : DifferentiableAt ℝ R Real.pi :=
      DifferentiableAt.comp (g := leafRadius) (f := fun t : ℝ => Complex.exp (t * Complex.I)) _
        ((contDiffAt_leafRadius (Complex.norm_exp_ofReal_mul_I Real.pi)).differentiableAt (by simp))
        (by fun_prop)
    have h3 : HasDerivAt (fun t => g (K 0 t)) (R Real.pi) Real.pi := by
      rw [funext h2]
      simpa using (hR.hasDerivAt.fun_mul (Real.hasDerivAt_sin Real.pi)).fun_neg
    have h4 := (g.hasFDerivAt.comp_hasDerivAt Real.pi
      ((K.contDiff 0).differentiable (by simp) Real.pi).hasDerivAt).unique h3
    rw [← hv, h1] at h4
    exact absurd h4.symm
      (by linarith [(leafRadius_mem (Complex.norm_exp_ofReal_mul_I Real.pi)).1] :
        (0 : ℝ) < R Real.pi).ne'

end Published5.SpecialLeaf
