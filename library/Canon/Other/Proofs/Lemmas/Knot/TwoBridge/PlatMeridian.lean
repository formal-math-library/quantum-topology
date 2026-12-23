import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatProjection
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Generation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.StraightMeridian
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# The puncture loops of the collar are meridians of the plat

A small circle of the four-punctured plane about one of the four points, put in the collar of the
upper handlebody, goes to a meridian of the knot beside everything further inside. So wherever
adding a meridian is a linear operator, that operator is the action of such a loop.

## Main results

* `Canon.PlatModel.map_collarUnion_circle`
* `Canon.PlatModel.platProjection_markedAction_holeLoop`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Canon.Skein (spaceFramedPoint vertical IsSpaceKnot horizontalVec horizontalPart unitLoop
  isSpaceKnot_circle)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {K : Knot} (hf : f '' endPoints = endPoints)
  (hK : K.1.image = platSet f)

lemma tangentMap_val_upperInclusion (v : TangentBundle (𝓡 3) upperHandlebody) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) (upperInclusion hf hK) v) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → E) v) :=
  (tangentMap_val_complementMap hK contDiff_id (mapsTo_upperHandlebody hf) v).trans
    (by rw [show toSphereThree ∘ id = toSphereThree from rfl])

/-- The flat lift of a curve of the plane, in the collar, is at height `1 / 32` with an upward
framing. -/
lemma tangentMap_val_layerMap_flatBand (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → E)
        (tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (layerMap isLayer_collar) (γ.flatBand t)) =
      spaceFramedPoint !₂[(γ t : ℝ × ℝ).1, (γ t : ℝ × ℝ).2, 1 / 32]
        ((1 / 16 : ℝ) • vertical) := by
  have hs : ContDiff ℝ ∞ (layerSpace 0 (1 / 16)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [layerSpace] <;> fun_prop
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_layerMap isLayer_collar).mdifferentiableAt (by simp))]
  refine (show tangentMap _ (𝓡 3) (layerSpace 0 (1 / 16) ∘ planeCoordinates) _ = _ from ?_)
  rw [tangentMap_comp_at _ (hs.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_planeCoordinates.mdifferentiableAt (by simp))]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show layerSpace 0 (1 / 16) ((γ t : ℝ × ℝ), (1 / 2 : ℝ)) =
      !₂[(γ t : ℝ × ℝ).1, (γ t : ℝ × ℝ).2, 1 / 32]
    ext i; fin_cases i <;> simp [layerSpace]; norm_num
  · have e : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Skein.TwicePuncturedDisc.spaceModel planeCoordinates
        (γ.flatBand t).proj (γ.flatBand t).2 = ((0, 1) : (ℝ × ℝ) × ℝ) :=
      DFunLike.congr_fun (differential_planeCoordinates _) _
    show mfderiv Skein.TwicePuncturedDisc.spaceModel (𝓡 3) (layerSpace 0 (1 / 16)) _
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Skein.TwicePuncturedDisc.spaceModel planeCoordinates
        (γ.flatBand t).proj (γ.flatBand t).2) = _
    rw [e, mfderiv_eq_fderiv]
    set x := planeCoordinates (γ.flatBand t).proj
    have hd : HasFDerivAt (layerSpace 0 (1 / 16)) (fderiv ℝ (layerSpace 0 (1 / 16)) x) x :=
      (hs.differentiable (by simp) x).hasFDerivAt
    refine PiLp.ext fun i => ?_
    have hi := DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd)).fderiv ((0, 1) : (ℝ × ℝ) × ℝ)
    rw [ContinuousLinearMap.comp_apply] at hi
    refine hi.symm.trans ?_
    fin_cases i
    · exact (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.fderiv _).trans (by simp [vertical, spaceFramedPoint])
    · exact (DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.fderiv _).trans (by simp [vertical, spaceFramedPoint])
    · exact (DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt
        (x := x)).const_mul (1 / 16 : ℝ) |>.const_add 0).fderiv _).trans (by simp [vertical, spaceFramedPoint])

variable {p : ℝ × ℝ} {r : ℝ} (hp : p ∈ endPoints) (hr : 0 < r) (hr2 : r < 2)
  {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane}
  (hγ : (range fun t => (γ t : ℝ × ℝ)) = {q | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = r ^ 2})

include hp hr hr2 hγ in
/-- The pushed circle beside a link further inside is a meridian extension. -/
theorem exists_isMeridianExtension_collar (M : FramedLink (𝓡 3) upperHandlebody) :
    ∃ U, K.IsMeridianExtension ((M.map (contMDiff_heightMap isHeightMap_pushHeight)
        (injective_heightMap _) (isOrientationPreserving_heightMap _).injective_mfderiv).map
          (contMDiff_upperInclusion hf hK) (injective_upperInclusion hf hK)
          (isOrientationPreserving_upperInclusion hf hK).injective_mfderiv) U ∧
      FramedLink.IsIsotopic (((γ.flatLift.map (contMDiff_layerMap isLayer_collar)
          (injective_layerMap _) (isOrientationPreserving_layerMap _).injective_mfderiv).union
          (M.map (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
            (isOrientationPreserving_heightMap _).injective_mfderiv)
          (disjoint_image_collar_push γ.flatLift M)).map
          (contMDiff_upperInclusion hf hK) (injective_upperInclusion hf hK)
          (isOrientationPreserving_upperInclusion hf hK).injective_mfderiv) U := by
  set hι := contMDiff_upperInclusion hf hK
  set hιi := injective_upperInclusion hf hK
  set hιd := (isOrientationPreserving_upperInclusion hf hK).injective_mfderiv
  set M' := M.map (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
    (isOrientationPreserving_heightMap _).injective_mfderiv
  set C := γ.flatLift.map (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
    (isOrientationPreserving_layerMap _).injective_mfderiv
  let q₀ : E := !₂[p.1, p.2, 1 / 32]
  let W : Set E := {q | (q 0 - p.1) ^ 2 + (q 1 - p.2) ^ 2 < 4 ∧ 0 < q 2 ∧ q 2 < 1 / 16}
  have hW : IsOpen W := (isOpen_lt (f := fun q : E => (q 0 - p.1) ^ 2 + (q 1 - p.2) ^ 2)
      (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_const (g := fun q : E => q 2) (by fun_prop)).inter
      (isOpen_lt (f := fun q : E => q 2) (by fun_prop) continuous_const))
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ r → q₀ + horizontalVec z ∈ W := fun z hz => by
    refine ⟨?_, by simp [q₀], by simp [q₀]; norm_num⟩
    simp [q₀]
    have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  have hline : ∀ q ∈ W, (q ∈ K.1.image ↔ horizontalPart (q - q₀) = 0) := by
    rintro q ⟨hq, hq0, hq1⟩
    rw [hK, mem_platSet_iff_of_nonneg hf hq0.le,
      mem_straighten_cups_iff (by rw [abs_of_pos hq0]; linarith)]
    have e : horizontalPart (q - q₀) = 0 ↔ (q 0, q 1) = p := by
      rw [Skein.horizontalPart_apply, Complex.ext_iff, Prod.ext_iff]
      simp [q₀, sub_eq_zero]
    rw [e]
    refine ⟨fun h => ?_, fun h => h ▸ hp⟩
    obtain ⟨a, b⟩ := p
    simp only [endPoints, mem_ofPred_eq, sq_eq_one_iff] at hp h
    simp only at hq
    obtain ⟨ha, hb⟩ := hp
    obtain ⟨h0, h1⟩ := h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases h0 with e0 | e0 <;>
      rcases h1 with e1 | e1 <;>
        first | (rw [e0, e1]; done) | (rw [e0, e1] at hq; norm_num at hq)
  let U : Set E := W ∩ {q | horizontalPart (q - q₀) ≠ 0}
  have hUo : IsOpen U := hW.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hUK : Disjoint U K.1.image := disjoint_left.2 fun q hq h => hq.2 ((hline q hq.1).1 h)
  have hL : ∀ x ∈ (M'.map hι hιi hιd).image, ∀ q ∈ W, toSphereThree q ≠ x.1 := by
    intro x hx q hq e
    rw [FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [FramedLink.image_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    have e' : q = (heightMap isHeightMap_pushHeight u : E) := toSphereThree_injective e
    have := sixteenth_lt_pushHeight (z := (u : E) 2) u.2.1
    have h2 := hq.2.2
    rw [e', heightMap_apply_two] at h2
    linarith
  -- the circle with its framing lengthened
  have hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot
      (fun t => q₀ + horizontalVec ((r : ℂ) * unitLoop t))
      (fun _ => ((1 - u) / 16 + u) • vertical) := fun u hu => by
    have h := isSpaceKnot_circle q₀ (z := (r : ℂ)) (by exact_mod_cast hr.ne') (ε := 1)
      (a := 0) (b := (1 - u) / 16 + u) (.inl rfl) (.inr (by linarith [hu.1, hu.2]))
    simpa using h
  have hmem : ∀ t, q₀ + horizontalVec ((r : ℂ) * unitLoop t) ∈ U := fun t => by
    have hn : ‖(r : ℂ) * unitLoop t‖ = r := by
      rw [norm_mul, Skein.norm_unitLoop, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨hdisc _ hn.le, fun e => ?_⟩
    rw [add_sub_cancel_left, Skein.horizontalPart_horizontalVec] at e
    rw [e, norm_zero] at hn
    exact hr.ne hn
  have hk1 : IsSpaceKnot (fun t => q₀ + horizontalVec ((r : ℂ) * unitLoop t))
      fun _ => vertical := by
    simpa using hknot 1 (by norm_num)
  obtain ⟨μ, hμ⟩ := Knot.exists_complementLink (K := K) hUo hUK hk1 hmem
  have hd : Disjoint (M'.map hι hιi hιd).image μ.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨v, hv, rfl⟩ := hx'
    obtain ⟨t, ht⟩ := hμ.le (mem_image_of_mem _ hv)
    exact hL _ hx _ (hmem t).1 (congrArg Bundle.TotalSpace.proj ht)
  have hC : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (C.map hι hιi hιd).support =
      range fun t => tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (spaceFramedPoint (q₀ + horizontalVec ((r : ℂ) * unitLoop t)) ((1 / 16 : ℝ) • vertical)) := by
    rw [FramedLink.support_map, FramedLink.support_map, image_image, image_image]
    simp only [tangentMap_val_upperInclusion]
    rw [show γ.flatLift.support = range γ.flatBand from
      iUnion_const (ι := Fin 1) (range γ.flatBand), ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have hc : (γ t : ℝ × ℝ) ∈ {q | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = r ^ 2} := hγ ▸ ⟨t, rfl⟩
      replace hc : ((γ t : ℝ × ℝ).1 - p.1) ^ 2 + ((γ t : ℝ × ℝ).2 - p.2) ^ 2 = r ^ 2 := hc
      set w : ℂ := ⟨((γ t : ℝ × ℝ).1 - p.1) / r, ((γ t : ℝ × ℝ).2 - p.2) / r⟩
      obtain ⟨s, hs⟩ := Skein.exists_unitLoop_eq (w := w) (by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        field_simp
        linear_combination hc)
      refine ⟨s, ?_⟩
      simp only [comp_apply, tangentMap_val_layerMap_flatBand, hs]
      refine congrArg (fun a => tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (spaceFramedPoint a ((1 / 16 : ℝ) • vertical))) ?_
      ext i
      fin_cases i <;> simp [q₀, w] <;> field_simp <;> ring
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, ht⟩ : (p.1 + r * (unitLoop s).re, p.2 + r * (unitLoop s).im) ∈
          range fun t => (γ t : ℝ × ℝ) := by
        rw [hγ]
        show _ = _
        have e : (unitLoop s).re ^ 2 + (unitLoop s).im ^ 2 = 1 := by
          rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
            Skein.norm_unitLoop, one_pow]
        linear_combination r ^ 2 * e
      refine ⟨t, ?_⟩
      simp only [comp_apply, tangentMap_val_layerMap_flatBand]
      refine congrArg (fun a => tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (spaceFramedPoint a ((1 / 16 : ℝ) • vertical))) ?_
      ext i
      fin_cases i <;> simp [q₀, show (γ t : ℝ × ℝ) = _ from ht]
  have hdC : Disjoint (M'.map hι hιi hιd).image (C.map hι hιi hιd).image := by
    rw [FramedLink.image_map, FramedLink.image_map C]
    exact (disjoint_image_iff hιi).2 (disjoint_image_collar_push γ.flatLift M).symm
  obtain ⟨U', hU', hiso⟩ := Knot.exists_isMeridianExtension_union_circle hW hr hdisc hline hL hμ hd
  refine ⟨U', hU', .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _
    (Knot.isIsotopic_union_of_spaceFamily hUo hUK (fun x hx q hq => hL x hx q hq.1)
      (fun x => q₀ + horizontalVec ((r : ℂ) * unitLoop x.2))
      (fun x => ((1 - x.1) / 16 + x.1) • vertical)
      (contDiff_const.add (horizontalVec.contDiff.comp
        (contDiff_const.mul (Skein.contDiff_unitLoop.comp contDiff_snd))))
      ((((contDiff_const.sub contDiff_fst).div_const _).add contDiff_fst).smul contDiff_const)
      hknot (fun _ _ t => hmem t) (μ := C.map hι hιi hιd) (μ' := μ) (by simpa using hC)
      (by simpa using hμ) hdC hd) hiso)⟩
  rw [FramedLink.support_map, FramedLink.support_union, image_union, FramedLink.support_union,
    union_comm]
  simp only [M', C, FramedLink.support_map]

include hp hr hr2 hγ in
/-- A linear map in which adding a meridian is an operator takes the action of a puncture loop to
that operator. -/
theorem map_collarUnion_circle {R : Type*} [CommRing R] {A : Rˣ} {N : Type*} [AddCommGroup N]
    [Module R N] (q : SkeinModule K.complementOrientation R A →ₗ[R] N) (X : N →ₗ[R] N)
    (hX : ∀ L U, K.IsMeridianExtension L U → q (SkeinModule.mk K.complementOrientation R A U) =
      X (q (SkeinModule.mk K.complementOrientation R A L)))
    (x : SkeinModule upperOrientation R A) :
    q (platProjection hf hK R A (collarUnion R A (γ.skein planarOrientation R A) x)) =
      X (q (platProjection hf hK R A x)) := by
  rw [platProjection]
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk c M =>
  simp only [map_smul]
  congr 1
  obtain ⟨U, hU, hiso⟩ := exists_isMeridianExtension_collar hf hK hp hr hr2 hγ M
  have hpush : SkeinModule.mk upperOrientation R A (M.map
      (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
      (isOrientationPreserving_heightMap _).injective_mfderiv) =
      SkeinModule.mk upperOrientation R A M := by
    conv_rhs => rw [← collarUnion_one R A (SkeinModule.mk upperOrientation R A M),
      SkeinAlgebra.one_eq_mk, collarUnion_mk]
    exact (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.empty_union _ _ rfl _)).symm
  rw [SimpleClosedCurve.skein, collarUnion_mk, SkeinModule.map_mk,
    SkeinModule.mk_eq_mk_of_isIsotopic hiso, hX _ _ hU, ← SkeinModule.map_mk (R := R) (A := A)
      (contMDiff_upperInclusion hf hK) (injective_upperInclusion hf hK)
      (isOrientationPreserving_upperInclusion hf hK), hpush]

omit hp hr hr2 hγ in
/-- In the complement of the plat the small loops of the marked half plane act as an operator that
adds a meridian. -/
theorem platProjection_markedAction_holeLoop {R : Type*} [CommRing R] {A : Rˣ}
    (X : SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A)
    (hX : ∀ L U, K.IsMeridianExtension L U →
      X (SkeinModule.mk K.complementOrientation R A L) = SkeinModule.mk _ R A U)
    (i : Fin 3) (v : SkeinModule upperOrientation R A) :
    platProjection hf hK R A (markedAction R A (MulOpposite.op
        ((Skein.FourPuncturedSphere.holeLoop i).skein _ R A)) v) =
      X (platProjection hf hK R A v) := by
  set p := Skein.FourPuncturedSphere.puncture i with hp'
  have hp : p ∈ endPoints := by
    fin_cases i <;> simp [p, Skein.FourPuncturedSphere.puncture, endPoints]
  set γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane :=
    (isPlaneLoop_oval (O := p) (P := (1 / 10, 1 / 10)) (by norm_num) fun e he h => by
      obtain ⟨a, b⟩ := hp
      obtain ⟨c, d⟩ := he
      rcases sq_eq_one_iff.1 a with a | a <;> rcases sq_eq_one_iff.1 b with b | b <;>
        rcases sq_eq_one_iff.1 c with c | c <;> rcases sq_eq_one_iff.1 d with d | d <;>
        norm_num [a, b, c, d] at h : IsPlaneLoop fourPuncturedPlane
      (ovalPoint p (1 / 10, 1 / 10))).curve
  have hγ : (range fun t => (γ t : ℝ × ℝ)) =
      {q | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = (1 / 10) ^ 2} := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨t, rfl⟩
      exact Skein.FourPuncturedSphere.ellipsePoint_round p (1 / 10) t
    · replace hq : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = (1 / 10) ^ 2 := hq
      obtain ⟨t, ht⟩ := Skein.exists_unitLoop_eq (w := ⟨10 * (q.1 - p.1), 10 * (q.2 - p.2)⟩) (by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        linear_combination 100 * hq)
      rw [Skein.unitLoop_eq] at ht
      have h1 := congrArg Complex.re ht
      have h2 := congrArg Complex.im ht
      rw [Complex.exp_ofReal_mul_I_re] at h1
      rw [Complex.exp_ofReal_mul_I_im] at h2
      simp only at h1 h2
      refine ⟨t, ?_⟩
      show Skein.FourPuncturedSphere.ellipsePoint p (1 / 10, 0) (0, 1 / 10) t = q
      ext <;> simp [Skein.FourPuncturedSphere.ellipsePoint, h1, h2] <;> ring
  rw [markedAction_apply, inclusionHom_skein _ γ rfl]
  exact map_collarUnion_circle hf hK hp (by norm_num) (by norm_num) hγ LinearMap.id X
    (fun L U h => (hX L U h).symm) v

end Canon.PlatModel

end
