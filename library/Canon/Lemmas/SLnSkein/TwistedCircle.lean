/-
The trivial circle with a full turn of the framing.
-/
import Canon.Lemmas.SLnSkein.TwistWeb
import Canon.Lemmas.Links3.Knot.HalfSpaceChart

/-!
# A twist on the trivial circle

In polar coordinates the right half of the unit circle is the first axis.  So the trivial circle,
with a full turn of the framing there or without, is the twisted or the straight strand inside a
ball.  Having no vertices, both are `n`-webs of the thickened plane for every `n`.
-/

open scoped Manifold ContDiff
open Set Real Published3.LongKnot

noncomputable section

namespace Skein.WebPicture

/-- The framing of the twisted circle at the angle `α`. -/
def turnFraming (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if 0 < cos α then
    !₂[sin (2 * π * smoothTransition ((tan α + 1) / 2)) * cos α,
      sin (2 * π * smoothTransition ((tan α + 1) / 2)) * sin α,
      cos (2 * π * smoothTransition ((tan α + 1) / 2))]
  else !₂[0, 0, 1]

/-- The framing is vertical where the circle is close to the second axis or on its left. -/
theorem turnFraming_eq {α : ℝ} (h : cos α ≤ |sin α|) : turnFraming α = !₂[0, 0, 1] := by
  rw [turnFraming]
  split_ifs with hc
  · have ht : tan α = sin α / cos α := tan_eq_sin_div_cos α
    rcases le_abs.1 h with h | h
    · have h1 : 1 ≤ tan α := by rwa [ht, one_le_div hc]
      rw [smoothTransition.one_of_one_le (by linarith)]
      simp
    · have h1 : tan α ≤ -1 := by rw [ht, div_le_iff₀ hc]; linarith
      rw [smoothTransition.zero_of_nonpos (by linarith)]
      simp
  · rfl

/-- The framing of the twisted circle is continuous. -/
theorem continuous_turnFraming : Continuous turnFraming := by
  refine continuous_iff_continuousAt.2 fun α => ?_
  rcases lt_or_ge 0 (cos α) with hc | hc
  · have h1 : ContinuousAt tan α := continuousAt_tan.2 hc.ne'
    have h2 : ContinuousAt (fun α => 2 * π * smoothTransition ((tan α + 1) / 2)) α :=
      (smoothTransition.continuous.continuousAt.comp
        ((h1.add continuousAt_const).div_const 2)).const_mul _
    have h3 : ContinuousAt (fun α => (!₂[sin (2 * π * smoothTransition ((tan α + 1) / 2)) * cos α,
      sin (2 * π * smoothTransition ((tan α + 1) / 2)) * sin α,
      cos (2 * π * smoothTransition ((tan α + 1) / 2))] : EuclideanSpace ℝ (Fin 3))) α := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      · exact (continuous_sin.continuousAt.comp h2).mul continuous_cos.continuousAt
      · exact (continuous_sin.continuousAt.comp h2).mul continuous_sin.continuousAt
      · exact continuous_cos.continuousAt.comp h2
    refine h3.congr ?_
    filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds hc)] with β hβ
    rw [turnFraming, if_pos hβ]
  · refine (continuousAt_const (y := (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))).congr ?_
    have h1 : cos α < |sin α| := by
      rcases hc.lt_or_eq with h | h
      · exact h.trans_le (abs_nonneg _)
      · have := sin_sq_add_cos_sq α
        rw [h, abs_pos]
        rintro h0
        simp [h, h0] at this
    filter_upwards [(continuous_cos.continuousAt.eventually_lt
      continuous_sin.abs.continuousAt h1)] with β hβ
    exact (turnFraming_eq hβ.le).symm

/-- The trivial circle in `ℝ³` with a full turn of the framing over its right half. -/
def twistedSpaceCurve : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  fun t => ⟨!₂[cos (2 * π * t), sin (2 * π * t), 0], turnFraming (2 * π * t)⟩

/-- The twisted circle in the thickened plane. -/
def twistedCircle : ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  fun t => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (twistedSpaceCurve t)

/-- The velocity of a framed curve over the unit circle. -/
theorem curveVelocity_circle {F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ t, (F t).proj = !₂[cos (2 * π * t), sin (2 * π * t), 0]) (t : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity F univ t)
      !₂[-(2 * π * sin (2 * π * t)), 2 * π * cos (2 * π * t), 0] := by
  have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  have hp : HasDerivAt (fun u => ![cos (2 * π * u), sin (2 * π * u), 0])
      ![-(2 * π * sin (2 * π * t)), 2 * π * cos (2 * π * t), 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [mul_comm] using hl.cos
    · simpa [mul_comm] using hl.sin
    · exact hasDerivAt_const t 0
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hp
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (F u).proj) univ t (1 : ℝ) = _
  rw [mfderivWithin_univ, mfderiv_eq_fderiv, funext hF]
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h.hasFDerivAt.fderiv).trans
    (one_smul ℝ _)

/-- The differential of the polar coordinates at a point of the first axis. -/
theorem fderiv_toHalfSpace_axis (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ toHalfSpace !₂[u, 0, 0] v =
      !₂[-(sin (arctan u) * (1 + u ^ 2)⁻¹ * v 0) - cos (arctan u) * v 1,
        cos (arctan u) * (1 + u ^ 2)⁻¹ * v 0 - sin (arctan u) * v 1, v 2] := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h := fun j => congrFun (fderiv_toHalfSpace_single !₂[u, 0, 0]) j
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, h]
  ext i
  fin_cases i <;> simp <;> ring

/-- Over the right half of the unit circle a framed curve is the image of one over the first axis
under the polar coordinates, if its framing is; `u = tan (2πt)`. -/
theorem framed_circle_eq {C F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hC : ∀ t, (C t).proj = !₂[cos (2 * π * t), sin (2 * π * t), 0])
    (hF : ∀ u, (F u).proj = !₂[u, 0, 0])
    (hv : ∀ u, @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity F univ u) !₂[1, 0, 0]) {t : ℝ}
    (ht : 0 < cos (2 * π * t))
    (h2 : @Eq (EuclideanSpace ℝ (Fin 3)) (C t).2
      (fderiv ℝ toHalfSpace !₂[tan (2 * π * t), 0, 0] (F (tan (2 * π * t))).2)) (a b c : ℝ) :
    (⟨(C t).proj, a • curveVelocity C univ t, b • (C t).2 + c • curveVelocity C univ t⟩ :
        TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
      tangentPairMap toHalfSpace ⟨(F (tan (2 * π * t))).proj,
        (a * (2 * π * (1 + tan (2 * π * t) ^ 2))) • curveVelocity F univ (tan (2 * π * t)),
        b • (F (tan (2 * π * t))).2 +
          (c * (2 * π * (1 + tan (2 * π * t) ^ 2))) • curveVelocity F univ (tan (2 * π * t))⟩ := by
  set u := tan (2 * π * t) with hu
  have hcos : cos (arctan u) = cos (2 * π * t) := by
    rw [cos_arctan, one_div, hu, inv_sqrt_one_add_tan_sq ht]
  have hsin : sin (arctan u) = sin (2 * π * t) := by
    rw [sin_arctan, hu, tan_div_sqrt_one_add_tan_sq ht]
  have hu0 : 1 + u ^ 2 ≠ 0 := by positivity
  have hw : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity C univ t)
      (fderiv ℝ toHalfSpace !₂[u, 0, 0] ((2 * π * (1 + u ^ 2)) • !₂[1, 0, 0])) := by
    rw [curveVelocity_circle hC, fderiv_toHalfSpace_axis, hcos, hsin]
    ext i
    fin_cases i <;> simp <;> field_simp
  have hp : (C t).proj = toHalfSpace (F u).proj := by
    rw [hC, hF]
    ext i
    fin_cases i <;> simp [toHalfSpace, hcos, hsin]
  have hd : mfderiv (𝓡 3) (𝓡 3) toHalfSpace (F u).proj = fderiv ℝ toHalfSpace !₂[u, 0, 0] := by
    rw [mfderiv_eq_fderiv, hF]
  have k1 : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (r : ℝ)
      (x : EuclideanSpace ℝ (Fin 3)), a • L (r • x) = L ((a * r) • x) := fun L r x => by
    rw [map_smul, map_smul, smul_smul]
  have k2 : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (r : ℝ)
      (x y : EuclideanSpace ℝ (Fin 3)), b • L y + c • L (r • x) = L (b • y + (c * r) • x) :=
    fun L r x y => by rw [map_smul, map_add, map_smul, map_smul, smul_smul]
  refine tangentPair_ext hp ?_ ?_
  · refine (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => a • x) hw).trans ((k1 _ _ _).trans ?_)
    exact congrArg₂ (fun (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)) => L ((a * (2 * π * (1 + u ^ 2))) • x)) hd.symm (hv u).symm
  · refine (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => b • x + c • y) h2 hw).trans
      ((k2 _ _ _ _).trans ?_)
    exact congrArg₂ (fun (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)) => L (b • (show EuclideanSpace ℝ (Fin 3) from (F u).2) +
        (c * (2 * π * (1 + u ^ 2))) • x)) hd.symm (hv u).symm

/-- The framing of the twisted circle is nowhere a multiple of the velocity. -/
theorem linearIndependent_turnFraming (α : ℝ) :
    LinearIndependent ℝ ![(!₂[-(2 * π * sin α), 2 * π * cos α, 0] : EuclideanSpace ℝ (Fin 3)),
      turnFraming α] := by
  obtain ⟨x, y, hxy, h⟩ : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      turnFraming α = !₂[x * cos α, x * sin α, y] := by
    rw [turnFraming]
    split_ifs
    · exact ⟨_, _, sin_sq_add_cos_sq _, rfl⟩
    · exact ⟨0, 1, by simp, by simp⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [h] at hab
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hab
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hab
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1 e2
  simp at e0 e1 e2
  have hα := sin_sq_add_cos_sq α
  have ha : a * (2 * π) = 0 := by linear_combination cos α * e1 - sin α * e0 - a * (2 * π) * hα
  have hb : b * x = 0 := by linear_combination cos α * e0 + sin α * e1 - b * x * hα
  refine ⟨(mul_eq_zero.1 ha).resolve_right (by positivity), ?_⟩
  have : b = 0 ∨ y = 0 := e2
  by_contra hb0
  have hx : x = 0 := (mul_eq_zero.1 hb).resolve_left hb0
  have hy : y = 0 := this.resolve_left hb0
  simp [hx, hy] at hxy

/-- The twisted circle is a web for every `n`. -/
theorem isWebParam_twistedCircle (n : ℕ) :
    IsWebParam n (fun _ : Fin 1 => twistedCircle)
      (Fin.elim0 : Fin 0 → ℝ →
        TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  obtain ⟨h1, -, h3, -⟩ := isWebParam_unknotCircle n
  refine ⟨fun i => ⟨⟨(h1 0).1.1, ?_, fun t _ => ?_⟩, fun t => ?_,
    fun _ => BoundarylessManifold.isInteriorPoint⟩, fun j => j.elim0, h3, fun i j => j.elim0,
    fun j => j.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  · refine ((contMDiff_splitEuclidean.continuous_tangentMap (by simp)).comp ?_).continuousOn
    exact (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (contMDiff_circleSpaceCurve.continuous.prodMk
        (continuous_turnFraming.comp (continuous_const.mul continuous_id)))
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (twistedSpaceCurve t).proj
    have hv : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity twistedCircle univ t)
        (L (curveVelocity twistedSpaceCurve univ t)) :=
      curveVelocity_comp_map (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
        uniqueDiffWithinAt_univ (mem_univ t)
        ((contMDiff_circleSpaceCurve t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
        fun _ _ => rfl
    have h := (linearIndependent_turnFraming (2 * π * t)).map' L.toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_mfderiv_planeSplit _))
    have e : L ∘ ![!₂[-(2 * π * sin (2 * π * t)), 2 * π * cos (2 * π * t), 0],
        turnFraming (2 * π * t)] = ![curveVelocity twistedCircle univ t, (twistedCircle t).2] := by
      funext i
      fin_cases i
      · exact (hv.trans (congrArg L (curveVelocity_circle (fun _ => rfl) t))).symm
      · rfl
    exact e ▸ h
  · have e : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    refine congrArg (tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit) (tangentBundle_ext ?_ ?_)
    · simp only [twistedSpaceCurve, e, cos_add_two_pi, sin_add_two_pi]
    · show turnFraming _ = turnFraming _
      simp only [turnFraming, tan_eq_sin_div_cos, e, cos_add_two_pi, sin_add_two_pi]

/-- The trivial circle with a full turn of the framing, as a web of the thickened plane. -/
def twistedCircleWeb (n : ℕ) : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n where
  frames := webFrames (fun _ : Fin 1 => twistedCircle) (Fin.elim0 : Fin 0 → _)
  vertices := ∅
  states := fun _ => ∅
  exists_param := ⟨_, _, _, _, Fin.elim0, isWebParam_twistedCircle n, rfl,
    (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm,
    funext fun _ => (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm⟩

/-- The oriented framed points of the twisted circle are the images of those in `ℝ³`. -/
theorem frames_twistedCircleWeb (n : ℕ) :
    (twistedCircleWeb n).frames = tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
      framedPoints twistedSpaceCurve univ := by
  have hv : ∀ t, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity twistedCircle univ t)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (twistedSpaceCurve t).proj
        (curveVelocity twistedSpaceCurve univ t)) := fun t =>
    curveVelocity_comp_map (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
      uniqueDiffWithinAt_univ (mem_univ t)
      ((contMDiff_circleSpaceCurve t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      fun _ _ => rfl
  show (⋃ _ : Fin 1, framedPoints twistedCircle univ) ∪ (⋃ i : Fin 0, _) = _
  rw [iUnion_const, iUnion_of_empty, union_empty]
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, tangentPairMap_framed rfl (hv t) a b c⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, tangentPairMap_framed rfl (hv t) a b c⟩

/-- The polar coordinates in the thickened plane. -/
def polarBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  planeSplit (toHalfSpace p)

/-- The polar coordinates are an oriented ball. -/
theorem isOrientedBall_polarBall :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) polarBall :=
  ⟨contMDiff_splitEuclidean.comp contDiff_toHalfSpace.contMDiff,
    fun p => (preserves_splitEuclidean (toHalfSpace p)).comp (preserves_toHalfSpace p)
      (contMDiff_splitEuclidean.mdifferentiable (by simp) _)
      (contDiff_toHalfSpace.contMDiff.mdifferentiable (by simp) p),
    (injective_splitEuclidean.comp isOpenEmbedding_toHalfSpace.injective).injOn⟩

/-- A curve over the unit circle is in the ball the picture of a curve over the first axis, if its
framing is over the right half. -/
theorem framedPoints_circle_inter {C F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hC : ∀ t, (C t).proj = !₂[cos (2 * π * t), sin (2 * π * t), 0])
    (hF : ∀ u, (F u).proj = !₂[u, 0, 0])
    (hv : ∀ u, @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity F univ u) !₂[1, 0, 0])
    (h2 : ∀ t, 0 < cos (2 * π * t) → @Eq (EuclideanSpace ℝ (Fin 3)) (C t).2
      (fderiv ℝ toHalfSpace !₂[tan (2 * π * t), 0, 0] (F (tan (2 * π * t))).2)) :
    tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' framedPoints C univ ∩
        pairsOver (polarBall '' standardBall) =
      tangentPairMap polarBall '' (framedPoints F univ ∩ pairsOver standardBall) := by
  have hcomp : ∀ x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) polarBall x =
        tangentPairMap planeSplit (tangentPairMap (J' := 𝓡 3) toHalfSpace x) := fun x => by
    have h := mfderiv_comp x.1
      (contMDiff_splitEuclidean.mdifferentiable (by simp) (toHalfSpace x.1))
      (contDiff_toHalfSpace.contMDiff.mdifferentiable (by simp) x.1)
    exact tangentPair_ext rfl congr($h x.2.1) congr($h x.2.2)
  ext y
  constructor
  · rintro ⟨⟨_, ⟨t, -, a, b, c, ha, hb, rfl⟩, rfl⟩, p, hp, hpy⟩
    have hpt : toHalfSpace p = (C t).proj := injective_splitEuclidean hpy
    have ht : 0 < cos (2 * π * t) := by
      have := toHalfSpace_zero_pos p
      rwa [hpt, hC] at this
    have h := framed_circle_eq hC hF hv ht (h2 t ht) a b c
    refine ⟨_, ⟨⟨tan (2 * π * t), trivial, _, b, _, by positivity, hb, rfl⟩, ?_⟩,
      (hcomp _).trans (congrArg _ h.symm)⟩
    have h1 : (C t).proj = toHalfSpace (F (tan (2 * π * t))).proj := congrArg Sigma.fst h
    rw [← isOpenEmbedding_toHalfSpace.injective (hpt.trans h1)]
    exact hp
  · rintro ⟨_, ⟨⟨u, -, a, b, c, ha, hb, rfl⟩, hB⟩, rfl⟩
    have hα : 2 * π * (arctan u / (2 * π)) = arctan u := by field_simp
    have ht : 0 < cos (2 * π * (arctan u / (2 * π))) := by
      rw [hα]
      exact cos_arctan_pos u
    have hr : 0 < 2 * π * (1 + u ^ 2) := by positivity
    have h := framed_circle_eq hC hF hv ht (h2 _ ht) (a / (2 * π * (1 + u ^ 2))) b
      (c / (2 * π * (1 + u ^ 2)))
    rw [hα, tan_arctan, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne'] at h
    rw [hcomp, ← h]
    refine ⟨⟨_, ⟨_, trivial, _, b, _, div_pos ha hr, hb, rfl⟩, rfl⟩, _, hB, ?_⟩
    exact congrArg planeSplit (congrArg Sigma.fst h).symm

/-- The circle with and without the full turn is the twisted and the straight strand in the ball,
and is the same outside it. -/
theorem twistedCircleWeb_picture (n : ℕ) :
    (twistedCircleWeb n).frames ∩ pairsOver (polarBall '' standardBall) =
        tangentPairMap polarBall '' (twist ∩ pairsOver standardBall) ∧
      (unknotWeb n).frames ∩ pairsOver (polarBall '' standardBall) =
        tangentPairMap polarBall '' (straight ∩ pairsOver standardBall) ∧
      (twistedCircleWeb n).frames \ pairsOver (polarBall '' standardBall) =
        (unknotWeb n).frames \ pairsOver (polarBall '' standardBall) := by
  have hv : ∀ u, @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity axisCurve univ u) !₂[1, 0, 0] :=
    fun u => curveVelocity_graph (hasDerivAt_const u 0) (hasDerivAt_const u 0)
  have hα : ∀ {α : ℝ}, 0 < cos α → cos (arctan (tan α)) = cos α ∧ sin (arctan (tan α)) = sin α :=
    fun h => ⟨by rw [cos_arctan, one_div, inv_sqrt_one_add_tan_sq h],
      by rw [sin_arctan, tan_div_sqrt_one_add_tan_sq h]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [frames_twistedCircleWeb, twist_eq]
    refine framedPoints_circle_inter (fun _ => rfl) (fun _ => rfl)
      (fun u => (curveVelocity_twistCurve u).trans (hv u)) fun t ht => ?_
    refine Eq.trans ?_ (fderiv_toHalfSpace_axis _ _).symm
    show turnFraming (2 * π * t) = _
    rw [turnFraming, if_pos ht, (hα ht).1, (hα ht).2]
    ext i
    fin_cases i <;> simp [twistCurve, mul_comm]
  · rw [frames_unknotWeb, straight_eq]
    refine framedPoints_circle_inter (C := circleSpaceCurve) (fun _ => rfl)
      (fun _ => rfl) hv fun t ht => ?_
    refine Eq.trans ?_ (fderiv_toHalfSpace_axis _ _).symm
    ext i
    fin_cases i <;> simp [circleSpaceCurve, axisCurve, graphCurve, spaceCurve]
  · have key : ∀ t, planeSplit (circleSpaceCurve t).proj ∉ polarBall '' standardBall →
        ∀ a b c : ℝ, (⟨(twistedSpaceCurve t).proj, a • curveVelocity twistedSpaceCurve univ t,
            b • (twistedSpaceCurve t).2 + c • curveVelocity twistedSpaceCurve univ t⟩ :
              TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
          ⟨(circleSpaceCurve t).proj, a • curveVelocity circleSpaceCurve univ t,
            b • (circleSpaceCurve t).2 + c • curveVelocity circleSpaceCurve univ t⟩ := by
      intro t ht a b c
      have hcs : cos (2 * π * t) ≤ |sin (2 * π * t)| := by
        by_contra! h
        have hc := (abs_nonneg _).trans_lt h
        refine ht ⟨!₂[tan (2 * π * t), 0, 0], fun i => ?_, congrArg planeSplit ?_⟩
        · have h1 : |tan (2 * π * t)| ≤ 3 := by
            rw [tan_eq_sin_div_cos, abs_div, abs_of_pos hc, div_le_iff₀ hc]
            linarith
          fin_cases i <;> simp [h1]
        · ext i
          fin_cases i <;> simp [toHalfSpace, circleSpaceCurve, spaceCurve, hα hc]
      have h2 : @Eq (EuclideanSpace ℝ (Fin 3)) (twistedSpaceCurve t).2 (circleSpaceCurve t).2 := by
        refine (turnFraming_eq hcs).trans ?_
        ext i
        fin_cases i <;> simp [circleSpaceCurve, spaceCurve]
      have h1 : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity twistedSpaceCurve univ t)
          (curveVelocity circleSpaceCurve univ t) := curveVelocity_congr (mem_univ t) fun _ _ => rfl
      exact tangentPair_ext rfl (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => a • v) h1)
        (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) => b • v + c • w) h2 h1)
    rw [frames_twistedCircleWeb, frames_unknotWeb]
    ext y
    constructor
    · rintro ⟨⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩, hy⟩
      exact ⟨⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, congrArg _ (key t hy a b c).symm⟩, hy⟩
    · rintro ⟨⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩, hy⟩
      exact ⟨⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, congrArg _ (key t hy a b c)⟩, hy⟩

end Skein.WebPicture
