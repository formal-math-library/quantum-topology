/-
Continuous coframes of the closures of the exteriors of knots in 3-manifolds with a coframe.
-/
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherNotions.ClosureFrame.Collar
import Canon.Lemmas.FurtherNotions.ClosureFrame.Glue
import Canon.Lemmas.FurtherNotions.ClosureFrame.ShellLoop

/-!
# Coframes of closures

A 3-manifold has a continuous coframe.  A tube of a knot, read in the coframe, gives a loop of
endomorphisms of `ℝ × ℂ` along the knot.  If this loop is not null-homotopic, the coframe extends,
from the exterior of the knot, to its closure by an annulus.  Twisting a tube once changes the
homotopy class of the loop, so every knot has tubes of this kind.

## Main results

* `Supplements.exists_coframe_closed`: the coframe of the closure.
* `Supplements.exists_tube_coframe_closed`: every knot has a tube whose closure has a coframe.
-/

open Set Filter Function Metric
open scoped Manifold Topology ContDiff Real unitInterval

noncomputable section

namespace Supplements

open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Manifold3.KKT
open FurtherNotions.ClosureFrame FurtherProofs.SurgeryFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The differential of a tube, read in a coframe. -/
def tubeField (T : Knot.Tube K) (Ω : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ) (p : ℝ × ℂ) :
    ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (Ω (T 0 p)).comp (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p)

variable [IsManifold (𝓡 3) ∞ M] (T : Knot.Tube K) {Ω : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ}
  (hΩ : ∀ y, Injective (Ω y)) (hΩc : Continuous fun u : TangentBundle (𝓡 3) M => Ω u.proj u.2)
include hΩ

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field of a tube is nonsingular. -/
theorem det_tubeField_ne_zero (p : ℝ × ℂ) : (tubeField T Ω p).det ≠ 0 :=
  (LinearEquiv.ofInjectiveEndo (tubeField T Ω p).toLinearMap
    ((hΩ _).comp (T.mfderiv_self_injective 0 p))).isUnit_det'.ne_zero

omit [IsManifold (𝓡 3) ∞ M] in
/-- A multiple of the coframe makes the field positive. -/
theorem exists_smul_tubeField_pos :
    ∃ ε : ℝ, ε ≠ 0 ∧ 0 < (tubeField T (fun y => ε • Ω y) 0).det := by
  have hs : ∀ ε : ℝ, (tubeField T (fun y => ε • Ω y) 0).det = ε ^ 3 * (tubeField T Ω 0).det :=
    fun ε => (LinearMap.det_smul ε (tubeField T Ω 0).toLinearMap).trans (by
      simp [Module.finrank_prod, Complex.finrank_real_complex, ContinuousLinearMap.det])
  rcases (det_tubeField_ne_zero T hΩ 0).lt_or_gt with h | h
  · exact ⟨-1, by norm_num, by rw [hs]; linarith⟩
  · exact ⟨1, one_ne_zero, by rwa [hs, one_pow, one_mul]⟩

include hΩc

/-- A field which is positive at one point is a map to the positive endomorphisms. -/
theorem exists_map_tubeField (hp : 0 < (tubeField T Ω 0).det) :
    ∃ E : C(Circle × ℂ, posEndo), ∀ (t : ℝ) (w : ℂ),
      (E (Circle.exp t, w) : ℝ × ℂ →L[ℝ] ℝ × ℂ) = tubeField T Ω (t, w) := by
  have hc : Continuous (tubeField T Ω) := continuousOn_univ.1 (continuousOn_comp_mfderiv isOpen_univ
    ((T.contMDiff_self 0).of_le (by simp)).contMDiffOn fun u _ => hΩc.continuousAt)
  have hdet : ∀ p, tubeField T Ω p ∈ posEndo := fun p => by
    by_contra h
    obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge
      (ContinuousLinearMap.continuous_det.comp hc) ⟨p, not_lt.1 h⟩ ⟨0, hp.le⟩
    exact det_tubeField_ne_zero T hΩ q hq
  obtain ⟨E, hE⟩ := exists_circleMap (Y := ℂ) (f := fun x => (⟨tubeField T Ω x, hdet x⟩ : posEndo))
    (hc.subtype_mk _) fun t w => Subtype.ext (ContinuousLinearMap.ext fun v => by
      have h1 : T 0 (t + 2 * π, w) = T 0 (t, w) := T.periodic 0 t w
      show Ω (T 0 (t + 2 * π, w)) _ = Ω (T 0 (t, w)) _
      rw [h1]
      exact congrArg (Ω (T 0 (t, w))) (mfderiv_tube_eq T h1 v))
  exact ⟨E, fun t w => congrArg Subtype.val (hE t w)⟩

/-- The ramp from the radius `3/2` to the radius `7/4`. -/
private def ramp (r : ℝ) : I := projIcc 0 1 zero_le_one (4 * r - 6)

/-- **The coframe of a closure.**  If the loop of a tube along the knot is not null-homotopic, the
closure has a continuous coframe. -/
theorem exists_coframe_closed [T2Space M] [CompactSpace M] {L : C(Circle, posEndo)}
    (hL : ∀ t : ℝ, (L (Circle.exp t) : ℝ × ℂ →L[ℝ] ℝ × ℂ) = tubeField T Ω (t, 0))
    (hLn : ¬ L.Nullhomotopic) :
    ∃ A : Closed T → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ p, Injective (A p)) ∧
      Continuous fun u : TangentBundle (𝓡 3) (Closed T) => A u.proj u.2 := by
  obtain ⟨E, hE⟩ := exists_map_tubeField T hΩ hΩc (hL 0 ▸ mem_posEndo.1 (L (Circle.exp 0)).2)
  obtain ⟨P, hP, hPh⟩ := exists_shellLoop
  let j : C(Circle × Annulus, Circle × ℂ) :=
    ⟨fun x => (x.1, x.2), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have hLE : ∀ z, L z = E (z, 0) := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact Subtype.ext ((hL t).trans (hE t 0).symm)
  have hEL : (L.comp ContinuousMap.fst).Homotopic (E.comp j) := ⟨{
    toFun := fun p => E (p.2.1, (p.1 : ℝ) • (p.2.2 : ℂ))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp [hLE]
    map_one_left := fun x => by simp [j] }⟩
  obtain ⟨H⟩ : P.Homotopic (E.comp j) := hPh.trans
    (((homotopic_one_or_turn L hLn).symm.comp (ContinuousMap.Homotopic.refl _)).trans hEL)
  classical
  let G : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun p => if h : 1 < ‖p.2‖ ∧ ‖p.2‖ < 2 then
    (H (ramp ‖p.2‖, (Circle.exp p.1, ⟨p.2, h⟩)) : ℝ × ℂ →L[ℝ] ℝ × ℂ) else 0
  have hGH : ∀ (p : ℝ × ℂ) (h : 1 < ‖p.2‖ ∧ ‖p.2‖ < 2),
    G p = H (ramp ‖p.2‖, (Circle.exp p.1, ⟨p.2, h⟩)) := fun p h => dif_pos h
  have hr : Continuous ramp := continuous_projIcc.comp (by fun_prop)
  have hG : ContinuousOn G {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : {p : ℝ × ℂ | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2} =>
        (H (ramp ‖x.1.2‖, (Circle.exp x.1.1, (⟨x.1.2, x.2⟩ : Annulus))) :
          ℝ × ℂ →L[ℝ] ℝ × ℂ) := by
      refine continuous_subtype_val.comp (H.continuous.comp ?_)
      have h2 : Continuous fun x : {p : ℝ × ℂ | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2} => x.1.2 :=
        continuous_snd.comp continuous_subtype_val
      exact (hr.comp h2.norm).prodMk ((Circle.exp.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk (h2.subtype_mk _))
    exact h1.congr fun x => (hGH x.1 x.2).symm
  obtain ⟨A, hA, hAc, hAG⟩ := exists_exterior_coframe T hΩ hΩc hG
    (fun p h₁ h₂ => by rw [hGH p ⟨h₁, h₂⟩]; exact injective_of_mem_posEndo (H _).2)
    (fun t w => by simp only [G, Circle.periodic_exp t]) (a := 7 / 4) (by norm_num)
    (fun p ha h₁ h₂ v => by
      have h1 : ramp ‖p.2‖ = 1 := projIcc_of_right_le _ (by linarith)
      rw [hGH p ⟨h₁, h₂⟩, h1, H.apply_one]
      exact DFunLike.congr_fun (hE p.1 p.2) v)
  have hC : IsCompact (Subtype.val ⁻¹' (T 0 '' (univ ×ˢ ball 0 (3 / 2)))ᶜ :
      Set (exteriorInterior T)) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact ((T.isOpenMap 0) _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
    · rw [Subtype.range_coe_subtype]
      intro y hy
      by_cases h : y ∈ range (T 0)
      · obtain ⟨⟨t, w⟩, rfl⟩ := h
        refine (apply_mem_exteriorInterior_iff T t w).2 (lt_of_not_ge fun hw => hy ?_)
        exact ⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 (hw.trans_lt (by norm_num))⟩, rfl⟩
      · show 0 < levelFn T y
        rw [levelFn_of_notMem T h]
        exact one_pos
  refine exists_coframe_glue (gluing T) (isSmooth_gluing T) hA injective_pieceCoframe hAc
    continuous_pieceCoframe hC fun x hx hxC u => ?_
  obtain ⟨p, ⟨-, hp⟩, hpx⟩ := not_not.1 hxC
  obtain ⟨y, hy⟩ := x
  obtain rfl : T 0 p = y := hpx
  have h₁ : 1 < ‖p.2‖ := (apply_mem_exteriorInterior_iff T p.1 p.2).1 hy
  have h₂ : ‖p.2‖ < 3 / 2 := mem_ball_zero_iff.1 hp
  have h₃ : ‖p.2‖ < 2 := h₂.trans (by norm_num)
  obtain ⟨v, rfl⟩ := (T.mfderiv_self_bijective 0 p).2 u
  have h0 : ramp ‖p.2‖ = 0 := projIcc_of_le_left _ (by linarith)
  refine (hAG ⟨T 0 p, hy⟩ p rfl h₃ v).trans (Eq.trans ?_ (pieceCoframe_mfderiv T h₁ h₃ hy v).symm)
  rw [hGH p ⟨h₁, h₃⟩, h0, H.apply_zero, hP]
  rfl

/-- **Every knot has a tube whose closure has a coframe.**  The tube preserves orientation. -/
theorem exists_tube_coframe_closed [T2Space M] [CompactSpace M] (K : Knot.Link (𝓡 3) M 1)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ T : Knot.Tube K, T.PreservesOrientation o ∧
      ∃ A : Closed T → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ p, Injective (A p)) ∧
        Continuous fun u : TangentBundle (𝓡 3) (Closed T) => A u.proj u.2 := by
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace o
  obtain ⟨ε, hε, hp⟩ := exists_smul_tubeField_pos T hΩ
  have hΩ' : ∀ y, Injective (ε • Ω y) := fun y v w h => hΩ y (smul_right_injective _ hε h)
  obtain ⟨E, hE⟩ := exists_map_tubeField T hΩ' (hΩc.const_smul ε) hp
  let L : C(Circle, posEndo) := E.comp ⟨fun z => (z, 0), by fun_prop⟩
  by_cases hL : L.Nullhomotopic
  swap
  · exact ⟨T, hT, exists_coframe_closed T hΩ' (hΩc.const_smul ε) (fun t => hE t 0) hL⟩
  refine ⟨T.twist fun _ => 1, fun i => Knot.Tube.twist_preserves _ (hT i), exists_coframe_closed _
    hΩ' (hΩc.const_smul ε) (L := L * turnMap (ContinuousMap.id Circle)) (fun t => ?_) ?_⟩
  · have h0 : Knot.Tube.twistMap 1 (t, 0) = (t, 0) := by simp [Knot.Tube.twistMap]
    have h1 := ((T.contMDiff_self 0).mdifferentiable (by simp)
      (Knot.Tube.twistMap 1 (t, 0))).hasMFDerivAt.comp (t, (0 : ℂ))
        (Knot.Tube.hasFDerivAt_twistMap 1 (t, 0)).hasMFDerivAt
    refine (congrArg (ContinuousLinearMap.comp · (axisTurn (Circle.exp t))) (hE t 0)).trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : Knot.Tube.twistDeriv 1 (t, 0) v = axisTurn (Circle.exp t) v := by
      simp [Knot.Tube.twistDeriv]
    show _ = (ε • Ω (T 0 (Knot.Tube.twistMap 1 (t, 0)))) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (T 0 ∘ Knot.Tube.twistMap 1) (t, 0) v)
    rw [h1.mfderiv]
    show _ = (ε • Ω (T 0 (Knot.Tube.twistMap 1 (t, 0)))) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0)
      (Knot.Tube.twistMap 1 (t, 0)) (Knot.Tube.twistDeriv 1 (t, 0) v))
    rw [h0, h2]
    rfl
  · simp [nullhomotopic_mul_turnMap_iff, hL, Circle.degree_id]

end Supplements

end
