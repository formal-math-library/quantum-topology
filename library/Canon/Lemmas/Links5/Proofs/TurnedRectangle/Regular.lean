/-
Regular rectangles are regular after a turn.
-/
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Frame
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.HeightDerivative
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Velocity

/-!
# Regularity and the turn

The turn carries the rectangles of a family to those of the turned family, at the dual heights and
with the four subsets and vertices moved on.  The linearised equation with free height is onto at a
rectangle if it is onto at the turned one: the two equations correspond, and the derivatives in the
height do so up to a factor and a value of the linearised operator.

## Main results

* `Links5.isHolomorphicOn_of_mem`: holomorphic rectangles solve the equation on the edges too.
* `Links5.isRegularRectangle_turned`: **the turned rectangle is regular**.
-/

open Set Filter HeegaardFloer Published5
open FloerAnalysis hiding rectangleStrip RectangleClass rectangleModuli rectangleStrip_eq
open HeegaardFloer.PathCoefficients (coefficients coefficients_self)
open FloerTheory.RectangleSigns (turnRate turnRate_pos)
open FarFloer.ContactIndependence (frameStructure triangleWeight)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X} {H : Set ℝ} {h k : ℝ}
  {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {φ : RectangleClass Tα Tβ Tγ Tδ x y v w}

/-- A holomorphic rectangle solves the equation at all points of the rectangle, also on the
edges. -/
theorem isHolomorphicOn_of_mem (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hu : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) : IsHolomorphicOn h (J h) r := by
  intro p hp
  set z := r.map p with hzdef
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source _
  have hfr := hr.isFramedOn
  have hmem := rectangleStrip_mem_nhdsWithin hp
  set g : ℝ × ℝ → Fin d → ℂ := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q) with hg
  have hd : ContinuousWithinAt (fderivWithin ℝ g strip) strip p :=
    (((contDiffWithinAt_chart_map hfr hp hz).mono_of_mem_nhdsWithin hmem).fderivWithin_right
      (m := 0) Orientation.uniqueDiffOn_strip (by simp) hp.1).continuousWithinAt
  have hC := ((contDiffWithinAt_coefficients hJ hH hfr hp hz).mono_of_mem_nhdsWithin
    hmem).continuousWithinAt
  have hF := (hd.clm_apply (continuousWithinAt_const (b := ((1 : ℝ), (0 : ℝ))))).add
    (hC.clm_apply (hd.clm_apply (continuousWithinAt_const (b := ((0 : ℝ), (1 : ℝ))))))
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hO
  have hOs : O ⊆ strip := fun q hq => (mem_rectangleStrip_of_mem_interior (h := h) hq).1
  have hne : (𝓝[O] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (Orientation.strip_subset_closure_interior hp.1)
  have hev : ∀ᶠ q in 𝓝[O] p, fderivWithin ℝ g strip q (1, 0) +
      coefficients (fun _ => J h (stripPoint q)) z (0, g q) (fderivWithin ℝ g strip q (0, 1)) =
        0 := by
    have h1 : ∀ᶠ q in 𝓝[O] p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source :=
      (FarFloer.Signs.contDiffWithinAt_frameInChart hfr hp hz).2.filter_mono
        (nhdsWithin_mono _ fun q hq => mem_rectangleStrip_of_mem_interior hq)
    filter_upwards [h1, self_mem_nhdsWithin] with q hq hqO
    rw [fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hqO) hOs)]
    exact fderiv_chart_map_equation hr hu hsq hqO hq
  have h0 := tendsto_nhds_unique (hF.mono hOs) (tendsto_const_nhds.congr' (hev.mono fun q hq =>
    hq.symm))
  have e : (coefficients (fun _ => J h (stripPoint p)) z (0, g p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      J h (stripPoint p) z := coefficients_self _ _ _
  exact eq_neg_of_add_eq_zero_left ((congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
    fderivWithin ℝ g strip p (1, 0) + L (fderivWithin ℝ g strip p (0, 1))) e.symm).trans h0)

/-- Turned right-hand sides depend linearly on the right-hand side. -/
theorem turnTarget_add_smul (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k c : ℝ)
    (f g : ℝ × ℝ → Fin d → ℂ) :
    turnTarget A k (f + c • g) = turnTarget A k f + c • turnTarget A k g := by
  funext p
  by_cases hp : p ∈ rectangleStrip k
  · simp [turnTarget, indicator_of_mem hp]
  · simp [turnTarget, indicator_of_notMem hp]

variable {J' : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The derivative in the height depends only on the structures at the points of the rectangles. -/
theorem heightDerivative_congr (hJ : IsSmoothOverRectangles (Ioi 0) J)
    (hJ' : ∀ h z, (h, z) ∈ rectangleDomain → J' h z = J h z) (hh : 0 < h) (r : StripRep d X)
    (χ : ℝ → ℝ) : heightDerivative r J' h χ = heightDerivative r J h χ := by
  have hs : IsSmoothOverRectangles (Ioi 0) J' := ContMDiffOn.congr hJ fun a ha => by
    rw [hJ' _ _ ⟨ha.1.1, mem_closedBall_zero_iff.2 ha.1.2.1, by
      rw [rectangleCorners, coe_heightPoint_zero, ← fourthVertex_eq]
      exact ha.1.2.2⟩]
  funext p
  by_cases hp : p ∈ rectangleStrip h
  · have he : ∀ a ∈ rectangleStrips (Ioi 0), J' a.1 (stripPoint a.2) = J a.1 (stripPoint a.2) :=
      fun a ha => hJ' _ _ (mk_stripPoint_mem_rectangleDomain ha.1 ha.2)
    have e : fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
        (fun a : ℝ × ℝ × ℝ => J' a.1 (stripPoint a.2) (r.map p)) (rectangleStrips (Ioi 0)) (h, p) =
        fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
          (fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2) (r.map p)) (rectangleStrips (Ioi 0))
          (h, p) :=
      fderivWithin_congr (fun a ha => congrFun (he a ha) (r.map p))
        (congrFun (he (h, p) ⟨hh, hp⟩) (r.map p))
    rw [heightDerivative_eq hs (Ioi_mem_nhds hh) r hp,
      heightDerivative_eq hJ (Ioi_mem_nhds hh) r hp, e]
    exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (triangleWeight (p - (0, h)) *
      triangleWeight p) • r.coframe p ((-deriv χ p.2 • L + _) _))
      (congrFun (he (h, p) ⟨hh, hp⟩) (r.map p))
  · simp [heightDerivative, if_neg hp]

/-- **The turned rectangle is regular** for the turned family. -/
theorem isRegularRectangle_turned (hk : 0 < k) (hJ : IsSmoothOverRectangles (Ioi 0) J)
    (hJ' : IsSmoothOverRectangles (Ioi 0) J')
    (hJJ : ∀ h z, (h, z) ∈ rectangleDomain → J' h z = J (dualHeight h) (rectangleTurn h z))
    (hsq : ∀ h z, (h, z) ∈ rectangleDomain → ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w)
    (hJe : SettlesAtEnds (J (dualHeight k)) (dualHeight k))
    {φ' : RectangleClass Tβ Tγ Tδ Tα y v w x}
    (hu' : (k, u.comp (turnMap k)) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J' φ')
    (hreg : IsRegularRectangle J φ (dualHeight k) u) :
    IsRegularRectangle J' φ' k (u.comp (turnMap k)) := by
  obtain ⟨hu, r, χ, hr, hχ, honto⟩ := hreg
  have hh : 0 < dualHeight k := dualHeight_pos hk
  have hc : ∀ h, 0 < h → IsComplexOn h (J h) := fun h hh p hp =>
    hsq h _ (mk_stripPoint_mem_rectangleDomain hh hp)
  have hball : ∀ h, 0 < h → ∀ z ∈ Metric.ball (0 : ℂ) 1, (h, z) ∈ rectangleDomain :=
    fun h hh z hz => ⟨hh, Metric.ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners h) hz⟩
  have hb := fun z hz => hsq _ z (hball _ hh z hz)
  have hb' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J' k z q (J' k z q w) = -w := fun z hz => by
    rw [hJJ _ _ (hball k hk z hz)]
    exact hsq _ _ (rectangleTurn_mem_domain (hball k hk z hz))
  have hK : IsTurnedStructure k (J (dualHeight k)) (J' k) := fun p hp =>
    (hJJ _ _ (mk_stripPoint_mem_rectangleDomain hk hp)).trans
      (congrArg (J (dualHeight k)) (stripPoint_turnPoint hk hp).symm)
  have hfr := hr.isFramedOn
  have hhol := isHolomorphicOn_of_mem hJ hh hr hu hb
  set A := frameStructure r (J (dualHeight k)) with hAdef
  have hA := contDiffOn_frameStructure hJ hh hfr
  have hAe := exists_endLimit_frameStructure hh hr hJe
  set r' := turnedRep r (J (dualHeight k)) k with hr'def
  have hr' : IsRectangleFrame r' (J' k) k Tβ Tγ Tδ Tα y v w x (u.comp (turnMap k)) :=
    isRectangleFrame_turnedRep hk hK hr hA hAe (hc _ hh) hhol fun p hp => by
      have hz := (mk_stripPoint_mem_rectangleDomain hk hp).2.1
      rw [hr.map_eq _ (mapsTo_turnPoint hk hp), stripPoint_turnPoint hk hp,
        StripDisc.diskExtension_apply hz]
      exact StripDisc.diskExtension_apply (turnMap k ⟨_, hz⟩).2
  obtain ⟨χ', hχ'⟩ := exists_isVertexCutoff hk
  refine ⟨hu', r', χ', hr', hχ', fun f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_turnTarget_eq hk hA hAe (fun p hp => ContinuousLinearMap.ext
    fun w => frameStructure_frameStructure hfr (hc _ hh) hp w) hf
  obtain ⟨c, ξ, hξ, rfl⟩ := honto g hg
  have hζ := turnedVelocity_mem hk hu.1 hr hu'.1 hr' hχ hχ'
  set ζ := (rectangleStrip k).indicator fun p =>
    (1 - χ' p.2) • r'.coframe p (mapVelocity r' p) - (turnRate k * χ (turnPoint k p).2) •
      r.coframe (turnPoint k p) (mapVelocity r (turnPoint k p)) with hζdef
  have hρ := (turnRate_pos hk).ne'
  -- the derivatives in the height
  have key : heightDerivative r' J' k χ' = (-turnRate k) • turnTarget A k
      (heightDerivative r J (dualHeight k) χ) + rectangleOperator r' (J' k) k ζ := by
    have e₁ := rectangleOperator_mapVelocity hJ' (Ioi_mem_nhds hk) hr' hu' hb' hχ'.1
      (contDiff_const (c := (1 : ℝ)))
    have e₂ := rectangleOperator_mapVelocity hJ (Ioi_mem_nhds hh) hr hu hb
      (contDiff_const (c := (0 : ℝ))) hχ.1
    have hV' := contDiffOn_indicator_mapVelocity (g := (fun _ => (1 : ℝ)) - χ') hr'.isFramedOn
      (contDiff_const.sub hχ'.1)
    have hV := contDiffOn_indicator_mapVelocity (g := χ - fun _ => (0 : ℝ)) hfr
      (hχ.1.sub contDiff_const)
    set V' : ℝ × ℝ → Fin d → ℂ := (rectangleStrip k).indicator fun p =>
      ((fun _ => (1 : ℝ)) - χ' : ℝ → ℝ) p.2 • r'.coframe p (mapVelocity r' p) with hV'def
    set V : ℝ × ℝ → Fin d → ℂ := (rectangleStrip (dualHeight k)).indicator fun p =>
      (χ - fun _ => (0 : ℝ) : ℝ → ℝ) p.2 • r.coframe p (mapVelocity r p) with hVdef
    have e₃ := rectangleOperator_turnSection hk hK hfr (hc _ hh) hV
    have e₄ := (heightDerivative_congr hJ' (fun h z hz => (hJJ h z hz).symm) hk r' _).symm.trans
      (heightDerivative_turnedRep hk hJ hfr hc hhol)
    have e₅ : ζ = (1 : ℝ) • V' + (-turnRate k) • turnSection k V := by
      funext p
      by_cases hp : p ∈ rectangleStrip k
      · simp only [hζdef, hV'def, hVdef, turnSection, Pi.add_apply, Pi.smul_apply,
          indicator_of_mem hp, Function.comp_apply, indicator_of_mem (mapsTo_turnPoint hk hp),
          Pi.sub_apply]
        module
      · simp [hζdef, hV'def, turnSection, indicator_of_notMem hp]
    have hT : ContDiffOn ℝ ∞ (turnSection k V) (rectangleStrip k) :=
      (hV.comp (contDiffOn_turnPoint k) (mapsTo_turnPoint hk)).congr fun p hp =>
        indicator_of_mem hp _
    rw [e₅, rectangleOperator_combination hV' hT, e₁, e₃, e₂, e₄,
      sub_eq_add_neg (heightDerivative r J _ _),
      ← neg_one_smul ℝ (heightDerivative r J (dualHeight k) χ), turnTarget_add_smul]
    module
  refine ⟨-(c / turnRate k), (1 : ℝ) • turnSection k ξ + (c / turnRate k) • ζ,
    combination_mem_rectangleSections hk (turnSection_mem hk hξ) hζ _ _, ?_⟩
  rw [rectangleOperator_combination (turnSection_mem hk hξ).1.2.1 hζ.1.2.1, key,
    rectangleOperator_turnSection hk hK hfr (hc _ hh) hξ.1.2.1, turnTarget_add_smul]
  match_scalars <;> field_simp
  simp

end Links5

end
