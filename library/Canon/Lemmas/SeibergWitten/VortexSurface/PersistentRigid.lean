/-
Rigid lines persist if small terms are added to the equations.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingRate
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentLines
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallChange
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallEnds

/-!
# Rigid lines and small further terms

The Seiberg-Witten equations for a one-form that moves for a while have small further terms in
monopole Floer theory.  Near a solution that is isolated for a given time of its clock there is a
solution with these terms, and it has the same time.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_isPerturbedLine`
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten SeibergWitten.VortexSurface
open FarTopology.InstantonClosed (boundedFlow diracL isFrameChange_one)
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Rigid solutions for moving one-forms persist. -/
private theorem exists_isFlowOn_moving {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ}
    (hw : ∀ t, IsTame he u fun _ => (w t, 0)) (hwS : ∀ t, S ≤ t → w (-t) = w (-S) ∧ w t = w S)
    {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y} (hz : IsMovingLine he u w x y z)
    (hzy : TendsToField e atTop z y) (hx : IsMonopole he u (fun _ => (w (-S), 0)) x)
    (hxN : MonopoleFloer.IsNondegenerate he u (fun _ => (w (-S), 0)) (blowUp e x))
    (hy : IsMonopole he u (fun _ => (w S, 0)) y)
    (hyN : MonopoleFloer.IsNondegenerate he u (fun _ => (w S, 0)) (blowUp e y))
    {m : ℕ} {b : Fin m → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hbc : ∀ i, HasCompactSupport (b i))
    {η : Fin m → Y → Fin 3 → ℝ} (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
    (h : IsRigidWith he u (fun i => clockField he (b i) (η i)) z)
    {X X' : MeasureTheory.Lp SpinorPair 2 (frameVolume e) →L[ℝ]
      MeasureTheory.Lp SpinorPair 2 (frameVolume e)}
    (hX : IsZeroPart sliceSymbol X (sliceOperator hn (hw 0).isSmoothMap hx.smooth))
    (hX' : IsZeroPart sliceSymbol X' (sliceOperator hn (hw 0).isSmoothMap hy.smooth))
    (h1 : boundedFlow (jetValue he SpinorPair) (diracL he sliceSymbol _ isFrameChange_one) X X' = m)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (Q : TameFamily he u E)
    {ε : ℕ → ℝ → E} (hε : ∀ n, ContDiff ℝ ∞ (ε n))
    (hε0 : ∀ r > 0, ∀ᶠ n in atTop, ∀ t, ‖ε n t‖ ≤ r) {θ : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
    (hθ0 : ∀ r > 0, ∀ᶠ n in atTop, ∀ t, fieldNorm e 2 (θ n t, 0) ≤ r) :
    ∃ z' : ℕ → ℝ → MonopoleFloer.Field Y,
      (∀ s > 0, ∀ᶠ n in atTop, IsNearWithin he u (fun _ _ => s) (z' n) z) ∧
      ∀ᶠ n in atTop,
        IsFlowOn he u (fun t x => (w t, 0) + ((θ n t, 0) + Q.map (ε n t) x)) univ (z' n) ∧
          ∀ i, curvatureMean he u (b i) (η i) (z' n) = curvatureMean he u (b i) (η i) z := by
  obtain ⟨o, F, rfl⟩ := FrameHodge.exists_orientedFrame he
  have hT := solvableOperator_freeOperator (e := F) hu hu0 hn
  have h2 (t : ℝ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      sliceOperator hn (hw t).isSmoothMap hx = sliceOperator hn isSmoothMap_zero hx :=
    LinearMap.ext fun v => FarTopology.InstantonClosed.FrameFields.ext'
      ((coe_sliceOperator_of_eq_const rfl hn _ hx v).trans (coe_sliceOperator_zero hn hx v).symm)
  have h3 {t : ℝ} {x : MonopoleFloer.Field Y} (hx : IsMonopole he u (fun _ => (w t, 0)) x)
      (hxN : MonopoleFloer.IsNondegenerate he u (fun _ => (w t, 0)) (blowUp F.toFun x)) :
      Function.Injective (freeOperator hn -
        pairTerm hn isSmoothMap_zero (pairSection he hx.smooth)) := by
    have h3 := hx.injective_sub_pairTerm (hn := hn) hu hu0 (hw t) hxN
    rwa [freeOperator_sub_pairTerm, h2, ← freeOperator_sub_pairTerm] at h3
  rw [h2] at hX hX'
  exact exists_isFlowOn_change hu hu0 (hT := hT) hz.smooth
    (hz.isExponentialPath hu hu0 hT hw hwS hzy (hx.isMorseAt hu hu0 (hw (-S)) hxN)
      (hy.isMorseAt hu hu0 (hw S) hyN)) (h3 hx hxN) (h3 hy hyN) hb hbc hη h hX hX' h1 Q hε hε0
        (fun n => ⟨hθ n, contMDiff_const⟩) hθ0 (fun _ _ => rfl) (fun _ => rfl) hz.flow

namespace SliceDatum

variable {D : SliceDatum}

/-- Paths near a path with a limit are near this limit at late times. -/
private theorem exists_eventually_isNearPair {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    (hzx : TendsToField D.frame l z x) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ z', IsSmoothFamily z' →
      IsNearWithin D.isLocalFrameOn D.field (fun _ _ => s) z' z →
        ∀ᶠ t in l, IsNearPair D.isLocalFrameOn D.field 0 r (z' t) x := by
  have he := D.isLocalFrameOn
  have hn := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hV := Real.sqrt_nonneg ((frameVolume D.frame).real univ)
  set V := √((frameVolume D.frame).real univ)
  refine ⟨r / (4 * (V + 1)), by positivity, fun z' hz' ⟨γ, hγ, h⟩ => ?_⟩
  filter_upwards [((tendsToField_iff he (isSmoothField_slice hz) hx).1 hzx 0).eventually_le_const
    (half_pos hr)] with t ht
  have hg : (fun q => γ (t, q)) ∈ gaugeGroup D.Slice :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun q => (h t q).1⟩
  have hzs := isSmoothField_slice hz t
  have hgs := isSmoothField_gaugeField (he := he) hn hg (isSmoothField_slice hz' t)
  refine ⟨_, hg, ?_⟩
  rw [← sub_add_sub_cancel _ (z t)]
  refine (fieldNorm_add_le he 0 ⟨hgs.1.sub hzs.1, hgs.2.sub hzs.2⟩
    ⟨hzs.1.sub hx.1, hzs.2.sub hx.2⟩).trans ((add_le_add
      (fieldNorm_zero_le_of_forall_norm_le ⟨hgs.1.sub hzs.1, hgs.2.sub hzs.2⟩ (by positivity)
        fun q => (h t q).2.2) ht).trans ?_)
  rw [← le_sub_iff_add_le, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- **Rigid lines persist** if small further terms are added to the equations. -/
theorem IsRigidLine.exists_isPerturbedLine (h : D.IsRigidLine w S b η x y z)
    (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0))
    {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ} (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × D.Slice => θ n p.1 p.2) (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
    (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0) :
    ∃ z' : ℕ → ℝ → MonopoleFloer.Field D.Slice,
      (∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z) ∧
      ∀ᶠ n in atTop, (∀ i, curvatureMean D.isLocalFrameOn D.field (b i) (η i) (z' n) =
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) z) ∧
          ∃ x' y', IsPerturbedLine D.isLocalFrameOn D.field (smallChange Q w (θ n) S (ε n)) x' y'
            (z' n) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field hu hu0
  have hS := h.neg_half_le
  have hε' (n : ℕ) : ContDiff ℝ ∞ fun t =>
      smoothTransition (-t - S) • (ε n).1 + smoothTransition (t - S) • (ε n).2 :=
    ((smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)).smul contDiff_const).add
      ((smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hε0 : ∀ r > 0, ∀ᶠ n in atTop, ∀ t,
      ‖smoothTransition (-t - S) • (ε n).1 + smoothTransition (t - S) • (ε n).2‖ ≤ r := by
    intro r hr
    have h1 (s : ℝ) (ε' : E) : ‖smoothTransition s • ε'‖ ≤ ‖ε'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg s)]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one s)
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hε).eventually_le_const (half_pos hr)]
      with n hn t
    linarith [norm_add_le (smoothTransition (-t - S) • (ε n).1)
      (smoothTransition (t - S) • (ε n).2), h1 (-t - S) (ε n).1, h1 (t - S) (ε n).2,
        norm_fst_le (ε n), norm_snd_le (ε n)]
  have hθ0' : ∀ r > 0, ∀ᶠ n in atTop, ∀ t, fieldNorm D.frame 2 (θ n t, 0) ≤ r := by
    intro r hr
    filter_upwards [hθ0.eventually_fieldNorm_le he (fun n => ⟨hθ n, contMDiff_const⟩)
      ⟨contMDiff_const, contMDiff_const⟩ (mem_univ (-(S + 1))) (mem_univ (S + 1)) (by linarith) 2
        hr] with n hn t
    rcases le_or_gt S |t| with ht | ht
    · rw [hθS n t ht, ← hθS n (-S) ((le_abs_self S).trans_eq (abs_neg S).symm)]
      simpa using hn (-S) ⟨by linarith, by linarith⟩
    · have ht := abs_lt.1 ht
      simpa using hn t ⟨by linarith, by linarith⟩
  have hx := h.isNondegenerate_left
  have hy := h.isNondegenerate_right
  obtain ⟨z', hzz, hz'⟩ := exists_isFlowOn_moving he hu hu0 hn h.isTame
    (fun t ht => ⟨h.eq_left (by linarith), h.eq_right ht⟩) h.isMovingLine h.tendsto_atTop
      hx.1 hx.2 hy.1 hy.2 h.contDiff_weight h.hasCompactSupport_weight h.contMDiff_test
        h.isRigidWith (isZeroPart_zeroPart (D := D.perturb (h.isTame 0)) hx.1.smooth)
          (isZeroPart_zeroPart (D := D.perturb (h.isTame 0)) hy.1.smooth) h.flow_eq Q hε' hε0 hθ
            hθ0'
  refine ⟨z', hzz, ?_⟩
  -- the new paths come to rest since they stay near monopoles
  obtain ⟨r, hr, h1⟩ := hx.exists_forall_tendsToField Q hε.fst_nhds (.inl ⟨rfl, rfl⟩)
  obtain ⟨r', hr', h2⟩ := hy.exists_forall_tendsToField Q hε.snd_nhds (.inr ⟨rfl, rfl⟩)
  obtain ⟨s, hs, h3⟩ := exists_eventually_isNearPair hx.1.smooth h.isMovingLine.smooth
    h.isMovingLine.tendsto_atBot hr
  obtain ⟨s', hs', h4⟩ := exists_eventually_isNearPair hy.1.smooth h.isMovingLine.smooth
    h.tendsto_atTop hr'
  filter_upwards [hz', h1, h2, hzz s hs, hzz s' hs'] with n ⟨⟨hs, hf⟩, hc⟩ h1 h2 h5 h6
  have hf (t : ℝ) : timeDeriv 1 (z' n) t = -MonopoleFloer.gradient D.isLocalFrameOn D.field
      (smallChange Q w (θ n) S (ε n) t) (z' n t) :=
    (hf t (mem_univ t)).trans (congrArg (fun q => -MonopoleFloer.gradient _ _ q _)
      (funext fun x => (add_assoc _ _ _).symm.trans (congrArg (· + _) (Prod.ext rfl (add_zero _)))))
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h3 _ hs h5)
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (h4 _ hs h6)
  obtain ⟨x', -, hx'⟩ := h1 (max (-T) (S + 1)) (z' n) ⟨hs, fun t ht => by
    have ht := (max_le_iff.1 (mem_ofPred.1 ht)).2
    rw [hf, h.smallChange_eq_left Q (hθS n) (by linarith)]⟩ fun t ht => hT t (by
      linarith [(max_le_iff.1 ht).1])
  obtain ⟨y', -, hy'⟩ := h2 (max T' (S + 1)) (z' n) ⟨hs, fun t ht => by
    have ht := (max_le_iff.1 (mem_ofPred.1 ht)).2
    rw [hf, h.smallChange_eq_right Q (hθS n) (by linarith)]⟩ fun t ht => hT' t (by
      linarith [(max_le_iff.1 ht).1])
  exact ⟨hc, x', y', hs, hf, hx', _, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
