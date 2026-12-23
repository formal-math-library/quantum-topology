import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Rescale
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafModel

/-!
# Surgery on the model as a move of arcs

Where arcs of a chart cross the slab of a leaf model in vertical lines, surgery on the model gives
the same knots as the arcs with the motion in the place of these lines.

## Main results

* `Canon.Clasper.LeafModel.sameType_moved`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.Clasper.LeafModel

open UnknotTube (V)
open PlaneMotion (shadow point toSlab ofSlab slabConj chartArcs SameType IsArcs IsTracks
  MeetsInLines)

variable {M : LeafModel}

/-- The motion of the model gives tracks of the points over which it does surgery. -/
theorem isTracks_tracks {P : Set ℂ}
    (hP : P ⊆ M.S ∪ {w | w.re ∈ Ioo (-1 / 2 : ℝ) 4 ∧ w.im = 0}
      ∪ {w | w.re = 0 ∧ w.im ∈ Ioo (-3 : ℝ) (-5 / 2)}) (hPC : P ⊆ M.C) :
    IsTracks M.C P M.F.tracks := by
  refine PlaneMotion.isTracks_tracks (M.supportedIn.mono sdiff_subset) hPC fun q hq => ?_
  rcases hP hq with (h | ⟨h, h'⟩) | ⟨h, h'⟩
  · exact M.others_back q h
  · exact M.supportedIn 1 q fun hn => hn.2 ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by simp [h']⟩
  · have := M.side_back _ h'
    rwa [show (⟨0, q.im⟩ : ℂ) = q from Complex.ext h.symm rfl] at this

/-- Where the arcs cross the slab of the model in the lines over `P`, surgery on the model gives
knots isotopic near the slab to those with the moved arcs. -/
theorem sameType_moved {Lo Hi : ℝ} (hLo : Lo < M.lo) (hHi : M.hi < Hi) {C' S' P : Set ℂ}
    (hC' : M.C ⊆ C') (hP : P ⊆ M.S ∪ {w | w.re ∈ Ioo (-1 / 2 : ℝ) 4 ∧ w.im = 0}
      ∪ {w | w.re = 0 ∧ w.im ∈ Ioo (-3 : ℝ) (-5 / 2)}) (hSP : M.S ⊆ P) (hfin : P.Finite)
    (hint : P ⊆ interior M.C) {c : ℂ → ℝ → V} (hc : IsArcs C' S' (chartArcs Lo Hi c))
    (hmid : {p : V | shadow p ∈ M.C ∧ p 2 ∈ Icc M.lo M.hi} ∩ ⋃ q ∈ S', c q '' Icc Lo Hi =
      {p : V | shadow p ∈ P ∧ p 2 ∈ Icc M.lo M.hi}) :
    SameType C' S' (slabConj Lo Hi M.psi) id (chartArcs Lo Hi c)
      (chartArcs Lo Hi (M.moved c)) := by
  classical
  have hd := M.delta_mem
  have hl : M.lo < M.hi := by linarith [M.lo_lt, M.lt_hi, hd.1]
  have hL : Lo < Hi := by linarith
  have hwl := sub_pos.2 hl
  have hwL := sub_pos.2 hL
  set Q : Set V := {p | shadow p ∈ M.C ∧ p 2 ∈ Icc M.lo M.hi}
  have hQ : IsClosed Q :=
    (M.isCompact_C.isClosed.preimage PlaneMotion.contDiff_shadow.continuous).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2))
  set G : V → V := fun y => if y ∈ Q then
    point (M.F.toFun ((y 2 - M.lo) / (M.hi - M.lo)) (shadow y)) (y 2) else y
  have hG : ∀ q z, chartArcs Lo Hi (M.moved c) q z =
      ofSlab Lo Hi (G (toSlab Lo Hi (chartArcs Lo Hi c q z))) := fun q z => by
    simp only [chartArcs, PlaneMotion.toSlab_ofSlab hL]
    rfl
  have hGQ : ∀ y ∈ Q, G y ∈ Q ∧ G y = point (M.F.toFun ((y 2 - M.lo) / (M.hi - M.lo)) (shadow y))
      (y 2) := fun y hy => by
    have e : G y = _ := if_pos hy
    refine ⟨?_, e⟩
    rw [e]
    exact ⟨by simpa using (M.supportedIn.mono sdiff_subset).mem _ hy.1, by simpa using hy.2⟩
  have hGn : ∀ y ∉ Q, G y = y := fun y hy => if_neg hy
  have hγ := isTracks_tracks hP (hint.trans interior_subset)
  have hline : ∀ q ∈ S', ∀ z ∈ Icc (0 : ℝ) 1, toSlab Lo Hi (chartArcs Lo Hi c q z) ∈ Q →
      shadow (toSlab Lo Hi (chartArcs Lo Hi c q z)) ∈ P := fun q hq z hz h => by
    refine (hmid.subset ⟨h, mem_biUnion hq ⟨Lo + (Hi - Lo) * z, ?_, ?_⟩⟩).1
    · exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    · simp [chartArcs, PlaneMotion.toSlab_ofSlab hL]
  have hQz : ∀ q ∈ S', ∀ z, toSlab Lo Hi (chartArcs Lo Hi c q z) ∈ Q → z ∈ Ioo (0 : ℝ) 1 :=
    fun q hq z h => by
      by_contra hz
      have h2 := h.2
      rw [hc.ends q hq z hz] at h2
      simp only [PlaneMotion.toSlab_apply_two, PlaneMotion.point_two, mem_Icc] at h2
      exact hz ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
  -- near each of its times an arc is moved by a smooth function of its height
  have hloc : ∀ q ∈ S', ∀ z, ∃ d : ℝ → V, ContDiff ℝ ∞ d ∧ (∀ w, d w 2 = 0) ∧
      (fun w => G (toSlab Lo Hi (chartArcs Lo Hi c q w))) =ᶠ[𝓝 z] fun w =>
        toSlab Lo Hi (chartArcs Lo Hi c q w) + d (toSlab Lo Hi (chartArcs Lo Hi c q w) 2) := by
    intro q hq z
    set B := fun w => toSlab Lo Hi (chartArcs Lo Hi c q w)
    have hB : Continuous B := (PlaneMotion.contDiff_toSlab.comp (hc.contDiff q hq)).continuous
    by_cases hz : B z ∈ Q
    swap
    · refine ⟨0, contDiff_const, fun w => by simp, ?_⟩
      filter_upwards [hB.continuousAt.eventually (hQ.isOpen_compl.mem_nhds hz)] with w hw
      simp [hGn (B w) hw, B]
    have hp := hline q hq z (Ioo_subset_Icc_self (hQz q hq z hz)) hz
    set p := shadow (B z) with hpdef
    refine ⟨fun w => point (M.F.toFun ((w - M.lo) / (M.hi - M.lo)) p) w - point p w,
      (PlaneMotion.contDiff_point.comp ((M.F.contDiff_toFun_comp le_rfl
        ((contDiff_id.sub contDiff_const).div_const _) contDiff_const).prodMk contDiff_id)).sub
        (PlaneMotion.contDiff_point_left p), fun w => by simp, ?_⟩
    have hU : IsOpen (interior M.C \ (P \ {p})) :=
      isOpen_interior.sdiff (hfin.sdiff.isClosed)
    filter_upwards [(PlaneMotion.contDiff_shadow.continuous.comp hB).continuousAt.eventually
        (hU.mem_nhds ⟨hint hp, fun h => h.2 hpdef.symm⟩),
      isOpen_Ioo.mem_nhds (hQz q hq z hz)] with w hw hw01
    show G (B w) = B w + _
    by_cases hwQ : B w ∈ Q
    · have e : shadow (B w) = p := by
        by_contra hne
        exact hw.2 ⟨hline q hq w (Ioo_subset_Icc_self hw01) hwQ, hne⟩
      rw [(hGQ _ hwQ).2, e, add_sub_assoc', ← e, PlaneMotion.point_shadow, add_sub_cancel_left]
    · have hn : (B w 2 - M.lo) / (M.hi - M.lo) ∉ Ioo (0 : ℝ) 1 := fun h => hwQ
        ⟨interior_subset hw.1, by
          constructor <;> nlinarith [h.1, h.2, div_mul_cancel₀ (B w 2 - M.lo) hwl.ne']⟩
      rw [hGn _ hwQ, show M.F.toFun ((B w 2 - M.lo) / (M.hi - M.lo)) p = p from
        hγ.ends p hp _ hn]
      simp
  have hA : IsArcs C' S' (chartArcs Lo Hi (M.moved c)) := by
    refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_, fun q hq z hz h0 => ?_,
      fun q hq q' hq' z hz z' hz' e => ?_⟩
    · rw [show chartArcs Lo Hi (M.moved c) q = ofSlab Lo Hi ∘ fun w =>
        G (toSlab Lo Hi (chartArcs Lo Hi c q w)) from funext (hG q)]
      refine PlaneMotion.contDiff_ofSlab.comp (contDiff_iff_contDiffAt.2 fun z => ?_)
      obtain ⟨d, hd, -, he⟩ := hloc q hq z
      have hB := PlaneMotion.contDiff_toSlab (lo := Lo) (hi := Hi) |>.comp (hc.contDiff q hq)
      exact ContDiffAt.congr_of_eventuallyEq (hB.add (hd.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hB))).contDiffAt he
    · rw [hG, hGn _ fun h => hz (hQz q hq z h), PlaneMotion.ofSlab_toSlab hL, hc.ends q hq z hz]
    · rw [hG]
      obtain ⟨h1, h2⟩ := hc.mem q hq z hz
      by_cases h : toSlab Lo Hi (chartArcs Lo Hi c q z) ∈ Q
      · obtain ⟨g1, g2⟩ := hGQ _ h
        refine ⟨by simpa using hC' g1.1, ?_⟩
        rw [g2, PlaneMotion.ofSlab_apply_two, PlaneMotion.point_two,
          ← PlaneMotion.ofSlab_apply_two, PlaneMotion.ofSlab_toSlab hL]
        exact h2
      · rw [hGn _ h, PlaneMotion.ofSlab_toSlab hL]
        exact ⟨h1, h2⟩
    · obtain ⟨d, hd', hd2, he⟩ := hloc q hq z
      set B := fun w => toSlab Lo Hi (chartArcs Lo Hi c q w)
      have hBd : HasDerivAt B (fderiv ℝ (toSlab Lo Hi) (chartArcs Lo Hi c q z)
          (deriv (chartArcs Lo Hi c q) z)) z :=
        (PlaneMotion.contDiff_toSlab.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
          ((hc.contDiff q hq).differentiable (by simp) z).hasDerivAt
      set D := fderiv ℝ (toSlab Lo Hi) (chartArcs Lo Hi c q z) (deriv (chartArcs Lo Hi c q) z)
      have hsum := hBd.add ((hd'.differentiable (by simp) (B z 2)).hasDerivAt.scomp z
        (PlaneMotion.hasDerivAt_two hBd))
      have hdd : deriv d (B z 2) 2 = 0 := by
        refine ((PlaneMotion.hasDerivAt_two
          (hd'.differentiable (by simp) (B z 2)).hasDerivAt).unique
          ((hasDerivAt_const (B z 2) (0 : ℝ)).congr_of_eventuallyEq (.of_forall hd2)))
      have h1 := (PlaneMotion.contDiff_ofSlab (lo := Lo) (hi := Hi)).differentiable (by simp)
        (B z + d (B z 2)) |>.hasFDerivAt.comp_hasDerivAt z hsum
      rw [(h1.congr_of_eventuallyEq (he.mono fun w hw => by simp [hG, hw, B])).deriv,
        ← map_zero (fderiv ℝ (ofSlab Lo Hi) (B z + d (B z 2)))] at h0
      have h2 := PlaneMotion.injective_fderiv_ofSlab hL _ h0
      have hD2 : D 2 = 0 := by simpa [hdd] using congrArg (fun v : V => v 2) h2
      rw [hD2, zero_smul, add_zero] at h2
      exact hc.deriv_ne_zero q hq z hz
        (PlaneMotion.injective_fderiv_toSlab hL _ (h2.trans (map_zero _).symm))
    · rw [hG, hG] at e
      replace e := PlaneMotion.injective_ofSlab hL e
      refine hc.injective q hq q' hq' z hz z' hz' (PlaneMotion.injective_toSlab hL ?_)
      set y := toSlab Lo Hi (chartArcs Lo Hi c q z)
      set y' := toSlab Lo Hi (chartArcs Lo Hi c q' z')
      by_cases h : y ∈ Q <;> by_cases h' : y' ∈ Q
      · rw [(hGQ y h).2, (hGQ y' h').2, PlaneMotion.point_inj] at e
        obtain ⟨e1, e2⟩ := e
        rw [e2] at e1
        rw [← PlaneMotion.point_shadow y, ← PlaneMotion.point_shadow y', M.F.injective _ e1, e2]
      · exact absurd (hGn y' h' ▸ e ▸ (hGQ y h).1) h'
      · exact absurd (hGn y h ▸ e.symm ▸ (hGQ y' h').1) h
      · rwa [hGn y h, hGn y' h'] at e
  refine ⟨hc, hA, fun K h => ?_⟩
  set κ := PlaneMotion.heightIsotopy (Real.log ((Hi - Lo) / (M.hi - M.lo)))
    ((Lo - M.lo) / (M.hi - M.lo))
  have hκ : ∀ y, κ.toFun 1 y = ofSlab M.lo M.hi (toSlab Lo Hi y) := fun y => by
    rw [PlaneMotion.heightIsotopy_toFun_one, Real.exp_log (div_pos hwL hwl)]
    ext i
    fin_cases i <;> simp [point, shadow, ofSlab, toSlab]
    field_simp
    ring
  have hκQ : ∀ y, κ.toFun 1 y ∈ PlaneMotion.slab M.C ↔ toSlab Lo Hi y ∈ Q := fun y => by
    rw [hκ]
    simp only [PlaneMotion.slab, Q, mem_ofPred_eq, PlaneMotion.shadow_ofSlab,
      PlaneMotion.ofSlab_apply_two, mem_Icc, le_div_iff₀ hwl, div_le_iff₀ hwl]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hin : ∀ y, toSlab Lo Hi y ∈ Q → y ∈ PlaneMotion.slab C' := fun y ⟨h1, h2, h3⟩ => by
    rw [PlaneMotion.shadow_toSlab] at h1
    rw [PlaneMotion.toSlab_apply_two] at h2 h3
    exact ⟨hC' h1, by nlinarith, by nlinarith⟩
  set K₁ := (h.replace hc).move κ
  have hK₁ : ∀ t, K₁.curve t = κ.toFun 1 ((h.replace hc).curve t) := fun t => rfl
  have h₁ : MeetsInLines K₁ M.C P := by
    refine ⟨M.isCompact_C.isClosed, hfin, hint, Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      refine ⟨?_, ht.2⟩
      rw [hK₁] at ht ⊢
      rw [hκQ] at ht
      have hs := hin _ ht
      rw [hκ, PlaneMotion.shadow_ofSlab]
      rw [MeetsInLines.replace_curve] at ht hs ⊢
      by_cases hK : K.curve t ∈ PlaneMotion.slab C'
      · rw [PlaneMotion.replaceCurve_of_mem hK] at ht ⊢
        exact hline _ (h.shadow_mem hK) _ hK.2 ht
      · rw [PlaneMotion.replaceCurve_of_notMem hK] at hs
        exact absurd hs hK
    · have hy' : toSlab M.lo M.hi y ∈ {p : V | shadow p ∈ P ∧ p 2 ∈ Icc M.lo M.hi} :=
        ⟨by simpa using hy.1, by
          rw [PlaneMotion.toSlab_apply_two]
          exact ⟨by nlinarith [hy.2.1], by nlinarith [hy.2.2]⟩⟩
      obtain ⟨q, hq, u, hu, e⟩ := mem_iUnion₂.1 (hmid.symm.subset hy').2
      refine ⟨?_, interior_subset (hint hy.1), hy.2⟩
      have hz : (u - Lo) / (Hi - Lo) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hu.1]) hwL.le, (div_le_one hwL).2 (by linarith [hu.2])⟩
      have : chartArcs Lo Hi c q ((u - Lo) / (Hi - Lo)) ∈ range (h.replace hc).curve := by
        rw [h.range_replace]
        exact .inr (mem_biUnion hq ⟨_, hz, rfl⟩)
      obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩
      rw [hK₁, ht, hκ, chartArcs, mul_div_cancel₀ _ hwL.ne', add_sub_cancel, e,
        PlaneMotion.toSlab_ofSlab hL, PlaneMotion.ofSlab_toSlab hl]
  obtain ⟨K', hK', e'⟩ := M.surgery P hP hSP K₁ h₁ hγ
  have back : ∀ x, κ.symm.toFun 1 (κ.toFun 1 x) = x := fun x => κ.left_inv 1 x
  refine ⟨K'.move κ.symm, h.replace hA, funext fun t => ?_, rfl,
    (e'.move κ.symm (L' := (h₁.insert hγ).move κ.symm) (fun _ => rfl) (fun _ => rfl) ?_).trans
        (.of_curve_eq (funext fun t => ?_))⟩
  · show κ.symm.toFun 1 (K'.curve t) = _
    rw [hK', comp_apply, comp_apply, hK₁, hκ]
    rw [← back (slabConj Lo Hi M.psi ((h.replace hc).curve t))]
    congr 1
    simp [hκ, slabConj, PlaneMotion.toSlab_ofSlab hl, PlaneMotion.toSlab_ofSlab hL]
  · rintro _ ⟨y, hy, rfl⟩
    refine hin _ ((hκQ _).1 ?_)
    rwa [show κ.toFun 1 (κ.symm.toFun 1 y) = y from κ.right_inv 1 y]
  · show κ.symm.toFun 1 ((h₁.insert hγ).curve t) = PlaneMotion.replaceCurve C' _ K.curve t
    rw [MeetsInLines.insert_curve]
    rw [← back (PlaneMotion.replaceCurve C' _ K.curve t)]
    congr 1
    by_cases hK : K.curve t ∈ PlaneMotion.slab C'
    · rw [PlaneMotion.replaceCurve_of_mem hK, hG]
      have ev : K₁.curve t = κ.toFun 1 (chartArcs Lo Hi c (shadow (K.curve t)) (K.curve t 2)) := by
        rw [hK₁, MeetsInLines.replace_curve, PlaneMotion.replaceCurve_of_mem hK]
      set a := chartArcs Lo Hi c (shadow (K.curve t)) (K.curve t 2)
      by_cases hQt : toSlab Lo Hi a ∈ Q
      · rw [PlaneMotion.insertCurve_of_mem (ev ▸ (hκQ a).2 hQt), ev, hκ a, hκ,
          PlaneMotion.toSlab_ofSlab hL, (hGQ _ hQt).2]
        ext i
        fin_cases i <;> simp [point, ofSlab, PlaneMotion.tracks, shadow]
      · rw [PlaneMotion.insertCurve_of_notMem (ev ▸ mt (hκQ a).1 hQt), ev, hGn _ hQt,
          PlaneMotion.ofSlab_toSlab hL]
    · have ev : K₁.curve t = κ.toFun 1 (K.curve t) := by
        rw [hK₁, MeetsInLines.replace_curve, PlaneMotion.replaceCurve_of_notMem hK]
      rw [PlaneMotion.replaceCurve_of_notMem hK,
        PlaneMotion.insertCurve_of_notMem (ev ▸ fun hm => hK (hin _ ((hκQ _).1 hm))), ev]

end Canon.Clasper.LeafModel
