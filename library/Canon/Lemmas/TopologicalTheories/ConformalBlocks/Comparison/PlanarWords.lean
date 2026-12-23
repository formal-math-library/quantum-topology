/-
Motions of the plane give words in the moves of the standard sphere.
-/
import Canon.Lemmas.Braid.DiscMotion.Generation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.DiscTrack

/-!
# Motions of the plane give words

The track of the marks along a motion is a path of configurations of the standard punctures in
the disc, homotopic to a product of rotations of neighbours.  Splitting off the half twists of
these rotations one after the other leaves a motion with null homotopic track, whose end is a
product of twists at the marks.

## Main definitions and results

* `BordismB.MarkedSurface.IsTrack F α β γ`: the track of the marks in the disc.
* `BordismB.MarkedSurface.isotopic_of_track`: homotopic tracks and equal final angles give
  isotopic diffeomorphisms.
* `BordismB.MarkedSurface.exists_letter`: the motion of one rotation.
* `BordismB.MarkedSurface.isWord_of_isMotion`: the extension of the end of a motion is a word.
-/

open scoped Manifold ContDiff Topology
open Set Filter Braid
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

variable {m : ℕ}

/-- The path of configurations follows, in the disc, the marks labelled by `α` along `F`. -/
def IsTrack (F : ℝ → ℂ → ℂ) (α β : Equiv.Perm (Fin m))
    (γ : Path (stdConf m α) (stdConf m β)) : Prop :=
  ∀ (t : unitInterval) k, (γ t).1 k = toDisc (F t (markPoint m (α k)))

/-- The end of a track. -/
theorem IsTrack.apply_one {F : ℝ → ℂ → ℂ} {α β : Equiv.Perm (Fin m)}
    {γ : Path (stdConf m α) (stdConf m β)} (h : IsTrack F α β γ) (k : Fin m) :
    F 1 (markPoint m (α k)) = markPoint m (β k) := by
  refine injective_toDisc (Eq.trans ?_ (toDisc_markPoint _).symm)
  have h1 := h 1 k
  rw [γ.target, stdConf_apply, Set.Icc.coe_one] at h1
  exact h1.symm

/-- A family which starts at the identity and ends by permuting the marks has a track. -/
theorem exists_isTrack {F : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F) (h₀ : ∀ z, F 0 z = z)
    {α β : Equiv.Perm (Fin m)} (h₁ : ∀ k, F 1 (markPoint m (α k)) = markPoint m (β k)) :
    ∃ γ, IsTrack F α β γ :=
  ⟨{  toFun := fun t => ⟨fun k => toDisc (F t (markPoint m (α k))),
        fun k l h => α.injective ((strictMono_markCoord m).injective
          (Complex.ofReal_injective (hF.injective t (injective_toDisc h)))),
        fun k => norm_toDisc_lt _⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun k => continuous_toDisc.comp
        (hF.contDiff.continuous.comp (continuous_subtype_val.prodMk continuous_const))) _
      source' := Subtype.ext (funext fun k => by
        simp only [Set.Icc.coe_zero, h₀, stdConf_apply, toDisc_markPoint])
      target' := Subtype.ext (funext fun k => by
        simp only [Set.Icc.coe_one, h₁, stdConf_apply, toDisc_markPoint]) }, fun _ _ => rfl⟩

/-- The smooth change of time of the unit interval. -/
private def smoothTime (t : unitInterval) : unitInterval :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem continuous_smoothTime : Continuous smoothTime :=
  (Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _

private theorem smoothTime_zero : smoothTime 0 = 0 := Subtype.ext Real.smoothTransition.zero

private theorem smoothTime_one : smoothTime 1 = 1 := Subtype.ext Real.smoothTransition.one

/-- **The track of two families in turn** is homotopic to the product of their tracks. -/
theorem exists_isTrack_inTurn {F G : ℝ → ℂ → ℂ} (hG0 : ∀ z, G 0 z = z)
    {α β δ : Equiv.Perm (Fin m)} {γ : Path (stdConf m α) (stdConf m β)}
    {γ' : Path (stdConf m β) (stdConf m δ)} (hγ : IsTrack F α β γ) (hγ' : IsTrack G β δ γ') :
    ∃ η, IsTrack (fun τ z => G (Real.smoothTransition (2 * τ - 1))
      (F (Real.smoothTransition (2 * τ)) z)) α δ η ∧ η.Homotopic (γ.trans γ') := by
  refine ⟨(γ.reparam smoothTime continuous_smoothTime smoothTime_zero smoothTime_one).trans
    (γ'.reparam smoothTime continuous_smoothTime smoothTime_zero smoothTime_one), fun t k => ?_,
    (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ _ _ _ _⟩).hcomp
      (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ _ _ _ _⟩)⟩
  simp only [Path.trans_apply]
  split_ifs with ht
  · rw [Path.coe_reparam, Function.comp_apply, hγ]
    simp [smoothTime, hG0, Real.smoothTransition.zero_of_nonpos
      (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)]
  · rw [Path.coe_reparam, Function.comp_apply, hγ']
    simp [smoothTime, hγ.apply_one, Real.smoothTransition.one_of_one_le
      (show (1 : ℝ) ≤ 2 * t by linarith)]

/-- A pair track has, for every numbering, a track homotopic to the counterclockwise rotation. -/
theorem exists_isTrack_rotPath {i : Fin (m - 1)} {M : ℝ → ℂ → ℂ} (hM : IsPlaneFamily M)
    (h₀ : ∀ z, M 0 z = z) (hP : IsPairTrack (markCoord m) i fun l t => M t (markPoint m l))
    (α : Equiv.Perm (Fin m)) :
    ∃ γ, IsTrack M α (BraidGroup.adjSwap m i * α) γ ∧ γ.Homotopic (rotPath m i true α) := by
  obtain ⟨γ, hγ⟩ := exists_isTrack hM h₀ (β := BraidGroup.adjSwap m i * α) fun k => hP.finish (α k)
  refine ⟨γ, hγ, homotopic_of_segInj _ _ fun t s hs hs' => ?_⟩
  have h := (IsPairTrack.injective_segment (fun k l h => standardCoord_strictMono m h) hP.toDisc
    (isPairTrack_rotPoint i) (⟨hs, hs'⟩ : s ∈ Icc (0 : ℝ) 1) t.2).comp α.injective
  convert h using 1
  funext k
  simp [hγ t k, rotPath_apply]

/-- **Motions with homotopic tracks and equal final angles give isotopic diffeomorphisms.** -/
theorem isotopic_of_track {F F' : ℝ → ℂ → ℂ} {a a' : Fin m → ℝ → ℝ}
    (hF : IsMotion (markPoint m) F a) (hF' : IsMotion (markPoint m) F' a')
    {α β : Equiv.Perm (Fin m)} {γ γ' : Path (stdConf m α) (stdConf m β)}
    (hγ : IsTrack F α β γ) (hγ' : IsTrack F' α β γ') (hhom : γ.Homotopic γ')
    (hθ : ∀ k, Complex.exp ((a k 1 : ℂ) * Complex.I) = 1) (hangle : ∀ k, a' k 1 = a k 1)
    {φ φ' : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ (F 1)) (hφ' : Extends φ' (F' 1)) : Morphism.Isotopic φ φ' := by
  have hend : ∀ {G : ℝ → ℂ → ℂ} {δ : Path (stdConf m α) (stdConf m β)}, IsTrack G α β δ →
      ∀ k, G 1 (markPoint m k) = markPoint m (α.symm.trans β k) := fun h k => by
    simpa using h.apply_one (α.symm k)
  obtain ⟨h⟩ := hhom
  set H : Fin m → ℝ × ℝ → ℂ := fun k p => ofDisc
    ((h (Set.projIcc 0 1 zero_le_one p.1, Set.projIcc 0 1 zero_le_one p.2)).1 (α.symm k))
  have hH : ∀ k, Continuous (H k) := fun k =>
    continuousOn_ofDisc.comp_continuous ((continuous_apply (α.symm k)).comp
      (continuous_subtype_val.comp (h.continuous.comp
        ((continuous_projIcc.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd))))) fun p => (h _).2.2 _
  refine isotopic_of_homotopic hF hF' (α.symm.trans β) (hend hγ) hθ (hend hγ') hangle
    H hH (fun p _ k l hkl => ?_) (fun k t ht => ?_) (fun k t ht => ?_) (fun k s _ => ?_)
    (fun k s _ => ?_) hφ hφ'
  · have e := congrArg toDisc hkl
    simp only [H] at e
    rw [toDisc_ofDisc ((h _).2.2 _), toDisc_ofDisc ((h _).2.2 _)] at e
    exact α.symm.injective ((h _).2.1 e)
  · simp only [H]
    rw [Set.projIcc_of_mem _ ht, show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from
      Set.projIcc_left _, h.apply_zero]
    show ofDisc ((γ _).1 _) = _
    rw [hγ, _root_.Equiv.apply_symm_apply, ofDisc_toDisc]
  · simp only [H]
    rw [Set.projIcc_of_mem _ ht, show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 from
      Set.projIcc_right _, h.apply_one]
    show ofDisc ((γ' _).1 _) = _
    rw [hγ', _root_.Equiv.apply_symm_apply, ofDisc_toDisc]
  · simp only [H]
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from Set.projIcc_left _, h.source]
    simp [stdConf_apply, ← toDisc_markPoint, ofDisc_toDisc]
  · simp only [H]
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 from Set.projIcc_right _, h.target]
    simp [stdConf_apply, ← toDisc_markPoint, ofDisc_toDisc]

/-- **The motion of one rotation**: it extends to a word and its track is homotopic to the
rotation. -/
theorem exists_letter (i : Fin (m - 1)) (b : Bool) :
    ∃ F, ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      IsPlaneFamily F ∧ (∀ z, F 0 z = z) ∧ Extends φ (F 1) ∧ IsWord φ ∧
      ∀ α, ∃ γ, IsTrack F α (BraidGroup.adjSwap m i * α) γ ∧ γ.Homotopic (rotPath m i b α) := by
  have hn : 2 ≤ m + 1 := by have := i.isLt; omega
  obtain ⟨M, a, hM, -, -, hP, hφ⟩ := exists_halfTurn_motion i hn
  have hw : IsWord (halfTurn (m + 1) hn (leftMark i).succ) :=
    .half hn _ (by have := i.isLt; simp [leftMark]; exact Nat.add_lt_of_lt_sub this)
  have hinj : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → Function.Injective fun l =>
      (1 - s) • toDisc (M t (markPoint m l)) + s • rotPoint m i true l t := fun s t hs ht =>
    IsPairTrack.injective_segment (fun k l h => standardCoord_strictMono m h) hP.toDisc
      (isPairTrack_rotPoint i) hs ht
  have hswap : ∀ l, BraidGroup.adjSwap m i (BraidGroup.adjSwap m i l) = l := fun l => by
    rw [adjSwap_eq, _root_.Equiv.swap_apply_self]
  have hM1 : ∀ l, M 1 (markPoint m l) = markPoint m (BraidGroup.adjSwap m i l) := fun l =>
    hP.finish l
  cases b with
  | true =>
    exact ⟨M, _, hM.toIsPlaneFamily, hM.apply_zero, hφ, hw,
      exists_isTrack_rotPath hM.toIsPlaneFamily hM.apply_zero hP⟩
  | false =>
    obtain ⟨K, hK, hl, hr⟩ := hM.toIsPlaneFamily.exists_symm
    have hK1 : ∀ l, K 1 (markPoint m l) = markPoint m (BraidGroup.adjSwap m i l) := fun l => by
      conv_lhs => rw [← hswap l, ← hM1]
      exact hl _ _
    have hF : IsPlaneFamily fun τ z => M (1 - τ) (K 1 z) :=
      (hK.reparam (σ := fun _ => (1 : ℝ)) contDiff_const).comp
        (hM.toIsPlaneFamily.reparam (σ := fun τ => 1 - τ) (contDiff_const.sub contDiff_id))
    have hF0 : ∀ z, M (1 - 0) (K 1 z) = z := fun z => by rw [sub_zero]; exact hr 1 z
    refine ⟨_, ⟨(halfTurn (m + 1) hn (leftMark i).succ).1.symm,
      (halfTurn (m + 1) hn (leftMark i).succ).2.symm⟩, hF, hF0, ⟨?_, fun z => ?_⟩, hw.inv,
      fun α => ?_⟩
    · conv_lhs => rw [← hφ.1]
      exact Diffeomorph.symm_apply_apply _ _
    · show (halfTurn (m + 1) hn (leftMark i).succ).1.symm (equatorChart Real.pi z) =
        equatorChart Real.pi (M (1 - 1) (K 1 z))
      rw [sub_self, hM.apply_zero]
      conv_lhs => rw [← hr 1 z, ← hφ.2]
      exact Diffeomorph.symm_apply_apply _ _
    · obtain ⟨γ, hγ⟩ := exists_isTrack hF hF0
        (β := BraidGroup.adjSwap m i * α) (α := α) fun k => by
          show M (1 - 1) (K 1 _) = _
          rw [sub_self, hM.apply_zero]
          exact hK1 (α k)
      refine ⟨γ, hγ, homotopic_of_segInj _ _ fun t s hs hs' => ?_⟩
      have h := ((hinj s (1 - t) ⟨hs, hs'⟩ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩).comp
        (BraidGroup.adjSwap m i).injective).comp α.injective
      convert h using 1
      funext k
      simp [hγ t k, rotPath_apply, rotPoint_false, hK1, Function.comp_def]

/-- A motion with null homotopic track extends to a product of twists at the marks. -/
theorem isWord_of_track_null {F : ℝ → ℂ → ℂ} {a : Fin m → ℝ → ℝ}
    (hF : IsMotion (markPoint m) F a)
    {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ (F 1)) {α : Equiv.Perm (Fin m)} {γ : Path (stdConf m α) (stdConf m α)}
    (hγ : IsTrack F α α γ) (hnull : γ.Homotopic (Path.refl _)) : IsWord φ := by
  obtain ⟨σ, hσ, hθ⟩ := hφ.exists_perm_angle hF
  have hz : ∀ k, ∃ z : ℤ, a k 1 = 2 * Real.pi * z := fun k => by
    obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (hθ k)
    refine ⟨z, ?_⟩
    have := congrArg Complex.im hz
    simp at this
    linarith
  choose z hz using hz
  obtain ⟨R, ψ, hR, hRx, hψ, hw⟩ := exists_turns_motion z
  have hfix : ∀ l, F 1 (markPoint m l) = markPoint m l := fun l => by
    simpa using hγ.apply_one (α.symm l)
  refine .isotopic (isotopic_of_track hR hF (γ := Path.refl _) (γ' := γ)
    (fun t k => by simp [stdConf_apply, hRx, toDisc_markPoint]) hγ hnull.symm
    (fun k => ?_) (fun k => ?_) hψ hφ) hw
  · simpa [mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (z k)
  · rw [hz, mul_one]

/-- **A motion whose track is a rotation word extends to a word**: split off the first rotation. -/
theorem isWord_of_isRotWord {α β : Equiv.Perm (Fin m)}
    {q : Path.Homotopic.Quotient (stdConf m α) (stdConf m β)} (hq : IsRotWord m α β q) :
    ∀ F a (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))),
      IsMotion (markPoint m) F a → Extends φ (F 1) →
        ∀ γ, IsTrack F α β γ → Path.Homotopic.Quotient.mk γ = q → IsWord φ := by
  induction hq with
  | refl α =>
    intro F a φ hF hφ γ hγ h
    exact isWord_of_track_null hF hφ hγ (Path.Homotopic.Quotient.exact h)
  | cons α β i b q _ ih =>
    intro F a φ hF hφ γ hγ h
    obtain ⟨M, ψ, hM, hM0, hψ, hwψ, htr⟩ := exists_letter i b
    obtain ⟨γM, hγM, hrot⟩ := htr α
    obtain ⟨K, hK, hl, hr⟩ := hM.exists_symm
    set σ := Real.smoothTransition
    have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    set F' : ℝ → ℂ → ℂ := fun τ z => F (σ (2 * τ - 1)) (M (1 - σ (2 * τ)) (K 1 z)) with hF'def
    have hF' : IsPlaneFamily F' :=
      ((hK.reparam (σ := fun _ => (1 : ℝ)) contDiff_const).comp
        (hM.reparam (σ := fun τ => 1 - σ (2 * τ))
          (contDiff_const.sub (hσs.comp (contDiff_const.mul contDiff_id))))).comp
        (hF.toIsPlaneFamily.reparam (σ := fun τ => σ (2 * τ - 1))
          (hσs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    have h0 : ∀ z, F' 0 z = z := fun z => by
      simp only [hF'def, σ, mul_zero, zero_sub, Real.smoothTransition.zero, sub_zero,
        Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), hF.apply_zero]
      exact hr 1 z
    have h1 : ∀ z, F' 1 z = F 1 (K 1 z) := fun z => by
      simp only [hF'def, σ, mul_one, Real.smoothTransition.one_of_one_le (one_le_two (α := ℝ)),
        sub_self, hM0, show (2 : ℝ) - 1 = 1 by norm_num, Real.smoothTransition.one]
    obtain ⟨a', ha'⟩ := exists_isMotion (markPoint m) hF' h0
    set φ' : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) :=
      Morphism.MarkedDiffeo.trans ⟨ψ.1.symm, ψ.2.symm⟩ φ
    have hφ' : Extends φ' (F' 1) := by
      refine ⟨?_, fun z => ?_⟩
      · show φ.1 (ψ.1.symm (standardPoint (m + 1) 0)) = _
        conv_lhs => rw [← hψ.1]
        exact (congrArg φ.1 (ψ.1.symm_apply_apply _)).trans hφ.1
      · show φ.1 (ψ.1.symm (equatorChart Real.pi z)) = _
        conv_lhs => rw [← hr 1 z, ← hψ.2]
        refine (congrArg φ.1 (ψ.1.symm_apply_apply _)).trans ?_
        rw [hφ.2, h1]
    have hKα : ∀ k, K 1 (markPoint m ((BraidGroup.adjSwap m i * α) k)) = markPoint m (α k) :=
      fun k => by rw [← hγM.apply_one k]; exact hl _ _
    have hback : IsTrack (fun τ z => M (1 - τ) (K 1 z)) (BraidGroup.adjSwap m i * α) α γM.symm :=
      fun t k => by
        rw [Path.symm_apply, Function.comp_apply, hγM, unitInterval.coe_symm_eq]
        simp only [hKα]
    obtain ⟨γ', hγ', hη⟩ := exists_isTrack_inTurn (F := fun τ z => M (1 - τ) (K 1 z))
      hF.apply_zero hback hγ
    have hmk : Path.Homotopic.Quotient.mk γ' = q := by
      rw [Path.Homotopic.Quotient.eq.2 hη, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.eq.2 hrot, h,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    have hw' := ih F' a' φ' ha' hφ' γ' hγ' hmk
    have he : ψ.trans φ' = φ := Morphism.MarkedDiffeo.ext_apply fun p => by
      show φ.1 (ψ.1.symm (ψ.1 p)) = φ.1 p
      rw [ψ.1.symm_apply_apply]
    exact he ▸ hwψ.comp hw'

/-- **The extension of the end of a motion is a word.** -/
theorem isWord_of_isMotion {F : ℝ → ℂ → ℂ} {a : Fin m → ℝ → ℝ}
    (hF : IsMotion (markPoint m) F a)
    {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ (F 1)) : IsWord φ := by
  obtain ⟨σ, hσ, -⟩ := hφ.exists_perm_angle hF
  obtain ⟨γ, hγ⟩ := exists_isTrack hF.toIsPlaneFamily hF.apply_zero (α := 1) (β := σ)
    fun k => hσ k
  exact isWord_of_isRotWord (isRotWord_of_path m 1 σ γ) F a φ hF hφ γ hγ rfl

end MarkedSurface

end BordismB
