/-
Diffeomorphisms of a standard marked sphere that fix the first point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereGeneration

/-!
# Diffeomorphisms of a standard marked sphere that fix the first point

The chart opposite the first point shows such a diffeomorphism, up to isotopy, as the end of a
motion of the plane.  The track of the other points is a product of rotations of neighbours; after
the half twists of these rotations have been split off, only twists at the points are left.

## Main definitions and results

* `RefinedNotions.InvariantStates.IsWord φ`: `φ` is isotopic to a product of twists and half twists of
  the points after the first, and of inverses.
* `RefinedNotions.InvariantStates.isWord_of_apply_first`: every diffeomorphism that fixes the first
  point is such a word.
* `RefinedNotions.InvariantStates.induction_of_apply_first`: the principle of induction that follows.
-/

open scoped Manifold ContDiff Topology
open Set Filter Braid BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace RefinedNotions.InvariantStates

variable {m : ℕ}

/-- The diffeomorphism of the standard marked sphere is isotopic to a product of twists at the
points after the first, half twists of neighbours among these, and inverses. -/
inductive IsWord : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) → Prop
  | refl : IsWord ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩
  | turn (l : Fin m) : IsWord (pointTurn (m + 1) l.succ 1)
  | half (hn : 2 ≤ m + 1) (i : Fin (m - 1)) : IsWord (halfTurn (m + 1) hn (leftMark i).succ)
  | trans {φ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))} :
      IsWord φ → IsWord ψ → IsWord (φ.trans ψ)
  | symm {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))} :
      IsWord φ → IsWord ⟨φ.1.symm, φ.2.symm⟩
  | isotopic {φ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))} :
      Morphism.Isotopic φ ψ → IsWord φ → IsWord ψ

/-- A diffeomorphism that another one undoes is its inverse. -/
theorem symm_eq_of_trans {S : MarkedSurface} {φ ψ : Morphism.MarkedDiffeo S S}
    (h : φ.trans ψ = ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩) :
    (⟨ψ.1.symm, ψ.2.symm⟩ : Morphism.MarkedDiffeo S S) = φ :=
  Morphism.MarkedDiffeo.ext_apply fun x =>
    (congrArg ψ.1.symm (DFunLike.congr_fun (congrArg Subtype.val h) x)).symm.trans
      (ψ.1.symm_apply_apply _)

/-- The twist by any number of turns at a point after the first is a word. -/
theorem isWord_pointTurn (l : Fin m) (k : ℤ) : IsWord (pointTurn (m + 1) l.succ k) := by
  have hneg : IsWord (pointTurn (m + 1) l.succ (-1)) := by
    have h := pointTurn_trans_pointTurn l.succ (-1) 1
    rw [neg_add_cancel, pointTurn_zero] at h
    exact symm_eq_of_trans h ▸ (IsWord.turn l).symm
  induction k using Int.induction_on with
  | zero => exact pointTurn_zero l.succ ▸ .refl
  | succ k ih => exact pointTurn_trans_pointTurn l.succ _ _ ▸ ih.trans (.turn l)
  | pred k ih =>
    rw [sub_eq_add_neg]
    exact pointTurn_trans_pointTurn l.succ _ _ ▸ ih.trans hneg

/-- **Products of twists at the points after the first are the ends of motions with still tracks**,
turning upward at each point by its number of turns. -/
theorem exists_turns_motion (z : Fin m → ℤ) :
    ∃ F, ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      IsMotion (markPoint m) F (fun k τ => 2 * Real.pi * z k * τ) ∧
      (∀ τ k, F τ (markPoint m k) = markPoint m k) ∧ Extends φ (F 1) ∧ IsWord φ := by
  suffices h : ∀ s : Finset (Fin m), ∃ F,
      ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      IsMotion (markPoint m) F (fun k τ => if k ∈ s then 2 * Real.pi * z k * τ else 0) ∧
      (∀ τ k, F τ (markPoint m k) = markPoint m k) ∧ Extends φ (F 1) ∧ IsWord φ by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ w => w, _, ⟨⟨contDiff_snd, ⟨fun _ w => w, contDiff_snd, fun _ _ => rfl,
      fun _ _ => rfl⟩, 0, fun _ _ _ => rfl⟩, fun _ => rfl, fun _ => by simp [contDiff_const],
      fun _ => by simp, fun τ k => ⟨rfl, 1, one_pos, by simp⟩⟩, fun _ _ => rfl,
      ⟨rfl, fun w => rfl⟩, .refl⟩
  | insert j s hj ih =>
    obtain ⟨F, φ, hF, hFx, hφ, hw⟩ := ih
    obtain ⟨G, hG, hGx, hGd, hψ⟩ := exists_pointTurn_motion j (z j)
    refine ⟨fun τ w => G τ (F τ w), φ.trans (pointTurn (m + 1) j.succ (z j)),
      ⟨hF.toIsPlaneFamily.comp hG.toIsPlaneFamily,
        fun w => by rw [hF.apply_zero, hG.apply_zero], fun k => ?_, fun k => by simp,
        fun τ k => ?_⟩, fun τ k => (congrArg (G τ) (hFx τ k)).trans (hGx τ k),
      ⟨(congrArg _ hφ.1).trans hψ.1, fun w => (congrArg _ (hφ.2 w)).trans (hψ.2 _)⟩,
      hw.trans (isWord_pointTurn j _)⟩
    · by_cases hk : k ∈ insert j s <;> simp only [hk, if_true, if_false]
      exacts [contDiff_const.mul contDiff_id, contDiff_const]
    · have h := Carries.comp (u := fun k => G τ (F τ (markPoint m k))) (hF.carries τ)
        (fun k => hF.differentiable τ _) (g := G τ)
        (η := fun k => if k = j then 2 * Real.pi * z j * τ else 0) fun k => by
          show G τ (F τ (markPoint m k)) = _ ∧ _
          rw [hFx]
          exact ⟨rfl, 1, one_pos, hGd τ k⟩
      obtain ⟨-, c, hc, h2⟩ := h k
      refine ⟨rfl, c, hc, h2.trans ?_⟩
      by_cases hk : k = j
      · subst hk
        simp [hj]
      · simp [hk]

/-- **The motion of one rotation**: it extends to a word and its track is homotopic to the
rotation. -/
theorem exists_letter (i : Fin (m - 1)) (b : Bool) :
    ∃ F, ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      IsPlaneFamily F ∧ (∀ z, F 0 z = z) ∧ Extends φ (F 1) ∧ IsWord φ ∧
      ∀ α, ∃ γ, IsTrack F α (BraidGroup.adjSwap m i * α) γ ∧ γ.Homotopic (rotPath m i b α) := by
  have hn : 2 ≤ m + 1 := by have := i.isLt; omega
  obtain ⟨M, a, hM, -, -, hP, hφ⟩ := exists_halfTurn_motion i hn
  cases b with
  | true =>
    exact ⟨M, _, hM.toIsPlaneFamily, hM.apply_zero, hφ, .half hn i,
      exists_isTrack_rotPath hM.toIsPlaneFamily hM.apply_zero hP⟩
  | false =>
    have hinj : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → Function.Injective fun l =>
        (1 - s) • toDisc (M t (markPoint m l)) + s • rotPoint m i true l t := fun s t hs ht =>
      IsPairTrack.injective_segment (fun k l h => standardCoord_strictMono m h) hP.toDisc
        (isPairTrack_rotPoint i) hs ht
    obtain ⟨K, hK, hl, hr⟩ := hM.toIsPlaneFamily.exists_symm
    have hK1 : ∀ l, K 1 (markPoint m l) = markPoint m (BraidGroup.adjSwap m i l) := fun l => by
      have h : M 1 (markPoint m (BraidGroup.adjSwap m i l)) = markPoint m l :=
        (hP.finish _).trans (by rw [adjSwap_eq, Equiv.swap_apply_self]; rfl)
      exact (congrArg (K 1) h.symm).trans (hl _ _)
    have hF : IsPlaneFamily fun τ z => M (1 - τ) (K 1 z) :=
      (hK.reparam (σ := fun _ => (1 : ℝ)) contDiff_const).comp
        (hM.toIsPlaneFamily.reparam (σ := fun τ => 1 - τ) (contDiff_const.sub contDiff_id))
    have hF0 : ∀ z, M (1 - 0) (K 1 z) = z := fun z => by rw [sub_zero]; exact hr 1 z
    refine ⟨_, ⟨(halfTurn (m + 1) hn (leftMark i).succ).1.symm,
      (halfTurn (m + 1) hn (leftMark i).succ).2.symm⟩, hF, hF0, ⟨?_, fun z => ?_⟩,
      (IsWord.half hn i).symm, fun α => ?_⟩
    · exact (congrArg _ hφ.1.symm).trans (Diffeomorph.symm_apply_apply _ _)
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

/-- **A motion whose track is a product of rotations extends to a word**: split off the first
rotation. -/
theorem isWord_of_isRotWord {α β : Equiv.Perm (Fin m)}
    {q : Path.Homotopic.Quotient (stdConf m α) (stdConf m β)} (hq : IsRotWord m α β q) :
    ∀ F a (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))),
      IsMotion (markPoint m) F a → Extends φ (F 1) →
        ∀ γ, IsTrack F α β γ → Path.Homotopic.Quotient.mk γ = q → IsWord φ := by
  induction hq with
  | refl α =>
    intro F a φ hF hφ γ hγ h
    obtain ⟨σ, -, hθ⟩ := hφ.exists_perm_angle hF
    have hz : ∀ k, ∃ z : ℤ, a k 1 = 2 * Real.pi * z := fun k => by
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (hθ k)
      refine ⟨z, ?_⟩
      have := congrArg Complex.im hz
      simp at this
      linarith
    choose z hz using hz
    obtain ⟨R, ψ, hR, hRx, hψ, hw⟩ := exists_turns_motion z
    refine .isotopic (isotopic_of_track hR hF (γ := Path.refl _) (γ' := γ)
      (fun t k => by simp [stdConf_apply, hRx, toDisc_markPoint]) hγ
      (Path.Homotopic.Quotient.exact h).symm (fun k => ?_) (fun k => ?_) hψ hφ) hw
    · simpa [mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (z k)
    · rw [hz, mul_one]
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
    have he : ψ.trans φ' = φ := Morphism.MarkedDiffeo.ext_apply fun p => by
      show φ.1 (ψ.1.symm (ψ.1 p)) = φ.1 p
      rw [ψ.1.symm_apply_apply]
    exact he ▸ hwψ.trans (ih F' a' φ' ha' hφ' γ' hγ' hmk)

/-- **Every diffeomorphism of a standard marked sphere that fixes the first point is a word** in the
twists at the other points and the half twists of neighbours among them. -/
theorem isWord_of_apply_first
    (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (h : φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) : IsWord φ := by
  obtain ⟨ψ, hψ, hev⟩ := exists_isotopic_eventually_eq φ h
  refine .isotopic hψ.symm ?_
  obtain ⟨F, hF, hFe⟩ := exists_planeFamily (m := m) (fun _ => ψ.1)
    (ψ.1.contMDiff.comp contMDiff_snd) hev fun _ _ hp => hp
  obtain ⟨H, hH, hl, -⟩ := hF.exists_symm
  obtain ⟨R, hR⟩ := hF.exists_radius
  obtain ⟨G, Gi, hG, hGi, hl', hr', hG0, hG1, L, hL, hGL⟩ :=
    BordismPresentation.PlaneSmale.exists_isotopy_to_compactlySupported
      (f := F 0) (fi := H 0) (hF.contDiff.comp (contDiff_const.prodMk contDiff_id))
      (hH.contDiff.comp (contDiff_const.prodMk contDiff_id)) (hl 0) (isCompact_closedBall (0 : ℂ) R)
      fun z hz => hR 0 z (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  obtain ⟨S, hS⟩ := hL.isBounded.exists_norm_le
  obtain ⟨a, ha⟩ := exists_isMotion (markPoint m) (F := G) ⟨hG, ⟨Gi, hGi, hl', hr'⟩, S + 1,
    fun t z hz => hGL t z fun hzL => by linarith [hS z hzL]⟩ hG0
  have hψ' : Extends ψ (G 1) := ⟨hev.self_of_nhds, fun z => by rw [hG1]; exact hFe 0 z⟩
  obtain ⟨σ, hσ, -⟩ := hψ'.exists_perm_angle ha
  obtain ⟨γ, hγ⟩ := exists_isTrack ha.toIsPlaneFamily ha.apply_zero (α := 1) (β := σ) fun k => hσ k
  exact isWord_of_isRotWord (isRotWord_of_path m 1 σ γ) G a ψ ha hψ' γ hγ rfl

/-- **Induction for the diffeomorphisms that fix the first point**: a property holds for all of them
when it is kept by isotopies, products and inverses and holds for the twists at the other points and
the half twists of neighbours among them. -/
theorem induction_of_apply_first
    {Q : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) → Prop}
    (isotopic : ∀ φ ψ, Morphism.Isotopic φ ψ → Q φ → Q ψ)
    (refl : Q ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩)
    (trans : ∀ φ ψ, Q φ → Q ψ → Q (φ.trans ψ)) (symm : ∀ φ, Q φ → Q ⟨φ.1.symm, φ.2.symm⟩)
    (turn : ∀ l : Fin m, Q (pointTurn (m + 1) l.succ 1))
    (half : ∀ (hn : 2 ≤ m + 1) (i : Fin (m - 1)), Q (halfTurn (m + 1) hn (leftMark i).succ))
    {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (h : φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) : Q φ := by
  have hw := isWord_of_apply_first φ h
  clear h
  induction hw with
  | refl => exact refl
  | turn l => exact turn l
  | half hn i => exact half hn i
  | trans _ _ h₁ h₂ => exact trans _ _ h₁ h₂
  | symm _ h => exact symm _ h
  | isotopic hi _ h => exact isotopic _ _ hi h

end RefinedNotions.InvariantStates
