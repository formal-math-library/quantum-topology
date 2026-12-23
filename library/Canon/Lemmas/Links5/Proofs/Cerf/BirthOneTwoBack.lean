/-
Births of the proof of a pair of indices one and two are births of a 1-handle and a 2-handle.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.BornLink
import Canon.Lemmas.Links5.Proofs.Cerf.HalfTubes
import Canon.Lemmas.Links5.Proofs.Cerf.Isotopies
import Canon.Lemmas.Links5.Proofs.Cerf.MovedBirth

/-!
# Births of a 1-handle and a 2-handle from those of the proof

In a birth of the proof of a pair of indices one and two the function is replaced by another one in
a chart of fixed size.  The birth is first contracted, to a part of the chart in which the cut of
the given attaching link can be made a multiple of that function.  There it is the birth of a
1-handle and a 2-handle.

## Main results

* `Links5.Cerf.exists_born_link`: the node after the birth shows an attaching link.
* `Links5.Cerf.exists_published_isBirthOneTwo`: every birth of the proof is one of these.
-/

open Set Filter Function Metric Canon HandleCalculus HandleCalculus.Cerf HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {A B : Node M}
  {N N' : Published5.Cerf.AttachingLink M}

/-- After a birth of the proof of a pair of indices one and two the node shows an attaching link, up
to isotopies, and the birth is that of a 1-handle and a 2-handle. -/
theorem exists_born_link (hA : Shows A N) (hB : B.IsRegular) (h : A.IsBirthOneTwo B) :
    ∃ N₁ N₂ B₂, Relation.EqvGen IsIsotopy N N₁ ∧ N₁.IsBirthOneTwo N₂ ∧ Shows B₂ N₂ ∧
      Relation.EqvGen IsProofIsotopy B₂ B := by
  obtain ⟨e, ψ, a, ha, hψ, ht, hcut, hsame, hdis, hkeep, hnew⟩ := h
  obtain ⟨η, η1, η2, η3, η4, η5⟩ := exists_halving
  have hlow : ∀ x, A.cut x < 0 ↔ N.cut x < 0 := fun x => Set.ext_iff.1 hA.low_eq x
  have hlev : ∀ x, A.cut x = 0 ↔ N.cut x = 0 := fun x => Set.ext_iff.1 hA.level_eq x
  have hflat : ∀ x ∈ ψ.source, A.cut x = a * flat (n := 3) (morseSign 1) (ψ x) := fun x hx => by
    rw [(hcut x hx).1, flat_morseSign_one]
  have hBcut : B.cut = movedCut A.cut ψ a 1 := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [movedCut_apply hflat one_ne_zero hx, dilate_one, mul_one, height_morseSign_one,
        (hcut x hx).2]
    · rw [movedCut_of_notMem hx, hsame x hx]
  -- the tubes of half the width
  set T : Fin B.count → ℝ × ℂ → M := fun i p => B.tube i (p.1, η p.2)
  set i₀ := e (.inr ())
  have hT : IsTubeSystem {x | movedCut A.cut ψ a 1 x = 0} T :=
    hBcut ▸ isTubeSystem_comp hB.isTubeSystem η1 η2 η3
  have hTA : ∀ k (p : ℝ × ℂ), T (e (.inl k)) p = A.tube k (p.1, η p.2) := fun k p => by
    simp only [T, hkeep]
  have hAout : ∀ k (p : ℝ × ℂ), A.tube k (p.1, η p.2) ∉ ψ.source := fun k p hx =>
    disjoint_left.1 (hdis k) hx ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (η4 p.2)⟩, rfl⟩
  have hout : ∀ i, i ≠ i₀ → ∀ p, T i p ∉ ψ.source := fun i hi p => by
    obtain ⟨k | _, rfl⟩ := e.surjective i
    · exact hTA k p ▸ hAout k p
    · exact absurd rfl hi
  have hin : ∀ p, T i₀ p ∈ ψ.source ∧ ‖ψ (T i₀ p)‖ ≤ 46 := fun p =>
    ⟨(hnew _ _ (η4 p.2)).1, by linarith [(hnew p.1 _ (η4 p.2)).2.1]⟩
  -- the cut of the link becomes the regular function near the centre
  set Φ := ψ.transHomeomorph (flatCoord (n := 3) (morseSign 1))
  have hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hψ _ (contDiff_flatCoord _)
      (contDiff_flatCoord_symm _)
  have hΦ0 : ∀ x, Φ x 0 = flat (n := 3) (morseSign 1) (ψ x) := fun x => flatCoord_apply_zero _
  have hsymm : (flatCoord (n := 3) (morseSign 1)).symm 0 = 0 :=
    (flatCoord (n := 3) (morseSign 1)).symm_apply_eq.2 (flatCoord_zero _).symm
  have hcentre : Φ.symm 0 = ψ.symm 0 := congrArg ψ.symm hsymm
  have h0ψ : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ψ.target := ht (mem_closedBall_self (by norm_num))
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Φ.target := by
    show (flatCoord (n := 3) (morseSign 1)).symm 0 ∈ ψ.target
    rwa [hsymm]
  have hneg : ∀ x ∈ Φ.source, N.cut x < 0 ↔ Φ x 0 < 0 := fun x hx => by
    rw [← hlow, hflat x hx, hΦ0, ← smul_eq_mul, smul_neg_iff_of_pos_left ha]
  have hzero : ∀ x ∈ Φ.source, N.cut x = 0 ↔ Φ x 0 = 0 := fun x hx => by
    rw [← hlev, hflat x hx, hΦ0, mul_eq_zero, or_iff_right ha.ne']
  obtain ⟨κ, h₁, hκ, h₁s, h₁neg, h₁zero, h₁lin, h₁crit⟩ := exists_linear_cut N.contMDiff_cut hΦ h0
    hneg hzero ((isHandleCut N).not_isCriticalPoint _ ((hzero _ (Φ.map_target h0)).2 (by
      rw [Φ.right_inv h0]
      rfl)))
  rw [hcentre] at h₁lin
  -- the contracted birth
  obtain ⟨k, φ, hk, hk1, hφ, htφ, hφs, hφd, hφc⟩ := exists_contracted_chart hψ ht h₁lin
  have hμ : 0 < (9 * κ * k)⁻¹ := by positivity
  have hG : IsHandleCut fun x => (9 * κ * k)⁻¹ * h₁ x :=
    ((isHandleCut N).of_signs h₁s h₁crit).const_mul hμ
  set G : M → ℝ := fun x => (9 * κ * k)⁻¹ * h₁ x
  have hGflat : ∀ x ∈ φ.source, G x = birthFlat (φ x) / 9 := fun x hx => by
    have h2 : h₁ x = κ * Φ x 0 := (hφs hx).2
    simp only [G]
    rw [h2, hΦ0, ← flat_morseSign_one, hφd, flat_dilate, PiLp.zero_apply]
    field_simp
    ring
  obtain ⟨c, f, hc, htc, hcs, hfs, hf0, hfout, hfin, hfcrit, hf1, hf1'⟩ :=
    exists_born_path hG.contMDiff hφ htφ hGflat
  set G' := f (-(1 / 3))
  have hbirth : IsBirth (n := 3) G G' 1 (1 / 9) 0 φ := ⟨by norm_num, by norm_num, hφ, htφ,
    fun x hx => by rw [hGflat x hx, flat_morseSign_one]; ring,
    fun x hx => by rw [hf1 x hx, height_morseSign_one]; ring, hf1'⟩
  have hG' : IsHandleCut G' :=
    hG.of_isBirth hbirth (hfs.comp (contMDiff_const.prodMk contMDiff_id))
  have hGsign : ∀ x, (G x < 0 ↔ A.cut x < 0) ∧ (G x = 0 ↔ A.cut x = 0) := fun x =>
    ⟨(smul_neg_iff_of_pos_left (b := h₁ x) hμ).trans ((h₁neg x).trans (hlow x).symm),
      (mul_eq_zero.trans (or_iff_right hμ.ne')).trans ((h₁zero x).trans (hlev x).symm)⟩
  have hsign : ∀ x, (G' x < 0 ↔ movedCut A.cut ψ a k x < 0) ∧
      (G' x = 0 ↔ movedCut A.cut ψ a k x = 0) := fun x => by
    by_cases hx : x ∈ φ.source
    · rw [hf1 x hx, movedCut_apply hflat hk.ne' (hφs hx).1, ← hφd, height_morseSign_one,
        ← smul_eq_mul (a * k), smul_neg_iff_of_pos_left (mul_pos ha hk), smul_eq_zero,
        or_iff_right (mul_pos ha hk).ne', div_eq_zero_iff, or_iff_left (by norm_num)]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, Iff.rfl⟩
    · have h2 : movedCut A.cut ψ a k x = A.cut x := by
        by_cases hxψ : x ∈ ψ.source
        · have h3 : 128 < ‖φ x‖ := by
            by_contra! h4
            have h5 := φ.map_target (htφ (mem_closedBall_zero_iff.2 h4))
            have h6 : contract (n := 3) (morseSign 1) 0 k (φ x) = ψ x := by
              rw [hφd]
              exact (dilation (n := 3) (morseSign 1) 0 hk.ne').left_inv (ψ x)
            rw [hφc, h6, ψ.left_inv hxψ] at h5
            exact hx h5
          rw [movedCut_apply hflat hk.ne' hxψ, ← hφd, height_zero_eq_flat _ (by nlinarith), hφd,
            flat_dilate, hflat x hxψ, PiLp.zero_apply]
          field_simp
          ring
        · exact movedCut_of_notMem hxψ
      rw [hf1' x hx, h2]
      exact hGsign x
  -- the nodes after the birth
  have hT' := isTubeSystem_movedTubes (i₀ := i₀) hψ ht ha hflat hT hout hin hk hk1
  have hset : {x | G' x = 0} = {x | movedCut A.cut ψ a k x = 0} := Set.ext fun x => (hsign x).2
  set B₂ : Node M := ⟨movedCut A.cut ψ a k, B.count, movedTubes ψ T i₀ k⟩
  have hB₂ : Shows B₂ (linkOfCut hG' (isTubeFamily_of_isTubeSystem (hset ▸ hT'))) :=
    ⟨⟨(contMDiff_movedCut hψ ht hA.isRegular.contMDiff_cut (κ := fun _ => k) contDiff_const
      (fun _ => hk) fun _ => hk1).comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id),
      fun x hx => mfderiv_movedCut_ne_zero hψ ht hA.isRegular.contMDiff_cut ha hflat
        hA.isRegular.mfderiv_ne_zero hk hk1 hx, hT'⟩, Set.ext fun x => (hsign x).1.symm, hset.symm,
      Equiv.refl _, fun _ _ _ _ => rfl⟩
  -- the nodes before the birth
  set U : Fin A.count → ℝ × ℂ → M := fun i p => A.tube i (p.1, η p.2)
  have hU : IsTubeSystem {x | A.cut x = 0} U := isTubeSystem_comp hA.isRegular.isTubeSystem η1 η2 η3
  have hset₁ : {x | G x = 0} = {x | A.cut x = 0} := Set.ext fun x => (hGsign x).2
  have hA₁ : Shows ⟨A.cut, A.count, U⟩ (linkOfCut hG (isTubeFamily_of_isTubeSystem (hset₁ ▸ hU))) :=
    ⟨⟨hA.isRegular.contMDiff_cut, hA.isRegular.mfderiv_ne_zero, hU⟩,
      Set.ext fun x => (hGsign x).1.symm, hset₁.symm, Equiv.refl _, fun _ _ _ _ => rfl⟩
  refine ⟨_, _, B₂, (eqvGen_isIsotopy_iff hA hA₁).2
    (.rel _ _ (isProofIsotopy_halving hA.isRegular η1 η2 η3 η5)), ?_, hB₂,
      .symm _ _ (.trans _ _ _ (.rel _ _ (isProofIsotopy_halving hB η1 η2 η3 η5)) ?_)⟩
  · have hsub : c.symm '' closedBall 0 16 ⊆ ψ.source := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hcs]
      refine (hφs (φ.map_target (htφ (mem_closedBall_zero_iff.2 ?_)))).1
      have := mem_closedBall_zero_iff.1 hy
      rw [norm_smul]
      norm_num
      linarith
    refine ⟨(Equiv.optionEquivSumPUnit _).trans e, c, 10, 16, 1 / 3, 1 / 48, f, hc, by norm_num,
      htc, by norm_num, by norm_num,
      fun i t w hw => ⟨?_, fun hx => hAout i (t, w) (hsub hx)⟩, hfs, hf0, rfl, fun s _ => hfout s,
      fun s _ => hfin s, hfcrit, fun t w hw => ?_⟩
    · exact (congrFun (update_of_ne (e.injective.ne Sum.inl_ne_inr) _ T) (t, w)).trans
        (hTA i (t, w))
    · obtain ⟨-, h4, -, h6, h7⟩ := hnew t _ (η4 w)
      refine ⟨(3 : ℝ)⁻¹ • ψ (T i₀ (t, w)), mem_ball_zero_iff.2 ?_, ?_, ?_, ?_⟩
      · have : ‖ψ (T i₀ (t, w))‖ < 4 := h4
        rw [norm_smul]
        norm_num
        linarith
      · rw [hcs, smul_inv_smul₀ (by norm_num), hφc]
        show movedTubes ψ T i₀ k i₀ (t, w) = _
        rw [movedTubes, update_self]
      · have : ψ (T i₀ (t, w)) 2 = (η w).re / 8 := h6
        rw [PiLp.smul_apply, this, η5 w hw]
        simp
        ring
      · have : ψ (T i₀ (t, w)) 3 = (η w).im / 8 := h7
        rw [PiLp.smul_apply, this, η5 w hw]
        simp
        ring
  · rw [hBcut]
    exact eqvGen_isProofIsotopy_movedCut hψ ht hA.isRegular.contMDiff_cut ha hflat
      hA.isRegular.mfderiv_ne_zero hT hout hin hk hk1

/-- **A birth of the proof of a pair of indices one and two is the birth of a 1-handle and a
2-handle**, up to isotopies before and after. -/
theorem exists_published_isBirthOneTwo (hA : Shows A N) (hB : Shows B N') (h : A.IsBirthOneTwo B) :
    ∃ N₁ N₂, Relation.EqvGen IsIsotopy N N₁ ∧ N₁.IsBirthOneTwo N₂ ∧
      Relation.EqvGen IsIsotopy N₂ N' :=
  let ⟨N₁, N₂, _, h₁, h₂, h₃, h₄⟩ := exists_born_link hA hB.isRegular h
  ⟨N₁, N₂, h₁, h₂, (eqvGen_isIsotopy_iff h₃ hB).2 h₄⟩

end Links5.Cerf
