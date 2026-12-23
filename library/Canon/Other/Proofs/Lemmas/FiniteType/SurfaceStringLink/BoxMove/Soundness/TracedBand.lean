import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedWords
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockTrack

/-!
# A box in a traced tangle

Between two words some neighbouring strands of a traced braid are the slots of a box, which meets
nothing else of the tangle. A pure word put there is the tangle with its strands in the box.

## Main results

* `Canon.SlabTangle.exists_tracedBand`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Real (smoothTransition)
open Canon.BraidWord (strand strandX strandY box coordMap)
open Canon.SlicedTangle (shiftWord ofWord_shiftWord)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {p n k d : ℕ}

/-- A word shifted among straight strands has its tracks shifted. -/
theorem strandXY_shiftWord (hd : d + k ≤ n) (b : BraidWord k) (P : Fin n) (t : ℝ) :
    (∀ i : Fin k, (P : ℕ) = d + i →
        strandX (shiftWord d hd b) P t = (d : ℝ) + strandX b i t ∧
          strandY (shiftWord d hd b) P t = strandY b i t) ∧
      (¬(d ≤ (P : ℕ) ∧ (P : ℕ) < d + k) →
        strandX (shiftWord d hd b) P t = (P : ℝ) + 1 ∧ strandY (shiftWord d hd b) P t = 0) := by
  have h := BraidWord.track_shiftWord_point d hd b P t
  constructor
  · intro i hi
    rw [dif_pos (by omega), show (⟨(P : ℕ) - d, by omega⟩ : Fin k) = i from
      Fin.ext (show (P : ℕ) - d = i by omega)] at h
    simpa [BraidWord.track, StrandSystem.toBlock] using h
  · intro hP
    rw [dif_neg hP] at h
    simpa [BraidWord.track, StrandSystem.base] using h

/-- The box of `k` slots onto the band of the middle word, at the positions from `d` on. -/
private def blockBand (d : ℕ) : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun x := !₂[x 0 + d, x 1, (x 2 + 4) / 9]
  invFun x := !₂[x 0 - d, x 1, 9 * x 2 - 4]
  left_inv x := by
    ext i
    fin_cases i <;> simp
    ring
  right_inv x := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop).contMDiff
  contMDiff_invFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop).contMDiff

private lemma blockBand_apply (x : V) : blockBand d x = !₂[x 0 + d, x 1, (x 2 + 4) / 9] := rfl

/-- Between two words the strands from `d` on are the slots of a box, and a pure word there is
inserted in it. -/
theorem exists_tracedBand (hd : d + k ≤ n) (a c : BraidWord n) (f : ℕ → κ) :
    ∃ j : V → V, Skein.IsPositiveEmbedding (standardOrientation 3) j ∧
      MapsTo j (slotBox k) (slotBox p) ∧
      (∀ s, tracedPart p (a ++ c) f s ∩ j '' slotBox k = j '' ⋃ (q : Fin k)
        (_ : f (TracedBraid.strandPerm n (BraidGroup.ofWord a) (d + q)) ∈ s), slot q) ∧
      ∀ b : BraidWord k, BraidGroup.toPerm (BraidGroup.ofWord b) = 1 →
        ∃ Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox p, Ψ x = x) ∧ ∀ s,
          Ψ '' tracedPart p (a ++ shiftWord d hd b ++ c) f s =
            (tracedPart p (a ++ c) f s \ j '' slotBox k) ∪ j '' ⋃ (q : Fin k)
              (_ : f (TracedBraid.strandPerm n (BraidGroup.ofWord a) (d + q)) ∈ s),
              strand b q '' Icc (-1) 2 := by
  obtain ⟨g, hgs, hgd, hg0, hgl, hgr⟩ :=
    exists_lineShift (show (1 / 2 : ℝ) ≤ k + 1 / 2 by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ _)])
  set ξ : ℝ → ℝ := fun t => d + t + g t with hξ
  have hξs : ContDiff ℝ ∞ ξ := (contDiff_const.add contDiff_id).add hgs
  have hξd : ∀ t, HasDerivAt ξ (1 + deriv g t) t := fun t =>
    ((hasDerivAt_id t).const_add (d : ℝ)).add ((hgs.differentiable (by simp) t).hasDerivAt)
  have hξpos : ∀ t, 0 < deriv ξ t := fun t => by
    rw [(hξd t).deriv]
    linarith [(abs_le.1 (hgd t)).1]
  have hξm : StrictMono ξ := strictMono_of_deriv_pos hξpos
  have hξI : ∀ t ∈ Icc (0 : ℝ) (k + 1), ξ t ∈ Ioo (d : ℝ) (d + k + 1) := fun t ht => by
    refine ⟨lt_of_lt_of_le ?_ (hξm.monotone ht.1), (hξm.monotone ht.2).trans_lt ?_⟩
    · simp [hξ, hgl 0 (by norm_num)]
    · have := hgr ((k : ℝ) + 1) (by linarith)
      simp [hξ]
      linarith
  set μ : V → V := coordMap ξ fun z => (z + 4) / 9 with hμ
  have hμin : ∀ x : V, x 0 ∈ Icc (1 / 2 : ℝ) (k + 1 / 2) → μ x = blockBand d x := fun x hx => by
    ext i
    fin_cases i <;> simp [hμ, hξ, coordMap, blockBand_apply, hg0 _ hx, add_comm]
  have hμmem : ∀ {y : V}, y ∈ μ '' slotBox k →
      y 0 ∈ Ioo (d : ℝ) (d + k + 1) ∧ y 1 ∈ Icc (-1 : ℝ) 1 ∧ y 2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    rintro _ ⟨x, ⟨h0, h1, h2, h3⟩, rfl⟩
    simp [hμ, coordMap, h1.1, h1.2, (hξI _ h0).1, (hξI _ h0).2]
    constructor <;> linarith
  have hdk : (d : ℝ) + k ≤ n := by exact_mod_cast hd
  have hμbox : MapsTo μ (slotBox k) (slotBox n) := fun x hx => by
    obtain ⟨⟨a0, b0⟩, h1, h2, h3⟩ := hμmem (mem_image_of_mem μ hx)
    exact ⟨⟨by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ _)], by linarith⟩, h1, by linarith,
      by linarith⟩
  -- the band is a box of the retimed tracks
  obtain ⟨R, hR, hRs⟩ := exists_retime (isProfile_linear (a ++ ([] : BraidWord n) ++ c))
    (isProfile_blockProfile a [] c)
  have hR' : ∀ x ∉ box n, R.symm x = x := fun x hx => symm_eq_self hR hx
  obtain ⟨Φ, hΦout, hΦ, hΦfix⟩ := exists_traced p hR'
  set j : V → V := fun x => tracedChart p (R.symm (μ x)) with hj
  have hjim : ∀ S : Set V, j '' S = Φ '' (tracedChart p '' (μ '' S)) := fun S => by
    simp only [image_image, hΦ]
    rfl
  have hjpos : Skein.IsPositiveEmbedding (standardOrientation 3) j := by
    have he := isPositiveEmbedding_comp_support (isPositiveEmbedding_tracedChart p)
      (Φ := R.symm) (N := n) fun x hx => hR' x fun hb => hx (box_subset_slotBox hb)
    have hz : ContDiff ℝ ∞ fun z : ℝ => (z + 4) / 9 :=
      (contDiff_id.add contDiff_const).div_const _
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving
      (he.2.1.comp (BraidWord.contDiff_coordMap hξs hz).contMDiff)
      (he.1.injective.comp (BraidWord.coordMap_injective hξm.injective fun x y h => by
        simpa using h))
      (he.isOrientationPreserving.comp
        (BraidWord.isOrientationPreserving_coordMap hξs hz fun x => mul_pos (hξpos _) (by simp))
        (he.2.1.mdifferentiable (by simp))
        ((BraidWord.contDiff_coordMap hξs hz).contMDiff.mdifferentiable (by simp)))
  have hjbox : MapsTo j (slotBox k) (slotBox p) := fun x hx => mapsTo_tracedChart p n
    (mapsTo_support (S := slotBox n) (fun y hy => hR' y fun hb => hy (box_subset_slotBox hb))
      (hμbox hx))
  have hΦinj : Injective Φ := fun _ _ h => Φ.injective h
  set π : Fin k → Fin n := fun i => ⟨d + i, by omega⟩ with hπ
  set T : Fin n → ℝ → V := timedStrand (a ++ ([] : BraidWord n) ++ c) (blockProfile a [] c) with hT
  have hblock : ∀ (q : Fin n) z, z ∈ Icc (1 / 3 : ℝ) (2 / 3) → ∀ i, bottomPerm a q = π i →
      T q z = μ (slotLine i (9 * z - 4)) := fun q z hz i hi => by
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    rw [hT, timedStrand_block_band a [] c q hz, hμin _ (by
      simp [slotLine_eq]; constructor <;> linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)])]
    simp [timedStrand, bandHeight_apply, blockBand_apply, slotLine_eq, strandX, strandY, hi, hπ]
    ring
  have hpair : ∀ (q : Fin n) z, T q z ∈ μ '' slotBox k →
      z ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧ ∃ i, bottomPerm a q = π i := fun q z hm => by
    obtain ⟨⟨h0, h0'⟩, -, hz⟩ := hμmem hm
    rw [hT] at h0 h0'
    have hz' : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := by simpa [hT, timedStrand] using hz
    rw [timedStrand_block_band a [] c q hz'] at h0 h0'
    simp [timedStrand, bandHeight_apply, strandX] at h0 h0'
    have h1 : d < (bottomPerm a q : ℕ) + 1 := by exact_mod_cast h0
    have h2 : (bottomPerm a q : ℕ) + 1 < d + k + 1 := by exact_mod_cast (by linarith :
      ((bottomPerm a q : ℕ) : ℝ) + 1 < (d : ℝ) + k + 1)
    exact ⟨hz', ⟨(bottomPerm a q : ℕ) - d, by omega⟩,
      Fin.ext (show (bottomPerm a q : ℕ) = d + ((bottomPerm a q : ℕ) - d) by omega)⟩
  have hlabel : ∀ i, ((bottomPerm a).symm (π i) : ℕ) =
      TracedBraid.strandPerm n (BraidGroup.ofWord a) (d + i) := fun i => by
    rw [TracedBraid.strandPerm_apply _ (show d + (i : ℕ) < n by omega)]
    simp [bottomPerm, Equiv.Perm.inv_def, hπ]
  have hmidbox : μ '' slotBox k ⊆ {v : V | v 2 ∈ Ioo (0 : ℝ) 1} := fun y hy => by
    obtain ⟨-, -, h1, h2⟩ := hμmem hy
    exact ⟨by linarith, by linarith⟩
  have hpart : ∀ s, tracedPart p (a ++ c) f s = Φ '' (tracedChart p ''
      (⋃ (q : Fin n) (_ : f q ∈ s), T q '' Icc (0 : ℝ) 1) ∪
        tracedEnds p n f
          (fun q => f (TracedBraid.strandPerm n (BraidGroup.ofWord (a ++ c)) q)) s) :=
    fun s => by
    rw [tracedPart_eq, image_union, image_tracedEnds hΦfix]
    congr 1
    simp only [image_iUnion₂, image_image, hΦ]
    refine iUnion₂_congr fun q _ => image_congr fun z _ => ?_
    congr 1
    rw [← hRs, R.symm_apply_apply, ← strand_eq_timed]
    simp
  refine ⟨j, hjpos, hjbox, fun s => ?_, fun b hb => ?_⟩
  · rw [hpart, hjim, hjim, ← image_inter hΦinj]
    congr 1
    rw [union_inter_distrib_right, ← image_inter (injective_tracedChart p)]
    have hends : tracedEnds p n f (fun q => f (TracedBraid.strandPerm n
        (BraidGroup.ofWord (a ++ c)) q)) s ∩ tracedChart p '' (μ '' slotBox k) = ∅ :=
      eq_empty_of_forall_notMem fun x hx =>
        notMem_of_mem_tracedEnds hx.1 (image_mono hmidbox hx.2)
    rw [hends, union_empty]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_image]
    constructor
    · rintro ⟨⟨q, hq, z, -, rfl⟩, hm⟩
      obtain ⟨hz, i, hi⟩ := hpair q z hm
      refine ⟨_, ⟨i, ?_, mem_image_of_mem _ ?_⟩, (hblock q z hz i hi).symm⟩
      · rwa [← hlabel, ← hi, Equiv.symm_apply_apply]
      · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rintro ⟨_, ⟨i, hi, ζ, hζ, rfl⟩, rfl⟩
      refine ⟨⟨(bottomPerm a).symm (π i), by rwa [hlabel], (ζ + 4) / 9,
        ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, ?_⟩, _, slotLine_mem_slotBox i hζ, rfl⟩
      rw [hblock _ _ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩ i (Equiv.apply_symm_apply _ _)]
      ring_nf
  -- the word in the band
  set w : BraidWord n := shiftWord d hd b with hw
  have hperm : BraidGroup.toPerm (BraidGroup.ofWord w) = 1 := by
    rw [hw, ofWord_shiftWord, BraidWord.toPerm_shift_eq_one _ _ hb]
  obtain ⟨Rb, hRb, hRbs⟩ := exists_retime (w := b)
    (φ := fun ζ => b.length * smoothTransition (1 - ζ))
    { contDiff := contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
      bottom := fun z hz => by simp [smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - z)]
      top := fun z hz => by simp [smoothTransition.zero_of_nonpos (by linarith : 1 - z ≤ 0)] }
    (isProfile_linear b)
  set G := conjugate (blockBand d) Rb with hG
  have hGsupp : ∀ x ∉ box n, G x = x := fun x hx => conjugate_eq_self _ hRb (by
    rintro ⟨y, ⟨⟨h0, h0'⟩, h1, h2, h2'⟩, rfl⟩
    refine hx ⟨?_, ?_, ?_⟩ <;>
      simp [blockBand_apply, h1.1, h1.2] <;> constructor <;>
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ _)])
  have hGfix : ∀ x : V, x 2 ∉ Icc (1 / 3 : ℝ) (2 / 3) ∨ x 0 ∉ Ioo (d : ℝ) (d + k + 1) →
      G x = x := fun x hx => by
    have e : Rb ((blockBand d).symm x) = (blockBand d).symm x := by
      have hs : (blockBand d).symm x = !₂[x 0 - d, x 1, 9 * x 2 - 4] := rfl
      rcases hx with h | h
      · refine eq_self_of_coord Rb.continuous hRb 2 (fun z hz => hz.2.2) fun hh => h ?_
        simp [hs] at hh
        constructor <;> linarith [hh.1, hh.2]
      · refine eq_self_of_coord Rb.continuous hRb 0 (fun z hz => hz.1) fun hh => h ?_
        simp [hs] at hh
        constructor <;> linarith [hh.1, hh.2]
    simp [hG, conjugate, e]
  obtain ⟨Rv, hRv, hRvs⟩ := exists_retime (isProfile_linear (a ++ w ++ c))
    (isProfile_blockProfile a w c)
  obtain ⟨Φv, hΦvout, hΦv, hΦvfix⟩ := exists_traced p hRv
  obtain ⟨ΦG, hΦGout, hΦG, hΦGfix⟩ := exists_traced p hGsupp
  set Tv : Fin n → ℝ → V := timedStrand (a ++ w ++ c) (blockProfile a w c)
  have hcase : ∀ (q : Fin n) z,
      (∀ i, bottomPerm a q = π i → z ∈ Icc (1 / 3 : ℝ) (2 / 3) →
        G (Tv q z) = μ (strand b i (9 * z - 4))) ∧
      ((z ∉ Icc (1 / 3 : ℝ) (2 / 3) ∨ ∀ i, bottomPerm a q ≠ π i) → G (Tv q z) = T q z) :=
    fun q z => by
    refine ⟨fun i hi hz => ?_, fun h => ?_⟩
    · have hk := ((strandXY_shiftWord hd b (bottomPerm a q)
        (b.length * smoothTransition (1 - (9 * z - 4)))).1 i (by rw [hi]))
      have hlen : w.length = b.length := by simp [hw, SlicedTangle.shiftWord]
      have e : Tv q z = blockBand d
          (timedStrand b (fun ζ => b.length * smoothTransition (1 - ζ)) i (9 * z - 4)) := by
        simp only [Tv]
        rw [timedStrand_block_band a w c q hz]
        simp only [timedStrand, bandHeight_apply, blockBand_apply, hlen]
        simp [hk.1, hk.2, hw, add_comm]
      obtain ⟨⟨h1, h2⟩, -⟩ := BraidWord.strand_mem_box b i (b.length * (1 - (9 * z - 4)))
      rw [e, hG, conjugate_apply, hRbs, ← strand_eq_timed, hμin _ (by
        simp [strand]
        constructor <;> linarith)]
    · by_cases hz : z ∈ Icc (1 / 3 : ℝ) (2 / 3)
      · have hi : ∀ i, bottomPerm a q ≠ π i := h.resolve_left (not_not_intro hz)
        set P := bottomPerm a q
        have hout : ¬(d ≤ (P : ℕ) ∧ (P : ℕ) < d + k) := fun hP =>
          hi ⟨(P : ℕ) - d, by omega⟩ (Fin.ext (show (P : ℕ) = d + ((P : ℕ) - d) by omega))
        have hk := (strandXY_shiftWord hd b P
          (w.length * smoothTransition (1 - (9 * z - 4)))).2 hout
        have e : Tv q z = T q z := by
          simp only [Tv, hT]
          rw [timedStrand_block_band a w c q hz, timedStrand_block_band a [] c q hz]
          simp only [timedStrand, bandHeight_apply, hw] at hk ⊢
          simp [hk.1, hk.2, strandX, strandY, P]
        rw [e, hT, timedStrand_block_band a [] c q hz]
        refine hGfix _ (Or.inr ?_)
        simp [timedStrand, bandHeight_apply, strandX]
        intro h0
        have h0' : d < (P : ℕ) + 1 := by exact_mod_cast h0
        have : d + k ≤ (P : ℕ) := by omega
        exact_mod_cast this
      · have e : Tv q z = T q z := by
          simp only [mem_Icc, not_and_or, not_le] at hz
          have hbw : bottomPerm w = bottomPerm ([] : BraidWord n) := by
            rw [bottomPerm, bottomPerm, hperm]
            simp [BraidGroup.ofWord]
          rcases hz with hz | hz
          · simp only [Tv, hT]
            rw [timedStrand_block_bottom a w c q (by linarith),
              timedStrand_block_bottom a [] c q (by linarith), hbw]
          · simp only [Tv, hT]
            rw [timedStrand_block_top a w c q (by linarith),
              timedStrand_block_top a [] c q (by linarith)]
        rw [e]
        exact hGfix _ (Or.inl (by simpa [hT, timedStrand] using hz))
  refine ⟨(Φv.trans ΦG).trans Φ, fun x hx => trans_eq_self
    (fun y hy => trans_eq_self hΦvout hΦGout hy) hΦout hx, fun s => ?_⟩
  have hperms : BraidGroup.toPerm (BraidGroup.ofWord (a ++ w ++ c)) =
      BraidGroup.toPerm (BraidGroup.ofWord (a ++ c)) := by
    simp [BraidGroup.ofWord_append, hperm]
  have hsp : ∀ q : Fin n, TracedBraid.strandPerm n (BraidGroup.ofWord (a ++ w ++ c)) q =
      TracedBraid.strandPerm n (BraidGroup.ofWord (a ++ c)) q := fun q => by
    rw [TracedBraid.strandPerm_apply _ q.isLt, TracedBraid.strandPerm_apply _ q.isLt, hperms]
  have hends : tracedEnds p n f (fun q => f (TracedBraid.strandPerm n
        (BraidGroup.ofWord (a ++ w ++ c)) q)) s =
      tracedEnds p n f
        (fun q => f (TracedBraid.strandPerm n (BraidGroup.ofWord (a ++ c)) q)) s := by
    simp only [tracedEnds, hsp]
  rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, image_comp, image_comp, tracedPart_eq,
    image_union, image_union, image_union, image_tracedEnds hΦvfix, image_tracedEnds hΦGfix,
    hends, hpart, hjim, hjim, ← image_sdiff hΦinj, ← image_union Φ, ← image_union Φ]
  congr 1
  rw [union_sdiff_distrib, ← image_sdiff (injective_tracedChart p)]
  have hd' : ∀ g', tracedEnds p n f g' s \ tracedChart p '' (μ '' slotBox k) =
      tracedEnds p n f g' s := fun g' => sdiff_eq_left.2 (disjoint_left.2 fun x hx hx' =>
    notMem_of_mem_tracedEnds hx (image_mono hmidbox hx'))
  rw [hd', union_right_comm, ← image_union]
  congr 1
  simp only [image_iUnion₂, image_image, hΦv, hΦG]
  rw [iUnion₂_congr fun i _ => (image_image (tracedChart p)
      (fun z => G (Rv (strand (a ++ w ++ c) i z))) _).symm, ← image_iUnion₂]
  congr 1
  simp only [strand_eq_timed, hRvs]
  ext x
  simp only [mem_union, mem_sdiff, mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨q, hq, z, hz01, rfl⟩
    by_cases h : z ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧ ∃ i, bottomPerm a q = π i
    · obtain ⟨hz, i, hi⟩ := h
      refine Or.inr ⟨i, ?_, 9 * z - 4, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        by rw [← strand_eq_timed]; exact ((hcase q z).1 i hi hz).symm⟩
      rwa [← hlabel, ← hi, Equiv.symm_apply_apply]
    · rw [not_and_or, not_exists] at h
      rw [(hcase q z).2 h]
      refine Or.inl ⟨⟨q, hq, z, hz01, rfl⟩, fun hm => ?_⟩
      obtain ⟨hz, i, hi⟩ := hpair q z hm
      exact h.elim (fun h => h hz) fun h => h i hi
  · rintro (⟨⟨q, hq, z, hz01, rfl⟩, hm⟩ | ⟨i, hi, ζ, hζ, rfl⟩)
    · refine ⟨q, hq, z, hz01, (hcase q z).2 ?_⟩
      rw [← not_exists, ← not_and_or]
      rintro ⟨hz, i, hi⟩
      exact hm ⟨_, slotLine_mem_slotBox i (z := 9 * z - 4) ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        (hblock q z hz i hi).symm⟩
    · refine ⟨(bottomPerm a).symm (π i), by rwa [hlabel], (ζ + 4) / 9,
        ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, ?_⟩
      rw [(hcase _ _).1 i (Equiv.apply_symm_apply _ _) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩,
        ← strand_eq_timed]
      ring_nf

end Canon.SlabTangle
