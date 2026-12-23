import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.KinkArc
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedKink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedWords

/-!
# Stabilising a traced braid keeps its tangle

A new last position with one crossing between two braids adds a kink to the tangle of a traced
braid. The kink lies on the smallest loops, clear of the rest of the tangle, so a diffeomorphism
supported there straightens it.

## Main results

* `Canon.SlabTangle.tracedCarries_stab`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function
open Real (smoothTransition arctan)
open Canon.BraidWord (strand box strandX strandY)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {p n : ℕ}

/-! ### The words -/

/-- A word read on one more strand. -/
private def widenWord (a : BraidWord n) : BraidWord (n + 1) :=
  a.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)

private theorem ofWord_widenWord (a : BraidWord n) :
    BraidGroup.ofWord (widenWord a) = TracedBraid.widen (BraidGroup.ofWord a) :=
  BraidGroup.ofWord_map_inclusion n.le_succ a
    (fun i => ⟨i, by have := i.isLt; omega⟩) fun _ => rfl

private theorem length_widenWord (a : BraidWord n) : (widenWord a).length = a.length :=
  List.length_map _

private theorem widenWord_castSucc (a : BraidWord n) (q : Fin n) :
    bottomPerm (widenWord a) q.castSucc = (bottomPerm a q).castSucc ∧
      ∀ φ z, timedStrand (widenWord a) φ q.castSucc z = timedStrand a φ q z := by
  obtain ⟨hb, hc⟩ := (BraidWord.Layer.coord_widen n.le_succ a).1 q
  have e : BraidWord.Layer.widen n.le_succ a = BraidWord.Layer.ofWord (widenWord a) := rfl
  rw [e] at hb hc
  refine ⟨by rw [← bottom_ofWord, ← bottom_ofWord]; exact hb, fun φ z => ?_⟩
  simp only [timedStrand, ← BraidWord.Layer.x_ofWord, ← BraidWord.Layer.y_ofWord]
  rw [show q.castSucc = q.castLE n.le_succ from rfl, (hc _).1, (hc _).2]

private theorem widenWord_last (a : BraidWord n) :
    bottomPerm (widenWord a) (Fin.last n) = Fin.last n ∧
      ∀ φ z, timedStrand (widenWord a) φ (Fin.last n) z = !₂[(n : ℝ) + 1, 0, z] := by
  obtain ⟨hb, hc⟩ := (BraidWord.Layer.coord_widen n.le_succ a).2 (Fin.last n) (by simp)
  have e : BraidWord.Layer.widen n.le_succ a = BraidWord.Layer.ofWord (widenWord a) := rfl
  rw [e] at hb hc
  refine ⟨by rw [← bottom_ofWord]; exact hb, fun φ z => ?_⟩
  simp only [timedStrand, ← BraidWord.Layer.x_ofWord, ← BraidWord.Layer.y_ofWord]
  rw [(hc _).1, (hc _).2]
  simp

/-- The word of the crossing between position `n` and the new one. -/
private def crossing (hn : 0 < n) (o : Bool) : BraidWord (n + 1) := [(⟨n - 1, by omega⟩, o)]

private theorem ofWord_crossing (hn : 0 < n) (o : Bool) :
    BraidGroup.ofWord (crossing hn o) = TracedBraid.letter (n + 1) (n - 1) o := by
  cases o <;> simp [crossing, BraidGroup.ofWord, TracedBraid.letter,
    TracedBraid.gen_of_lt (show n - 1 + 1 < n + 1 by omega)]

private theorem left_crossing (hn : 0 < n) :
    BraidGroup.left (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)) =
      (⟨n - 1, by omega⟩ : Fin n).castSucc :=
  rfl

private theorem right_crossing (hn : 0 < n) :
    BraidGroup.right (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)) = Fin.last n :=
  Fin.ext (by simp [BraidGroup.right]; omega)

private theorem bottomPerm_crossing (hn : 0 < n) (o : Bool) :
    bottomPerm (crossing hn o) =
      Equiv.swap (⟨n - 1, by omega⟩ : Fin n).castSucc (Fin.last n) := by
  rw [← left_crossing hn, ← right_crossing hn]
  cases o <;>
    simp [bottomPerm, crossing, BraidGroup.ofWord, BraidGroup.toPerm_σ, Equiv.Perm.inv_def]

/-- The strands of a word between two others, at the profile of the three bands. -/
private abbrev banded {N : ℕ} (a v b : BraidWord N) : Fin N → ℝ → V :=
  timedStrand (a ++ v ++ b) (blockProfile a v b)

private theorem banded_two {N : ℕ} (a v b : BraidWord N) (q : Fin N) (z : ℝ) :
    banded a v b q z 2 = z := by
  simp [banded, timedStrand]

private theorem banded_middle (a b : BraidWord n) (q : Fin n) {z : ℝ}
    (hz : z ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    banded a [] b q z = !₂[(bottomPerm a q : ℝ) + 1, 0, z] := by
  rw [banded, timedStrand_block_band a [] b q hz]
  ext i
  fin_cases i <;> simp [bandHeight_apply, timedStrand, strandX, strandY]

private theorem banded_top (hn : 0 < n) (o : Bool) (a b : BraidWord n) (q : Fin n) {z : ℝ}
    (hz : 5 / 9 ≤ z) :
    banded (widenWord a) (crossing hn o) (widenWord b) q.castSucc z = banded a [] b q z := by
  rw [banded, banded, timedStrand_block_top _ _ _ _ hz, timedStrand_block_top _ _ _ _ hz,
    length_widenWord, (widenWord_castSucc a q).2]

private theorem banded_bottom (hn : 0 < n) (o : Bool) (a b : BraidWord n) (q : Fin (n + 1)) {z : ℝ}
    (hz : z ≤ 4 / 9) {x : Fin n}
    (hx : Equiv.swap (⟨n - 1, by omega⟩ : Fin n).castSucc (Fin.last n)
      (bottomPerm (widenWord a) q) = x.castSucc) :
    banded (widenWord a) (crossing hn o) (widenWord b) q z =
      banded a [] b ((bottomPerm a).symm x) z := by
  rw [banded, banded, timedStrand_block_bottom _ _ _ _ hz, timedStrand_block_bottom _ _ _ _ hz,
    bottomPerm_crossing, hx, length_widenWord, (widenWord_castSucc b x).2]
  simp [bottomPerm]

/-- A position away from the crossing keeps its strand. -/
private theorem banded_other (hn : 0 < n) (o : Bool) (a b : BraidWord n) (q : Fin n) (z : ℝ)
    (hq : bottomPerm a q ≠ ⟨n - 1, by omega⟩) :
    banded (widenWord a) (crossing hn o) (widenWord b) q.castSucc z = banded a [] b q z := by
  have hne : ((bottomPerm a q).castSucc : Fin (n + 1)) ≠ (⟨n - 1, by omega⟩ : Fin n).castSucc :=
    fun h => hq (Fin.castSucc_injective _ h)
  rcases le_or_gt z (4 / 9) with h₁ | h₁
  · rw [banded_bottom hn o a b q.castSucc h₁ (x := bottomPerm a q)]
    · simp
    · rw [(widenWord_castSucc a q).1, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _)]
  rcases le_or_gt (5 / 9) z with h₂ | h₂
  · exact banded_top hn o a b q h₂
  have hm : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨by linarith, by linarith⟩
  have hne' : ((bottomPerm a q).castSucc : Fin (n + 1)) ≠ ⟨n - 1, by omega⟩ := hne
  rw [banded_middle a b q hm, banded, timedStrand_block_band _ _ _ _ hm, (widenWord_castSucc a q).1]
  ext i
  fin_cases i <;>
    simp [bandHeight_apply, timedStrand, crossing, strandX, strandY, left_crossing hn,
      right_crossing hn, Equiv.swap_apply_of_ne_of_ne hne' (Fin.castSucc_ne_last _), hne',
      Fin.castSucc_ne_last]

/-- The strand from position `n` runs through the crossing and on at the new position. -/
private theorem banded_first (hn : 0 < n) (o : Bool) (a b : BraidWord n) (q : Fin n) {z : ℝ}
    (hz : z ≤ 2 / 3) (hq : bottomPerm a q = ⟨n - 1, by omega⟩) :
    banded (widenWord a) (crossing hn o) (widenWord b) q.castSucc z =
      !₂[(n : ℝ) + crossShift z, (if o then 1 else -1) * crossDepth z, z] := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : n - 1 + 1 = n := by omega
    exact_mod_cast this
  rcases le_or_gt z (4 / 9) with h | h
  · rw [banded, timedStrand_block_bottom _ _ _ _ h, bottomPerm_crossing,
      (widenWord_castSucc a q).1, hq, Equiv.swap_apply_left, (widenWord_last b).2,
      crossShift_of_le h, crossDepth_of_notMem fun hm => absurd hm.1 (not_lt.2 h)]
    simp
  have hm : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨by linarith, hz⟩
  rw [banded, timedStrand_block_band _ _ _ _ hm, (widenWord_castSucc a q).1, hq]
  ext i
  fin_cases i <;>
    simp [bandHeight_apply, timedStrand, crossing, strandX, strandY, left_crossing hn,
      right_crossing hn, Equiv.swap_apply_left, crossShift, crossDepth,
      show 1 - (9 * z - 4) = 5 - 9 * z by ring]
  linear_combination (1 - smoothTransition (smoothTransition (5 - 9 * z))) * hcast

/-- The strand from the new position runs through the crossing the other way. -/
private theorem banded_second (hn : 0 < n) (o : Bool) (a b : BraidWord n) {z : ℝ}
    (hz : 1 / 3 ≤ z) :
    banded (widenWord a) (crossing hn o) (widenWord b) (Fin.last n) z =
      !₂[(n : ℝ) + 1 - crossShift z, -((if o then 1 else -1) * crossDepth z), z] := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : n - 1 + 1 = n := by omega
    exact_mod_cast this
  rcases le_or_gt (5 / 9) z with h | h
  · rw [banded, timedStrand_block_top _ _ _ _ h, (widenWord_last a).2, crossShift_of_ge h,
      crossDepth_of_notMem fun hm => absurd hm.2 (not_lt.2 h)]
    simp
  have hm : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨hz, by linarith⟩
  have hne : Fin.last n ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [banded, timedStrand_block_band _ _ _ _ hm, (widenWord_last a).1]
  ext i
  fin_cases i <;>
    simp [bandHeight_apply, timedStrand, crossing, strandX, strandY, left_crossing hn,
      right_crossing hn, Equiv.swap_apply_right, crossShift, crossDepth, hne,
      show 1 - (9 * z - 4) = 5 - 9 * z by ring]
  · linear_combination smoothTransition (smoothTransition (5 - 9 * z)) * hcast
  · cases o <;> simp

private theorem banded_mem (a b : BraidWord n) (q : Fin n) (z : ℝ) :
    banded a [] b q z 0 ≤ n := by
  simpa [banded, timedStrand] using
    ((BraidWord.strand_mem_box (a ++ b) q (blockProfile a [] b z)).1.2)

private theorem exists_to_banded (p : ℕ) {N : ℕ} (a v b : BraidWord N) (f : ℕ → κ) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox p, Φ x = x) ∧ ∀ s,
      Φ '' tracedPart p (a ++ v ++ b) f s =
        tracedChart p '' (⋃ (q : Fin N) (_ : f q ∈ s), banded a v b q '' Icc (0 : ℝ) 1) ∪
        tracedEnds p N f
          (fun q => f (TracedBraid.strandPerm N (BraidGroup.ofWord (a ++ v ++ b)) q)) s := by
  obtain ⟨D, hD, hDs⟩ :=
    exists_retime (isProfile_linear (a ++ v ++ b)) (isProfile_blockProfile a v b)
  obtain ⟨Φ, hout, hΦ, hfix⟩ := exists_traced p hD
  refine ⟨Φ, hout, fun s => ?_⟩
  rw [tracedPart_eq, image_union, image_tracedEnds hfix]
  congr 1
  simp only [image_iUnion₂, image_image, hΦ, strand_eq_timed, hDs]

/-! ### The pieces of the kink -/

private theorem continuous_sectorAngle (p : ℕ) : Continuous (sectorAngle p) :=
  continuous_const.sub (Real.continuous_arctan.comp (by fun_prop))

private theorem image_sectorAngle (p : ℕ) {s t : ℝ} (h : s ≤ t) :
    sectorAngle p '' Icc s t = Icc (sectorAngle p t) (sectorAngle p s) :=
  (continuous_sectorAngle p).continuousOn.image_Icc_of_antitoneOn h
    ((sectorAngle_strictAnti p).antitone.antitoneOn _)

/-- A loop outside the sector is an interval of angles. -/
theorem returnLoop_eq (p j : ℕ) :
    returnLoop p j = loopPoint p (tracedRadius p ((j : ℝ) + 1)) ''
      Icc (sectorAngle p 0) (sectorAngle p 1 + 2 * π) := by
  have h10 : sectorAngle p 1 < sectorAngle p 0 := sectorAngle_strictAnti p one_pos
  have hπ := Real.two_pi_pos
  have hr := tracedRadius_pos (p := p) ((j : ℝ) + 1)
  ext x
  constructor
  · rintro ⟨⟨θ₀, -, rfl⟩, hx⟩
    set θ := toIcoMod hπ (sectorAngle p 0) θ₀ with hθdef
    have hθ := toIcoMod_mem_Ico hπ (sectorAngle p 0) θ₀
    have he : θ₀ = θ + (toIcoDiv hπ (sectorAngle p 0) θ₀ : ℤ) * (2 * π) := by
      have := toIcoMod_add_toIcoDiv_zsmul hπ (sectorAngle p 0) θ₀
      rw [zsmul_eq_mul] at this
      exact this.symm
    have hpt : loopPoint p (tracedRadius p ((j : ℝ) + 1)) θ₀ =
        loopPoint p (tracedRadius p ((j : ℝ) + 1)) θ := by
      rw [loopPoint_eq_sectorPoint, loopPoint_eq_sectorPoint, he, sectorPoint_add_turns]
    refine ⟨θ, ⟨hθ.1, ?_⟩, hpt.symm⟩
    by_contra hlt
    rw [not_le] at hlt
    have hm : θ - 2 * π ∈ sectorAngle p '' Icc (0 : ℝ) 1 := by
      rw [image_sectorAngle p zero_le_one]
      exact ⟨by linarith, by linarith [hθ.2]⟩
    obtain ⟨z, hz, hze⟩ := hm
    have hz' : z ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
      · rintro rfl
        linarith [hθ.2]
      · rintro rfl
        linarith
    refine hx ⟨!₂[(j : ℝ) + 1, 0, z], by simpa using hz', ?_⟩
    rw [tracedChart_eq_sectorPoint hz, hze, hpt, loopPoint_eq_sectorPoint,
      show θ - 2 * π = θ + (-1 : ℤ) * (2 * π) by push_cast; ring, sectorPoint_add_turns]
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨⟨θ, trivial, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    rw [tracedChart_apply (Ioo_subset_Icc_self hy), loopPoint_eq_sectorPoint] at he
    obtain ⟨-, k, hk⟩ := sectorPoint_inj (tracedRadius_pos _) hr
      (congrArg (fun v : V => v 0) he) (congrArg (fun v : V => v 2) he)
    have ha := sectorAngle_strictAnti p hy.1
    have hb := sectorAngle_strictAnti p hy.2
    have hk0 : (0 : ℝ) < k := by nlinarith [hθ.1]
    have hk1 : (k : ℝ) < 1 := by nlinarith [hθ.2]
    norm_cast at hk0 hk1
    omega

/-- The kink is the two passes through the crossing and the new loop. -/
private theorem kink_eq (p n : ℕ) (o : Bool) :
    kinkPoint p n o '' Icc (π - arctan (5 / 4 * windowSlope p))
        (3 * π + arctan (5 / 4 * windowSlope p)) =
      tracedChart p ''
          ((fun z => !₂[(n : ℝ) + crossShift z, (if o then 1 else -1) * crossDepth z, z]) ''
            Icc 0 (21 / 32)) ∪
        tracedChart p ''
          ((fun z => !₂[(n : ℝ) + 1 - crossShift z, -((if o then 1 else -1) * crossDepth z), z]) ''
            Icc (11 / 32) 1) ∪
        returnLoop p n := by
  have hc : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
  have ha := arctan_windowSlope_lt p
  have ha0 := Real.arctan_pos.2 (windowSlope_pos p)
  have hπ := Real.pi_gt_three
  have htop : sectorAngle p (21 / 32) = π - arctan (5 / 4 * windowSlope p) := by
    rw [sectorAngle, windowSlope]
    congr 2
    field_simp
    ring
  have hbot : sectorAngle p (11 / 32) + 2 * π = 3 * π + arctan (5 / 4 * windowSlope p) := by
    rw [sectorAngle, windowSlope, show ((11 : ℝ) / 32 - 1 / 2) / (6 * ((p : ℝ) + 1)) =
      -(5 / 4 * (1 / (8 * (6 * ((p : ℝ) + 1))))) by field_simp; ring, Real.arctan_neg]
    ring
  have hA0 : π + arctan (windowSlope p) ≤ sectorAngle p 0 := by
    rw [sectorAngle, show ((0 : ℝ) - 1 / 2) / (6 * ((p : ℝ) + 1)) =
      -(4 * windowSlope p) by rw [windowSlope]; field_simp; ring, Real.arctan_neg]
    linarith [Real.arctan_mono (show windowSlope p ≤ 4 * windowSlope p by
      linarith [windowSlope_pos p])]
  have hA1 : sectorAngle p 1 + 2 * π ≤ 3 * π - arctan (windowSlope p) := by
    rw [sectorAngle, show ((1 : ℝ) - 1 / 2) / (6 * ((p : ℝ) + 1)) = 4 * windowSlope p by
      rw [windowSlope]; field_simp; ring]
    linarith [Real.arctan_mono (show windowSlope p ≤ 4 * windowSlope p by
      linarith [windowSlope_pos p])]
  have hanti := (sectorAngle_strictAnti p).antitone
  have h0hi : sectorAngle p (21 / 32) ≤ sectorAngle p 0 := hanti (by norm_num)
  have hlo1 : sectorAngle p 1 + 2 * π ≤ sectorAngle p (11 / 32) + 2 * π := by
    linarith [hanti (show (11 / 32 : ℝ) ≤ 1 by norm_num)]
  have h01 : sectorAngle p 0 ≤ sectorAngle p 1 + 2 * π := by
    have := Real.arctan_lt_pi_div_two ((1 - 1 / 2) / (6 * ((p : ℝ) + 1)))
    have := Real.neg_pi_div_two_lt_arctan ((0 - 1 / 2) / (6 * ((p : ℝ) + 1)))
    simp only [sectorAngle]
    linarith
  rw [← htop, ← hbot, ← Icc_union_Icc_eq_Icc (h0hi.trans h01) hlo1,
    ← Icc_union_Icc_eq_Icc h0hi h01, image_union, image_union, union_right_comm]
  congr 1
  · congr 1
    · rw [← image_sectorAngle p (by norm_num), image_image, image_image]
      refine image_congr fun z hz => ?_
      have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
      obtain ⟨h1, h2⟩ := kinkPoint_first (o := o) (p := p) (θ := sectorAngle p z) (by
        linarith [hanti hz.1, Real.neg_pi_div_two_lt_arctan ((0 - 1 / 2) / (6 * ((p : ℝ) + 1))),
          show sectorAngle p 0 = π - arctan ((0 - 1 / 2) / (6 * ((p : ℝ) + 1))) from rfl])
      rw [kinkPoint, h1, h2, passHeight_sectorAngle hz', tracedChart_eq_sectorPoint hz']
    · rw [← image_add_const_Icc, ← image_sectorAngle p (by norm_num), image_image, image_image,
        image_image]
      refine image_congr fun z hz => ?_
      have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
      obtain ⟨h1, h2⟩ := kinkPoint_second (o := o) (p := p) (θ := sectorAngle p z + 2 * π) (by
        linarith [hanti hz.2, Real.arctan_lt_pi_div_two ((1 - 1 / 2) / (6 * ((p : ℝ) + 1))),
          show sectorAngle p 1 = π - arctan ((1 - 1 / 2) / (6 * ((p : ℝ) + 1))) from rfl])
      rw [add_sub_cancel_right] at h1 h2
      rw [kinkPoint, h1, h2, passHeight_sectorAngle hz',
        show sectorAngle p z + 2 * π = sectorAngle p z + (1 : ℤ) * (2 * π) by simp,
        sectorPoint_add_turns, tracedChart_eq_sectorPoint hz', add_sub_assoc]
  · rw [returnLoop_eq]
    refine image_congr fun θ hθ => ?_
    obtain ⟨h1, h2⟩ := kinkPoint_middle (o := o) (hA0.trans hθ.1) (hθ.2.trans hA1)
    rw [kinkPoint, h1, h2, loopPoint_eq_sectorPoint]

/-! ### What stays clear of the kink -/

/-- The part of the plane that the motion of the kink may use. -/
private def nearKink (p n : ℕ) : Set V :=
  {x | -tracedRadius p n ≤ x 0 - ((p : ℝ) + 1 / 2) ∧
    x 0 - ((p : ℝ) + 1 / 2) ≤ 2 / 5 * tracedRadius p n ∧
    |x 2 - 1 / 2| ≤ tracedRadius p n / 2 ∧
    |x 2 - 1 / 2| ≤ tracedRadius p n / 10 + (x 0 - kinkLine p n) ∧
    (x 0 = kinkLine p n → |x 2 - 1 / 2| ≤ 9 / 8 * windowSlope p * tracedRadius p n)}

/-- A loop meets the region only on its vertical part. -/
private theorem loopPoint_left {r θ : ℝ} (hr : 0 < r)
    (h₁ : -r ≤ r * (loopShape θ * Real.cos θ))
    (h₂ : r * (loopShape θ * Real.cos θ) ≤ 2 / 5 * r)
    (h₃ : |r * (loopShape θ * Real.sin θ)| ≤ r / 2)
    (h₄ : |r * (loopShape θ * Real.sin θ)| ≤ r / 10 + (r * (loopShape θ * Real.cos θ) + r)) :
    loopShape θ * Real.cos θ = -1 := by
  set x := loopShape θ * Real.cos θ with hx
  set w := loopShape θ * Real.sin θ with hw
  rw [abs_mul, abs_of_pos hr] at h₃ h₄
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 2 / 5 := by nlinarith
  have hw3 : |w| ≤ 1 / 2 := by nlinarith
  have hw4 : |w| ≤ 1 / 10 + (x + 1) := by nlinarith
  have hS := one_le_loopShape θ
  have hsum : 1 ≤ x ^ 2 + w ^ 2 := by
    have : x ^ 2 + w ^ 2 = loopShape θ ^ 2 := by
      simp only [x, w, mul_pow]
      rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    nlinarith
  have hx5 : x < -(4 / 5) := by
    by_contra hle
    have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs w, abs_nonneg w]
    nlinarith
  have hsin : |Real.sin θ| ≤ 3 / 10 := by
    have : loopShape θ * |Real.sin θ| = |w| := by
      rw [hw, abs_mul, abs_of_pos (loopShape_pos θ)]
    nlinarith [abs_nonneg (Real.sin θ)]
  have hcos : Real.cos θ < 0 := by
    by_contra hle
    nlinarith [mul_nonneg (loopShape_pos θ).le (not_lt.1 hle)]
  have h9 : 9 / 10 ≤ -Real.cos θ := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ), abs_nonneg (Real.sin θ)]
  rw [hx, loopShape_of_le h9, inv_neg, neg_mul, inv_mul_cancel₀ hcos.ne]

private theorem eq_of_mem_nearKink {x : V} (hx : x ∈ nearKink p n) {t : ℝ} (ht : t ≤ n)
    (h0 : x 0 = (p : ℝ) + 1 / 2 - tracedRadius p t) :
    t = n ∧ |x 2 - 1 / 2| ≤ 9 / 8 * windowSlope p * tracedRadius p n := by
  have h1 : tracedRadius p n ≤ tracedRadius p t := (strictAnti_tracedRadius p).antitone ht
  have h2 : tracedRadius p t ≤ tracedRadius p n := by linarith [hx.1]
  have e := le_antisymm h2 h1
  exact ⟨(strictAnti_tracedRadius p).injective e,
    hx.2.2.2.2 (by rw [h0, e]; rfl)⟩

/-- A strand of the old word meets the region only inside the window. -/
private theorem banded_notMem (a b : BraidWord n) (q : Fin n) {z : ℝ}
    (hq : (bottomPerm a q : ℕ) + 1 = n → z ∈ Icc 0 (11 / 32) ∪ Icc (21 / 32) 1) :
    tracedChart p (banded a [] b q z) ∉ nearKink p n := by
  intro hm
  obtain ⟨he, hb⟩ := eq_of_mem_nearKink hm (banded_mem a b q z) (by simp [tracedChart])
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hc : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
  have hb' : |z - 1 / 2| ≤ 9 / 64 := by
    have e2 : tracedChart p (banded a [] b q z) 2 - 1 / 2 =
        tracedRadius p n * ((z - 1 / 2) / (6 * ((p : ℝ) + 1))) := by
      simp [tracedChart, banded_two, he]
    rw [e2, abs_mul, abs_of_pos hr, abs_div, abs_of_pos hc, windowSlope] at hb
    have hb2 : |z - 1 / 2| / (6 * ((p : ℝ) + 1)) ≤ 9 / 8 * (1 / (8 * (6 * ((p : ℝ) + 1)))) :=
      le_of_mul_le_mul_left (by linarith) hr
    rw [div_le_iff₀ hc] at hb2
    refine hb2.trans (le_of_eq ?_)
    field_simp
    ring
  obtain ⟨hl, hu⟩ := abs_le.1 hb'
  rw [banded_middle a b q ⟨by linarith, by linarith⟩] at he
  simp at he
  have hq' : (bottomPerm a q : ℕ) + 1 = n := by exact_mod_cast he
  rcases hq hq' with h | h <;> linarith [h.1, h.2]

/-- The ends of the old tangle do not meet the region. -/
private theorem tracedEnds_notMem (hp : p ≤ n) {f g : ℕ → κ} {s : Set κ} {x : V}
    (hx : x ∈ tracedEnds p n f g s) : x ∉ nearKink p n := by
  intro hm
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hc : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
  have hA : 9 / 8 * windowSlope p * tracedRadius p n <
      tracedRadius p n * (1 / 2 / (6 * ((p : ℝ) + 1))) := by
    rw [windowSlope, mul_comm (tracedRadius p n)]
    refine mul_lt_mul_of_pos_right ?_ hr
    rw [show 9 / 8 * (1 / (8 * (6 * ((p : ℝ) + 1)))) = 9 / 64 / (6 * ((p : ℝ) + 1)) by
      field_simp; ring, div_lt_div_iff_of_pos_right hc]
    norm_num
  simp only [tracedEnds, mem_union, mem_iUnion] at hx
  rcases hx with (⟨q, hq, z, hz, rfl⟩ | ⟨q, hq, z, hz, rfl⟩) | ⟨q, hq, hl⟩
  · have hqn : (q : ℝ) + 1 ≤ p := by exact_mod_cast hq.1
    obtain ⟨he, hb⟩ := eq_of_mem_nearKink hm (t := (q : ℝ) + 1)
      (hqn.trans (Nat.cast_le.2 hp)) (by simp [tracedRadius_of_le hqn])
    simp [he] at hb
    have h1 := hz.1
    simp [tracedChart, he] at h1
    norm_num at h1
    linarith [le_abs_self (z - 1 / 2)]
  · have hqn : (q : ℝ) + 1 ≤ p := by exact_mod_cast hq.1
    obtain ⟨he, hb⟩ := eq_of_mem_nearKink hm (t := (q : ℝ) + 1)
      (hqn.trans (Nat.cast_le.2 hp)) (by simp [tracedRadius_of_le hqn])
    simp at hb
    have h1 := hz.2
    simp [tracedChart, he] at h1
    rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, mul_comm (tracedRadius p n)] at h1
    rw [mul_comm (tracedRadius p n)] at hA
    linarith [neg_abs_le (z - 1 / 2), show -(1 / 2) / (6 * ((p : ℝ) + 1)) * tracedRadius p n =
      -(1 / 2 / (6 * ((p : ℝ) + 1)) * tracedRadius p n) by ring]
  · obtain ⟨⟨θ, -, rfl⟩, hl⟩ := hl
    set r := tracedRadius p ((q : ℝ) + 1) with hrdef
    have hr' : 0 < r := tracedRadius_pos _
    have hqn : (q : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
    have hrn : tracedRadius p n ≤ r := (strictAnti_tracedRadius p).antitone hqn
    have e0 : loopPoint p r θ 0 = (p : ℝ) + 1 / 2 + r * (loopShape θ * Real.cos θ) := by
      simp [loopPoint, mul_assoc]
    have e2 : loopPoint p r θ 2 - 1 / 2 = r * (loopShape θ * Real.sin θ) := by
      simp [loopPoint, mul_assoc]
    obtain ⟨m1, m2, m3, m4, -⟩ := id hm
    rw [e0, kinkLine] at m4
    rw [e0] at m1 m2
    rw [e2] at m3 m4
    have hleft := loopPoint_left (θ := θ) hr' (by linarith) (by linarith) (by linarith)
      (by linarith)
    have h0 : loopPoint p r θ 0 = (p : ℝ) + 1 / 2 - r := by rw [e0, hleft]; ring
    obtain ⟨he, hb⟩ := eq_of_mem_nearKink hm hqn h0
    set z := 1 / 2 + 6 * ((p : ℝ) + 1) * ((loopPoint p r θ 2 - 1 / 2) / r) with hz
    refine hl ⟨!₂[(q : ℝ) + 1, 0, z], ?_, ?_⟩
    · have hre : r = tracedRadius p n := by rw [hrdef, he]
      have hb' : |6 * ((p : ℝ) + 1) * ((loopPoint p r θ 2 - 1 / 2) / r)| < 1 / 2 := by
        rw [abs_mul, abs_of_pos hc, abs_div, abs_of_pos hr', ← lt_div_iff₀' hc, div_lt_iff₀ hr']
        rw [hre] at hb ⊢
        linarith [hA, hb, mul_comm (tracedRadius p n) (1 / 2 / (6 * ((p : ℝ) + 1)))]
      obtain ⟨hb1, hb2⟩ := abs_lt.1 hb'
      simp only [mem_ofPred_eq]
      simp [z]
      constructor <;> linarith
    · ext i
      fin_cases i
      · simp [tracedChart, ← hrdef]
        linarith [h0]
      · simp [tracedChart, loopPoint]
      · simp [tracedChart, ← hrdef, z]
        field_simp
        ring

/-- The kink is straightened away from any closed set clear of the region. -/
private theorem exists_kinkMotion (hp : p ≤ n) (hn : 0 < n) (o : Bool) {T : Set V}
    (hT : IsClosed T) (hfree : ∀ x ∈ T, x ∉ nearKink p n) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox p, Φ x = x) ∧ (∀ x ∈ T, Φ x = x) ∧
      Φ '' (kinkPoint p n o '' Icc (π - arctan (5 / 4 * windowSlope p))
          (3 * π + arctan (5 / 4 * windowSlope p))) =
        tracedChart p '' ((fun z : ℝ => !₂[(n : ℝ), 0, z]) '' Icc (11 / 32) (21 / 32)) := by
  set r := tracedRadius p n with hrdef
  have hr : 0 < r := tracedRadius_pos _
  have hA := windowSlope_pos p
  have hA' := windowSlope_le p
  have hbox : ∀ x : V, x ∈ nearKink p n → |x 1| ≤ 3 / 4 → x ∈ openSlotBox p := by
    intro x hx hy
    have h1 : r < (p : ℝ) + 1 / 2 := by
      have := strictAnti_tracedRadius p (show (0 : ℝ) < n by exact_mod_cast hn)
      rw [tracedRadius_of_le (Nat.cast_nonneg p), sub_zero] at this
      exact this
    have h2 : r ≤ 1 / 2 := by
      refine ((strictAnti_tracedRadius p).antitone (Nat.cast_le.2 hp)).trans (le_of_eq ?_)
      rw [tracedRadius_of_le le_rfl]
      ring
    obtain ⟨m1, m2, m3, -, -⟩ := hx
    refine ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩,
      ⟨by linarith [(abs_le.1 m3).1], by linarith [(abs_le.1 m3).2]⟩⟩
  set S := (openSlotBox p)ᶜ ∪ T with hS
  have hSc : IsClosed S := by
    refine IsClosed.union (IsOpen.isClosed_compl ?_) hT
    exact ((isOpen_Ioo.preimage (contDiff_coord 0).continuous).inter
      ((isOpen_Ioo.preimage (contDiff_coord 1).continuous).inter
        (isOpen_Ioo.preimage (contDiff_coord 2).continuous)))
  have hSfree : ∀ x ∈ S, x ∈ nearKink p n → 3 / 4 < |x 1| := fun x hx hm => by
    rcases hx with hx | hx
    · exact not_le.1 fun hy => hx (hbox x hm hy)
    · exact absurd hm (hfree x hx)
  obtain ⟨Φ, hΦ, hfix⟩ := exists_diffeomorph_straight (x₀ := kinkLine p n) (k := 1 / 2)
    (a := windowSlope p * r) (a' := 9 / 8 * windowSlope p * r)
    (σ := if o then 1 else -1) (d := 3 / 4) (mul_pos hA hr) (by nlinarith)
    (c := kinkArc p n o) (contDiff_kinkArc p n o) (fun t ht => kinkArc_of_le ht) (by norm_num)
    (fun t => (abs_kinkArc_depth_le p n o t).trans (by norm_num))
    (fun t => by
      have hd := ((contDiff_kinkArc p n o).differentiable (by simp) t).hasDerivAt
      have hi := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
      by_contra hne
      rw [not_or, not_not, not_not] at hne
      refine deriv_kinkArc_plane_ne_zero p n o t (((hi 0).prodMk (hi 2)).deriv.trans ?_)
      simp [hne.1, hne.2])
    (by cases o <;> simp)
    (fun s t hst _ _ e0 e2 => kinkArc_double hp o hst e0 e2)
    (convex_kinkPlane p n)
    (fun t ht => ⟨kinkArc_mem_kinkPlane hp o ht, line_mem_kinkPlane ht⟩)
    (fun t ht => line_notMem_kinkPlane ht) hSc
    (fun x hx hy hm => by
      obtain ⟨m1, m2, m3, m4, m5⟩ := hm
      exact (hSfree x hx ⟨m1, m2, m3, m4, fun he => (m5 he).le.trans (by nlinarith)⟩).not_ge hy)
    (fun y t hy ht hx => (hSfree _ hx (by
      refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> simp [kinkLine, ← hrdef]
      all_goals nlinarith [abs_nonneg (t - 1 / 2)])).not_ge (by simpa using hy))
  refine ⟨Φ, fun x hx => hfix x (Or.inl fun h => hx ?_), fun x hx => hfix x (Or.inr hx), ?_⟩
  · exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩
  · rw [← image_kinkArc p n o (by linarith) (by linarith), image_image, image_image]
    have hc : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
    have hch : ∀ z : ℝ, tracedChart p !₂[(n : ℝ), 0, z] =
        !₂[kinkLine p n, 0, r / (6 * ((p : ℝ) + 1)) * z + (1 / 2 - r / (6 * ((p : ℝ) + 1)) / 2)] :=
      fun z => by
        simp [tracedChart, kinkLine, ← hrdef]
        ring
    have himage : (fun z : ℝ => r / (6 * ((p : ℝ) + 1)) * z + (1 / 2 - r / (6 * ((p : ℝ) + 1)) / 2))
        '' Icc (11 / 32) (21 / 32) =
        Icc (1 / 2 - 5 / 4 * windowSlope p * r) (1 / 2 + 5 / 4 * windowSlope p * r) := by
      rw [Set.image_affine_Icc' (div_pos hr hc)]
      congr 1 <;> (rw [windowSlope]; field_simp; ring)
    simp only [hΦ, hch]
    rw [← himage, image_image]

/-! ### Stabilisation -/

private theorem tracedCarries_stab_words (hp : p ≤ n) (hn : 0 < n) (o : Bool) (a b : BraidWord n)
    (f : ℕ → κ) :
    TracedCarries p (a ++ [] ++ b) f (widenWord a ++ crossing hn o ++ widenWord b)
      (Function.update f n (f (TracedBraid.strandPerm n (BraidGroup.ofWord a) (n - 1)))) := by
  set q₀ : Fin n := (bottomPerm a).symm ⟨n - 1, by omega⟩ with hq₀
  have hlab : TracedBraid.strandPerm n (BraidGroup.ofWord a) (n - 1) = q₀ := by
    rw [TracedBraid.strandPerm_apply _ (show n - 1 < n by omega)]
    simp [q₀, bottomPerm, Equiv.Perm.inv_def]
  rw [hlab]
  set g := Function.update f n (f q₀) with hg
  have hgn : g n = f q₀ := by simp [g]
  have hgl : ∀ q : Fin n, g q = f q := fun q => update_of_ne (ne_of_lt q.isLt) _ _
  have hbot : ∀ q, bottomPerm a q = (⟨n - 1, by omega⟩ : Fin n) ↔ q = q₀ := fun q => by
    rw [hq₀, Equiv.eq_symm_apply]
  obtain ⟨Φv, hv0, hv⟩ := exists_to_banded p a [] b f
  obtain ⟨Φw, hw0, hw⟩ := exists_to_banded p (widenWord a) (crossing hn o) (widenWord b) g
  set P := banded a [] b with hP
  set Q := banded (widenWord a) (crossing hn o) (widenWord b) with hQ
  set Z : Fin n → Set ℝ := fun q =>
    if q = q₀ then Icc 0 (11 / 32) ∪ Icc (21 / 32) 1 else Icc 0 1
  set bv : ℕ → κ := fun q => f (TracedBraid.strandPerm n (BraidGroup.ofWord (a ++ [] ++ b)) q)
  set stay : Set κ → Set V := fun s =>
    tracedChart p '' (⋃ (q : Fin n) (_ : f q ∈ s), P q '' Z q) ∪ tracedEnds p n f bv s with hstay
  have hPc : ∀ q, Continuous (P q) := fun q => by
    obtain ⟨h1, h2⟩ := contDiff_strandXY (a ++ b) q
    have hφ := (isProfile_blockProfile a [] b).contDiff
    refine (contDiff_euclidean.2 fun i => ?_ : ContDiff ℝ ∞ (P q)).continuous
    fin_cases i <;> simp [P, banded, timedStrand]
    exacts [h1.comp hφ, h2.comp hφ, contDiff_id]
  have hclosed : IsClosed (stay univ) := by
    refine IsClosed.union (IsCompact.isClosed ?_) ?_
    · refine (isCompact_iUnion fun q => isCompact_iUnion fun _ => ?_).image
        (contDiff_tracedChart p).continuous
      refine IsCompact.image ?_ (hPc q)
      simp only [Z]
      split_ifs
      exacts [isCompact_Icc.union isCompact_Icc, isCompact_Icc]
    · have hlc : ∀ q : Fin n, Continuous fun z : ℝ => (!₂[(q : ℝ) + 1, 0, z] : V) := fun q =>
        (contDiff_euclidean.2 fun i => by
          fin_cases i <;> simp
          exacts [contDiff_const, contDiff_const, contDiff_id] :
          ContDiff ℝ ∞ fun z : ℝ => (!₂[(q : ℝ) + 1, 0, z] : V)).continuous
      refine (IsClosed.union ?_ ?_).union ?_ <;>
        refine isClosed_iUnion_of_finite fun q => isClosed_iUnion_of_finite fun _ =>
          IsCompact.isClosed ?_
      · exact isCompact_Icc.image (hlc q)
      · exact isCompact_Icc.image (hlc q)
      · rw [returnLoop_eq]
        refine isCompact_Icc.image (contDiff_euclidean.2 fun i => ?_ : ContDiff ℝ ∞ _).continuous
        fin_cases i <;> simp [loopPoint]
        exacts [contDiff_const.add ((contDiff_const.mul contDiff_loopShape).mul Real.contDiff_cos),
          contDiff_const, contDiff_const.add
            ((contDiff_const.mul contDiff_loopShape).mul Real.contDiff_sin)]
  have hfree : ∀ x ∈ stay univ, x ∉ nearKink p n := by
    rintro x (⟨y, hy, rfl⟩ | hx)
    · simp only [mem_iUnion] at hy
      obtain ⟨q, -, z, hz, rfl⟩ := hy
      refine banded_notMem a b q fun h => ?_
      have : q = q₀ := (hbot q).1 (Fin.ext (by simp; omega))
      simpa [Z, this] using hz
    · exact tracedEnds_notMem hp hx
  obtain ⟨Ψ, hΨ0, hΨT, hΨ⟩ := exists_kinkMotion hp hn o hclosed hfree
  set K : Set V := kinkPoint p n o '' Icc (π - arctan (5 / 4 * windowSlope p))
    (3 * π + arctan (5 / 4 * windowSlope p)) with hK
  set L : Set V := tracedChart p '' ((fun z : ℝ => !₂[(n : ℝ), 0, z]) '' Icc (11 / 32) (21 / 32))
  have hmono : ∀ s, stay s ⊆ stay univ := fun s => by
    rintro x (hx | hx)
    · refine Or.inl (image_mono ?_ hx)
      exact iUnion₂_subset fun q _ => subset_iUnion₂_of_subset q (mem_univ _) subset_rfl
    · refine Or.inr ?_
      simp only [tracedEnds, mem_union, mem_iUnion, mem_univ, and_true, exists_prop] at hx ⊢
      rcases hx with (⟨q, ⟨h, -⟩, hx⟩ | ⟨q, ⟨h, -⟩, hx⟩) | ⟨q, ⟨h, -⟩, hx⟩
      exacts [Or.inl (Or.inl ⟨q, h, hx⟩), Or.inl (Or.inr ⟨q, h, hx⟩), Or.inr ⟨q, h, hx⟩]
  have hnc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : n - 1 + 1 = n := by omega
    exact_mod_cast this
  -- the old tangle
  have hold : ∀ s, Φv '' tracedPart p (a ++ [] ++ b) f s =
      stay s ∪ ⋃ (_ : f q₀ ∈ s), L := fun s => by
    have hseg : (⋃ (q : Fin n) (_ : f q ∈ s), P q '' Icc (0 : ℝ) 1) =
        (⋃ (q : Fin n) (_ : f q ∈ s), P q '' Z q) ∪
          ⋃ (_ : f q₀ ∈ s), (fun z : ℝ => !₂[(n : ℝ), 0, z]) '' Icc (11 / 32) (21 / 32) := by
      have hmid : P q₀ '' Icc (11 / 32) (21 / 32) =
          (fun z : ℝ => !₂[(n : ℝ), 0, z]) '' Icc (11 / 32) (21 / 32) := by
        refine image_congr fun z hz => ?_
        rw [hP, banded_middle a b q₀ ⟨by linarith [hz.1], by linarith [hz.2]⟩, (hbot q₀).2 rfl]
        simp [hnc]
      have hsplit : ∀ q, P q '' Icc (0 : ℝ) 1 =
          P q '' Z q ∪ ⋃ (_ : q = q₀), P q '' Icc (11 / 32) (21 / 32) := fun q => by
        by_cases h : q = q₀
        · subst h
          simp only [Z, if_true, iUnion_true, ← image_union]
          rw [union_right_comm, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
            Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
        · simp [Z, h]
      ext x
      simp only [hsplit, mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨q, hq, h | ⟨rfl, h⟩⟩
        exacts [Or.inl ⟨q, hq, h⟩, Or.inr ⟨hq, hmid ▸ h⟩]
      · rintro (⟨q, hq, h⟩ | ⟨hq, h⟩)
        exacts [⟨q, hq, Or.inl h⟩, ⟨q₀, hq, Or.inr ⟨rfl, hmid ▸ h⟩⟩]
    rw [hv s, hseg]
    ext x
    simp only [stay, L, image_union, image_iUnion, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ((h | h) | h)
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
    · rintro ((h | h) | h)
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  -- the new one
  have hnew : ∀ s, Φw '' tracedPart p (widenWord a ++ crossing hn o ++ widenWord b) g s =
      stay s ∪ ⋃ (_ : f q₀ ∈ s), K := fun s => by
    set bw : ℕ → κ := fun q => g (TracedBraid.strandPerm (n + 1)
      (BraidGroup.ofWord (widenWord a ++ crossing hn o ++ widenWord b)) q)
    have hbw : ∀ q : Fin n, bw q = bv q := fun q => by
      simp only [bw, bv, BraidGroup.ofWord_append, map_mul, ofWord_widenWord, ofWord_crossing,
        TracedBraid.strandPerm_widen,
        TracedBraid.strandPerm_letter (show n - 1 + 1 < n + 1 by omega),
        Equiv.Perm.mul_apply, List.append_nil, show n - 1 + 1 = n by omega]
      set x := TracedBraid.strandPerm n (BraidGroup.ofWord b) q with hx
      have hxn : x < n := TracedBraid.strandPerm_lt _ q.isLt
      rcases eq_or_ne x (n - 1) with h | h
      · rw [h, Equiv.swap_apply_left, TracedBraid.strandPerm_apply_of_le _ le_rfl, hgn, hlab]
      · rw [Equiv.swap_apply_of_ne_of_ne h hxn.ne]
        exact update_of_ne (TracedBraid.strandPerm_lt _ hxn).ne _ _
    have hends : tracedEnds p (n + 1) g bw s =
        tracedEnds p n f bv s ∪ ⋃ (_ : f q₀ ∈ s), returnLoop p n := by
      ext x
      simp [tracedEnds, Fin.exists_fin_succ', hgl, hgn, hbw, not_lt.2 hp, hp, or_assoc]
    have hstr : (⋃ (q : Fin (n + 1)) (_ : g q ∈ s), Q q '' Icc (0 : ℝ) 1) =
        (⋃ (q : Fin n) (_ : f q ∈ s), P q '' Z q) ∪ ⋃ (_ : f q₀ ∈ s),
          ((fun z => !₂[(n : ℝ) + crossShift z, (if o then 1 else -1) * crossDepth z, z]) ''
              Icc 0 (21 / 32) ∪
            (fun z => !₂[(n : ℝ) + 1 - crossShift z, -((if o then 1 else -1) * crossDepth z), z]) ''
              Icc (11 / 32) 1) := by
      have hother : ∀ q ≠ q₀, Q q.castSucc '' Icc (0 : ℝ) 1 = P q '' Z q := fun q hq => by
        simp only [Z, if_neg hq]
        exact image_congr fun z _ => banded_other hn o a b q z fun h => hq ((hbot q).1 h)
      have hfirst : Q q₀.castSucc '' Icc (0 : ℝ) 1 =
          P q₀ '' Icc (21 / 32) 1 ∪
            (fun z => !₂[(n : ℝ) + crossShift z, (if o then 1 else -1) * crossDepth z, z]) ''
              Icc 0 (21 / 32) := by
        rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 21 / 32 by norm_num)
          (show (21 / 32 : ℝ) ≤ 1 by norm_num), image_union, union_comm]
        congr 1
        · exact image_congr fun z hz => banded_top hn o a b q₀ (by linarith [hz.1])
        · exact image_congr fun z hz =>
            banded_first hn o a b q₀ (by linarith [hz.2]) ((hbot q₀).2 rfl)
      have hsecond : Q (Fin.last n) '' Icc (0 : ℝ) 1 =
          P q₀ '' Icc 0 (11 / 32) ∪
            (fun z => !₂[(n : ℝ) + 1 - crossShift z, -((if o then 1 else -1) * crossDepth z), z]) ''
              Icc (11 / 32) 1 := by
        rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 11 / 32 by norm_num)
          (show (11 / 32 : ℝ) ≤ 1 by norm_num), image_union]
        congr 1
        · exact image_congr fun z hz => banded_bottom hn o a b (Fin.last n) (by linarith [hz.2])
            (by rw [(widenWord_last a).1, Equiv.swap_apply_right])
        · exact image_congr fun z hz => banded_second hn o a b (by linarith [hz.1])
      ext x
      simp only [mem_iUnion, mem_union, exists_prop, Fin.exists_fin_succ', Fin.val_castSucc,
        Fin.val_last, hgl, hgn, hsecond]
      constructor
      · rintro (⟨q, hq, h⟩ | ⟨hq, h | h⟩)
        · by_cases hqq : q = q₀
          · subst hqq
            rw [hfirst] at h
            rcases h with h | h
            exacts [Or.inl ⟨q₀, hq, by simp only [Z, if_true, image_union]; exact Or.inr h⟩,
              Or.inr ⟨hq, Or.inl h⟩]
          · exact Or.inl ⟨q, hq, hother q hqq ▸ h⟩
        · exact Or.inl ⟨q₀, hq, by simp only [Z, if_true, image_union]; exact Or.inl h⟩
        · exact Or.inr ⟨hq, Or.inr h⟩
      · rintro (⟨q, hq, h⟩ | ⟨hq, h | h⟩)
        · by_cases hqq : q = q₀
          · subst hqq
            simp only [Z, if_true, image_union] at h
            rcases h with h | h
            exacts [Or.inr ⟨hq, Or.inl h⟩, Or.inl ⟨q₀, hq, by rw [hfirst]; exact Or.inl h⟩]
          · exact Or.inl ⟨q, hq, (hother q hqq).symm ▸ h⟩
        · exact Or.inl ⟨q₀, hq, by rw [hfirst]; exact Or.inr h⟩
        · exact Or.inr ⟨hq, Or.inr h⟩
    rw [hw s, hends, hstr, hK, kink_eq]
    ext x
    simp only [stay, image_union, image_iUnion, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ((h | ⟨hs, h⟩) | h | ⟨hs, h⟩)
      exacts [Or.inl (Or.inl h), Or.inr ⟨hs, Or.inl h⟩, Or.inl (Or.inr h), Or.inr ⟨hs, Or.inr h⟩]
    · rintro ((h | h) | ⟨hs, h | h⟩)
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inl (Or.inr ⟨hs, h⟩),
        Or.inr (Or.inr ⟨hs, h⟩)]
  have hkink : ∀ s, Ψ '' (stay s ∪ ⋃ (_ : f q₀ ∈ s), K) = stay s ∪ ⋃ (_ : f q₀ ∈ s), L :=
    fun s => by
    rw [image_union, image_iUnion, hΨ,
      (image_congr fun x hx => hΨT x (hmono s hx)).trans (image_id' _)]
  refine ⟨(Φv.trans Ψ.symm).trans Φw.symm, fun x hx => ?_, fun s => ?_⟩
  · exact trans_eq_self (fun y hy => trans_eq_self hv0 (fun z hz => symm_eq_self hΨ0 hz) hy)
      (fun z hz => symm_eq_self hw0 hz) hx
  · rw [show ⇑((Φv.trans Ψ.symm).trans Φw.symm) = ⇑Φw.symm ∘ ⇑Ψ.symm ∘ ⇑Φv from rfl, image_comp,
      image_comp, hold s, ← hkink s, ← hnew s]
    simp [image_image]

/-- A stabilisation of a traced braid has the tangle of the braid. -/
theorem tracedCarries_stab (hp : p ≤ n) (hn : 0 < n) (α β : BraidGroup n) (o : Bool)
    (v : BraidWord n) (w : BraidWord (n + 1)) (f : ℕ → κ)
    (hv : BraidGroup.ofWord v = α * β)
    (hw : BraidGroup.ofWord w =
      TracedBraid.widen α * TracedBraid.letter (n + 1) (n - 1) o * TracedBraid.widen β) :
    TracedCarries p v f w
      (Function.update f n (f (TracedBraid.strandPerm n α (n - 1)))) := by
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective α
  obtain ⟨b, rfl⟩ := BraidGroup.ofWord_surjective β
  refine ((tracedCarries_of_ofWord_eq (w := a ++ [] ++ b) ?_ f).trans
    (tracedCarries_stab_words hp hn o a b f)).trans (tracedCarries_of_ofWord_eq ?_ _)
  · rw [hv, List.append_nil, BraidGroup.ofWord_append]
  · rw [hw]
    simp only [BraidGroup.ofWord_append, ofWord_widenWord, ofWord_crossing]

end Canon.SlabTangle

end
