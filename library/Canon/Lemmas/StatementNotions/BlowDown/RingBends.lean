/-
The classes of the parts of a ring member at the two bends of the ring.
-/
import Canon.Lemmas.StatementNotions.BlowDown.RingMember

/-!
# The bends of a ring member

Round each bend of the ring the member has the blackboard framing, and its diagram reads as the
slab of a cup, or of a cap, on the right of the strands of the cable.

## Main results

* `StatementNotions.BlowDown.IsRingRoom.isClassOf_bend`
-/

open Set Real
open Autonomous.WordCat

noncomputable section

namespace StatementNotions.BlowDown

open TangleB.FramedHom (stacking)

variable {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ} {a c : ℕ} {X : FramedTangleB a c}

/-- The generator of a bend: the cap that is passed from left to right at the top, the cup that
is passed from right to left at the bottom. -/
def bendGen : Bool → Gen TangleB.RibbonCat.sig
  | true => .cap true
  | false => .cup false

/-- **A bend.** A part of the member round one bend of the ring has the class of the slab of the
bend. -/
theorem IsRingRoom.isClassOf_bend (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ) (top : Bool)
    {za zb : ℝ} (h0 : 0 ≤ za) (h1 : zb ≤ 1) (hflat : Icc za zb ⊆ flatLevels)
    (hnode : if top then za < 3 / 4 ∧ 3 / 4 < zb ∧ 1 / 4 < za
      else za < 1 / 4 ∧ 1 / 4 < zb ∧ zb < 3 / 4)
    (hX : X.IsSlabOf (hr.isCableRing_member ε).tangle (H * za) (H * zb)) :
    (stacking.slabClass ⟨cable.map Prod.snd, bendGen top, []⟩).IsClassOf X := by
  have hρ := hr.pos
  have hH := hr.height_pos
  have hmem := hr.isCableRing_member ε
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = if top then 1 / 2 else 0 := ⟨_, rfl⟩
  have hcos : cos (2 * π * s₀) = if top then -1 else 1 := by
    cases top <;> simp [hs₀, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
  have hsin : sin (2 * π * s₀) = 0 := by
    cases top <;> simp [hs₀, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
  have hlev : za < ringLevel s₀ ∧ ringLevel s₀ < zb := by
    rw [ringLevel, hcos]
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hnode ⊢ <;>
      constructor <;> linarith [hnode.1, hnode.2.1]
  -- the level points of the ring in the window are over the bend
  have hcrit : ∀ s, ringLevel s ∈ Icc za zb → sin (2 * π * s) = 0 →
      ringLevel s = ringLevel s₀ := fun s hs hs0 => by
    have h2 := sin_sq_add_cos_sq (2 * π * s)
    rw [hs0] at h2
    obtain ⟨ha, hb⟩ := hs
    simp only [ringLevel, hcos] at ha hb ⊢
    have h3 : cos (2 * π * s) ^ 2 = 1 := by linarith
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hnode ⊢ <;>
      rcases sq_eq_one_iff.1 h3 with h | h <;> rw [h] at ha hb ⊢ <;>
      linarith [hnode.1, hnode.2.1, hnode.2.2]
  have hflat' : ∀ s, ringLevel s ∈ Icc za zb → ringLevel s ≤ 2 / 5 ∨ 3 / 5 ≤ ringLevel s :=
    fun s hs => by
    rcases hflat hs with (h | h) | h
    · exact Or.inl (by linarith [mem_Iio.1 h])
    · exact Or.inl h.2.le
    · exact Or.inr (mem_Ioi.1 h).le
  have hdiv : ∀ z, z ∈ Icc (H * za) (H * zb) → z / H ∈ Icc za zb := fun z hz =>
    ⟨by rw [le_div_iff₀ hH]; linarith [hz.1], by rw [div_le_iff₀ hH]; linarith [hz.2]⟩
  have hblack : X.IsBlackboard := hX.isBlackboard fun q hq hz =>
    hr.member_flat ε hq (hflat (hdiv _ hz))
  -- the points of the member in the window
  have hpts : ∀ j ∈ hmem.tangle.toTangleB.jets, j.1.2.2 ∈ Icc (H * za) (H * zb) →
      (∃ q ∈ cable, j = ((q.1, 0, j.1.2.2), (0, 0, if q.2 then -H else H))) ∨
        ∃ s, j = (memberCircle x₀ r ρ H ε s, deriv (memberCircle x₀ r ρ H ε) s) ∧
          ringLevel s ∈ Icc za zb := fun j hj hz => by
    rcases hmem.mem_jets_tangle.1 hj with hj | ⟨s, rfl⟩
    · obtain ⟨i, z, -, rfl⟩ :=
        (hmem.isGraphBraid.mem_jets_tangle fun i => (cable.get i).2).1 hj
      obtain ⟨hv, hd⟩ := spunPath_memberPhase x₀ (cable.get i).1 ε (hflat (hdiv z hz))
      refine Or.inl ⟨_, List.get_mem cable i, ?_⟩
      simp only [hv, hd, Prod.smul_mk, Prod.fst_zero, Prod.snd_zero, smul_eq_mul,
        mul_zero, mul_one]
    · exact Or.inr ⟨s, rfl, by
        simpa [memberCircle, cylPoint, mul_div_cancel_left₀ _ hH.ne'] using hdiv _ hz⟩
  have hplane : ∀ j ∈ hmem.tangle.toTangleB.jets, j.1.2.2 ∈ Icc (H * za) (H * zb) →
      j.1.2.1 = 0 := fun j hj hz => by
    rcases hpts j hj hz with ⟨q, -, e⟩ | ⟨s, rfl, hs⟩
    · rw [e]
    · exact congrArg (fun u : ℝ × ℝ × ℝ => u.2.1)
        (memberCircle_of_flat x₀ r ρ H ε (hflat' s hs)).1
  have halone : ∀ j ∈ hmem.tangle.toTangleB.jets, j.1.2.2 ∈ Icc (H * za) (H * zb) →
      ∀ j' ∈ hmem.tangle.toTangleB.jets, TangleB.proj j'.1 = TangleB.proj j.1 → j'.1 = j.1 :=
    fun j hj hz j' hj' hp => by
    have e : j'.1.2.2 = j.1.2.2 := (Prod.ext_iff.1 hp).2
    exact TangleB.eq_of_proj_eq_of_depth_eq hp
      ((hplane j' hj' (by rw [e]; exact hz)).trans (hplane j hj hz).symm)
  have hpoint : ∀ s, ringLevel s = ringLevel s₀ →
      memberCircle x₀ r ρ H ε s = (x₀ + r, 0, H * ringLevel s₀) := fun s hs => by
    have hsn : sin (2 * π * s) = 0 := by
      have h2 := sin_sq_add_cos_sq (2 * π * s)
      have h3 : cos (2 * π * s) = cos (2 * π * s₀) := by
        simp only [ringLevel] at hs
        linarith
      rw [h3, hcos] at h2
      cases top <;> simp at h2 ⊢ <;> linarith
    rw [(memberCircle_of_flat x₀ r ρ H ε (hflat' s (hs ▸ ⟨hlev.1.le, hlev.2.le⟩))).1, hs,
      ringRadial, hsn, neg_zero, saturation_zero, mul_zero, add_zero]
  obtain ⟨zn, hzn⟩ : ∃ zn, zn = H * ringLevel s₀ := ⟨_, rfl⟩
  have hzI : zn ∈ Icc (H * za) (H * zb) := by
    rw [hzn]
    exact ⟨mul_le_mul_of_nonneg_left hlev.1.le hH.le, mul_le_mul_of_nonneg_left hlev.2.le hH.le⟩
  have hturn : hmem.tangle.toTangleB.IsTurn (x₀ + r, zn) top top := by
    refine ⟨Sum.inr 0, s₀, mem_univ _, ?_, ?_, ?_, ?_, ?_, fun j hj hq => ?_⟩
    · show TangleB.proj (memberCircle x₀ r ρ H ε s₀) = _
      rw [hpoint s₀ rfl, hzn]
      rfl
    · show (deriv (memberCircle x₀ r ρ H ε) s₀).2.2 = 0
      rw [deriv_memberCircle_height, hsin, mul_zero, mul_zero]
    · have e2 : iteratedDeriv 2 (fun τ => H * ringLevel τ) s₀ =
          H * (π / 2 * (cos (2 * π * s₀) * (2 * π))) := by
        rw [iteratedDeriv_succ', iteratedDeriv_one,
          show deriv (fun τ => H * ringLevel τ) = fun τ => H * (π / 2 * sin (2 * π * τ)) from
            funext fun τ => ((hasDerivAt_ringLevel τ).const_mul H).deriv]
        have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) s₀ := by
          simpa using (hasDerivAt_id s₀).const_mul (2 * π)
        exact ((h.sin.const_mul (π / 2)).const_mul H).deriv
      show if top then iteratedDeriv 2 (fun τ => H * ringLevel τ) s₀ < 0
        else 0 < iteratedDeriv 2 (fun τ => H * ringLevel τ) s₀
      rw [e2, hcos]
      cases top <;> simp <;> positivity
    · show (deriv (memberCircle x₀ r ρ H ε) s₀).1 ≠ 0
      rw [deriv_memberCircle_of_sin_eq_zero x₀ r ρ H ε hsin, hcos]
      cases top <;> simp [hρ.1.ne', pi_ne_zero]
    · show top = true ↔ 0 < (deriv (memberCircle x₀ r ρ H ε) s₀).1
      rw [deriv_memberCircle_of_sin_eq_zero x₀ r ρ H ε hsin, hcos]
      have h := mul_pos hρ.1 (mul_pos (by norm_num : (0 : ℝ) < 8) pi_pos)
      cases top <;> simp <;> nlinarith
    · show j.1 = memberCircle x₀ r ρ H ε s₀
      have hzj : j.1.2.2 = zn := (Prod.ext_iff.1 hq).2
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> rw [hpoint s₀ rfl]
      · exact (Prod.ext_iff.1 hq).1
      · exact hplane j hj (hzj ▸ hzI)
      · exact hzj.trans hzn
  have hleft : hmem.tangle.toTangleB.IsStrandWord 0 (x₀ + r) zn (cable.map Prod.snd) := by
    refine ⟨cable.map fun q => ((q.1, 0, zn), (0, 0, if q.2 then -H else H)), fun j => ⟨?_, ?_⟩,
      ?_, ?_, ?_⟩
    · intro hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
      have hzH : zn ∈ Icc 0 H := ⟨by nlinarith [hzI.1], by nlinarith [hzI.2]⟩
      obtain ⟨hv, hd⟩ := spunPath_memberPhase x₀ (cable.get i).1 ε (hflat (hdiv zn hzI))
      refine ⟨hmem.mem_jets_tangle.2 (Or.inl
        ((hmem.isGraphBraid.mem_jets_tangle fun i => (cable.get i).2).2 ⟨i, zn, hzH, ?_⟩)),
        rfl, ?_, ?_⟩
      · simp only [hv, hd, Prod.smul_mk, Prod.fst_zero, Prod.snd_zero, smul_eq_mul,
          mul_zero, mul_one]
      · have := abs_lt.1 (hmem.abs_sub_lt i)
        linarith [hr.lt_centre]
      · have := abs_lt.1 (hmem.abs_sub_lt i)
        linarith
    · rintro ⟨hj, hz, -, hx⟩
      rcases hpts j hj (hz ▸ hzI) with ⟨q, hq, e⟩ | ⟨s, rfl, -⟩
      · exact List.mem_map.2 ⟨q, hq, by rw [e, hz]⟩
      · exfalso
        have hs : ringLevel s = ringLevel s₀ :=
          mul_left_cancel₀ hH.ne' (hz.trans hzn)
        rw [hpoint s hs] at hx
        exact lt_irrefl _ hx
    · exact List.pairwise_map.2 (hr.sorted.imp fun h => h)
    · intro j hj
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hj
      dsimp only
      split_ifs <;> linarith
    · rw [TangleB.jetSigns, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      show q.2 = decide ((if q.2 then -H else H) < 0)
      cases q.2 <;> simp <;> linarith
  have hright : hmem.tangle.toTangleB.IsStrandWord (x₀ + r) hmem.tangle.width zn [] := by
    refine ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, ?_⟩, List.Pairwise.nil,
      fun _ hj => absurd hj List.not_mem_nil, rfl⟩
    rintro ⟨hj, hz, hx, -⟩
    exfalso
    rcases hpts j hj (hz ▸ hzI) with ⟨q, hq, e⟩ | ⟨s, rfl, -⟩
    · have := abs_lt.1 (hr.cable_mem q hq)
      rw [e] at hx
      dsimp only at hx
      linarith
    · rw [hpoint s (mul_left_cancel₀ hH.ne' (hz.trans hzn))] at hx
      exact lt_irrefl _ hx
  have hword : hmem.tangle.toTangleB.IsWordIn 0 hmem.tangle.width (H * za) (H * zb) []
      [⟨cable.map Prod.snd, bendGen top, []⟩] := by
    refine ⟨[zn], [[_]], List.pairwise_singleton _ _, fun z hz => ?_,
      List.Forall₂.cons (TangleB.isItemAt_nil_iff.2 ⟨_, ⟨TangleB.isClearLevel_zero_width _ zn,
        x₀ + r, ?_, ?_, ?_, hleft, hright⟩, rfl⟩) List.Forall₂.nil, rfl,
      fun z hz hz' => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
    · rw [List.mem_singleton.1 hz, hzn]
      exact ⟨mul_lt_mul_of_pos_left hlev.1 hH, mul_lt_mul_of_pos_left hlev.2 hH⟩
    · linarith [hr.lt_centre]
    · show x₀ + r < x₀ + r + 2 * ρ
      linarith
    · cases top <;> exact hturn
    · refine TangleB.exists_isLevelWord_of_alone _ fun j hj hjz => ⟨?_, halone j hj (hjz ▸ hz)⟩
      rcases hpts j hj (hjz ▸ hz) with ⟨q, -, e⟩ | ⟨s, rfl, hs⟩
      · rw [e]
        dsimp only
        split_ifs <;> linarith
      · show (deriv (memberCircle x₀ r ρ H ε) s).2.2 ≠ 0
        rw [deriv_memberCircle_height]
        refine mul_ne_zero hH.ne' (mul_ne_zero (by positivity) fun h => hz' ?_)
        rw [List.mem_singleton, ← hjz, hzn, ← hcrit s hs h]
        rfl
  exact stacking.isClassOf_slabClass hblack
    (hX.isMorseWord (mul_nonneg hH.le h0) (by
      show H * zb ≤ H
      nlinarith) hword)

end StatementNotions.BlowDown

end
