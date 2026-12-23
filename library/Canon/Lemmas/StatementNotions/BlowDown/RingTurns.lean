/-
The classes of the parts of a ring member in which the cable is turned.
-/
import Canon.Lemmas.StatementNotions.BlowDown.GraphShift
import Canon.Lemmas.StatementNotions.BlowDown.RingMember

/-!
# The turning slabs of a ring member

Below the ring the cable makes `-ε` turns; between the bends the cable and the rising leg make
`ε` turns, beside the falling leg.

## Main results

* `StatementNotions.BlowDown.IsRingRoom.isClassOf_lower`, `isClassOf_middle`
-/

open Set Real
open CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

namespace StatementNotions.BlowDown

open TangleB.Curve (graphRays graphFrames spunPath mem_graphRays_iff_of_le
  mem_graphFrames_iff_of_le)
open TangleB.FramedHom (stacking strands)
open TangleB.RibbonCat (twistWordAut)

/-- A strand turned by a smooth phase is differentiable. -/
theorem differentiable_spunPath (x₀ x : ℝ) {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) :
    Differentiable ℝ (spunPath x₀ x φ) := fun z =>
  (TangleB.Curve.hasDerivAt_spunPath x₀ x ((h.differentiable (by simp)) z)).differentiableAt

/-- The phase that makes `ε` turns along a smooth step of the height is smooth. -/
theorem contDiff_turns (H z₀ : ℝ) (ε : ℤ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z => 2 * π * (ε : ℝ) * f ((z + z₀) / H) :=
  contDiff_const.mul (hf.comp ((contDiff_id.add contDiff_const).div_const H))

variable {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ} {a c : ℕ} {X : FramedTangleB a c}

/-- Below the ring the cable makes `-ε` turns. -/
theorem IsRingRoom.isClassOf_lower (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ)
    (hX : X.IsSlabOf (hr.isCableRing_member ε).tangle 0 (H / 5)) :
    (stacking.tensor (strands (([] : List (ℝ × Bool)).map Prod.snd))
      (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ (-ε)).hom)
        (strands (([] : List (ℝ × Bool)).map Prod.snd)))).IsClassOf X := by
  have hρ := hr.pos
  have hH := hr.height_pos
  have h1 := hr.lt_one
  have h2 := hr.lt_centre
  have hh : H / 5 ≤ H := by linarith
  set φ : ℝ → ℝ := fun z => 2 * π * ((-ε : ℤ) : ℝ) * lowerTurn ((z + 0) / H) with hφ
  have hcd : ContDiff ℝ ∞ φ := contDiff_turns H 0 (-ε) contDiff_lowerTurn
  have heq : ∀ z ∈ Icc (0 : ℝ) (H / 5), memberPhase H ε z = φ z := fun z hz => by
    have : z / H ≤ 2 / 5 := by
      rw [div_le_iff₀ hH]
      linarith [hz.2]
    simp only [hφ, memberPhase, middleTurn_of_le this, add_zero, Int.cast_neg]
    ring
  have hmember := hr.isCableRing_member ε
  have hgr : ∀ (x : ℝ) (d : Bool), graphRays (H / 5) (spunPath x₀ x (memberPhase H ε)) d =
      graphRays (H / 5) (spunPath x₀ x φ) d := fun x d =>
    TangleB.Curve.graphRays_congr (by linarith)
      (differentiable_spunPath x₀ x hmember.phase_contDiff) (differentiable_spunPath x₀ x hcd)
      (fun z hz => by simp only [spunPath, heq z hz]) d
  have hgf : ∀ x : ℝ,
      graphFrames (H / 5) (spunPath x₀ x (memberPhase H ε)) (memberPhase H ε) =
        graphFrames (H / 5) (spunPath x₀ x φ) φ := fun x =>
    TangleB.Curve.graphFrames_congr (fun z hz => by simp only [spunPath, heq z hz])
      (fun z hz => by rw [heq z hz]) fun z hz => by rw [heq z hz]
  refine TangleB.FramedHom.isClassOf_tensor_twistWordAut_zpow_of_sets (R := r - ρ) (φ := φ)
    (x₀ := x₀) (H := H / 5) (by simpa using hr.sorted) (by simp)
    (fun q hq => (hr.cable_mem q hq).trans (by linarith)) (by simp) (by linarith) (by linarith)
    (by linarith) ?_ (by linarith) (hX.2.1.trans (sub_zero _)) hcd ?_ ?_ ?_ ?_
  · rw [hX.1]
    show _ < x₀ + r + 2 * ρ
    linarith
  · simp [hφ, lowerTurn_of_le (show (0 : ℝ) ≤ 1 / 20 by norm_num)]
  · simp only [hφ, lowerTurn_of_ge (show 3 / 20 ≤ (H / 5 + 0) / H by
      rw [le_div_iff₀ hH]; linarith)]
    ring
  · ext ⟨p, v⟩
    simp only [List.append_nil, List.not_mem_nil, iUnion_of_empty, iUnion_empty, empty_union,
      mem_iUnion]
    rw [hX.2.2.1, hmember.orientedCarrier_tangle]
    simp only [show p + (0, 0, 0) = p by simp, sub_zero, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, hq, hqm⟩ | ⟨s, k, -, e⟩, hz⟩
      · refine ⟨q, hq, ?_⟩
        rw [← hgr, mem_graphRays_iff_of_le hh]
        exact ⟨hqm, hz.2⟩
      · exfalso
        have e' := congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) (Prod.mk.inj e).1
        simp only [memberCircle, cylPoint] at e'
        nlinarith [hz.2, (ringLevel_mem s).1]
    · rintro ⟨q, hq, hqm⟩
      rw [← hgr, mem_graphRays_iff_of_le hh] at hqm
      obtain ⟨z, hz, k, hk, e⟩ := hqm.1
      exact ⟨Or.inl ⟨q, hq, hqm.1⟩, by rw [(Prod.mk.inj e).1]; exact hz.1, hqm.2⟩
  · ext ⟨p, v⟩
    simp only [List.append_nil, List.not_mem_nil, iUnion_of_empty, iUnion_empty, empty_union,
      mem_iUnion]
    rw [hX.2.2.2, hmember.framing_tangle]
    simp only [show p + (0, 0, 0) = p by simp, sub_zero, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, hq, hqm⟩ | ⟨s, e⟩, hz⟩
      · refine ⟨q, hq, ?_⟩
        rw [← hgf, mem_graphFrames_iff_of_le hh]
        exact ⟨hqm, hz.2⟩
      · exfalso
        have e' := congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) (Prod.mk.inj e).1
        simp only [memberCircle, cylPoint] at e'
        nlinarith [hz.2, (ringLevel_mem s).1]
    · rintro ⟨q, hq, hqm⟩
      rw [← hgf, mem_graphFrames_iff_of_le hh] at hqm
      obtain ⟨z, hz, e⟩ := hqm.1
      exact ⟨Or.inl ⟨q, hq, hqm.1⟩, by rw [(Prod.mk.inj e).1]; exact hz.1, hqm.2⟩

/-- Between the bends the cable and the rising leg make `ε` turns beside the falling leg. -/
theorem IsRingRoom.isClassOf_middle (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ)
    (hX : X.IsSlabOf (hr.isCableRing_member ε).tangle (3 * H / 8) (5 * H / 8)) :
    (stacking.tensor (strands (([] : List (ℝ × Bool)).map Prod.snd))
      (stacking.tensor
        (stacking.real (twistWordAut ((cable ++ [(x₀ + (r - ρ), false)]).map Prod.snd) ^ ε).hom)
        (strands ([(x₀ + (r + ρ), true)].map Prod.snd)))).IsClassOf X := by
  have hρ := hr.pos
  have hH := hr.height_pos
  have h1 := hr.lt_one
  have h2 := hr.lt_centre
  have hmember := hr.isCableRing_member ε
  have hle : (5 * H / 8 - 3 * H / 8) = H / 4 := by ring
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ,
      φ = fun z => 2 * π * (ε : ℝ) * middleTurn ((z + 3 * H / 8) / H) := ⟨_, rfl⟩
  have hcd : ContDiff ℝ ∞ φ := hφ ▸ contDiff_turns H _ ε contDiff_middleTurn
  have hper : ∀ z ∈ Icc (0 : ℝ) (H / 4), cos (memberPhase H ε (z + 3 * H / 8)) = cos (φ z) ∧
      sin (memberPhase H ε (z + 3 * H / 8)) = sin (φ z) := fun z hz => by
    have hl : 3 / 20 ≤ (z + 3 * H / 8) / H := by
      rw [le_div_iff₀ hH]
      linarith [hz.1]
    have e : memberPhase H ε (z + 3 * H / 8) = φ z + ((-ε : ℤ) : ℝ) * (2 * π) := by
      simp only [hφ, memberPhase, lowerTurn_of_ge hl, Int.cast_neg]
      ring
    rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  have hsp : ∀ q : ℝ × Bool, ∀ z ∈ Icc (0 : ℝ) (H / 4),
      spunPath x₀ q.1 (memberPhase H ε) (z + 3 * H / 8) = spunPath x₀ q.1 φ z := fun q z hz => by
    simp only [spunPath, (hper z hz).1, (hper z hz).2]
  have hcab : ∀ q : ℝ × Bool,
      (∀ p v, (p + (0, 0, 3 * H / 8), v) ∈ graphRays H (spunPath x₀ q.1 (memberPhase H ε)) q.2 ∧
        p.2.2 ∈ Icc 0 (H / 4) ↔ (p, v) ∈ graphRays (H / 4) (spunPath x₀ q.1 φ) q.2) ∧
      ∀ p v, (p + (0, 0, 3 * H / 8), v) ∈
          graphFrames H (spunPath x₀ q.1 (memberPhase H ε)) (memberPhase H ε) ∧
        p.2.2 ∈ Icc 0 (H / 4) ↔ (p, v) ∈ graphFrames (H / 4) (spunPath x₀ q.1 φ) φ := fun q => by
    refine ⟨fun p v => ?_, fun p v => ?_⟩
    · have hd : Differentiable ℝ fun z =>
          spunPath x₀ q.1 (memberPhase H ε) (z + 3 * H / 8) :=
        (differentiable_spunPath x₀ q.1 hmember.phase_contDiff).comp
          (differentiable_id.add_const _)
      rw [mem_graphRays_shift (by linarith) (by linarith), TangleB.Curve.graphRays_congr
        (by linarith) hd (differentiable_spunPath x₀ q.1 hcd) (hsp q)]
    · rw [mem_graphFrames_shift (by linarith) (by linarith),
        TangleB.Curve.graphFrames_congr (hsp q) (fun z hz => (hper z hz).2)
          fun z hz => (hper z hz).1]
  -- the two legs
  have hleg : ∀ s, ringLevel s ∈ Icc (3 / 8 : ℝ) (5 / 8) →
      (1 / 2 < sin (2 * π * s) ∨ sin (2 * π * s) < -(1 / 2)) := fun s hs => by
    have h3 := sin_sq_add_cos_sq (2 * π * s)
    obtain ⟨ha, hb⟩ := hs
    simp only [ringLevel] at ha hb
    rcases le_or_gt 0 (sin (2 * π * s)) with hs | hs
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  have hex : ∀ z ∈ Icc (0 : ℝ) (H / 4), ∀ up : Bool, ∃ s, H * ringLevel s = z + 3 * H / 8 ∧
      if up then 1 / 2 < sin (2 * π * s) else sin (2 * π * s) < -(1 / 2) := fun z hz up => by
    have hm : (z + 3 * H / 8) / H ∈ Icc (3 / 8 : ℝ) (5 / 8) :=
      ⟨by rw [le_div_iff₀ hH]; linarith [hz.1], by rw [div_le_iff₀ hH]; linarith [hz.2]⟩
    obtain ⟨s, hs, hsin⟩ := exists_ringLevel_eq (x := (z + 3 * H / 8) / H)
      ⟨by linarith [hm.1], by linarith [hm.2]⟩ up
    refine ⟨s, by rw [hs]; field_simp, ?_⟩
    rcases hleg s (hs ▸ hm) with h | h <;> cases up
    · simp only [Bool.false_eq_true, if_false] at hsin
      linarith
    · exact h
    · exact h
    · simp only [if_true] at hsin
      linarith
  have hlev : ∀ (p : ℝ × ℝ × ℝ) s, p + (0, 0, 3 * H / 8) = memberCircle x₀ r ρ H ε s →
      p.2.2 ∈ Icc 0 (H / 4) → ringLevel s ∈ Icc (3 / 8 : ℝ) (5 / 8) := fun p s e hz => by
    have e' : p.2.2 + 3 * H / 8 = H * ringLevel s := congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) e
    constructor <;> nlinarith [hz.1, hz.2]
  have hlegSlope : ∀ z, deriv (spunPath x₀ (x₀ + (r - ρ)) φ) z =
      deriv (spunPath x₀ (x₀ + (r - ρ)) fun z => 2 * π * ε * middleTurn (z / H))
        (z + 3 * H / 8) := fun z => by
    rw [← deriv_comp_add_const, hφ]
    rfl
  refine TangleB.FramedHom.isClassOf_tensor_twistWordAut_zpow_of_sets (R := r - ρ / 2) (φ := φ)
    (x₀ := x₀) (H := H / 4) ?_ (by simp) ?_ ?_ (by linarith) (by linarith) (by linarith) ?_
    (by linarith) (hX.2.1.trans hle) hcd ?_ ?_ ?_ ?_
  · simp only [List.nil_append, List.pairwise_append, List.mem_append, List.mem_singleton,
      List.pairwise_singleton, hr.sorted, true_and]
    refine ⟨fun q hq q' e => ?_, fun q hq q' e => ?_⟩
    · subst e
      have := abs_lt.1 (hr.cable_mem q hq)
      dsimp only
      linarith
    · subst e
      rcases hq with hq | rfl
      · have := abs_lt.1 (hr.cable_mem q hq)
        dsimp only
        linarith
      · dsimp only
        linarith
  · simp only [List.mem_append, List.mem_singleton]
    rintro q (hq | rfl)
    · exact (hr.cable_mem q hq).trans (by linarith)
    · rw [abs_lt]
      constructor <;> dsimp only <;> linarith
  · simp only [List.mem_singleton]
    rintro q rfl
    rw [hX.1]
    refine ⟨by dsimp only; linarith, ?_⟩
    show x₀ + (r + ρ) < x₀ + r + 2 * ρ
    linarith
  · rw [hX.1]
    show _ < x₀ + r + 2 * ρ
    linarith
  · rw [hφ]
    simp only [middleTurn_of_le (show (0 + 3 * H / 8) / H ≤ 2 / 5 by
      rw [div_le_iff₀ hH]; linarith), mul_zero]
  · rw [hφ]
    simp only [middleTurn_of_ge (show 3 / 5 ≤ (H / 4 + 3 * H / 8) / H by
      rw [le_div_iff₀ hH]; linarith)]
    ring
  · ext ⟨p, v⟩
    rw [hX.2.2.1, hle, hmember.orientedCarrier_tangle]
    simp only [List.nil_append, mem_union, mem_iUnion, mem_ofPred_eq, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro ⟨⟨q, hq, hqm⟩ | ⟨s, k, hk, e⟩, hz⟩
      · exact Or.inr ⟨q, Or.inl hq, ((hcab q).1 p v).1 ⟨hqm, hz⟩⟩
      obtain ⟨ep, ev⟩ := Prod.mk.inj e
      have ez : p.2.2 + 3 * H / 8 = H * ringLevel s :=
        congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) ep
      rcases hleg s (hlev p s ep hz) with hs | hs
      · refine Or.inr ⟨_, Or.inr rfl, p.2.2, hz, k * (H * (π / 2 * sin (2 * π * s))),
          mul_pos hk (by positivity), Prod.ext ?_ ?_⟩
        · have ep' := ep.trans (memberCircle_of_half_lt_sin x₀ r ρ H ε hs).1
          obtain ⟨x, y, z⟩ := p
          simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at ep' ez ⊢
          simp only [spunPath, hφ, show (z + 3 * H / 8) / H = ringLevel s by
            rw [ez]; field_simp, add_sub_cancel_left]
          exact ⟨ep'.1, ep'.2.1, trivial⟩
        · show v = _
          rw [ev, deriv_memberCircle_of_half_lt_sin x₀ r ρ H ε hH.ne' hs, hlegSlope, ez,
            smul_smul]
          simp
      · refine Or.inl ⟨_, rfl, p.2.2, hz, k * -(H * (π / 2 * sin (2 * π * s))), ?_,
          Prod.ext ?_ ?_⟩
        · exact mul_pos hk (neg_pos.2 (mul_neg_of_pos_of_neg hH
            (mul_neg_of_pos_of_neg (by positivity) (by linarith))))
        · have ep' := ep.trans (memberCircle_of_sin_lt x₀ r ρ H ε hs).1
          obtain ⟨x, y, z⟩ := p
          simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at ep' ⊢
          exact ⟨ep'.1, ep'.2.1, trivial⟩
        · show v = _
          rw [ev, deriv_memberCircle_of_sin_lt x₀ r ρ H ε hs, deriv_const]
          simp
    · rintro (⟨q, rfl, z, hz, k, hk, e⟩ | ⟨q, hq | rfl, hqm⟩)
      · obtain ⟨s, hs, hsin⟩ := hex z hz false
        simp only [Bool.false_eq_true, if_false] at hsin
        obtain ⟨ep, ev⟩ := Prod.mk.inj e
        have hneg : H * (π / 2 * sin (2 * π * s)) < 0 :=
          mul_neg_of_pos_of_neg hH (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        refine ⟨Or.inr ⟨s, k / -(H * (π / 2 * sin (2 * π * s))), div_pos hk (neg_pos.2 hneg),
          Prod.ext ?_ ?_⟩, by rw [ep]; exact hz⟩
        · show p + _ = _
          rw [ep, (memberCircle_of_sin_lt x₀ r ρ H ε hsin).1, hs]
          simp
        · show v = _
          rw [ev, deriv_memberCircle_of_sin_lt x₀ r ρ H ε hsin, deriv_const]
          simp only [if_true, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.fst_zero, Prod.snd_zero,
            mul_one, Prod.mk.injEq, true_and]
          rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
      · obtain ⟨hqm, hz⟩ := ((hcab q).1 p v).2 hqm
        exact ⟨Or.inl ⟨q, hq, hqm⟩, hz⟩
      · obtain ⟨z, hz, k, hk, e⟩ := hqm
        obtain ⟨s, hs, hsin⟩ := hex z hz true
        simp only [if_true] at hsin
        obtain ⟨ep, ev⟩ := Prod.mk.inj e
        have hpos : 0 < H * (π / 2 * sin (2 * π * s)) := by positivity
        refine ⟨Or.inr ⟨s, k / (H * (π / 2 * sin (2 * π * s))), div_pos hk hpos,
          Prod.ext ?_ ?_⟩, by rw [ep]; exact hz⟩
        · show p + _ = _
          rw [ep, (memberCircle_of_half_lt_sin x₀ r ρ H ε hsin).1, hs, hφ]
          simp [spunPath, show ringLevel s = (z + 3 * H / 8) / H by rw [← hs]; field_simp]
        · show v = _
          rw [ev, deriv_memberCircle_of_half_lt_sin x₀ r ρ H ε hH.ne' hsin, hlegSlope, ← hs,
            smul_smul, div_mul_cancel₀ _ hpos.ne']
          simp
  · ext ⟨p, v⟩
    rw [hX.2.2.2, hle, hmember.framing_tangle]
    simp only [List.nil_append, mem_union, mem_iUnion, mem_ofPred_eq, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro ⟨⟨q, hq, hqm⟩ | ⟨s, e⟩, hz⟩
      · exact Or.inr ⟨q, Or.inl hq, ((hcab q).2 p v).1 ⟨hqm, hz⟩⟩
      obtain ⟨ep, ev⟩ := Prod.mk.inj e
      have ez : p.2.2 + 3 * H / 8 = H * ringLevel s :=
        congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) ep
      obtain ⟨x, y, z⟩ := p
      have ez' : (z + 3 * H / 8) / H = ringLevel s := by
        rw [show z + 3 * H / 8 = H * ringLevel s from ez]
        field_simp
      rcases hleg s (hlev _ s ep hz) with hs | hs
      · rw [(memberCircle_of_half_lt_sin x₀ r ρ H ε hs).1] at ep
        rw [(memberCircle_of_half_lt_sin x₀ r ρ H ε hs).2] at ev
        simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at ep
        exact Or.inr ⟨_, Or.inr rfl, z, hz, by
          simp [spunPath, hφ, ez', ep.1, ep.2.1, ev]⟩
      · rw [(memberCircle_of_sin_lt x₀ r ρ H ε hs).1] at ep
        rw [(memberCircle_of_sin_lt x₀ r ρ H ε hs).2] at ev
        simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at ep
        exact Or.inl ⟨_, rfl, z, hz, by simp [ep.1, ep.2.1, ev]⟩
    · rintro (⟨q, rfl, z, hz, e⟩ | ⟨q, hq | rfl, hqm⟩)
      · obtain ⟨s, hs, hsin⟩ := hex z hz false
        simp only [Bool.false_eq_true, if_false] at hsin
        obtain ⟨ep, ev⟩ := Prod.mk.inj e
        refine ⟨Or.inr ⟨s, ?_⟩, by rw [ep]; exact hz⟩
        rw [ep, ev, (memberCircle_of_sin_lt x₀ r ρ H ε hsin).1,
          (memberCircle_of_sin_lt x₀ r ρ H ε hsin).2, hs]
        simp
      · obtain ⟨hqm, hz⟩ := ((hcab q).2 p v).2 hqm
        exact ⟨Or.inl ⟨q, hq, hqm⟩, hz⟩
      · obtain ⟨z, hz, e⟩ := hqm
        obtain ⟨s, hs, hsin⟩ := hex z hz true
        simp only [if_true] at hsin
        obtain ⟨ep, ev⟩ := Prod.mk.inj e
        refine ⟨Or.inr ⟨s, ?_⟩, by rw [ep]; exact hz⟩
        rw [ep, ev, (memberCircle_of_half_lt_sin x₀ r ρ H ε hsin).1,
          (memberCircle_of_half_lt_sin x₀ r ρ H ε hsin).2, hs, hφ]
        simp [spunPath, show ringLevel s = (z + 3 * H / 8) / H by rw [← hs]; field_simp]

end StatementNotions.BlowDown

end
