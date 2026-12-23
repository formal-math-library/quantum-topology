import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SquareReplacement
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SmoothedCode

/-!
# Oriented smoothings of projections

The link of the smoothed pieces projects to the smoothed code: going on from a visit at the
smoothed crossing by the other branch is the successor of the smoothed state.
-/

noncomputable section

open Set Function
open scoped Topology

namespace Canon

namespace Link

variable {L : Link} {p : Bool → Fin L.numComponents × ℝ}

/-- The pieces that miss the crossing are whole circles, so their points may be shifted by a
turn, along the link and along the smoothed link. -/
lemma exists_wrap {m : ℕ} {place : L.Piece p → ℝ → Fin m × ℝ}
    (hend : ∀ β, SameParam (place β (pieceLength β)) (place (pieceNext β) 0))
    (haff : ∀ β, ∃ (i : Fin m) (o μ : ℝ), 0 < μ ∧ ∀ a, place β a = (i, o + μ * a))
    (k : {k : Fin L.numComponents // ∀ b, (p b).1 ≠ k}) (x : ℝ) :
    SameParam (place (.inl k) x) (place (.inl k) (Int.fract x)) ∧
      SameParam (piecePoint (.inl k : L.Piece p) x)
        (piecePoint (.inl k : L.Piece p) (Int.fract x)) := by
  obtain ⟨i, o, μ, -, hμ⟩ := haff (.inl k)
  obtain ⟨-, n, hn⟩ := hend (.inl k)
  simp only [pieceNext, Sum.map_inl, id, pieceLength, Sum.elim_inl, hμ] at hn
  refine ⟨?_, rfl, -⌊x⌋, by simp [piecePoint, Int.fract, sub_eq_add_neg]⟩
  refine ⟨by rw [hμ, hμ], n * ⌊x⌋, ?_⟩
  simp only [hμ, Int.fract]
  push_cast
  linear_combination (⌊x⌋ : ℝ) * hn

/-- A piece that misses the crossing is run along at speed one on the smoothed link: it is a
component of the link, moved by a translation of the parameter. -/
lemma exists_translate {L' : Link} {K : CornerData L p}
    {place : L.Piece p → ℝ → Fin L'.numComponents × ℝ}
    (hend : ∀ β, SameParam (place β (pieceLength β)) (place (pieceNext β) 0))
    (haff : ∀ β, ∃ (i : Fin L'.numComponents) (o μ : ℝ), 0 < μ ∧ ∀ a, place β a = (i, o + μ * a))
    (hcurve : ∀ β a, a ∈ Ioo (-K.radius) (pieceLength β) →
      L'.curve (place β a).1 (place β a).2 = K.pieceCurve β a)
    (k : Fin L.numComponents) (hk : ∀ b, (p b).1 ≠ k) :
    ∃ (i : Fin L'.numComponents) (o : ℝ), ∀ t, L'.curve i (o + t) = L.curve k t := by
  obtain ⟨i, o, μ, hμ, hpl⟩ := haff (.inl ⟨k, hk⟩)
  have key : ∀ t, L'.curve i (o + μ * t) = L.curve k t := fun t => by
    have h₁ := L'.curve_eq_of_sameParam (exists_wrap hend haff ⟨k, hk⟩ t).1
    have h₂ := hcurve (.inl ⟨k, hk⟩) (Int.fract t)
      ⟨by linarith [Int.fract_nonneg t, K.radius_pos], Int.fract_lt_one t⟩
    simp only [hpl] at h₁ h₂
    rw [← h₁, h₂]
    show L.curve k (Int.fract t) = L.curve k t
    rw [Int.fract]
    simpa using (L.periodic k).sub_int_mul_eq (x := t) (n := ⌊t⌋)
  obtain ⟨-, n, hn⟩ := hend (.inl ⟨k, hk⟩)
  simp only [pieceNext, Sum.map_inl, id, pieceLength, Sum.elim_inl, hpl, mul_zero, add_zero,
    mul_one] at hn
  have hμn : μ = ((-n : ℤ) : ℝ) := by push_cast; linarith
  suffices h : (-n : ℤ) = 1 by
    refine ⟨i, o, fun t => ?_⟩
    have := key t
    rwa [hμn, h, Int.cast_one, one_mul] at this
  have hpos : 0 < (-n : ℤ) := by exact_mod_cast hμn ▸ hμ
  by_contra hne
  have h : L.curve k μ⁻¹ = L.curve k 0 := by
    rw [← key, ← key, mul_inv_cancel₀ hμ.ne', mul_zero, add_zero]
    exact L'.periodic i o
  obtain ⟨-, m, hm⟩ := L.eq_imp _ _ _ _ h
  have h₂ : (2 : ℝ) ≤ μ := by rw [hμn]; exact_mod_cast (show (2 : ℤ) ≤ -n by omega)
  have h₃ : μ⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h₂
  have h₄ := inv_pos.2 hμ
  have hm' : (m : ℝ) = -μ⁻¹ := by linarith
  have : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
  have : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at *
  omega

end Link

namespace LinkDiagram

open Link SkeinState

variable {D : LinkDiagram} {L : Link}

/-- The link whose corners replace the square of a chart at a crossing projects to the oriented
smoothing of the crossing. -/
theorem exists_smooth_of_visits (hg : L.IsGeneric)
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hP : D.IsVisitList L P)
    (c : Fin D.numCrossings) (K : CornerData L fun b => P (c, b)) :
    ∃ L' : Link, (D.smooth c).IsProjectionOf L' ∧ K.IsSquareReplacement L' K.corner ∧
      L'.image = (⋃ β, K.pieceCurve β '' Ico 0 (Link.pieceLength β)) ∧
      (∀ β, ∀ a ∈ Ico 0 (Link.pieceLength β), ∃ (i : Fin L'.numComponents) (o μ : ℝ), 0 < μ ∧
        ∀ᶠ x in 𝓝 a, L'.curve i (o + μ * x) = K.pieceCurve β x) ∧
      (∀ k, (∀ b, (P (c, b)).1 ≠ k) →
        ∃ (i : Fin L'.numComponents) (o : ℝ), ∀ t, L'.curve i (o + t) = L.curve k t) ∧
      ∃ M : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ,
        (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id) ∧
        ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c →
          L'.curve (M w).1 (M w).2 = L.curve (P w).1 (P w).2 := by
  classical
  have hP₀ := hP
  obtain ⟨hinj, hrange, hpartner, -, -, -, hnext⟩ := hP
  have hmem : ∀ w, (P w).2 ∈ Ico (0 : ℝ) 1 := fun w => ((hrange _).1 ⟨w, rfl⟩).1
  have hPinj : ∀ {v w}, SameParam (P v) (P w) → v = w := fun h =>
    hinj (L.eq_of_sameParam_of_mem (hmem _) (hmem _) h)
  revert K
  set p : Bool → Fin L.numComponents × ℝ := fun b => P (c, b)
  intro K
  have hne : ¬SameParam (p true) (p false) := fun h => by simpa using hPinj h
  obtain ⟨L', place, hg', haff, hend, hcover, hplace, hmid, hmeet, hcurve⟩ := K.exists_link hg
  choose B A hA hB using fun w => Link.exists_piecePoint (p := p) hne (P w)
  have hstart : ∀ b, B (c, b) = .inr b ∧ A (c, b) = 0 := fun b =>
    Link.piecePoint_injective hne (hA _) (a' := 0) (β' := .inr b)
      ⟨le_rfl, Link.pieceLength_pos _⟩ ((hB (c, b)).trans ⟨rfl, 0, by simp [p, Link.piecePoint]⟩)
  set sw : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool := fun w =>
    if w.1 = c then (c, !w.2) else w
  have hswc : ∀ b, sw (c, b) = (c, !b) := fun b => if_pos rfl
  have hswne : ∀ {w : Fin D.numCrossings × Bool}, w.1 ≠ c → sw w = w := fun h => if_neg h
  have hsw : Involutive sw := by
    rintro ⟨d, b⟩
    by_cases h : d = c
    · subst h
      rw [hswc, hswc, Bool.not_not]
    · rw [hswne (w := (d, b)) h, hswne (w := (d, b)) h]
  set τ := smoothPerm D.visitPerm c
  have hτ : ∀ w, τ w = D.visitPerm (sw w) := by
    rintro ⟨d, b⟩
    by_cases h : d = c
    · subst h
      rw [hswc]
      exact smoothPerm_apply_visit _ _ _
    · rw [hswne (w := (d, b)) h]
      exact smoothPerm_apply_of_ne h
  have hfr := L'.sameParam_fract'
  -- the places of the visits on the new link
  set M : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ := fun w =>
    ((place (B (sw w)) (A (sw w))).1, Int.fract (place (B (sw w)) (A (sw w))).2)
  have hMp : ∀ w, SameParam (M w) (place (B (sw w)) (A (sw w))) := fun w => hfr _
  have hM : ∀ x y, SameParam (M x) (M y) → x = y := fun x y h => by
    obtain ⟨e₁, e₂⟩ := hplace _ _ _ _ (hA _) (hA _) ((hMp x).symm.trans (h.trans (hMp y)))
    refine hsw.injective (hPinj ?_)
    have := hB (sw x)
    rw [e₁, e₂] at this
    exact this.symm.trans (hB (sw y))
  have hMnext : ∀ w, (M (τ w)).1 = (M w).1 ∧ ∀ z, (M z).1 = (M w).1 →
      circleGap (M w).2 (M (τ w)).2 ≤ circleGap (M w).2 (M z).2 := by
    intro w
    set u := sw w with hu
    set β := B u with hβ
    set a := A u with ha
    set z := D.visitPerm u
    obtain ⟨hzc, hzmin⟩ := hnext u
    set d := circleGap (P u).2 (P z).2 with hd
    have hd0 : 0 < d := circleGap_pos _ _
    obtain ⟨i, o, μ, hμ, hpl⟩ := haff β
    obtain ⟨huc, n, hn⟩ := hB u
    -- the end of an arc is the next visit at the latest
    have hle : ∀ b, β = .inr b → a + d ≤ Link.pieceLength β := by
      intro b hb
      have he : (P (c, L.endBranch p b)).1 = (P u).1 := by
        rw [← huc, ← hβ, hb]
        exact Link.endBranch_fst (p := p) b
      obtain ⟨k, hk⟩ := Link.exists_start_add_pieceLength (L := L) (p := p) b
      have hlt : a < Link.pieceLength β := (hA u).2
      have := hzmin _ he
      rw [circleGap_eq (d := Link.pieceLength β - a) (sub_pos.2 hlt)
        (by linarith [Link.pieceLength_le_one β, (hA u).1])
        ⟨k + n, by
          rw [← hβ, hb] at hn
          simp only [Link.piecePoint, Sum.elim_inr] at hn
          rw [hb]
          push_cast
          linarith⟩] at this
      linarith
    -- points before the next visit lie on no other piece
    have hwrap : ∀ x, a ≤ x → x < a + d → ∃ β', ∃ a' ∈ Ico 0 (Link.pieceLength β'),
        SameParam (place β x) (place β' a') ∧
          SameParam (Link.piecePoint β x) (Link.piecePoint β' a') := by
      intro x hx₁ hx₂
      rcases hcase : β with k | b
      · exact ⟨.inl k, Int.fract x, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          Link.exists_wrap hend haff k x⟩
      · exact ⟨.inr b, x, ⟨le_trans (hA u).1 hx₁, hcase ▸ hx₂.trans_le (hle b hcase)⟩,
          ⟨rfl, 0, by simp⟩, rfl, 0, by simp⟩
    have hpoint : ∀ x, SameParam ((P u).1, (P u).2 + (x - a)) (Link.piecePoint β x) := by
      intro x
      refine ⟨huc.symm.trans (by rcases hcase : β with k | b <;>
        simp [← hβ, hcase, Link.piecePoint]), -n, ?_⟩
      have h : ∀ y, (Link.piecePoint β y).2 = (Link.piecePoint β 0).2 + y := by
        intro y
        rcases hcase : β with k | b <;> simp [Link.piecePoint]
      rw [← hβ, ← ha] at hn
      rw [h] at hn
      rw [h]
      push_cast
      linarith
    have hzpoint : SameParam (P z) (Link.piecePoint β (a + d)) := by
      refine SameParam.trans (SameParam.symm ?_) (hpoint (a + d))
      obtain ⟨k, hk⟩ := exists_add_circleGap (P u).2 (P z).2
      exact ⟨hzc.symm, -k, by push_cast; linarith⟩
    have htarget : SameParam (M (τ w)) (place β (a + d)) := by
      rw [show τ w = z from hτ w]
      refine (hMp z).trans ?_
      rcases hcase : β with k | b
      · have hz := (hB z).trans ((hcase ▸ hzpoint).trans
          (Link.exists_wrap hend haff k (a + d)).2)
        obtain ⟨e₁, e₂⟩ := Link.piecePoint_injective hne (hA z)
          (⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ : Int.fract (a + d) ∈
            Ico 0 (Link.pieceLength (.inl k : L.Piece p))) hz
        have hzc' : z.1 ≠ c := fun h => by
          rw [show z = (c, z.2) from Prod.ext h rfl, (hstart _).1] at e₁
          exact Sum.inr_ne_inl e₁
        rw [hswne hzc', e₁, e₂]
        exact (Link.exists_wrap hend haff k (a + d)).1.symm
      · rcases (hle b hcase).eq_or_lt with h | h
        · rw [h, hcase]
          have hz : z = (c, L.endBranch p b) := hPinj (by
            rw [h, hcase] at hzpoint
            refine hzpoint.trans ?_
            obtain ⟨k, hk⟩ := Link.exists_start_add_pieceLength (L := L) (p := p) b
            exact ⟨(Link.endBranch_fst (p := p) b).symm, -k, by
              simp only [Link.piecePoint, Sum.elim_inr, p] at hk ⊢; push_cast; linarith⟩)
          rw [hz, hswc, (hstart _).1, (hstart _).2]
          exact (hend (.inr b)).symm
        · obtain ⟨e₁, e₂⟩ := Link.piecePoint_injective hne (hA z) (β' := β) (a' := a + d)
            ⟨by linarith [(hA u).1], h⟩ ((hB z).trans hzpoint)
          have hzc' : z.1 ≠ c := fun hz => by
            rw [show z = (c, z.2) from Prod.ext hz rfl, (hstart _).2] at e₂
            linarith [(hA u).1]
          rw [hswne hzc', e₁, e₂, hcase]
          exact ⟨rfl, 0, by simp⟩
    obtain ⟨hMc, k₁, hk₁⟩ := hMp w
    rw [← hu, ← hβ, ← ha, hpl] at hMc hk₁
    -- no mark is met before that
    have hbefore : ∀ x, (M x).1 = (M w).1 → μ * d ≤ circleGap (M w).2 (M x).2 := by
      intro x hx
      by_contra hlt
      rw [not_le] at hlt
      set g := circleGap (M w).2 (M x).2 with hg
      have hg₀ : 0 < g / μ := div_pos (circleGap_pos _ _) hμ
      have hg₁ : g / μ < d := (div_lt_iff₀ hμ).2 (by linarith)
      obtain ⟨β', a', ha', hp₁, hp₂⟩ := hwrap (a + g / μ) (by linarith) (by linarith)
      have hxg : SameParam (M x) (place β (a + g / μ)) := by
        obtain ⟨k₂, hk₂⟩ := exists_add_circleGap (M w).2 (M x).2
        refine ⟨by rw [hpl]; exact hx.trans hMc, k₁ + k₂, ?_⟩
        simp only at hk₁
        simp only [hpl, mul_add, mul_div_cancel₀ _ hμ.ne']
        rw [← hg] at hk₂
        push_cast
        linarith
      obtain ⟨e₁, e₂⟩ := hplace _ _ _ _ (hA _) ha' ((hMp x).symm.trans (hxg.trans hp₁))
      have hxu : SameParam (P (sw x)) ((P u).1, (P u).2 + g / μ) := by
        have := hB (sw x)
        rw [e₁, e₂] at this
        have hq := hpoint (a + g / μ)
        rw [add_sub_cancel_left] at hq
        exact this.symm.trans (hp₂.symm.trans hq.symm)
      obtain ⟨hxc, k, hk⟩ := hxu
      have := hzmin (sw x) hxc
      rw [circleGap_eq (d := g / μ) hg₀ (by linarith [circleGap_le_one (P u).2 (P z).2])
        ⟨k, by simp only at hk; linarith⟩] at this
      linarith
    have hgap : circleGap (M w).2 (M (τ w)).2 = μ * d := by
      obtain ⟨-, k₂, hk₂⟩ := htarget
      refine circleGap_eq (mul_pos hμ hd0) ((hbefore w rfl).trans (circleGap_le_one _ _))
        ⟨k₂ - k₁, ?_⟩
      simp only at hk₁
      simp only [hpl] at hk₂
      push_cast
      linarith
    refine ⟨htarget.1.trans (by rw [hpl]; exact hMc.symm), fun x hx => ?_⟩
    rw [hgap]
    exact hbefore x hx
  -- the visits away from the crossing lie outside its square
  have hout : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c →
      L'.curve (M w).1 (M w).2 = L.curve (P w).1 (P w).2 ∧
      ∃ r : ℝ, 0 < r ∧ deriv (L'.shadow (M w).1) (M w).2 =
        r • deriv (L.shadow (P w).1) (P w).2 := by
    intro w hw
    have hm : K.IsMiddle (B w) (A w) := by
      refine K.isMiddle_of_meet (hA w) (r := P (w.1, !w.2))
        (fun h => ?_) ?_ fun b h => ?_
      · have := congrArg Prod.snd (hPinj (h.trans (hB w)))
        simp at this
      · rw [← L.shadow_eq_of_sameParam (hB w)]
        exact (hpartner w).symm
      · exact hw (congrArg Prod.fst (hPinj ((hB w).symm.trans h)))
    obtain ⟨h₁, r, hr, h₂⟩ := hmid _ _ (hA w) hm
    have hs := hMp w
    rw [hswne hw] at hs
    refine ⟨?_, r, hr, ?_⟩
    · rw [← L'.curve_eq_of_sameParam hs, h₁, ← L.curve_eq_of_sameParam (hB w)]
    · rw [← L'.deriv_shadow_eq_of_sameParam hs, h₂, ← L.deriv_shadow_eq_of_sameParam (hB w)]
  suffices hV : (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id) from
    ⟨L', hV.isProjectionOf hg', K.isSquareReplacement_pieces hcover hmeet fun β a ha =>
      hcurve β a ⟨by linarith [ha.1, K.radius_pos], ha.2⟩,
      (K.image_eq_and_germ haff hcover hcurve).1, (K.image_eq_and_germ haff hcover hcurve).2,
      exists_translate hend haff hcurve, M, hV, fun w hw => (hout w hw).1⟩
  refine hP₀.isVisitList_smooth_of_marks c
    (fun w => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hM hMnext hout ?_ ?_
  · rintro q hq ⟨r, hr, hne', hsh⟩
    obtain ⟨β, a, ha, hqa⟩ := hcover q
    obtain ⟨β', a', ha', hra⟩ := hcover r
    rw [L'.shadow_eq_of_sameParam hqa, L'.shadow_eq_of_sameParam hra] at hsh
    rcases hmeet β' β a' a ha' ha hsh with ⟨rfl, rfl⟩ | ⟨hm', hm⟩
    · exact absurd (hra.symm.trans hqa) hne'
    have h₁ := (hmid β a ha hm).1
    have h₂ := (hmid β' a' ha' hm').1
    simp only [Link.shadow, h₁, h₂] at hsh
    have hd : L.IsDoublePoint
        ((Link.piecePoint β a).1, Int.fract (Link.piecePoint β a).2) := by
      refine L.isDoublePoint_of_eq (q := Link.piecePoint β' a') ?_ fun h => hne' ?_
      · exact (hsh : L.shadow _ _ = L.shadow _ _).trans
          (L.shadow_eq_of_sameParam (L.sameParam_fract' _))
      · obtain ⟨rfl, rfl⟩ := Link.piecePoint_injective hne ha' ha
          (SameParam.trans h (L.sameParam_fract' _))
        exact hra.symm.trans hqa
    obtain ⟨u, hu⟩ := (hrange _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hd⟩
    obtain ⟨rfl, rfl⟩ := Link.piecePoint_injective hne (hA u) ha
      ((hB u).trans (hu ▸ L.sameParam_fract' _))
    have huc : u.1 ≠ c := fun h => by
      have e : u = (c, u.2) := Prod.ext h rfl
      have := (hm u.2 (e ▸ (hstart u.2).1)).1
      rw [e, (hstart _).2] at this
      linarith [K.radius_pos]
    exact ⟨u, huc, (hswne huc ▸ hMp u).trans hqa⟩
  · -- the circles without visits are the pieces of the components without visits
    have hmissed : ∀ j : {j // ∀ w, (P w).1 ≠ j}, ∀ b, (p b).1 ≠ j.1 := fun j b => j.2 (c, b)
    -- a mark on a circle of a missed piece comes from a visit on that component
    have hinl : ∀ (k : {k // ∀ b, (p b).1 ≠ k}) w, (M w).1 = (place (.inl k) 0).1 →
        (P (sw w)).1 = k.1 := by
      intro k w hw
      obtain ⟨i, o, μ, hμ, hpl⟩ := haff (.inl k)
      have h₁ : SameParam (M w) (place (.inl k) (((M w).2 - o) / μ)) := by
        refine ⟨by rw [hw, hpl, hpl], 0, ?_⟩
        simp only [hpl, mul_div_cancel₀ _ hμ.ne']
        simp
      obtain ⟨e₁, -⟩ := hplace _ _ _ _ (hA _)
        (⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ : Int.fract (((M w).2 - o) / μ) ∈
          Ico 0 (Link.pieceLength (.inl k : L.Piece p)))
        ((hMp w).symm.trans (h₁.trans (Link.exists_wrap hend haff k _).1))
      have := (hB (sw w)).1
      rw [e₁] at this
      exact this.symm
    refine Nat.card_congr (Equiv.ofBijective (fun j : {j // ∀ w, (P w).1 ≠ j} =>
      (⟨(place (.inl ⟨j.1, hmissed j⟩) 0).1, fun w h => j.2 _ (hinl _ _ h)⟩ :
        {i : Fin L'.numComponents // ∀ w, (M w).1 ≠ i})) ⟨fun j j' h => ?_, ?_⟩)
    · obtain ⟨i, o, μ, hμ, hpl⟩ := haff (.inl ⟨j.1, hmissed j⟩)
      obtain ⟨i', o', μ', hμ', hpl'⟩ := haff (.inl ⟨j'.1, hmissed j'⟩)
      have h' : i = i' := by simpa [hpl, hpl'] using congrArg Subtype.val h
      obtain ⟨hs₁, -⟩ := Link.exists_wrap hend haff ⟨j.1, hmissed j⟩ ((o' - o) / μ)
      have h₁ : SameParam (place (.inl ⟨j'.1, hmissed j'⟩) 0)
          (place (.inl ⟨j.1, hmissed j⟩) ((o' - o) / μ)) :=
        ⟨by rw [hpl, hpl']; exact h'.symm, 0, by simp [hpl, hpl', mul_div_cancel₀ _ hμ.ne']⟩
      obtain ⟨e₁, -⟩ := hplace _ _ _ _ ⟨le_rfl, Link.pieceLength_pos _⟩
        (⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ : Int.fract ((o' - o) / μ) ∈
          Ico 0 (Link.pieceLength (.inl ⟨j.1, hmissed j⟩ : L.Piece p))) (h₁.trans hs₁)
      simp only [Sum.inl.injEq, Subtype.mk.injEq] at e₁
      exact Subtype.ext e₁.symm
    · rintro ⟨i, hi⟩
      obtain ⟨β, a, ha, hia, -⟩ := hcover (i, 0)
      obtain ⟨i', o, μ, -, hpl⟩ := haff β
      have hi' : ∀ x, (place β x).1 = i := fun x =>
        (by rw [hpl, hpl] : (place β x).1 = (place β a).1).trans hia
      rcases β with k | b
      · refine ⟨⟨k.1, fun w hw => ?_⟩, Subtype.ext (hi' 0)⟩
        have hwc : w.1 ≠ c := fun h => k.2 w.2
          (by rw [← hw, show w = (c, w.2) from Prod.ext h rfl])
        obtain ⟨e₁, -⟩ := Link.piecePoint_injective hne (hA w)
          (β' := .inl k) (a' := Int.fract (P w).2) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          ((hB w).trans ⟨hw, -⌊(P w).2⌋, by
            simp [Link.piecePoint, Int.fract, sub_eq_add_neg]⟩)
        refine hi w ?_
        rw [← hi' (A w), ← e₁, (hMp w).1, hswne hwc]
      · refine absurd ?_ (hi (c, !b))
        rw [(hMp _).1, hswc, Bool.not_not, (hstart b).1, (hstart b).2]
        exact hi' 0

/-- Every oriented smoothing of a diagram of a link is a diagram of a link. -/
theorem IsProjectionOf.exists_smooth (hD : D.IsProjectionOf L) (c : Fin D.numCrossings) :
    ∃ L' : Link, (D.smooth c).IsProjectionOf L' := by
  obtain ⟨P, hP⟩ := hD.exists_visits
  have hne : ¬SameParam (P (c, true)) (P (c, false)) := fun h => by
    simpa using hP.injective (L.eq_of_sameParam_of_mem ((hP.mem_range _).1 ⟨_, rfl⟩).1
      ((hP.mem_range _).1 ⟨_, rfl⟩).1 h)
  obtain ⟨K⟩ := hD.1.nonempty_cornerData (p := fun b => P (c, b)) hne (hP.partner (c, true))
  obtain ⟨L', h, -⟩ := exists_smooth_of_visits hD.1 hP c K
  exact ⟨L', h⟩

end LinkDiagram

end Canon
