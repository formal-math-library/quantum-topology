import Canon.Other.Proofs.Lemmas.Braid.Braiding.Marked
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.ArcStrand
import Canon.Other.Proofs.Lemmas.Braid.Closure.SwitchedLabels
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SwitchArcs
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.MatchedHeights

/-!
# One word for all switchings of switch pairs

A link with switch pairs is braided so that one word carries the pairs: the two letters of a pair
have opposite signs and one pair of strands, different pairs come one after the other, and
reversing the letters of some pairs gives words whose closures present the surgeries on the link
with these pairs switched.

## Main results

* `Canon.Link.SwitchPairs.exists_switchWord`
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace Canon.Link.SwitchPairs

open Braiding BraidGroup BraidWord

variable {L : Link} {d : ℕ} (P : L.SwitchPairs d)

/-- Heights that switch the marks of the pairs outside `S` and keep the other crossings have the
order of heights that switch the pairs outside `S`. -/
theorem IsSwitching.lt_of_lt (hL : L.IsGeneric) {S : Finset (Fin d)}
    {f g : Fin L.numComponents → ℝ → ℝ} (hf : P.IsSwitching S f)
    (hpg : ∀ i, Periodic (g i) 1) (hsg : L.SeparatesDoublePoints g)
    (hmarked : ∀ m : Fin d × Bool,
      g (P.mark false m).1 (P.mark false m).2 < g (P.mark true m).1 (P.mark true m).2 ↔ m.1 ∈ S)
    (hother : ∀ x y : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = L.shadow y.1 y.2 →
      reduceParam x ≠ reduceParam y →
      (∀ m, L.shadow x.1 x.2 ≠ L.shadow (P.mark true m).1 (P.mark true m).2) →
        (g y.1 y.2 < g x.1 x.2 ↔ L.curve y.1 y.2 2 < L.curve x.1 x.2 2))
    {p q : Fin L.numComponents × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1)
    (hpq : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hlt : f p.1 p.2 < f q.1 q.2) :
    g p.1 p.2 < g q.1 q.2 := by
  have hval : ∀ {x y : Fin L.numComponents × ℝ}, SameParam x y → g x.1 x.2 = g y.1 y.2 :=
    fun {x y} ⟨h₁, k, hk⟩ => apply_eq_of_reduceParam hpg
      (reduceParam_eq_iff.2 ⟨h₁, -k, by push_cast; linarith⟩)
  -- the order kept or turned round at one crossing, the higher branch being `y`
  have key : ∀ x y : Fin L.numComponents × ℝ, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow x.1 x.2 = L.shadow y.1 y.2 → L.curve x.1 x.2 2 < L.curve y.1 y.2 2 →
        (f x.1 x.2 < f y.1 y.2 → g x.1 x.2 < g y.1 y.2) ∧
        (f y.1 y.2 < f x.1 x.2 → g y.1 y.2 < g x.1 x.2) := by
    intro x y hx hy hs hz
    have hne : ¬ SameParam x y := fun h => hz.ne (by rw [L.curve_eq_of_sameParam h])
    obtain ⟨hsw, hkeep⟩ := hf x y hs hz
    by_cases hm : ∃ m, L.shadow x.1 x.2 = L.shadow (P.mark true m).1 (P.mark true m).2
    · obtain ⟨m, hm⟩ := hm
      have hlow : ∀ {z}, SameParam z (P.mark false m) → L.curve z.1 z.2 2 <
          L.curve (P.mark true m).1 (P.mark true m).2 2 := fun {z} h => by
        rw [← L.curve_eq_of_sameParam h]
        exact (P.isMarking hL).lower_lt m
      -- the branches are the two visits of the mark
      obtain ⟨hxb, hya⟩ : SameParam x (P.mark false m) ∧ SameParam y (P.mark true m) := by
        have hz' := (P.isMarking hL).lower_lt m
        rcases hL.sameParam_or hs hm with h | h | h
        · exact absurd h hne
        · rcases hL.sameParam_or (hs.symm.trans hm) (hs.symm.trans (hm.trans (P.shadow_mark m)))
            with h' | h' | h'
          · exact absurd (SameParam.trans h (SameParam.symm h')) hne
          · exfalso
            rw [← L.curve_eq_of_sameParam h, ← L.curve_eq_of_sameParam h'] at hz
            exact absurd hz hz'.not_gt
          · exact absurd hz' (by rw [L.curve_eq_of_sameParam h']; exact lt_irrefl _)
        · rcases hL.sameParam_or hs (hm.trans (P.shadow_mark m)) with h' | h' | h'
          · exact absurd h' hne
          · exact ⟨h', h⟩
          · exact absurd hz' (by
              rw [L.curve_eq_of_sameParam (SameParam.trans (SameParam.symm h) h')]
              exact lt_irrefl _)
      have hiff : P.IsSwitched S y ↔ m.1 ∉ S := by
        constructor
        · rintro ⟨i, hi, hyi, k, hk⟩
          obtain ⟨r, hr⟩ : ∃ r, SameParam (P.mark true (i, r)) y := by
            rcases hk with hk | hk
            exacts [⟨false, hyi.symm, k, hk⟩, ⟨true, hyi.symm, k, hk⟩]
          have : m = (i, r) := (P.isMarking hL).injective m (i, r)
            (L.shadow_eq_of_sameParam (SameParam.trans hr hya))
          rwa [this]
        · intro hi
          obtain ⟨h₁, k, hk⟩ := SameParam.symm hya
          refine ⟨m.1, hi, h₁.symm, k, ?_⟩
          obtain ⟨i, _ | _⟩ := m
          exacts [Or.inl hk, Or.inr hk]
      rw [hval hxb, hval hya]
      have hne' : g (P.mark false m).1 (P.mark false m).2 ≠ g (P.mark true m).1 (P.mark true m).2 :=
        fun e => hne (by
          rw [← hval hxb, ← hval hya] at e
          rw [hsg x y hx hy hs e]
          exact ⟨rfl, 0, by simp⟩)
      by_cases hS : m.1 ∈ S
      · have := hkeep fun h => hiff.1 h hS
        exact ⟨fun _ => (hmarked m).2 hS, fun h => absurd h this.not_gt⟩
      · have := hsw (hiff.2 hS)
        exact ⟨fun h => absurd h this.not_gt,
          fun _ => lt_of_le_of_ne (not_lt.1 fun h => hS ((hmarked m).1 h)) hne'.symm⟩
    · have hnot : ¬ P.IsSwitched S y := fun ⟨i, _, hyi, k, hk⟩ => hm <| by
        rcases hk with hk | hk
        · exact ⟨(i, false), hs.trans
            (L.shadow_eq_of_sameParam (p := P.mark true (i, false)) ⟨hyi.symm, k, hk⟩)⟩
        · exact ⟨(i, true), hs.trans
            (L.shadow_eq_of_sameParam (p := P.mark true (i, true)) ⟨hyi.symm, k, hk⟩)⟩
      have := hkeep hnot
      refine ⟨fun _ => (hother y x hs.symm (fun e => hne ?_) fun m e => hm ⟨m, hs.trans e⟩).2 hz,
        fun h => absurd h this.not_gt⟩
      obtain ⟨h₁, k, hk⟩ := reduceParam_eq_iff.1 e
      exact ⟨h₁.symm, k, by linarith⟩
  rcases lt_trichotomy (L.curve p.1 p.2 2) (L.curve q.1 q.2 2) with h | h | h
  · exact (key p q hp hq hpq h).1 hlt
  · have : p = q := L.eq_of_sameParam_of_mem hp hq (L.eq_imp _ _ _ _ (by
      simp only [shadow, Prod.mk.injEq] at hpq
      ext j; fin_cases j; exacts [hpq.1, hpq.2, h]))
    exact absurd hlt (by rw [this]; exact lt_irrefl _)
  · exact (key q p hq hp hpq.symm h).2 hlt

/-- The letters of a word whose closure presents the switchings of the pairs: the two letters of a
pair, their signs and strands, and the classes. -/
theorem exists_switchWord (hL : L.IsGeneric) (hc : L.IsCentred) :
    ∃ (n : ℕ) (w : BraidWord n) (ℓ : Fin d × Bool → Fin w.length)
      (label : Fin n → Fin L.numComponents),
      (∀ i, ℓ (i, false) < ℓ (i, true)) ∧
      (∀ i j, i ≠ j → ℓ (i, true) < ℓ (j, false) ∨ ℓ (j, true) < ℓ (i, false)) ∧
      (∀ i, (w.get (ℓ (i, true))).2 = !(w.get (ℓ (i, false))).2) ∧
      (∀ i, s(topOf w (ℓ (i, false)) (left (w.get (ℓ (i, false))).1),
          topOf w (ℓ (i, false)) (right (w.get (ℓ (i, false))).1)) =
        s(topOf w (ℓ (i, true)) (left (w.get (ℓ (i, true))).1),
          topOf w (ℓ (i, true)) (right (w.get (ℓ (i, true))).1))) ∧
      ∀ (S : Finset (Fin d)) (f : Fin L.numComponents → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
        (hp : ∀ i, Periodic (f i) 1) (hsep : L.SeparatesDoublePoints f)
        (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
        (hv : ∀ i, IsFraming ((L.withHeight hL f hf hp hsep).curve i) (v i))
        (φ : Fin L.numComponents → ℤ) (N : OrientedHomologySphere),
        P.IsSwitching S f →
        (∀ i, SpatialFramedLink.framingNumber
          ⟨L.withHeight hL f hf hp hsep, v, hv⟩ i = φ i) →
        SpatialFramedLink.IsSurgeryPresentation ⟨L.withHeight hL f hf hp hsep, v, hv⟩
          N.orientation →
        IsClosureClass (ofWord (w.flipAt ((Sᶜ ×ˢ (Finset.univ : Finset Bool)).image ℓ)))
          (φ ∘ label) N.toClass := by
  classical
  obtain ⟨δ, hδ, τ, hτ, ε, hε, hlong, hmargin⟩ := P.exists_margins
  obtain ⟨M, hM, e, D, strand, c, hb, hs, hcinj, hnear, hsign, hclose, hU⟩ :=
    exists_markedBraiding L hL hc _ _ (P.isMarking hL) hδ hτ hε
  obtain ⟨hhalf, hapart⟩ := hmargin (fun i t => M.shadow (e i) t) hclose
  have hV := hs.isVisitPlacement
  -- the arcs in the braided link
  have harc : ∀ i β, ∃ s t, s ≤ t ∧
      SameParam (strand (c (i, false), β)) (e (P.arcComp i β), s) ∧
      SameParam (strand (c (i, true), β)) (e (P.arcComp i β), t) ∧
      Icc s t ⊆ Icc (P.arcEnd i β false - δ) (P.arcEnd i β true + δ) := by
    intro i β
    have hend : ∀ r, ∃ s, |s - P.arcEnd i β r| < δ ∧
        SameParam (strand (c (i, r), β)) (e (P.arcComp i β), s) := fun r => by
      obtain ⟨hi, k, hk⟩ := hnear (i, r) β
      refine ⟨(strand (c (i, r), β)).2 - k, ?_, ?_, -k, by push_cast; ring⟩
      · rw [sub_right_comm]
        cases β <;> exact hk
      · rw [← Equiv.symm_apply_eq]
        cases β <;> exact hi
    obtain ⟨s, hs₁, hs₂⟩ := hend false
    obtain ⟨t, ht₁, ht₂⟩ := hend true
    rw [abs_lt] at hs₁ ht₁
    exact ⟨s, t, by linarith [hlong i β], hs₂, ht₂,
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  choose s t hst hvis₀ hvis₁ hsub using harc
  set A : Fin d → Bool → ℝ := fun i β => M.turns (e (P.arcComp i β)) (s i β)
  set B : Fin d → Bool → ℝ := fun i β => M.turns (e (P.arcComp i β)) (t i β)
  have hAB : ∀ i β, A i β ≤ B i β := fun i β => (hb.turns_strictMono _).monotone (hst i β)
  have hhalfTurn : ∀ i β, B i β < A i β + 1 / 2 := fun i β => by
    obtain ⟨v, hv⟩ := hhalf i β
    exact hb.turns_lt_add_half (hst i β) fun u hu => hv u (hsub i β hu)
  have hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc (A i true) (B i true), ∀ k : ℤ,
      x + k ∉ Icc (A j true) (B j true) := by
    intro i j hij x hx k hxk
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (hst i true)
      (hb.continuous_turns _).continuousOn hx
    obtain ⟨u', hu', hue'⟩ := intermediate_value_Icc (hst j true)
      (hb.continuous_turns _).continuousOn hxk
    exact hapart i j hij u (hsub i true hu) u' (hsub j true hu')
      (hb.sameRay_shadow (k := -k) (by rw [hue, hue']; push_cast; ring))
  obtain ⟨φ, hφ⟩ := exists_forall_translate_avoid (fun i => A i true) (fun i => B i true)
    (fun i => hAB i true) (fun i => by linarith [hhalfTurn i true]) hsep
  choose k hkA hkB using hφ
  obtain ⟨n, w, E, hfree, hpos, hedge, hord⟩ := hb.exists_wordCutAt hM hs φ
  set ℓ : Fin d × Bool → Fin w.length := fun p => E (c p) with hℓ
  have hfr : ∀ i, ∀ x, φ + k i ≤ x → x < φ + k i + 1 → Int.fract (x - φ) = x - φ - k i :=
    fun i x h₁ h₂ => Int.fract_eq_iff.2 ⟨by linarith, by linarith, k i, by ring⟩
  have hβ : ∀ i r, Int.fract (M.crossingAngle strand (c (i, r)) - φ) =
      (if r then B i true else A i true) - φ - k i := fun i r => by
    cases r
    · rw [← hb.fract_turns_sub hV (x := (c (i, false), true)) (hvis₀ i true) φ]
      exact hfr i _ (hkA i) (by linarith [hAB i true, hkB i])
    · rw [← hb.fract_turns_sub hV (x := (c (i, true), true)) (hvis₁ i true) φ]
      exact hfr i _ (by linarith [hAB i true, hkA i]) (hkB i)
  have hlt : ∀ i, ℓ (i, false) < ℓ (i, true) := fun i => hord _ _ (by
    rw [hβ, hβ]
    simp only [Bool.false_eq_true, if_false, if_true]
    have : s i true ≠ t i true := fun e' => by
      have := hV.eq_of_sameParam (SameParam.trans (hvis₀ i true)
        (SameParam.symm (e' ▸ hvis₁ i true)))
      simp [hcinj.eq_iff] at this
    linarith [hb.turns_strictMono (e (P.arcComp i true)) ((hst i true).lt_of_ne this)])
  -- the two branches of a pair at a letter
  have hstrand : ∀ i β, w.slotTop (ℓ (i, false), w.closureDiagram.inSlot (ℓ (i, false)) β) =
      w.slotTop (ℓ (i, true), w.closureDiagram.inSlot (ℓ (i, true)) β) := by
    intro i β
    obtain ⟨-, m₀, hm₀⟩ := hb.turns_visit hV (c (i, false), β)
    -- both arcs turn through the same angles
    obtain ⟨a, ha⟩ : ∃ a : ℤ, A i β = A i true + a := by
      obtain ⟨a, ha⟩ := Int.fract_eq_fract.1 ((hb.fract_turns_sub hV (hvis₀ i β) 0).trans
        (hb.fract_turns_sub hV (x := (c (i, false), true)) (hvis₀ i true) 0).symm)
      exact ⟨a, by simp only [A]; linarith⟩
    obtain ⟨b, hb'⟩ : ∃ b : ℤ, B i β = B i true + b := by
      obtain ⟨b, hb'⟩ := Int.fract_eq_fract.1 ((hb.fract_turns_sub hV (hvis₁ i β) 0).trans
        (hb.fract_turns_sub hV (x := (c (i, true), true)) (hvis₁ i true) 0).symm)
      exact ⟨b, by simp only [B]; linarith⟩
    obtain rfl : a = b := by
      have h₁ := Int.cast_lt.1 (show ((a - b : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by
        push_cast; linarith [hAB i β, hAB i true, hhalfTurn i β, hhalfTurn i true])
      have h₂ := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < ((a - b : ℤ) : ℝ) by
        push_cast; linarith [hAB i β, hAB i true, hhalfTurn i β, hhalfTurn i true])
      omega
    exact hb.slotTop_eq_of_turns hs E hpos hedge hord (hvis₀ i β) (hvis₁ i β) (hst i β)
      (k := k i + a) (by push_cast; linarith [hkA i]) (by push_cast; linarith [hkB i])
  have hpair : ∀ x : Fin w.length, s(topOf w x (left (w.get x).1), topOf w x (right (w.get x).1)) =
      s(w.slotTop (x, w.closureDiagram.inSlot x true),
        w.slotTop (x, w.closureDiagram.inSlot x false)) := fun x => by
    rw [slotTop_inSlot, slotTop_inSlot]
    have h : ∀ β, w.slotPos (x, w.closureDiagram.inSlot x β) =
        if slotIsRight (w.get x).2 (if β then (if (w.get x).2 then 3 else 1) else 0)
          then right (w.get x).1 else left (w.get x).1 := fun β => rfl
    rw [h, h]
    cases (w.get x).2 <;> simp [slotIsRight, Sym2.eq_swap]
  have hmono : ∀ x y, E x ≤ E y → Int.fract (M.crossingAngle strand x - φ) ≤
      Int.fract (M.crossingAngle strand y - φ) := fun x y h =>
    not_lt.1 fun h' => (hord y x h').not_ge h
  -- the closures
  have hw : w.closureDiagram.IsProjectionVia M fun x => strand (E.symm x.1, x.2) :=
    hs.reindex hfree E hpos hedge
  obtain ⟨lab, hlab⟩ := w.exists_labelsPositions hw
  refine ⟨n, w, ℓ, e.symm ∘ lab, hlt, fun i j hij => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · by_contra! hne
    have h₁ := hmono _ _ hne.1
    have h₂ := hmono _ _ hne.2
    rw [hβ, hβ] at h₁ h₂
    simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂
    rcases le_total (A i true - k i) (A j true - k j) with h | h
    · exact hsep i j hij (A j true + ((k i - k j : ℤ) : ℝ)) (by
        push_cast; constructor <;> linarith) (k j - k i) (by
        push_cast; constructor <;> linarith [hAB j true])
    · exact hsep j i (Ne.symm hij) (A i true + ((k j - k i : ℤ) : ℝ)) (by
        push_cast; constructor <;> linarith) (k i - k j) (by
        push_cast; constructor <;> linarith [hAB i true])
  · show w.closureDiagram.isPositive (E (c (i, true))) =
      !w.closureDiagram.isPositive (E (c (i, false)))
    rw [hpos, hpos]
    have h₀ := hsign (i, false)
    have h₁ := hsign (i, true)
    have hc := P.cross_mul_cross_neg i
    simp only [mark, arcComp, arcEnd, if_true, Bool.false_eq_true, if_false] at h₀ h₁
    rcases lt_trichotomy (planeCross (deriv (L.shadow (P.upper i)) (P.upperStart i))
        (deriv (L.shadow (P.lower i)) (P.lowerStart i))) 0 with h | h | h
    · rw [h₁.2 (pos_of_mul_neg_right hc h.le)]
      simpa using fun e' => h.not_gt (h₀.1 e')
    · simp [h] at hc
    · rw [h₀.2 h, Bool.not_true, Bool.eq_false_iff]
      exact fun e' => (neg_of_mul_neg_right hc h.le).not_gt (h₁.1 e')
  · rw [hpair, hpair, hstrand i true, hstrand i false]
  intro S f hf hpf hsepf v hv φ' N hsw hφ' hN
  obtain ⟨g, hg, hpg, hsg, g', hg', hpg', hsg', hmarked, hother, hiso, hswitch⟩ :=
    hU (Sᶜ ×ˢ Finset.univ)
  have h₁ : (L.withHeight hL f hf hpf hsepf).IsIsotopicMatching
      (L.withHeight hL g hg hpg hsg) id id :=
    isIsotopicMatching_withHeight hL hf hpf hsepf hg hpg hsg fun p q hp hq hpq hlt =>
      IsSwitching.lt_of_lt P hL hsw hpg hsg (fun m => (hmarked m).trans (by simp)) hother hp hq
        hpq hlt
  obtain ⟨e', ψ, h, hψ, he⟩ := h₁.trans hiso
  have hlab' := hlab.isLabelledClosure_flipAt hM hw (hh := hg') (hp := hpg') (hsep := hsg')
    ((Sᶜ ×ˢ (Finset.univ : Finset Bool)).image ℓ) fun (x : Fin w.length) => ?_
  · obtain ⟨u, hu, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply
      (M.withHeight hM g' hg' hpg' hsg') fun j => φ' (e.symm j)
    refine ⟨_, _, _, u, hu, lab, N, hlab', fun p => hn (lab p),
      hN.of_isIsotopicUnoriented (SpatialFramedLink.IsIsotopic.symm
        ⟨e', SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
          (F := ⟨L.withHeight hL f hf hpf hsepf, v, hv⟩)
          (G := ⟨M.withHeight hM g' hg' hpg' hsg', u, hu⟩) e' ψ h hψ
          fun i => (hn _).trans ?_⟩).isIsotopicUnoriented, rfl⟩
    exact (congrArg φ' ((congrArg e.symm (he i)).trans (e.symm_apply_apply i))).trans (hφ' i).symm
  -- the crossings switched are those of the letters
  · have hmem : x ∈ (Sᶜ ×ˢ (Finset.univ : Finset Bool)).image ℓ ↔
        E.symm x ∈ (Sᶜ ×ˢ (Finset.univ : Finset Bool)).image c := by
      simp only [hℓ, Finset.mem_image, Equiv.eq_symm_apply]
    have hne : g' (strand (E.symm x, false)).1 (strand (E.symm x, false)).2 ≠
        g' (strand (E.symm x, true)).1 (strand (E.symm x, true)).2 := fun e'' => by
      have := hsg' _ _ (hV.mem_Ico _) (hV.mem_Ico _) (hV.shadow_eq _).symm e''
      simpa using congrArg Prod.snd (hV.injective this)
    simp only [LinkDiagram.switchVisits]
    split_ifs with hx
    · simp only [Bool.not_true, Bool.not_false]
      exact lt_of_le_of_ne (not_lt.1 fun h' => (hswitch _).1 h' (hmem.1 hx)) hne.symm
    · exact (hswitch _).2 fun h' => hx (hmem.2 h')

end Canon.Link.SwitchPairs

end
