import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentSweep
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.PausedTracks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptTopEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TwinMovies
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TwinSlides

/-!
# The swings over and under agree

A sweep and the opposite one, run with pauses between the stretches, have twin movies: regular
stretches before the curl and after it is undone, the twin curls, and between them slides, which
carry the ends of the top, on which loop and strand of the curls lie. So the swings over and under
have one class.

## Main results

* `Link.FarArc.IsBend.exists_hasTwinStretch_middle`, `Link.FarArc.IsBend.exists_twinMovies`;
* `ClarkMorrisonWalker.IsMovieFunctor.swingsAgree`.
-/

noncomputable section

open Set
open scoped ContDiff Real
open Real (sin cos)

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace Link.FarArc

/-- The middle of a pause. -/
def midPause (n k : ℕ) : ℝ :=
  (pauseTime n (2 * k) + pauseTime n (2 * k + 1)) / 2

theorem lt_midPause (n k : ℕ) : pauseTime n (2 * k) < midPause n k := by
  have := pauseTime_lt (n := n) (show 2 * k < 2 * k + 1 by omega)
  rw [midPause]
  linarith

theorem midPause_lt (n k : ℕ) : midPause n k < pauseTime n (2 * k + 1) := by
  have := pauseTime_lt (n := n) (show 2 * k < 2 * k + 1 by omega)
  rw [midPause]
  linarith

theorem pauseTime_le {n i j : ℕ} (h : i ≤ j) : pauseTime n i ≤ pauseTime n j :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (pauseTime_lt h).le

/-- A time lies in a pause or in a stretch between. -/
theorem exists_pause_or_stretch {n i j : ℕ} (hij : i ≤ j) {τ : ℝ}
    (hτ : τ ∈ Icc (pauseTime n (2 * i)) (pauseTime n (2 * j + 1))) :
    (∃ k, i ≤ k ∧ k ≤ j ∧ τ ∈ Icc (pauseTime n (2 * k)) (pauseTime n (2 * k + 1))) ∨
      ∃ k, i ≤ k ∧ k < j ∧ τ ∈ Icc (pauseTime n (2 * k + 1)) (pauseTime n (2 * k + 2)) := by
  induction j, hij using Nat.le_induction with
  | base => exact .inl ⟨i, le_rfl, le_rfl, hτ⟩
  | succ j hij ih =>
    rcases le_total (pauseTime n (2 * (j + 1))) τ with h | h
    · exact .inl ⟨j + 1, by omega, le_rfl, h, hτ.2⟩
    rcases le_total (pauseTime n (2 * j + 1)) τ with h' | h'
    · exact .inr ⟨j, hij, by omega, h', h⟩
    · rcases ih ⟨hτ.1, h'⟩ with ⟨k, h₁, h₂, hk⟩ | ⟨k, h₁, h₂, hk⟩
      exacts [.inl ⟨k, h₁, by omega, hk⟩, .inr ⟨k, h₁, by omega, hk⟩]

variable {L : Link} {F : L.FarArc} {a b β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {A B A' B' : Link}
  {T : LinkCobordism A B} {T' : LinkCobordism A' B'}

/-- Marks increase. -/
theorem le_mark {n : ℕ} {c : ℕ → ℝ} (hmono : ∀ k < n, c k < c (k + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hmono j (by omega)).le

/-- Through regular stretches the projection stays in general position. -/
theorem isClear_pausedTime {n i j : ℕ} {c : ℕ → ℝ}
    (hclear : ∀ k ≤ n, F.IsClear fun x => cos (θ (c k)) + d (c k) x)
    (hmono : ∀ k < n, c k < c (k + 1)) (hij : i ≤ j) (hj : j ≤ n)
    (hreg : ∀ k, i ≤ k → k < j → F.IsRegularStretch θ d (c k) (c (k + 1))) :
    ∀ τ ∈ Icc (pauseTime n (2 * i)) (pauseTime n (2 * j + 1)),
      F.IsClear fun x => cos (θ (pausedTime n c τ)) + d (pausedTime n c τ) x := fun τ hτ => by
  rcases exists_pause_or_stretch hij hτ with ⟨k, h₁, h₂, hk⟩ | ⟨k, h₁, h₂, hk⟩
  · rw [pausedTime_pause c (h₂.trans hj) hk]
    exact hclear k (h₂.trans hj)
  · exact hreg k h₁ h₂ _ (pausedTime_stretch c (by omega) (hmono k (by omega)).le hk)

namespace IsBend

variable {h : F.IsBend β θ d}

/-- Stretches with twin movies keep the sum of the signs. -/
theorem HasTwinStretch.switchedWrithe_eq {D D' : LinkDiagram} {t t' s s' : ℝ}
    {V : D.Drawing (h.stage s)} {V' : D'.Drawing (h.stage s')} {P}
    (h₁ : h.HasTwinStretch T T' t t' V V' P) : F.switchedWrithe V' = F.switchedWrithe V := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hw, -⟩ := h₁
  exact hw

/-- Stretches that carry the ends of the top compose to one that does, when the sum of the signs is
not zero. -/
theorem HasTwinStretch.trans_topEnds {D D' D'' : LinkDiagram} {t m t' s r s' : ℝ}
    {V : D.Drawing (h.stage s)} {W : D'.Drawing (h.stage r)} {V' : D''.Drawing (h.stage s')}
    (h₁ : h.HasTwinStretch T T' t m V W (F.TopEnds V W))
    (h₂ : h.HasTwinStretch T T' m t' W V' (F.TopEnds W V')) (hne : F.switchedWrithe V ≠ 0) :
    h.HasTwinStretch T T' t t' V V' (F.TopEnds V V') := by
  have hW : (F.switched W).Nonempty := Finset.nonempty_iff_ne_empty.2 fun e =>
    hne (h₁.switchedWrithe_eq ▸ by simp [switchedWrithe, e])
  obtain ⟨u, hu⟩ := F.exists_isTopEnd W hW false
  obtain ⟨v, hv⟩ := F.exists_isTopEnd W hW true
  exact (h₁.trans h₂).mono fun p q p' q' ⟨hp, hq, hp', hq'⟩ =>
    ⟨u, v, ⟨hp, hq, hu, hv⟩, hu, hv, hp', hq'⟩

variable {n k₀ k₁ : ℕ} {c : ℕ → ℝ} (h)
  (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
  (hclear : ∀ k ≤ n, F.IsClear fun x => cos (θ (c k)) + d (c k) x)
  (hmono : ∀ k < n, c k < c (k + 1))
  (hslice : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (h.stage (pausedTime n c τ)))
  (hslice' : ∀ τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (h.neg.stage (pausedTime n c τ)))

include hT hL hclear hmono hslice hslice'

/-- **Between the curls the stretches have twin movies that carry the ends of the top.** -/
theorem exists_hasTwinStretch_middle (hlt : k₀ < k₁) (hk₁ : k₁ < n)
    (hθ : ∀ s ∈ Icc (c k₀) (c (k₁ + 1)), θ s = π / 2)
    (hmid : ∀ k, k₀ < k → k < k₁ → F.IsRegularStretch θ d (c k) (c (k + 1)) ∨
      F.IsSlideStretch a b h (c k) (c (k + 1)))
    {D : LinkDiagram} (V : D.Drawing (h.stage (c (k₀ + 1)))) (hne : F.switchedWrithe V ≠ 0)
    {D' : LinkDiagram} (V' : D'.Drawing (h.stage (c k₁))) :
    h.HasTwinStretch T T' (pauseTime n (2 * k₀ + 2)) (pauseTime n (2 * k₁ + 1)) V V'
      (F.TopEnds V V') := by
  have hφ := contDiff_pausedTime n c
  have hsin : ∀ k, k₀ ≤ k → k ≤ k₁ + 1 → 0 < sin (θ (c k)) := fun k h₁ h₂ => by
    rw [hθ _ ⟨le_mark hmono h₁ (by omega), le_mark hmono h₂ (by omega)⟩, Real.sin_pi_div_two]
    exact one_pos
  have hrest : ∀ {k}, k ≤ n → ∀ τ ∈ Icc (pauseTime n (2 * k)) (pauseTime n (2 * k + 1)),
      pausedTime n c τ = c k := fun hk τ hτ => pausedTime_pause c hk hτ
  have hI : ∀ {i j : ℕ} {t t' : ℝ}, pauseTime n i ≤ t → t' ≤ pauseTime n j → j ≤ 2 * n + 1 →
      Icc t t' ⊆ Icc (0 : ℝ) 1 := fun {i _ _ _} h₁ h₂ hj τ hτ =>
    ⟨((show (0 : ℝ) ≤ pauseTime n i by rw [pauseTime]; positivity).trans h₁).trans hτ.1,
      (hτ.2.trans h₂).trans (pauseTime_mem hj).2⟩
  suffices key : ∀ k, k₀ + 1 ≤ k → k ≤ k₁ → ∃ (E : LinkDiagram) (W : E.Drawing (h.stage (c k))),
      h.HasTwinStretch T T' (pauseTime n (2 * k₀ + 2)) (midPause n k) V W (F.TopEnds V W) by
    obtain ⟨E, W, hW⟩ := key k₁ hlt le_rfl
    have hsub := hI (lt_midPause n k₁).le (le_refl (pauseTime n (2 * k₁ + 1))) (by omega)
    exact hW.trans_topEnds (h.hasTwinStretch_regular_topEnds hT hL hφ (midPause_lt n k₁)
      (hrest hk₁.le _ ⟨(lt_midPause n k₁).le, (midPause_lt n k₁).le⟩)
      (hrest hk₁.le _ ⟨pauseTime_le (by omega), le_rfl⟩)
      (fun τ hτ => by
        rw [hrest hk₁.le τ ⟨(lt_midPause n k₁).le.trans hτ.1, hτ.2⟩]
        exact hclear k₁ hk₁.le)
      (fun τ hτ => hslice τ (hsub hτ)) (fun τ hτ => hslice' τ (hsub hτ)) W V'
      (hsin k₁ hlt.le (by omega)) (hsin k₁ hlt.le (by omega))) hne
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have hsub := hI (le_refl (pauseTime n (2 * k₀ + 2))) (midPause_lt n (k₀ + 1)).le (by omega)
    refine ⟨D, V, h.hasTwinStretch_regular_topEnds hT hL hφ (lt_midPause n (k₀ + 1))
      (hrest (by omega) _ ⟨le_rfl, pauseTime_le (by omega)⟩)
      (hrest (by omega) _ ⟨(lt_midPause n _).le, (midPause_lt n _).le⟩)
      (fun τ hτ => ?_) (fun τ hτ => hslice τ (hsub hτ)) (fun τ hτ => hslice' τ (hsub hτ)) V V
      (hsin _ (by omega) (by omega)) (hsin _ (by omega) (by omega))⟩
    rw [hrest (k := k₀ + 1) (by omega) τ ⟨hτ.1, hτ.2.trans (midPause_lt n _).le⟩]
    exact hclear _ (by omega)
  | succ k hk ih =>
    intro hk'
    obtain ⟨E, W, hW⟩ := ih (by omega)
    have hsub := hI (lt_midPause n k).le (midPause_lt n (k + 1)).le (by omega)
    have hlt' : midPause n k < midPause n (k + 1) := (midPause_lt n k).trans
      ((pauseTime_lt (by omega)).trans (lt_midPause n (k + 1)))
    have h₀ : pausedTime n c (midPause n k) = c k :=
      hrest (by omega) _ ⟨(lt_midPause n k).le, (midPause_lt n k).le⟩
    have h₁ : pausedTime n c (midPause n (k + 1)) = c (k + 1) :=
      hrest (by omega) _ ⟨(lt_midPause n _).le, (midPause_lt n _).le⟩
    rcases hmid k (by omega) (by omega) with hreg | hslide
    · have hclear' : ∀ τ ∈ Icc (midPause n k) (midPause n (k + 1)),
          F.IsClear fun x => cos (θ (pausedTime n c τ)) + d (pausedTime n c τ) x := fun τ hτ =>
        isClear_pausedTime hclear hmono k.le_succ (by omega)
          (fun i h₁ h₂ => by
            obtain rfl : i = k := by omega
            exact hreg) τ
          ⟨(lt_midPause n k).le.trans hτ.1, hτ.2.trans (midPause_lt n _).le⟩
      obtain ⟨Wp, -, -, -⟩ := h.exists_drawing_path hT hL hφ hlt' hclear'
        (LinkDiagram.Drawing.exists_of_eq (congrArg h.stage h₀) W).choose
      obtain ⟨W', -⟩ := LinkDiagram.Drawing.exists_of_eq
        (show h.stage (c (k + 1)) = h.stage (pausedTime n c
          (projIcc (midPause n k) (midPause n (k + 1)) hlt'.le (midPause n (k + 1)))) by
          rw [projIcc_of_mem _ (right_mem_Icc.2 hlt'.le), h₁]) (Wp (midPause n (k + 1)))
      exact ⟨E, W', hW.trans_topEnds (h.hasTwinStretch_regular_topEnds hT hL hφ hlt' h₀ h₁ hclear'
        (fun τ hτ => hslice τ (hsub hτ)) (fun τ hτ => hslice' τ (hsub hτ)) W W'
        (hsin k (by omega) (by omega)) (hsin _ (by omega) (by omega))) hne⟩
    · obtain ⟨E', W', hW'⟩ := h.exists_hasTwinStretch_slide hT hL hφ.continuous
        (midPause_lt n k) (pauseTime_lt (show 2 * k + 1 < 2 * k + 2 by omega))
        (lt_midPause n (k + 1))
        (fun τ hτ => hrest (by omega) τ ⟨(lt_midPause n k).le.trans hτ.1, hτ.2⟩)
        (fun τ hτ => pausedTime_stretch c (by omega) (hmono k (by omega)).le hτ)
        (fun τ hτ => hrest (by omega) τ ⟨hτ.1, hτ.2.trans (midPause_lt n _).le⟩)
        (fun τ hτ => hslice τ (hsub hτ)) (fun τ hτ => hslice' τ (hsub hτ)) hslide
        (hclear k (by omega)) W
      exact ⟨E', W', hW.trans_topEnds hW' hne⟩

/-- **The bend and the opposite one have twin movies.** -/
theorem exists_twinMovies {t₀ t₁ : ℝ} (hlt : k₀ < k₁) (hk₁ : k₁ < n) (hc₀ : c 0 = 0)
    (hcn : c n = 1) (ht : t₀ = a ∧ t₁ = b ∨ t₀ = b ∧ t₁ = a) (hsin : sin β = 0)
    (hθ : ∀ s ∈ Icc (c k₀) (c (k₁ + 1)), θ s = π / 2)
    (hcurl : F.IsCurlStretch a b h (c k₀) (c (k₀ + 1)) t₀ false)
    (hback : F.IsCurlStretch a b h (c k₁) (c (k₁ + 1)) t₁ true)
    (hrest : ∀ k < n, k ≠ k₀ → k ≠ k₁ → F.IsRegularStretch θ d (c k) (c (k + 1)) ∨
      k₀ < k ∧ k < k₁ ∧ F.IsSlideStretch a b h (c k) (c (k + 1)))
    {K K' : Link} (hK : h.stage 0 = K) (hK' : h.stage 1 = K') {D₀ D₁ : LinkDiagram}
    (V₀ : D₀.Drawing K) (V₁ : D₁.Drawing K') :
    ∃ (J : Movie T 0 V₀ 1 V₁) (J' : Movie T' 0 V₀ 1 V₁)
      (G : allStates ℤ V₀.isPlanar_ofLinkDiagram ⟶ allStates ℤ V₁.isPlanar_ofLinkDiagram)
      (G' : allStates ℤ V₀.isPlanar_ofLinkDiagram ⟶ allStates ℤ V₁.isPlanar_ofLinkDiagram),
      J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧ J.HasMatrix G ∧ J'.HasMatrix G' ∧
        Twin.IsTwinMap (Twin.refl D₀) (Twin.refl D₁) ℤ G G' ∧
        (ofLinkDiagram D₁).numNegative = (ofLinkDiagram D₀).numNegative := by
  subst hK hK'
  have hφ := contDiff_pausedTime n c
  have hpause : ∀ {k}, k ≤ n → ∀ τ ∈ Icc (pauseTime n (2 * k)) (pauseTime n (2 * k + 1)),
      pausedTime n c τ = c k := fun hk τ hτ => pausedTime_pause c hk hτ
  have hθ₀ : sin (θ 0) = 0 := by rw [h.angle_of_nonpos 0 le_rfl, Real.sin_zero]
  have hθ₁ : sin (θ 1) = 0 := by rw [h.angle_of_one_le 1 le_rfl, hsin]
  have hV₀ : F.switched V₀ = ∅ := hT.switched_eq_empty V₀ hθ₀ fun x =>
    congrFun (h.bend_of_nonpos 0 le_rfl) x
  have hV₁ : F.switched V₁ = ∅ := hT.switched_eq_empty V₁ hθ₁ fun x =>
    congrFun (h.bend_of_one_le 1 le_rfl) x
  have hP0 : pauseTime n (2 * 0) = 0 := pauseTime_zero n
  have hPn : pauseTime n (2 * n + 1) = 1 := pauseTime_last n
  have hI : ∀ {i j : ℕ}, i ≤ j → j ≤ 2 * n + 1 →
      Icc (pauseTime n i) (pauseTime n j) ⊆ Icc (0 : ℝ) 1 := fun hij hj =>
    Icc_subset_Icc (pauseTime_mem (hij.trans hj)).1 (pauseTime_mem hj).2
  -- the curls
  obtain ⟨q, r, hU, hout, -, Dc, Ec, Vc, Wc, hdisc, hMc⟩ := hcurl.differsOver
  simp only [Bool.false_eq_true, if_false] at hMc
  change Dc.Drawing (h.stage (c k₀)) at Vc
  change Ec.Drawing (h.stage (c (k₀ + 1))) at Wc
  obtain ⟨M, hM, hMt⟩ := hMc
  obtain ⟨q', r', hU', hout', -, Eu, Du, Vu, Wu, hdisc', hMu⟩ := hback.differsOver
  simp only [if_true] at hMu
  change Eu.Drawing (h.stage (c k₁)) at Vu
  change Du.Drawing (h.stage (c (k₁ + 1))) at Wu
  obtain ⟨N, hN, hNt⟩ := hMu
  -- before the curl
  have hsubA : Icc (midPause n 0) (pauseTime n (2 * k₀ + 1)) ⊆
      Icc (pauseTime n (2 * 0)) (pauseTime n (2 * k₀ + 1)) :=
    Icc_subset_Icc (lt_midPause n 0).le le_rfl
  obtain ⟨MA, heA, -, hA⟩ := h.exists_hasTwinStretch_regular (T := T) (T' := T') hT hL hφ
    (t := midPause n 0) (t' := pauseTime n (2 * k₀ + 1))
    ((midPause_lt n 0).trans_le (pauseTime_le (by omega)))
    ((hpause n.zero_le _ ⟨(lt_midPause n 0).le, (midPause_lt n 0).le⟩).trans hc₀)
    (hpause (by omega) _ ⟨pauseTime_le (by omega), le_rfl⟩)
    (fun τ hτ => isClear_pausedTime hclear hmono k₀.zero_le (by omega)
      (fun k _ hk => (hrest k (by omega) (by omega) (by omega)).resolve_right
        fun hk' => absurd hk'.1 (by omega)) τ (hsubA hτ))
    (fun τ hτ => hslice τ (hI (by omega) (by omega) (hsubA hτ)))
    (fun τ hτ => hslice' τ (hI (by omega) (by omega) (hsubA hτ))) V₀ Vc
  have hVc : F.switched Vc = ∅ := by rw [heA, hV₀, Finset.map_empty]
  -- after the curl is undone
  have hsubB : Icc (pauseTime n (2 * k₁ + 2)) (midPause n n) ⊆
      Icc (pauseTime n (2 * (k₁ + 1))) (pauseTime n (2 * n + 1)) :=
    Icc_subset_Icc le_rfl (midPause_lt n n).le
  obtain ⟨MB, heB, -, hB⟩ := h.exists_hasTwinStretch_regular (T := T) (T' := T') hT hL hφ
    (t := pauseTime n (2 * k₁ + 2)) (t' := midPause n n)
    ((pauseTime_le (show 2 * k₁ + 2 ≤ 2 * n by omega)).trans_lt (lt_midPause n n))
    (hpause (k := k₁ + 1) (by omega) _ ⟨le_rfl, pauseTime_le (by omega)⟩)
    ((hpause le_rfl _ ⟨(lt_midPause n n).le, (midPause_lt n n).le⟩).trans hcn)
    (fun τ hτ => isClear_pausedTime hclear hmono (show k₁ + 1 ≤ n by omega) le_rfl
      (fun k hk hk' => (hrest k hk' (by omega) (by omega)).resolve_right
        fun hk' => absurd hk'.2.1 (by omega)) τ (hsubB hτ))
    (fun τ hτ => hslice τ (hI (by omega) le_rfl (hsubB hτ)))
    (fun τ hτ => hslice' τ (hI (by omega) le_rfl (hsubB hτ))) Wu V₁
  have hWu : F.switched Wu = ∅ :=
    Finset.map_eq_empty.1 (heB.symm.trans hV₁)
  -- the twin curls
  have hWc := (hT.switched_curl hM hMt).trans (by rw [hVc])
  have hVu := (hT.switched_curl hN hNt).trans (by rw [hWu])
  obtain ⟨Jc, Jc', hJc, hJc', hFc, hFc', hone⟩ := h.exists_movies_curl (T := T) (T' := T')
    hφ.continuous (pauseTime_lt (show 2 * k₀ + 1 < 2 * k₀ + 2 by omega))
    (hpause (k := k₀) (by omega) _ ⟨pauseTime_le (by omega), le_rfl⟩)
    (hpause (k := k₀ + 1) (by omega) _ ⟨le_rfl, pauseTime_le (by omega)⟩)
    (fun τ hτ => hslice τ (hI (by omega) (by omega) hτ))
    (fun τ hτ => hslice' τ (hI (by omega) (by omega) hτ))
    (fun τ hτ => hU _ (pausedTime_stretch c (by omega) (hmono k₀ (by omega)).le hτ)) hout hM hVc hWc
  obtain ⟨Ju, Ju', hJu, hJu', hFu, hFu', hone'⟩ := h.exists_movies_uncurl (T := T) (T' := T')
    hφ.continuous (pauseTime_lt (show 2 * k₁ + 1 < 2 * k₁ + 2 by omega))
    (hpause (k := k₁) (by omega) _ ⟨pauseTime_le (by omega), le_rfl⟩)
    (hpause (k := k₁ + 1) (by omega) _ ⟨le_rfl, pauseTime_le (by omega)⟩)
    (fun τ hτ => hslice τ (hI (by omega) (by omega) hτ))
    (fun τ hτ => hslice' τ (hI (by omega) (by omega) hτ))
    (fun τ hτ => hU' _ (pausedTime_stretch c hk₁ (hmono k₁ hk₁).le hτ)) hout' hN hWu hVu
  -- between the curls
  have hsingle : F.switched Wc = {M.crossing} := hWc.trans (by ext; simp)
  have hsingle' : F.switched Vu = {N.crossing} := hVu.trans (by ext; simp)
  have hne : F.switchedWrithe Wc ≠ 0 := by
    rw [switchedWrithe, hsingle, Finset.sum_singleton]
    split <;> decide
  obtain ⟨U, hUW, U', hUV, Jm, Jm', Gm, Gm', hJm, hJm', hFm, hFm', htwin, hw, hcarry⟩ :=
    h.exists_hasTwinStretch_middle hT hL hclear hmono hslice hslice' hlt hk₁ hθ
      (fun k h₁ h₂ => (hrest k (by omega) (by omega) (by omega)).imp_right fun e => e.2.2)
      Wc hne Vu
  obtain rfl := hUW.symm.trans hWc
  obtain rfl := hUV.symm.trans hVu
  -- loop and strand of the curls are the ends of the top
  have hpos : ∀ k, k₀ ≤ k → k ≤ k₁ + 1 → 0 < sin (θ (c k)) := fun k h₁ h₂ => by
    rw [hθ _ ⟨le_mark hmono h₁ (by omega), le_mark hmono h₂ (by omega)⟩, Real.sin_pi_div_two]
    exact one_pos
  obtain ⟨p₀, hp₀⟩ := F.exists_isTopEnd Wc (hsingle ▸ Finset.singleton_nonempty _) false
  obtain ⟨q₀, hq₀⟩ := F.exists_isTopEnd Wc (hsingle ▸ Finset.singleton_nonempty _) true
  obtain ⟨p₁, hp₁⟩ := F.exists_isTopEnd Vu (hsingle' ▸ Finset.singleton_nonempty _) false
  obtain ⟨q₁, hq₁⟩ := F.exists_isTopEnd Vu (hsingle' ▸ Finset.singleton_nonempty _) true
  have hcm := hcarry p₀ q₀ p₁ q₁ ⟨hp₀, hq₀, hp₁, hq₁⟩
  obtain ⟨-, i, hi, hlie⟩ := id hMt
  obtain ⟨-, i', hi', hlie'⟩ := id hNt
  have hends : (t₀ = a ∨ t₀ = b) ∧ (t₁ = a ∨ t₁ = b) := by
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  have hcM : ∀ {e p}, F.IsTopEnd Wc e p → ∀ B,
      ((e = true ↔ t₀ = b) → markedCircle p B = markedCircle M.loopPoint B) ∧
        (¬(e = true ↔ t₀ = b) → markedCircle p B = markedCircle M.strandPoint B) := fun hp =>
    hp.markedCircle_eq_of_curl hT (hpos (k₀ + 1) (by omega) (by omega)) hdisc M hsingle
      (hM.2.2.1 _ (List.mem_singleton.2 rfl)) hi hends.1 hlie
  have hcN : ∀ {e p}, F.IsTopEnd Vu e p → ∀ B,
      ((e = true ↔ t₁ = b) → markedCircle p B = markedCircle N.loopPoint B) ∧
        (¬(e = true ↔ t₁ = b) → markedCircle p B = markedCircle N.strandPoint B) := fun hp =>
    hp.markedCircle_eq_of_curl hT (hpos k₁ (by omega) (by omega)) hdisc' N hsingle'
      (hN.2.2.1 _ (List.mem_singleton.2 rfl)) hi' hends.2 hlie'
  have hab : a ≠ b := hT.lt.ne
  have hs : (N.s : ℕ) % 2 = (M.s : ℕ) % 2 :=
    slot_parity_eq_of_switchedWrithe hsingle hsingle' hw
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q,
      CarriesPairKept (insert M.crossing ((∅ : Finset (Fin Dc.numCrossings)).image M.old))
          (insert N.crossing ((∅ : Finset (Fin Du.numCrossings)).image N.old)) Gm M.loopPoint
          M.strandPoint p q ∧
        (∀ B, markedCircle p (N.loopState B) = markedCircle N.strandPoint (N.loopState B)) ∧
          ∀ B, markedCircle q (N.loopState B) = markedCircle N.loopPoint (N.loopState B) := by
    rcases ht with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact ⟨p₁, q₁,
        hcm.congr (fun B => ((hcM hp₀ B).1 (by simp [e₀, hab])).symm)
          (fun B => ((hcM hq₀ B).2 (by simp [e₀, hab])).symm) (fun _ => rfl) fun _ => rfl,
        fun B => (hcN hp₁ _).2 (by simp [e₁]), fun B => (hcN hq₁ _).1 (by simp [e₁])⟩
    · exact ⟨q₁, p₁,
        hcm.swap.congr (fun B => ((hcM hq₀ B).1 (by simp [e₀])).symm)
          (fun B => ((hcM hp₀ B).2 (by simp [e₀])).symm) (fun _ => rfl) fun _ => rfl,
        fun B => (hcN hq₁ _).2 (by simp [e₁, hab]), fun B => (hcN hp₁ _).1 (by simp [e₁, hab])⟩
  have hcurls := hone.isTwinMap_comp_comp (hD := Vc.isPlanar_ofLinkDiagram)
    (hD' := (h.switching Vc hVc).drawing.isPlanar_ofLinkDiagram) (hH := Wu.isPlanar_ofLinkDiagram)
    (hH' := (h.switching Wu hWu).drawing.isPlanar_ofLinkDiagram) hone' hs htwin hpq hp hq
  -- all together
  obtain ⟨U, hUV₀, U', hUVc, Ja, Ja', Ga, Ga', hJa, hJa', hFa, hFa', htwinA, -, -⟩ := hA
  obtain rfl := hUV₀.symm.trans hV₀
  obtain rfl := hUVc.symm.trans hVc
  obtain ⟨U, hUWu, U', hUV₁, Jb, Jb', Gb, Gb', hJb, hJb', hFb, hFb', htwinB, -, -⟩ := hB
  obtain rfl := hUWu.symm.trans hWu
  obtain rfl := hUV₁.symm.trans hV₁
  obtain ⟨Js, Js', Gs, Gs', hJs, hJs', hFs, hFs', htwinS⟩ := h.exists_movies_switch (T := T)
    (T' := T') V₀ hV₀ hθ₀ (hP0 ▸ lt_midPause n 0)
    (fun τ hτ => by
      have := hslice τ (hI (i := 2 * 0) (j := 2 * 0 + 1) (by omega) (by omega)
        ⟨hP0.le.trans hτ.1, hτ.2.trans (midPause_lt n 0).le⟩)
      rwa [hpause n.zero_le τ ⟨hP0.le.trans hτ.1, hτ.2.trans (midPause_lt n 0).le⟩, hc₀] at this)
    (fun τ hτ => by
      have := hslice' τ (hI (i := 2 * 0) (j := 2 * 0 + 1) (by omega) (by omega)
        ⟨hP0.le.trans hτ.1, hτ.2.trans (midPause_lt n 0).le⟩)
      rwa [hpause n.zero_le τ ⟨hP0.le.trans hτ.1, hτ.2.trans (midPause_lt n 0).le⟩, hc₀,
        h.stage_neg hθ₀] at this)
  obtain ⟨Je, Je', Ge, Ge', hJe, hJe', hFe, hFe', htwinE⟩ := h.exists_movies_switch_back (T := T)
    (T' := T') V₁ hV₁ hθ₁ (hPn ▸ midPause_lt n n)
    (fun τ hτ => by
      have := hslice τ (hI (i := 2 * n) (j := 2 * n + 1) (by omega) le_rfl
        ⟨(lt_midPause n n).le.trans hτ.1, hτ.2.trans hPn.ge⟩)
      rwa [hpause le_rfl τ ⟨(lt_midPause n n).le.trans hτ.1, hτ.2.trans hPn.ge⟩, hcn] at this)
    (fun τ hτ => by
      have := hslice' τ (hI (i := 2 * n) (j := 2 * n + 1) (by omega) le_rfl
        ⟨(lt_midPause n n).le.trans hτ.1, hτ.2.trans hPn.ge⟩)
      rwa [hpause le_rfl τ ⟨(lt_midPause n n).le.trans hτ.1, hτ.2.trans hPn.ge⟩, hcn,
        h.stage_neg hθ₁] at this)
  exact ⟨(Js.append Ja).append ((Jc.append (Jm.append Ju)).append (Jb.append Je)),
    (Js'.append Ja').append ((Jc'.append (Jm'.append Ju')).append (Jb'.append Je')), _, _,
    (hJs.append hJa).append ((hJc.append (hJm.append hJu)).append (hJb.append hJe)),
    (hJs'.append hJa').append ((hJc'.append (hJm'.append hJu')).append (hJb'.append hJe')),
    (hFs.append hFa).append ((hFc.append (hFm.append hFu)).append (hFb.append hFe)),
    (hFs'.append hFa').append ((hFc'.append (hFm'.append hFu')).append (hFb'.append hFe')),
    (htwinS.comp htwinA).comp (hcurls.comp (htwinB.comp htwinE)),
    numNegative_eq_of_switched_eq_empty hV₀ hV₁⟩

end IsBend

end Link.FarArc

namespace ClarkMorrisonWalker

open LinkCobordism

/-- **The swings over and under have one class**: an arc with two turns has a sweep, and the sweep
and the opposite one have twin movies. -/
theorem IsMovieFunctor.swingsAgree {i₀ : GaussianIntˣ} {col : DrawnColouring}
    {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt i₀} [G.Additive]
    {κ : ∀ X : DrawnDiagram, FormalComparison G X.drawing.isPlanar_ofLinkDiagram}
    {hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt i₀ X.diagram}
    {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
      (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
    (hF : IsMovieFunctor hsq cls) (hcol : MultipliesAtColumns col)
    (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt i₀ X.diagram)
      (hY : IsSquareZero GaussianInt i₀ Y.diagram) (step : MovieStep X.diagram Y.diagram),
      step.IsMovieStep → ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
        step.IsDisorientedStepMap φ → ∃ n, IsNormalisedStep col X Y step n ∧
          (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)
    (hmap : ∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing),
      ∃ φ, J.IsDisorientedMovieMap GaussianInt i₀ (hsq X) (hsq Y) φ) :
    SwingsAgree cls := by
  intro X F hF₂ D V
  obtain ⟨hH, a, b, hT⟩ := hF₂
  obtain ⟨θ, d, h, n, k₀, k₁, c, t₀, t₁, hc₀, hcn, hlt, hk₁, ht, hclear, hmono, hcurl, hback, hθ,
    hrest⟩ := hT.exists_isSweep hH X.drawing.generic
  obtain ⟨S, hS, hslice⟩ := h.exists_track (α := π) rfl rfl hc₀ hcn
  obtain ⟨S', hS', hslice'⟩ := h.neg.exists_track (α := π) (Real.cos_neg π) (by simp) hc₀ hcn
  obtain ⟨J, J', G₁, G₂, hJ, hJ', hG₁, hG₂, htwin, hn⟩ := h.exists_twinMovies
    (T := S.toLinkCobordism) (T' := S'.toLinkCobordism) hT X.drawing.generic hclear hmono
    hslice hslice' hlt hk₁ hc₀ hcn ht Real.sin_pi hθ hcurl hback hrest h.stage_zero
    (h.stage_one rfl rfl) X.drawing V
  show cls X ⟨F.swung π, D, V⟩ (SphereIsotopy.trackHom (F.swing π π rfl rfl) _) =
    cls X ⟨F.swung π, D, V⟩ (SphereIsotopy.trackHom (F.swing (-π) π _ _) _)
  rw [← hS, ← hS']
  exact hF.cls_eq_of_twin hcol hstep hmap (Y := ⟨F.swung π, D, V⟩)
    (IsIsotopicRelBoundary.refl _) (IsIsotopicRelBoundary.refl _) hJ hJ' hG₁ hG₂ htwin hn

end ClarkMorrisonWalker

end Canon

end
