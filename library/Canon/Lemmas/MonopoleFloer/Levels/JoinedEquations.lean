/-
Monopole equations on joined moving cylinders near the one-forms of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.JoinedLines
import Canon.Lemmas.MonopoleFloer.Levels.NearTerms
import Canon.Lemmas.MonopoleFloer.Levels.StandardLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Composites
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndNumbers
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.JoinedFamilies

/-!
# Equations on joined lines

Let two moving cylinders be joined in a long neck.  If the monopole equations on both are perturbed
by maps near the one-forms of the path of data, then so are those on the whole cylinder.  With one
more small form they give the composition of the continuation maps.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsNearTerm.join`: the equations on the whole cylinder.
* `FurtherProofs.MonopoleKnot.DataPath.exists_map_eq_comp`: the continuation map.
-/

open MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' s'' : ℝ} {L : TimeLine s s'} {L' : TimeLine s' s''}
  {q q' q'' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {ρ r R₀ : ℝ} {n n' : ℕ}

/-- Pairs on a moving cylinder at other times are pairs on another one. -/
private theorem isField_translate {s₁ s₁' : ℝ} {L₁ : TimeLine s₁ s₁'} {v : ℝ × Y → PairSpace}
    (hv : (P.line L₁).theory.IsField v) (a : ℝ) :
    (P.line L).theory.IsField (fun x => v (x.1 + a, x.2)) ∧
      (P.comp L.contDiff).slice (fun x => v (x.1 + a, x.2)) =
        fun τ => (P.comp L₁.contDiff).slice v (τ + a) := by
  have h1 := pathEquiv_datum (P := P.comp L.contDiff) (Q := P.comp L₁.contDiff) rfl 0 0
  have h2 := (((P.comp L₁.contDiff).datum 0).pathEquiv.symm_apply_eq.1
    (((P.comp L₁.contDiff).datum 0).pathEquiv_symm_translate v a)).trans (congrFun
      (congrArg DFunLike.coe h1) _)
  have h3 := isSmooth_pairs_line.1
    ((((P.comp L₁.contDiff).datum 0).pathEquiv.apply_symm_apply v).symm ▸ hv.1)
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (p.1 + a, p.2) :=
    ((contDiff_id.add contDiff_const).comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (congrArg (P.line L).pairs.IsSmooth h2).mpr
      (isSmooth_pairs_line.2 ⟨h3.1.comp h4, h3.2.1.comp h4, h3.2.2.comp h4⟩)
  · exact hv.2.imp fun C hC x => hC _
  · exact congrArg Prod.snd (((P.comp L.contDiff).datum 0).pathEquiv.symm_apply_eq.2 h2)

/-- Values on a moving cylinder at other times. -/
private theorem pathEquiv_sub_add {s₁ s₁' : ℝ} {L₁ : TimeLine s₁ s₁'}
    (z : ℝ → MonopoleFloer.Field Y) (a : ℝ) (x : ℝ × Y) :
    ((P.comp L.contDiff).datum 0).pathEquiv (0, z) (x.1 - a, x.2) =
      ((P.comp L₁.contDiff).datum 0).pathEquiv (0, fun τ => z (τ - a)) x := by
  have h1 := pathEquiv_datum (P := P.comp L.contDiff) (Q := P.comp L₁.contDiff) rfl 0 0
  exact (congrFun (congrFun (congrArg DFunLike.coe h1) (0, z)) (x.1 - a, x.2)).symm

/-- On a half of a moving cylinder the perturbation is that of the half. -/
private theorem term_eq_of_isHalf {s₁ s₁' : ℝ} {L₁ : TimeLine s₁ s₁'} {G : (P.line L₁).Family Λ}
    {Q : (P.line L).Family Λ'} {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)} {u : ℝ × Y → ℝ}
    {f : Λ → Λ'} {l : Λ} (h : G.IsHalf Q j u r R₀ f) (hr : R₀ ≤ 2 * r) {a : ℝ}
    (hj : ∀ x, j x = (x.1 + a, x.2)) {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ v, (P.line L).theory.IsField v → Q.term (f l) v =
      ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)))
    {v : ℝ × Y → PairSpace} (hv : (P.line L₁).theory.IsField v) {x : ℝ × Y}
    (hx : u (x.1 - a, x.2) < 2 * r) : G.term l v x = ((P.comp L₁.contDiff).datum 0).pathEquiv
      (0, fun τ => p (τ - a) ((P.comp L₁.contDiff).slice v τ)) x := by
  obtain ⟨h1, h2⟩ := isField_translate (L := L) hv a
  have h3 : x = j (x.1 - a, x.2) := (hj _).symm ▸ Prod.ext (sub_add_cancel _ _).symm rfl
  refine (congrArg (G.term l v) h3).trans ((h.term_eq l hr le_rfl
    (u := fun x => v (x.1 + a, x.2)) (fun x _ => congrArg v (hj x).symm) _ hx).trans
      ((congrFun (hp _ h1) _).trans ((pathEquiv_sub_add (L₁ := L₁) _ a x).trans ?_)))
  exact congrFun (congrArg (fun w : ℝ → MonopoleFloer.Field Y => ((P.comp L₁.contDiff).datum
    0).pathEquiv (0, fun τ => p (τ - a) (w τ))) (funext fun τ => (congrFun h2 (τ - a)).trans
      (congrArg ((P.comp L₁.contDiff).slice v) (sub_add_cancel τ a)))) x

/-- **Joined equations**: on long necks, perturbations near those of the path are joined to such
perturbations. -/
theorem IsNearTerm.join {Q : (P.line L).Family Λ} {Q' : (P.line L').Family Λ'} {l : Λ} {l' : Λ'}
    (h : P.IsNearTerm L q q' ρ n (Q.term l)) (h' : P.IsNearTerm L' q' q'' ρ n' (Q'.term l')) :
    ∃ R, ∀ {r R₀ : ℝ} (hr : 0 < r), R ≤ r → R₀ ≤ 2 * r →
      ∀ {G : (P.line (L.join L' hr)).Family (Λ × Λ')},
        G.IsHalf Q (P.lineNeck L L' hr).left
          (fun p => PropertyP.lateTime (2 + (1 * p.1 - (L.bound + 3)))) r R₀ Prod.fst →
        G.IsHalf Q' (P.lineNeck L L' hr).right
          (fun p => PropertyP.lateTime (2 + (-1 * p.1 - (L'.bound + 3)))) r R₀ Prod.snd →
        P.IsNearTerm (L.join L' hr) q q'' ρ (n + n') (G.term (l, l')) := by
  obtain ⟨p, hp, hpn, c, hc, hc', hcc⟩ := h
  obtain ⟨p', hp', hpn', k, hk, hk', hkk⟩ := h'
  obtain ⟨R, hR⟩ := (finite_range c).bddAbove
  obtain ⟨R', hR'⟩ := (finite_range k).bddBelow
  refine ⟨max R (-R'), fun {r R₀} hr hRr hR₀ G hG hG' => ?_⟩
  have hRc (i : Fin n) : c i + 1 < L.bound + r + 3 := by
    linarith [hR (mem_range_self i), le_max_left R (-R'), L.one_le_bound]
  have hRk (i : Fin n') : -(L'.bound + r + 3) < k i := by
    linarith [hR' (mem_range_self i), le_max_right R (-R'), L'.one_le_bound]
  set b := L.bound - L'.bound with hb
  have hJ {τ : ℝ} (hτ : τ < b) : (L.join L' hr).toFun τ = L.toFun (τ - -(L'.bound + r + 3)) :=
    (congrArg _ (by ring)).trans (TimeLine.join_apply_left (L' := L') hr (by linarith))
  have hJ' {τ : ℝ} (hτ : b ≤ τ) : (L.join L' hr).toFun τ = L'.toFun (τ - (L.bound + r + 3)) :=
    (congrArg _ (by ring)).trans (TimeLine.join_apply_right (L := L) hr (by linarith))
  let w (τ : ℝ) : MonopoleFloer.Field Y → MonopoleFloer.Field Y :=
    if τ < b then p (τ - -(L'.bound + r + 3)) else p' (τ - (L.bound + r + 3))
  have hw {τ : ℝ} (hτ : τ < b) : w τ = p (τ - -(L'.bound + r + 3)) := if_pos hτ
  have hw' {τ : ℝ} (hτ : b ≤ τ) : w τ = p' (τ - (L.bound + r + 3)) := if_neg hτ.not_gt
  have hA {u q I τ} (h : P.IsRest L.toFun p u q I) (hτ : τ < b) (hI : τ - -(L'.bound + r + 3) ∈ I) :
      (L.join L' hr).toFun τ = u ∧ w τ = q :=
    ⟨(hJ hτ).trans (h.2 _ hI).1, (hw hτ).trans (h.2 _ hI).2⟩
  have hA' {u q I τ} (h : P.IsRest L'.toFun p' u q I) (hτ : b ≤ τ)
      (hI : τ - (L.bound + r + 3) ∈ I) : (L.join L' hr).toFun τ = u ∧ w τ = q :=
    ⟨(hJ' hτ).trans (h.2 _ hI).1, (hw' hτ).trans (h.2 _ hI).2⟩
  refine ⟨w, fun v hv => funext fun x => ?_, fun τ x hx => ?_,
    Fin.append (fun i => c i + -(L'.bound + r + 3)) fun i => k i + (L.bound + r + 3),
    fun τ₀ hτ₀ => ?_, fun τ₀ hτ₀ => ?_, fun τ₀ τ₁ h01 ht => ?_⟩
  · rcases lt_or_ge x.1 b with hx | hx
    · refine (term_eq_of_isHalf hG hR₀ (fun _ => rfl) hp hv
        ((P.lineNeck L L' hr).isNeckHalf_left.source_eq.subset ⟨trivial, ?_⟩)).trans
          (SliceDatum.pathEquiv_congr _ rfl (congrFun (hw hx) _).symm)
      show 1 * (x.1 - -(L'.bound + r + 3)) - (L.bound + 3) < 2 * r
      linarith
    · refine (term_eq_of_isHalf hG' hR₀ (fun _ => rfl) hp' hv
        ((P.lineNeck L L' hr).isNeckHalf_right.source_eq.subset ⟨trivial, ?_⟩)).trans
          (SliceDatum.pathEquiv_congr _ rfl (congrFun (hw' hx) _).symm)
      show -1 * (x.1 - (L.bound + r + 3)) - (L'.bound + 3) < 2 * r
      linarith
  · rcases lt_or_ge τ b with hτ | hτ
    · rw [hJ hτ, hw hτ]
      exact hpn _ x hx
    · rw [hJ' hτ, hw' hτ]
      exact hpn' _ x hx
  · have h1 (i : Fin n) : τ₀ - -(L'.bound + r + 3) < c i := by
      have h1 := hτ₀ (Fin.castAdd n' i)
      rw [Fin.append_left] at h1
      linarith
    have h2 (i : Fin n') : τ₀ - (L.bound + r + 3) < k i := by
      have h1 := hτ₀ (Fin.natAdd n i)
      rw [Fin.append_right] at h1
      linarith
    have h3 := hc _ h1
    refine ⟨h3.1, fun τ hτ => ?_⟩
    rcases lt_or_ge τ b with h | h
    · exact hA h3 h (mem_Iic.2 (sub_le_sub_right hτ _))
    · have h4 := hc' (τ₀ - -(L'.bound + r + 3)) fun i => by linarith [hRc i, mem_Iic.1 hτ]
      obtain rfl : s = s' := (h3.2 _ self_mem_Iic).1.symm.trans (h4.2 _ self_mem_Ici).1
      obtain rfl : q = q' := (h3.2 _ self_mem_Iic).2.symm.trans (h4.2 _ self_mem_Ici).2
      exact hA' (hk _ h2) h (mem_Iic.2 (sub_le_sub_right hτ _))
  · have h1 (i : Fin n) : c i + 1 < τ₀ - -(L'.bound + r + 3) := by
      have h1 := hτ₀ (Fin.castAdd n' i)
      rw [Fin.append_left] at h1
      linarith
    have h2 (i : Fin n') : k i + 1 < τ₀ - (L.bound + r + 3) := by
      have h1 := hτ₀ (Fin.natAdd n i)
      rw [Fin.append_right] at h1
      linarith
    have h3 := hk' _ h2
    refine ⟨h3.1, fun τ hτ => ?_⟩
    rcases lt_or_ge τ b with h | h
    · have h4 := hk (τ₀ - (L.bound + r + 3)) fun i => by linarith [hRk i, mem_Ici.1 hτ]
      obtain rfl : s' = s'' := (h4.2 _ self_mem_Iic).1.symm.trans (h3.2 _ self_mem_Ici).1
      obtain rfl : q' = q'' := (h4.2 _ self_mem_Iic).2.symm.trans (h3.2 _ self_mem_Ici).2
      exact hA (hc' _ h1) h (mem_Ici.2 (sub_le_sub_right hτ _))
    · exact hA' h3 h (mem_Ici.2 (sub_le_sub_right hτ _))
  · have h1 (i : Fin n) : c i + 1 < τ₀ - -(L'.bound + r + 3) ∨ τ₁ - -(L'.bound + r + 3) < c i := by
      have h1 := ht (Fin.castAdd n' i)
      rw [Fin.append_left] at h1
      exact h1.imp (fun h => by linarith) fun h => by linarith
    have h2 (i : Fin n') : k i + 1 < τ₀ - (L.bound + r + 3) ∨ τ₁ - (L.bound + r + 3) < k i := by
      have h1 := ht (Fin.natAdd n i)
      rw [Fin.append_right] at h1
      exact h1.imp (fun h => by linarith) fun h => by linarith
    rcases lt_or_ge τ₁ b with h | h
    · obtain ⟨u, q₁, h3⟩ := hcc _ _ (sub_le_sub_right h01 _) h1
      exact ⟨u, q₁, h3.1, fun τ hτ => hA h3 (hτ.2.trans_lt h)
        ⟨sub_le_sub_right hτ.1 _, sub_le_sub_right hτ.2 _⟩⟩
    · rcases lt_or_ge τ₀ b with h' | h'
      · have h3 := hc' _ fun i => (h1 i).resolve_right (by linarith [hRc i])
        have h4 := hk _ fun i => (h2 i).resolve_left (by linarith [hRk i])
        exact ⟨s', q', h3.1, fun τ hτ => (lt_or_ge τ b).elim
          (fun h => hA h3 h (sub_le_sub_right hτ.1 _)) fun h => hA' h4 h (sub_le_sub_right hτ.2 _)⟩
      · obtain ⟨u, q₁, h3⟩ := hkk _ _ (sub_le_sub_right h01 _) h2
        exact ⟨u, q₁, h3.1, fun τ hτ => hA' h3 (h'.trans hτ.1)
          ⟨sub_le_sub_right hτ.1 _, sub_le_sub_right hτ.2 _⟩⟩

/-- The time on the ends of a moving cylinder is unbounded. -/
private theorem exists_lt_time {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} (hr d hr' d') (τ : ℝ) :
    ∃ x, τ < (P.ends (hq := hq) (hq' := hq') L hr d hr' d').time x := by
  let W : (P.line L).Ends _ _ := P.ends L hr d hr' d'
  have h : ((|τ| + 1, Classical.arbitrary Y) : ℝ × Y) ∈ (W.map (.inr ())).source :=
    (W.mem_source_map (.inr ()) _).2 (by
      show 0 < 1 * (|τ| + 1)
      positivity)
  refine ⟨_, lt_of_lt_of_eq ?_ (W.isEndSystem.apply_map (.inr ()) _ h).symm⟩
  show τ < 1 * (|τ| + 1)
  linarith [le_abs_self τ]

variable (P)

open SpincBundle.Continuation in
/-- **Composites.**  On lines near `t` which are joined after a long pause there are equations near
the one-forms of the path, up to `ρ + ε`, whose continuation map is the composition of those of the
lines, up to a sign. -/
theorem exists_map_eq_comp (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {s s' s''}
    {L : TimeLine s s'} {L' : TimeLine s' s''} {m m'}, L.IsSlow t δ m → L'.IsSlow t δ m' →
      ∀ {q q' q''} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
        {hq'' : IsTame (P.datum s'').isLocalFrameOn (P.datum s'').field q''} {hr d hr' d' hr'' d''}
        {ρ n n' Q Q'} (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ n Q)
        (h' : P.IsStandard (hq := hq') (hq' := hq'') L' hr' d' hr'' d'' ρ n' Q'),
        ∃ (r : ℝ) (h0 : 0 < r),
          let W := P.ends (hq := hq) (hq' := hq'') (L.join L' h0) hr d hr'' d''
          ∃ (G : (P.line (L.join L' h0)).Family Unit) (hG : G.IsOver W) (a : ℝ) (χ : ℤˣ),
            G.metric () = 1 ∧ P.IsNearTerm (L.join L' h0) q q'' (ρ + ε) (n + n' + 1) (G.term ()) ∧
            (∀ i, Disjoint (Icc a (a + 1) ×ˢ univ) (G.neckTerm i).support) ∧
            (∀ x, (G.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) ∧
            map W hG.isCylindrical =
              χ • map _ h'.isOver.isCylindrical ∘ₗ map _ h.isOver.isCylindrical := by
  obtain ⟨δ, hδ, H⟩ := exists_isNearTerm_add (Λ := Unit × Unit) P t hε
  refine ⟨δ, hδ, ?_⟩
  intro s s' s'' L L' m m' hL hL' q q' q'' hq hq' hq'' hr d hr' d' hr'' d'' ρ n n' Q Q' h h'
  have h0 (k : ℕ) : (0 : ℝ) < k + 1 := by positivity
  let W := P.ends L hr d hr' d'
  let W' := P.ends L' hr' d' hr'' d''
  let V (k : ℕ) := P.ends (L.join L' (h0 k)) hr d hr'' d''
  have hW' : W'.ExtendsGauge := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := P.exists_isNeckOf L L'
    exact (h1 hr d hr' d' hr'' d'').1
  have hf : ∀ k, W.swap.toEnd k = W.toEnd k.swap := by rintro (k | k) <;> rfl
  obtain ⟨G, hG, hGs, hX⟩ := exists_isStretching (X := fun k => P.lineNeck L L' (h0 k)) (W := V)
    (fun k => P.isNeckOf_lineNeck hr d hr' d' hr'' d'' L L' (h0 k))
    (fun k => P.hasOuterEnds_lineNeck hr d hr' d' hr'' d'' L L' (h0 k))
    (h.isOver.reorder (Equiv.sumComm _ _).bijective hf) h'.isOver (fun x => h.time_lt)
    (fun x => h'.time_lt) (.inl fun _ _ => rfl)
    (fun _ _ => SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun _ => rfl))
    (h.isRegularOver.hasRegularEnds.reorder (Equiv.sumComm _ _).bijective hf rfl)
    h'.isRegularOver.hasRegularEnds fun k τ U hU hne => by
      obtain rfl := hU.eq_univ hne
      exact (exists_lt_time hr d hr'' d'' τ).imp fun _ h => ⟨mem_univ _, h⟩
  -- in the middle of the first line only forms act
  let a (k : ℕ) : ℝ := -(L'.bound + (k + 1) + 3)
  have hKG (k : ℕ) (i) : Disjoint (Icc (a k) (a k + 1) ×ˢ univ) ((G k).neckTerm i).support := by
    refine disjoint_left.2 fun y hy hyG => ?_
    obtain ⟨x, rfl⟩ : ∃ x, (P.lineNeck L L' (h0 k)).left x = y :=
      ⟨(y.1 + (L'.bound + (k + 1) + 3), y.2), Prod.ext (add_neg_cancel_right _ _) rfl⟩
    have h1 : a k ≤ x.1 + a k ∧ x.1 + a k ≤ a k + 1 := hy.1
    obtain ⟨i', hi'⟩ := hGs k i x ((P.lineNeck L L' (h0 k)).isNeckHalf_left.source_eq.subset
      ⟨trivial, by
        show 1 * x.1 - (L.bound + 3) < 2 * (k + 1)
        linarith [L.one_le_bound, h0 k]⟩) hyG
    obtain ⟨j, hj⟩ := h.exists_eq_endTerm i'
    rw [hj] at hi'
    have h2 := (SpincBundle.Ends.mem_of_mem_support_endTerm hi').1
    rcases j with j | j
    · have h3 : 0 < -1 * (x.1 + -(-1 * L.bound)) := h2.2
      linarith [L.one_le_bound]
    · have h3 : 0 < 1 * (x.1 + -(1 * L.bound)) := h2.2
      linarith [L.one_le_bound]
  obtain ⟨A, hA⟩ := h.isNearTerm.join h'.isNearTerm
  obtain ⟨R, hR⟩ := hX.exists_isHalf
  obtain ⟨χ, hχ⟩ := exists_signsMultiply hX.tendsto hX.isNeckOf hX.hasOuterEnds
  obtain ⟨k, ⟨ζ, hζ, hζK, hζδ, h1, h2⟩, hAk, hRk⟩ :=
    ((SpincBundle.Continuation.exists_map_eq_comp hX (by simp) hW'
    (h.isRegularOver.of_withLimits zero_le_two h.isRegularOver.hasRegularEnds fun x => ⟨x, rfl⟩)
    (h'.isRegularOver.of_withLimits zero_le_two h'.isRegularOver.hasRegularEnds fun x => ⟨x, rfl⟩)
    (hχ hX _ _ h.metric_eq_one h'.metric_eq_one) (fun k => (hG k).hasNecks)
    (fun k => isCompact_Icc.prod isCompact_univ) hKG (fun k U hU hne => by
      obtain rfl := hU.eq_univ hne
      rw [univ_inter, interior_prod_eq, interior_Icc, interior_univ]
      exact (nonempty_Ioo.2 (lt_add_one (a k))).prod univ_nonempty)
    (A := fun _ => {ζ | ∀ x, ‖ζ x‖ ≤ δ}) (fun _ _ hζ _ => hζ.eventually_norm_smul_le hδ)
    (fun _ _ _ _ _ =>
      SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun _ => rfl)) 0).and
      ((hX.tendsto.eventually_ge_atTop A).and (hX.tendsto.eventually_ge_atTop (R / 2)))).exists
  set G₀ := (G k).comp (f := fun _ : Unit => ((), ())) contDiff_const
  have hG₀ : G₀.IsOver (V k) := (hG k).comp _
  refine ⟨k + 1, h0 k, G₀.addForm (b := fun _ => 1) contDiff_const hζ,
    ⟨hG₀.posDef, hG₀.exists_endTerm, hG₀.isInner, hG₀.disjoint⟩, a k, χ k,
      hX.metric_eq_one (fun _ => h.metric_eq_one) (fun _ => h'.metric_eq_one) k ((), ()), ?_, hKG k,
        h1, h2 _⟩
  refine (congrArg (P.IsNearTerm _ _ _ _ _) (funext₂ fun v x => ?_)).mpr
    (H (hL.join (h0 k) hL').norm_sub_le (hA (h0 k) hAk (by linarith) (hR k).1 (hR k).2.1) hζ hζK
      hζδ)
  exact (G₀.addForm_term _ hζ () v x).trans (congrArg (_ + ·) (one_smul ℝ _))

end FurtherProofs.MonopoleKnot.DataPath
