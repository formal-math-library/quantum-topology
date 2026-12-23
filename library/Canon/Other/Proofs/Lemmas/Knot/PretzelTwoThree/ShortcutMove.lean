import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlShadows
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Windings

/-!
# The shortcut of the curl is a graph

The smoothing that leaves out the curl never falls in the height, so a linear change of the height
moves its shadow to a graph, of the class of the base of the curl.

## Main results

* `Canon.PretzelTwoThree.levelMoves_shortKnot_graphLoop`
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

variable {n a : ℤ} {t : ℝ}

private abbrev shortcutShadow (n a : ℤ) : ℝ → ℝ × ℝ :=
  planeShadow (shortcut (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000)
    (17 / 100) (325 / 1000))

/-- The shadow of the shortcut rises, and stands right of the moving side at the beginning. -/
lemma shortcutShadow_cases {z : ℝ} (h0 : 166 / 1000 ≤ z) (h1 : z < 1011 / 1000) :
    ∃ p v : ℝ × ℝ, shortcutShadow n a z = p ∧ HasDerivAt (shortcutShadow n a) v z ∧ 0 ≤ v.2 ∧
      (z ≤ 238 / 1000 → p.1 ∈ Ioo (3 / 4 + (a : ℝ)) (7 / 4 + a)) ∧
      (z ≤ 168 / 1000 → p.2 = z) ∧
      (211 / 1000 < z → p = (curlGraph n a (z + 155 / 1000), z + 155 / 1000)) := by
  have h := isSelfCrossing_curlCrossing n a
  rcases lt_or_ge z (169 / 1000) with c | c
  · obtain ⟨hp, hv⟩ := hasDerivAt_planeShadow_shift (n := n) (a := a) (z := z) (c := 0)
      (f := shortcut (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000) (17 / 100)
        (325 / 1000))
      (by simpa using h.shortcut_eventuallyEq_before (by linarith)) ⟨by linarith, by linarith⟩
    rw [add_zero] at hp hv
    rw [curlAside_of_off (.inl (by linarith)), curlRise_of_le (by linarith)] at hp
    exact ⟨_, _, hp, hv, (deriv_curlRise_pos (.inl (by linarith))).le,
      fun _ => ⟨by linarith, by linarith⟩, fun _ => rfl, fun d => by linarith⟩
  rcases le_or_gt z (171 / 1000) with d | d
  · obtain ⟨u, w, u', w', hu, -, -, -, -, hw', -, hp, hv⟩ :=
      hasDerivAt_planeShadow_corner (z := z) (one_mul 1) (one_mul 1) (one_mul 1)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
        (shortcut_eventuallyEq_corner (M := curlCrossing n a)
          (x := (5 / 6 + (a : ℝ), 17 / 100, 20 / 100)) (t₁ := 325 / 1000)
          (show z ∈ Ioo (17 / 100 - 2 / 1000) (17 / 100 + 2 / 1000) from
            ⟨by linarith, by linarith⟩))
    obtain ⟨u1, u2⟩ := abs_lt.1 hu
    refine ⟨_, _, hp, hv, by simpa using hw', fun _ => ⟨?_, ?_⟩, fun d => by linarith,
      fun d => by linarith⟩ <;> simp only <;> linarith
  · have hf := h.shortcut_eventuallyEq_after (z := z) (by linarith)
    rw [show (325 / 1000 : ℝ) - 17 / 100 = 155 / 1000 by norm_num] at hf
    have flat : z + 155 / 1000 < 45 / 100 → _ := fun e =>
      hasDerivAt_planeShadow_shift hf ⟨by linarith, e⟩
    rcases le_or_gt z (211 / 1000) with e | e
    · obtain ⟨hp, hv⟩ := flat (by linarith)
      obtain ⟨a1, a2⟩ := curlAside_mem (z + 155 / 1000)
      refine ⟨_, _, hp, hv, ?_, fun _ => ⟨?_, by simp only; linarith⟩, fun g => by linarith,
        fun g => by linarith⟩
      · rcases le_or_gt (z + 155 / 1000) (335 / 1000) with g | g
        · simp only
          rw [deriv_curlRise_fall ⟨by linarith, g⟩,
            deriv_step_of_off (by norm_num) (.inr (by linarith))]
          norm_num
        · exact (deriv_curlRise_pos (.inr g)).le
      · simp only
        rcases le_or_gt (z + 155 / 1000) (350 / 1000) with g | g
        · linarith [(curlAside_late_mem (t := z + 155 / 1000) ⟨by linarith, g⟩).1]
        · rw [curlAside_of_end (by linarith)]
          linarith [step_le_one (350 / 1000) (365 / 1000) (z + 155 / 1000)]
    · have hg : planeShadow (curlCrossing n a) =ᶠ[𝓝 (z + 155 / 1000)]
          fun u => (curlGraph n a u, u) := by
        filter_upwards [Ioo_mem_nhds (show 365 / 1000 < z + 155 / 1000 by linarith)
          (show z + 155 / 1000 < 1255 / 1000 by linarith)] with u hu
        simp [planeShadow, curlCrossing_of_late ⟨hu.1.le, hu.2.le⟩]
      have hd : DifferentiableAt ℝ (planeShadow (curlCrossing n a)) (z + 155 / 1000) :=
        (h.knot.smooth.fst.prodMk h.knot.smooth.snd.fst).differentiable (by simp) _
      have hs : (deriv (planeShadow (curlCrossing n a)) (z + 155 / 1000)).2 = 1 := by
        have h2 : HasDerivAt (fun u => (planeShadow (curlCrossing n a) u).2)
            (deriv (planeShadow (curlCrossing n a)) (z + 155 / 1000)).2 (z + 155 / 1000) :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt
        exact h2.unique ((hasDerivAt_id _).congr_of_eventuallyEq
          (hg.fun_comp Prod.snd))
      have hf' := planeShadow_eventuallyEq hf
      refine ⟨_, _, hf'.eq_of_nhds.trans hg.eq_of_nhds,
        (hd.hasDerivAt.comp_add_const z (155 / 1000)).congr_of_eventuallyEq hf',
        hs ▸ zero_le_one, fun g => ?_, fun g => by linarith, fun _ => rfl⟩
      rw [curlGraph_of_flat ⟨by linarith, by linarith⟩]
      exact ⟨by linarith, by linarith⟩

/-- The shadow of the shortcut as a knot: it never falls, and where it may meet the heights of the
sides it is beside them. -/
lemma shortShadow_facts (t : ℝ) :
    let S := planeShadow (isSelfCrossing_curlCrossing n a).shortKnot
    ∃ v : ℝ × ℝ, HasDerivAt S v t ∧ 0 ≤ v.2 ∧
      (t ∈ Icc (0 : ℝ) (84 / 1000) → (S t).1 ∈ Ioo (3 / 4 + (a : ℝ)) (7 / 4 + a)) ∧
      (t = 0 → (S t).2 = 166 / 1000) ∧
      (t ∈ Icc (84 / 1000 : ℝ) (9 / 10) →
        S t = (curlGraph n a (321 / 1000 + 845 / 1000 * t), 321 / 1000 + 845 / 1000 * t)) := by
  intro S
  have h := isSelfCrossing_curlCrossing n a
  set z := 17 / 100 - 4 / 1000 + (1 - (325 / 1000 - 17 / 100)) * Int.fract t with hz
  obtain ⟨p, v, hp, hv, hv2, hX, h166, hlate⟩ := shortcutShadow_cases (n := n) (a := a) (z := z)
    (by linarith [Int.fract_nonneg t]) (by linarith [Int.fract_lt_one t])
  obtain ⟨e1, e2⟩ := hasDerivAt_planeShadow_unitRepeat h.shortcut_fit hp hv
  have e1' : S t = p + ((⌊t⌋ : ℝ) * n, (⌊t⌋ : ℝ) * (1 : ℤ)) := e1
  have unit : t ∈ Ico (0 : ℝ) 1 → S t = p ∧ z = 166 / 1000 + 845 / 1000 * t := fun ht => by
    rw [e1', Int.floor_eq_zero_iff.2 ht, hz, Int.fract_eq_self.2 ht]
    exact ⟨by simp, by ring⟩
  refine ⟨_, e2, ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · exact mul_nonneg (by norm_num) hv2
  · obtain ⟨e, ez⟩ := unit ⟨ht.1, by linarith [ht.2]⟩
    exact e ▸ hX (by linarith [ht.2])
  · obtain ⟨e, ez⟩ := unit ⟨ht.ge, by linarith⟩
    rw [e, h166 (by linarith), ez, ht, mul_zero, add_zero]
  · obtain ⟨e, ez⟩ := unit ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [e, hlate (by linarith [ht.1]), ez]
    ring_nf

/-- The shortcut moves to every graph of the class of the base of the curl. -/
theorem levelMoves_shortKnot_graphLoop {g : ℝ → ℝ} (hg : IsGraph n a (a + 1) g) :
    LevelMoves ∅ (planeShadow (isSelfCrossing_curlCrossing n a).shortKnot) (graphLoop g) := by
  have h := isSelfCrossing_curlCrossing n a
  set S := planeShadow h.shortKnot
  have hk := h.isStraightKnot_shortKnot
  have hsm : ContDiff ℝ ∞ S := hk.1.smooth.fst.prodMk hk.1.smooth.snd.fst
  have hint : ∀ (t : ℝ) (m : ℤ), S (t + m) = S t + ((m : ℝ) * n, (m : ℝ) * (1 : ℤ)) :=
    planeShadow_unitRepeat_add_int _ _ _
  have hper : ∀ t, S (t + 1) = S t + ((n : ℝ), 1) := fun t => by simpa using hint t 1
  set g₀ : ℝ → ℝ := fun w => (S (w - 166 / 1000)).1
  have hlate : ∀ t ∈ Icc (84 / 1000 : ℝ) (9 / 10),
      S t = (curlGraph n a (321 / 1000 + 845 / 1000 * t), 321 / 1000 + 845 / 1000 * t) :=
    fun t ht => (shortShadow_facts t).choose_spec.2.2.2.2 ht
  have hmono : Monotone fun t => (S t).2 :=
    monotone_of_deriv_nonneg (hsm.snd.differentiable (by simp)) fun t => by
      obtain ⟨v, hv, hv2, -⟩ := shortShadow_facts (n := n) (a := a) t
      rwa [(show HasDerivAt (fun t => (S t).2) v.2 t from
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv).deriv]
  have hq : (S (584 / 1000)).1 = 5 / 6 + (a : ℝ) + 1 := by
    rw [hlate _ (by norm_num), curlGraph_of_upper (by norm_num)]
  have hp : (S (84 / 1000)).1 = 5 / 6 + (a : ℝ) := by
    rw [hlate _ (by norm_num), curlGraph_of_flat (by norm_num)]
  have hg₀ : IsGraph n a (a + 1) g₀ :=
    { smooth := hsm.fst.comp (contDiff_id.sub contDiff_const)
      add_one := fun w => by
        simp only [g₀]
        rw [show w + 1 - 166 / 1000 = w - 166 / 1000 + 1 by ring, hper]
        simp
      quarter := by
        simp only [g₀]; norm_num at hp ⊢; rw [hp]; constructor <;> linarith
      threeQuarters := by
        simp only [g₀]; norm_num at hq ⊢; rw [hq]; constructor <;> linarith }
  have m₁ : LevelMove ∅ S fun t => graphLoop g₀ (t + 166 / 1000) := by
    refine ⟨fun x => ((S x.2).1, (1 - x.1) * (S x.2).2 + x.1 * (x.2 + 166 / 1000)),
      (hsm.fst.comp contDiff_snd).prodMk (((contDiff_const.sub contDiff_fst).mul
        (hsm.snd.comp contDiff_snd)).add (contDiff_fst.mul (contDiff_snd.add contDiff_const))),
      fun r hr => ?_, fun r _ t ht => ht.elim, fun t => by simp [S],
      fun t => by simp [graphLoop, g₀]⟩
    rcases hr.1.eq_or_lt with rfl | hr0
    · simpa using isLevelLoop_planeShadow (K := n) (J := 1) hk.1 hk.2 time_shortKnot
        (fun t => unitRepeat_add_one _ _ t)
    set W : ℝ → ℝ := fun t => (1 - r) * (S t).2 + r * (t + 166 / 1000)
    have hW : StrictMono W := fun s t hst => by
      have h1 := mul_le_mul_of_nonneg_left (hmono hst.le) (sub_nonneg.2 hr.2)
      simp only [W] at h1 ⊢
      linarith [mul_lt_mul_of_pos_left hst hr0]
    have hWint : ∀ (t : ℝ) (m : ℤ), W (t + m) = W t + m := fun t m => by
      simp only [W, hint]
      push_cast
      simp
      ring
    show IsLevelLoop fun t => ((S t).1, W t)
    refine
      { smooth := hsm.fst.prodMk ((contDiff_const.mul hsm.snd).add
          (contDiff_const.mul (contDiff_id.add contDiff_const)))
        periodic := ⟨n, 1, fun t => Prod.ext (by simp [hper]) (by simpa using hWint t 1)⟩
        injective := fun s t ⟨k, l, e⟩ => ?_
        moving := fun t e => ?_
        free := fun t k l => ⟨fun e => ?_, fun e => ?_⟩ }
    · have e2 : W s = W (t + l) := by rw [hWint]; exact congrArg Prod.snd e
      exact ⟨-l, by push_cast; linarith [hW.injective e2]⟩
    · obtain ⟨v, hv, hv2, -⟩ := shortShadow_facts (n := n) (a := a) t
      have hd : HasDerivAt (fun t => ((S t).1, W t)) (v.1, (1 - r) * v.2 + r * 1) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv).prodMk
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv).const_mul
            (1 - r)).add
            (((hasDerivAt_id t).add_const _).const_mul r))
      rw [hd.deriv] at e
      have e2 : (1 - r) * v.2 + r * 1 = 0 := congrArg Prod.snd e
      linarith [mul_nonneg (sub_nonneg.2 hr.2) hv2]
    · obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
      have hT : W (t + ((-l : ℤ) : ℝ)) = 1 / 4 := by
        rw [hWint]; push_cast; linarith
      have e0 : (S (t + ((-l : ℤ) : ℝ))).1 = 3 / 4 + ((k - l * n : ℤ) : ℝ) := by
        rw [hint]; push_cast; simp only [Prod.fst_add]; linarith
      set T := t + ((-l : ℤ) : ℝ)
      have h0 : W 0 < W T := by
        rw [hT]
        obtain ⟨v, -, -, -, hW0, -⟩ := shortShadow_facts (n := n) (a := a) 0
        simp only [W, S, hW0 rfl]
        linarith
      have h84 : W T ≤ W (84 / 1000) := by
        rw [hT]
        simp only [W, hlate _ (show (84 / 1000 : ℝ) ∈ Icc _ _ by norm_num)]
        nlinarith [hr.2]
      obtain ⟨v, -, -, hX, -⟩ := shortShadow_facts (n := n) (a := a) T
      have hXT := hX ⟨(hW.lt_iff_lt.1 h0).le, hW.le_iff_le.1 h84⟩
      simp only [S] at e0
      rw [e0] at hXT
      exact int_add_ne_of_mem (c := (3 / 4 : ℝ)) (m := a) (k := k - l * n)
        (x := 3 / 4 + ((k - l * n : ℤ) : ℝ)) ⟨hXT.1, by linarith [hXT.2]⟩ rfl
    · obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
      have hT : W (t + ((-l : ℤ) : ℝ)) = 3 / 4 := by
        rw [hWint]; push_cast; linarith
      have e0 : (S (t + ((-l : ℤ) : ℝ))).1 = 1 / 4 + ((k - l * n : ℤ) : ℝ) := by
        rw [hint]; push_cast; simp only [Prod.fst_add]; linarith
      set T := t + ((-l : ℤ) : ℝ)
      have h4 : W (4 / 10) < W T := by
        rw [hT]
        simp only [W, hlate _ (show (4 / 10 : ℝ) ∈ Icc _ _ by norm_num)]
        nlinarith [hr.2]
      have h584 : W T ≤ W (584 / 1000) := by
        rw [hT]
        simp only [W, hlate _ (show (584 / 1000 : ℝ) ∈ Icc _ _ by norm_num)]
        nlinarith [hr.2]
      have a1 := hW.lt_iff_lt.1 h4
      have a2 := hW.le_iff_le.1 h584
      rw [hlate T ⟨by linarith, by linarith⟩,
        curlGraph_of_upper ⟨by linarith, by linarith⟩] at e0
      exact int_add_ne_of_mem (c := (1 / 4 : ℝ)) (m := a + 1) (k := k - l * n)
        (x := 5 / 6 + (a : ℝ) + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩ e0.symm
  have m₂ : LevelMove ∅ (fun t => graphLoop g₀ (t + 166 / 1000)) fun t => graphLoop g₀ t :=
    levelMove_reparam hg₀.isLevelLoop (contDiff_id.add contDiff_const) contDiff_id
      (fun t => add_right_comm _ _ _) (fun _ => rfl) (fun t => by simp) (fun t => by simp)
      fun t ht => ht.elim
  exact (m₁.moves.trans m₂.moves).trans (levelMove_graph hg₀ hg fun t ht => ht.elim).moves

end Canon.PretzelTwoThree

end
