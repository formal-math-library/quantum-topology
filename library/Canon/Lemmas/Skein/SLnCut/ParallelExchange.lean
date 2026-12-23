/-
The exchange of two parallel level legs at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.PairBox
import Canon.Lemmas.Skein.SLnCut.LevelClass
import Canon.Lemmas.Skein.SLnCut.PlugMove
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# The exchange of two parallel legs at a wall

If of two legs of the same orientation, consecutive in height at the wall, the one on the lower
line is the higher, the class of the web is expanded over the webs in which the two heights are
exchanged, with the weights of a positive crossing; if it is the lower, with those of a negative
crossing.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_level_pos`, `mk_plug_level_neg`: the two expansions.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ} {a h : Fin k → ℝ} {st : Fin k → Fin n} {i j : Fin k}

/-- A thin sub-box between two neighbouring heights, away from all others. -/
theorem exists_thin (hh : ∀ l, |h l| ≤ 3) (hlt : h j < h i)
    (hcons : ∀ l, l ≠ i → l ≠ j → h l < h j ∨ h i < h l) :
    ∃ ν > 0, |(h i + h j) / 2| + 3 * ν ≤ 3 ∧ ν ≤ h i - h j ∧
      ∀ l, l ≠ i → l ≠ j → 3 * ν < |h l - (h i + h j) / 2| := by
  have h0 : |(h i + h j) / 2| < 3 := by
    have h1 := abs_le.1 (hh i)
    have h2 := abs_le.1 (hh j)
    rw [abs_lt]
    constructor <;> linarith
  have h1 : ∀ᶠ ν in 𝓝[>] (0 : ℝ), |(h i + h j) / 2| + 3 * ν ≤ 3 ∧ ν ≤ h i - h j ∧
      ∀ l, l ≠ i → l ≠ j → 3 * ν < |h l - (h i + h j) / 2| := by
    refine nhdsWithin_le_nhds ((Tendsto.eventually_le_const h0 ?_).and
      ((Tendsto.eventually_le_const (sub_pos.2 hlt) tendsto_id).and (eventually_all.2 fun l => ?_)))
    · simpa using (by fun_prop : Continuous fun ν : ℝ => |(h i + h j) / 2| + 3 * ν).tendsto 0
    · by_cases hl : l = i ∨ l = j
      · exact Eventually.of_forall fun ν h1 h2 => absurd hl (not_or.2 ⟨h1, h2⟩)
      · simp only [not_or] at hl
        have hpos : 0 < |h l - (h i + h j) / 2| := abs_pos.2 fun he => by
          rcases hcons l hl.1 hl.2 with hc | hc <;> linarith
        refine (Tendsto.eventually_lt_const (v := (0 : ℝ)) hpos ?_).mono fun ν hν _ _ => hν
        simpa using (by fun_prop : Continuous fun ν : ℝ => 3 * ν).tendsto (0 : ℝ)
  obtain ⟨ν, hν, h2⟩ := (h1.and self_mem_nhdsWithin).exists.imp fun ν h => And.intro h.2 h.1
  exact ⟨ν, hν, h2⟩

/-- A positively ordered pair of parallel consecutive legs is expanded with the weights of a
positive crossing over the webs with their two heights exchanged. -/
theorem IsBase.mk_plug_level_pos (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) (hl : ∀ l, |line l| ≤ 3) (hline : Function.Injective line)
    (ha : ∀ l, |a l| ≤ 3) (hh : ∀ l, |h l| ≤ 3) (hinj : Function.Injective h)
    (hij : line i < line j) (hside : (loc i).2 = (loc j).2) (hlt : h j < h i)
    (hcons : ∀ l, l ≠ i → l ≠ j → h l < h j ∨ h i < h l)
    (hT : IsTangle (fun l => (loc l).2) line (levelTangle (fun l => (loc l).2) line a h st))
    (hT₁ : IsTangle (fun l => (loc l).2) line
      (levelTangle (fun l => (loc l).2) line a (h ∘ Equiv.swap i j) (st ∘ Equiv.swap i j)))
    (hT₂ : IsTangle (fun l => (loc l).2) line
      (levelTangle (fun l => (loc l).2) line a (h ∘ Equiv.swap i j) st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      SLnSkein.posStay v (st j) (st i) • StatedSLnSkein.mk o R v (hB.plug s hT₁) +
        SLnSkein.posSwap v (st j) (st i) • StatedSLnSkein.mk o R v (hB.plug s hT₂) := by
  set h₀ := (h i + h j) / 2 with hh₀
  obtain ⟨ν, hν, hb, hνle, hout⟩ := exists_thin hh hlt hcons
  have hne : i ≠ j := fun he => hij.ne (congrArg line he)
  let side : Fin k → Bool := fun l => (loc l).2
  let aa : Fin 3 → ℝ × ℝ := ![(1 / 2, -1 / 2), (-1 / 2, 1 / 2), (-1 / 2, 1 / 2)]
  let sts : Fin 3 → Fin k → Fin n := ![st, st ∘ Equiv.swap i j, st]
  let hs : Fin 3 → Fin k → ℝ := ![h, h ∘ Equiv.swap i j, h ∘ Equiv.swap i j]
  let T : Fin 3 → Data n k 0 := fun w =>
    pairTangle side line h h₀ ν i j (aa w).1 (aa w).2 (sts w)
  have haa : ∀ w, |(aa w).1| ≤ 1 / 2 ∧ |(aa w).2| ≤ 1 / 2 ∧ (aa w).1 ≠ (aa w).2 := by
    intro w
    fin_cases w <;> simp [aa] <;> norm_num
  have hTw : ∀ w, IsTangle side line (T w) := fun w =>
    isTangle_pairTangle hν hb hl hline hij hh hinj hout (haa w).1 (haa w).2.1 (haa w).2.2
  have ha3 : ∀ w, |(aa w).1| ≤ 3 ∧ |(aa w).2| ≤ 3 := fun w =>
    ⟨(haa w).1.trans (by norm_num), (haa w).2.1.trans (by norm_num)⟩
  -- each level web is isotopic to its pair tangle
  have hiso : ∀ w, ∀ hL : IsTangle side line (levelTangle side line a (hs w) (sts w)),
      StatedSLnSkein.mk o R v (hB.plug s hL) = StatedSLnSkein.mk o R v (hB.plug s (hTw w)) := by
    intro w hL
    have hcvx : ∀ r ∈ Icc (0 : ℝ) 1, ∀ l l', l ≠ l' → ∀ x : ℝ,
        (1 - r) * hs w l + r * pairLegG h h₀ ν i j (aa w).1 (aa w).2 l x ≠
            (1 - r) * hs w l' + r * pairLegG h h₀ ν i j (aa w).1 (aa w).2 l' x ∨
          (r = 1 ∧ 5 / 8 ≤ x ∧ ({l, l'} : Set (Fin k)) = {i, j}) := by
      intro r hr
      have hS : ∀ x : ℝ, 0 ≤ smoothTransition (5 / 2 - 4 * x) ∧
          smoothTransition (5 / 2 - 4 * x) ≤ 1 :=
        fun x => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have hmem : ∀ l x, l = i ∨ l = j → h j ≤ pairLegG h h₀ ν i j (aa w).1 (aa w).2 l x ∧
          pairLegG h h₀ ν i j (aa w).1 (aa w).2 l x ≤ h i := by
        intro l x hl
        have hb' : ∀ a : ℝ, |a| ≤ 1 / 2 → h j ≤ pairG h₀ ν a x ∧ pairG h₀ ν a x ≤ h i := by
          intro a ha
          obtain ⟨h1, h2⟩ := abs_le.1 ha
          obtain ⟨h3, h4⟩ := hS x
          have h5 : -(1 / 2 : ℝ) ≤ a * smoothTransition (5 / 2 - 4 * x) ∧
              a * smoothTransition (5 / 2 - 4 * x) ≤ 1 / 2 := ⟨by nlinarith, by nlinarith⟩
          have h6 := mul_le_mul_of_nonneg_left h5.1 hν.le
          have h7 := mul_le_mul_of_nonneg_left h5.2 hν.le
          constructor <;> simp only [pairG, hh₀] <;> linarith
        rcases hl with rfl | rfl
        · simpa [pairLegG] using hb' _ (haa w).1
        · simpa [pairLegG, hne.symm] using hb' _ (haa w).2.1
      have hsw : ∀ l, l ≠ i → l ≠ j → hs w l = h l := by
        intro l h1 h2
        fin_cases w <;> simp [hs, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hswm : ∀ l, l = i ∨ l = j → h j ≤ hs w l ∧ hs w l ≤ h i := by
        rintro l (rfl | rfl) <;> fin_cases w <;>
          simp [hs, Equiv.swap_apply_left, Equiv.swap_apply_right, hlt.le]
      have hrest : ∀ l x, l ≠ i → l ≠ j →
          pairLegG h h₀ ν i j (aa w).1 (aa w).2 l x = h l := fun l x h1 h2 => by
        simp [pairLegG, h1, h2]
      have hmix : ∀ l l' x, (l = i ∨ l = j) → l' ≠ i → l' ≠ j →
          (1 - r) * hs w l + r * pairLegG h h₀ ν i j (aa w).1 (aa w).2 l x ≠
            (1 - r) * hs w l' + r * pairLegG h h₀ ν i j (aa w).1 (aa w).2 l' x := by
        intro l l' x hl h1 h2 he
        rw [hsw l' h1 h2, hrest l' x h1 h2, show (1 - r) * h l' + r * h l' = h l' by ring] at he
        obtain ⟨e1, e2⟩ := hswm l hl
        obtain ⟨e3, e4⟩ := hmem l x hl
        rcases hcons l' h1 h2 with hc | hc <;> nlinarith [hr.1, hr.2]
      have hpair : ∀ x : ℝ, r ≠ 1 ∨ x < 5 / 8 →
          (1 - r) * hs w i + r * pairLegG h h₀ ν i j (aa w).1 (aa w).2 i x ≠
            (1 - r) * hs w j + r * pairLegG h h₀ ν i j (aa w).1 (aa w).2 j x := by
        intro x hx he
        have hd : pairG h₀ ν (aa w).1 x - pairG h₀ ν (aa w).2 x =
            ν * ((aa w).1 - (aa w).2) * smoothTransition (5 / 2 - 4 * x) := by
          simp only [pairG]
          ring
        simp only [pairLegG, if_true, if_neg hne.symm] at he
        have he' : (1 - r) * (hs w i - hs w j) +
            r * (ν * ((aa w).1 - (aa w).2) * smoothTransition (5 / 2 - 4 * x)) = 0 := by
          rw [← hd]
          linarith
        have hS0 := (hS x).1
        have hr0 : r = 1 → 0 < smoothTransition (5 / 2 - 4 * x) := fun h1 =>
          smoothTransition.pos_of_pos (by linarith [hx.resolve_left (not_not.2 h1)])
        have hpos : 0 < (1 - r) * (h i - h j) + r * (ν * smoothTransition (5 / 2 - 4 * x)) := by
          rcases hr.2.lt_or_eq with h1 | h1
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (sub_pos.2 hlt))
              (mul_nonneg hr.1 (mul_nonneg hν.le hS0))
          · have := hr0 h1
            subst h1
            nlinarith
        fin_cases w <;> simp [hs, aa] at he' <;> linarith
      intro l l' hll x
      by_cases h1 : l = i ∨ l = j <;> by_cases h2 : l' = i ∨ l' = j
      · by_cases hx : r = 1 ∧ 5 / 8 ≤ x
        · refine .inr ⟨hx.1, hx.2, ?_⟩
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
            first | exact absurd rfl hll | rfl | exact Set.pair_comm _ _
        · have hx' : r ≠ 1 ∨ x < 5 / 8 := by
            by_cases h : r = 1
            · exact .inr (not_le.1 fun h' => hx ⟨h, h'⟩)
            · exact .inl h
          refine .inl ?_
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
            first | exact absurd rfl hll | exact hpair x hx' | exact (hpair x hx').symm
      · simp only [not_or] at h2
        exact .inl (hmix l l' x h1 h2.1 h2.2)
      · simp only [not_or] at h1
        exact .inl (hmix l' l x h2 h1.1 h1.2).symm
      · simp only [not_or] at h1 h2
        refine .inl ?_
        rw [hsw l h1.1 h1.2, hrest l x h1.1 h1.2, hsw l' h2.1 h2.2, hrest l' x h2.1 h2.2,
          show (1 - r) * h l + r * h l = h l by ring,
          show (1 - r) * h l' + r * h l' = h l' by ring]
        exact hinj.ne hll
    refine hB.mk_plug_staged_congr s (fun _ => contDiff_const) (fun _ => contDiff_const)
      (contDiff_pairLegY i j _ _) (contDiff_pairLegG h h₀ ν i j _ _) hl hline
      (fun l x _ => ⟨ha l, ?_⟩) (fun l x _ => ⟨?_, ?_⟩) (fun r hr l l' he => ?_)
      (fun r hr l l' hll x _ => (hcvx r hr l l' hll x).imp_right ?_) hL (hTw w)
    · have hY : ∀ a c : ℝ, |a| ≤ 3 → |c| ≤ 3 → |pairY a c x| ≤ 3 := fun a c ha hc => by
        rw [abs_le] at *
        constructor <;> simp only [pairY] <;>
          nlinarith [smoothTransition.nonneg (4 * x - 1), smoothTransition.le_one (4 * x - 1)]
      unfold pairLegY
      split_ifs
      exacts [hY _ _ (ha3 w).1 (by norm_num [abs_le]), hY _ _ (ha3 w).2 (by norm_num [abs_le]),
        by norm_num]
    · fin_cases w <;> simp [hs, hh]
    · have hG : ∀ a : ℝ, |a| ≤ 1 / 2 → |pairG h₀ ν a x| ≤ 3 := fun a ha => by
        obtain ⟨h1, h2⟩ := abs_le.1 ha
        have h3 := smoothTransition.nonneg (5 / 2 - 4 * x)
        have h4 := smoothTransition.le_one (5 / 2 - 4 * x)
        have h5 : -(1 / 2 : ℝ) ≤ a * smoothTransition (5 / 2 - 4 * x) ∧
            a * smoothTransition (5 / 2 - 4 * x) ≤ 1 / 2 := ⟨by nlinarith, by nlinarith⟩
        have h6 := mul_le_mul_of_nonneg_left h5.1 hν.le
        have h7 := mul_le_mul_of_nonneg_left h5.2 hν.le
        rw [abs_le]
        constructor <;> simp only [pairG] <;> linarith [le_abs_self h₀, neg_abs_le h₀]
      unfold pairLegG
      split_ifs
      exacts [hG _ (haa w).1, hG _ (haa w).2.1, hh l]
    · by_contra hll
      rcases hcvx r hr l l' hll 0 with h' | ⟨-, h', -⟩
      · exact h' he
      · norm_num at h'
    · rintro ⟨rfl, hx', hset⟩
      rcases Set.pair_eq_pair_iff.1 hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pairLegY, hne.symm, pairY_of_ge (show (1 : ℝ) / 2 ≤ x by linarith)] <;> nlinarith
  set B := thinBox h₀ ν hν hb
  have hvert : ∀ w, vertices (fun l => (loc l).2) (T w) = ∅ := fun w => vertices_staged
  have hmove := hB.isWallMove_plug s hTw B
    (A := ![crossingAtWall (!side i), twoAtWall (!side i) (!side i),
      twoAtWall (!side i) (!side i)]) (V := fun _ => ∅)
    (P := ![wallStates ![st j, st i], wallStates ![st j, st i], wallStates ![st i, st j]])
    (fun w => ?_) (fun w => ?_) (fun w q => ?_) (fun w w' => ?_) (fun w w' => ?_)
    (fun w w' q => ?_) (fun w z hz _ => ?_)
  · have h1 := StatedSLnSkein.mk_crossingAtWall (R := R) (v := v) (b := !side i) (i := st j)
      (j := st i) (W := fun w => hB.plug s (hTw w)) hmove
    refine (hiso 0 hT).trans ((?_ : _ = _).trans (congrArg₂ (fun x y => _ • x + _ • y)
      (hiso 1 hT₁).symm (hiso 2 hT₂).symm))
    exact h1
  · rw [frames_pairTangle_inter hν hb hne hside.symm (ha3 w).1 (ha3 w).2 hout]
    congr 2
    fin_cases w <;> simp [aa, crossingAtWall, twoAtWall, oriented] <;> cases side i <;> rfl
  · simp [hvert]
  · rw [states_pairTangle_inter hν hb hne hout (ha3 w).1 (ha3 w).2 q]
    congr 2
    ext p
    fin_cases w <;> simp [sts, aa, wallStates, strandPos, Fin.exists_fin_two] <;> norm_num <;>
      tauto
  · exact subset_antisymm
      (fun y hy => ⟨frames_pairTangle_diff hν hb (ha3 w).1 (ha3 w).2 _ _ _ hy, hy.2⟩)
      (fun y hy => ⟨frames_pairTangle_diff hν hb (ha3 w').1 (ha3 w').2 _ _ _ hy, hy.2⟩)
  · simp [hvert]
  · have hval : ∀ w l, l ≠ i → l ≠ j → sts w l = st l := fun w l h1 h2 => by
      fin_cases w <;> simp [sts, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have key : ∀ w w', states side (T w) q \ B.map '' standardHalfBall ⊆
        states side (T w') q := by
      rintro w w' p ⟨hp, hpK⟩
      simp only [T, pairTangle, states_staged] at hp ⊢
      obtain ⟨l, hl', rfl⟩ := hp
      by_cases h12 : l = i ∨ l = j
      · exact absurd (pairLeg_zero_mem hν hb hne (ha3 w).1 (ha3 w).2 h12) hpK
      · simp only [not_or] at h12
        refine ⟨l, by rw [hval w' l h12.1 h12.2, ← hval w l h12.1 h12.2]; exact hl', ?_⟩
        simp [pairLegY, pairLegG, h12.1, h12.2]
    exact subset_antisymm (fun p hp => ⟨key w w' hp, hp.2⟩) fun p hp => ⟨key w' w hp, hp.2⟩
  · obtain ⟨l | a, b⟩ := z
    swap
    · exact a.elim0
    obtain rfl : b = side l := hz
    by_cases h12 : l = i ∨ l = j
    · left
      convert pairLeg_zero_mem (h := h) hν hb hne (ha3 w).1 (ha3 w).2 h12 using 2
      simp [T, pairTangle, stagedTangle, vertical, Data.endPos, depth_endTime, stagePoint,
        stageY_of_le zero_le_one, stageH_of_le (show (0 : ℝ) ≤ 3 / 2 by norm_num), h₀]
    · simp only [not_or] at h12
      right
      have he : ((T w).endPos (.inl l, side l)).2 = h l := by
        simp [T, pairTangle, stagedTangle, vertical, Data.endPos, depth_endTime, stagePoint,
          stageH_of_le (show (0 : ℝ) ≤ 3 / 2 by norm_num), pairLegG, h12.1, h12.2]
      rw [he]
      have := hout l h12.1 h12.2
      simp only [B, thinBox, SubBox.toHeight, mem_Icc]
      rintro ⟨h1, h2⟩
      rcases le_abs.1 this.le with h' | h' <;> linarith

/-- A negatively ordered pair of parallel consecutive legs is expanded with the weights of a
negative crossing over the webs with their two heights exchanged. -/
theorem IsBase.mk_plug_level_neg (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) (hl : ∀ l, |line l| ≤ 3) (hline : Function.Injective line)
    (ha : ∀ l, |a l| ≤ 3) (hh : ∀ l, |h l| ≤ 3) (hinj : Function.Injective h)
    (hij : line i < line j) (hside : (loc i).2 = (loc j).2) (hlt : h i < h j)
    (hcons : ∀ l, l ≠ i → l ≠ j → h l < h i ∨ h j < h l)
    (hT : IsTangle (fun l => (loc l).2) line (levelTangle (fun l => (loc l).2) line a h st))
    (hT₁ : IsTangle (fun l => (loc l).2) line
      (levelTangle (fun l => (loc l).2) line a (h ∘ Equiv.swap i j) (st ∘ Equiv.swap i j)))
    (hT₂ : IsTangle (fun l => (loc l).2) line
      (levelTangle (fun l => (loc l).2) line a (h ∘ Equiv.swap i j) st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      SLnSkein.negStay v (st i) (st j) • StatedSLnSkein.mk o R v (hB.plug s hT₁) +
        SLnSkein.negSwap v (st i) (st j) • StatedSLnSkein.mk o R v (hB.plug s hT₂) := by
  have hne : i ≠ j := fun he => hij.ne (congrArg line he)
  have hswap : ∀ g : Fin k → Fin n, (g ∘ Equiv.swap i j) ∘ Equiv.swap i j = g := fun g => by
    ext l
    simp
  have hswap' : (h ∘ Equiv.swap i j) ∘ Equiv.swap i j = h := by
    ext l
    simp
  have hL : ∀ g : Fin k → Fin n,
      IsTangle (fun l => (loc l).2) line (levelTangle (fun l => (loc l).2) line a h g) :=
    fun _ => isTangle_level hl hline ha hh hinj
  have hexp := fun g hg hg₁ hg₂ => hB.mk_plug_level_pos (R := R) (v := v) (a := a)
    (h := h ∘ Equiv.swap i j) (st := g) (i := i) (j := j) s hl hline ha (fun l => hh _)
    (hinj.comp (Equiv.injective _)) hij hside (by simpa using hlt) (fun l h1 h2 => by
      simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hcons l h1 h2) hg hg₁ hg₂
  simp only [hswap'] at hexp
  set X : (Fin k → Fin n) → StatedSLnSkein n o R v :=
    fun g => StatedSLnSkein.mk o R v (hB.plug s (hL g))
  have h₁ := hexp (st ∘ Equiv.swap i j) hT₁ (hL _) (hL _)
  have h₂ := hexp st hT₂ (hL _) (hL _)
  change _ = _ • X _ + _ • X _ at h₁ h₂
  rw [h₁, h₂]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hswap,
    smul_add, smul_smul]
  change X st = _
  have hv : ((v⁻¹ ^ 2 : Rˣ) : R) * ↑(v ^ 2) = 1 := by rw [← Units.val_mul]; simp
  have hq : (SLnSkein.qParam n v : R) * ↑(SLnSkein.qParam n v)⁻¹ = 1 := Units.mul_inv _
  simp only [SLnSkein.negStay, SLnSkein.negSwap, SLnSkein.posStay, SLnSkein.posSwap,
    Units.val_pow_eq_pow_val] at hv ⊢
  rcases lt_trichotomy (st i) (st j) with hlt' | heq | hgt
  · simp only [if_neg hlt'.ne, if_neg hlt'.ne', if_neg hlt'.not_gt, if_pos hlt']
    match_scalars
    · linear_combination -hv
    · ring
  · have hst : st ∘ Equiv.swap i j = st := by
      ext l
      rcases eq_or_ne l i with rfl | h1
      · simp [heq]
      rcases eq_or_ne l j with rfl | h2
      · simp [heq]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp only [hst, heq, lt_irrefl, if_false, if_true]
    match_scalars
    linear_combination -((SLnSkein.qParam n v : R) * ↑(SLnSkein.qParam n v)⁻¹) * hv - hq
  · simp only [if_neg hgt.ne, if_neg hgt.ne', if_neg hgt.not_gt, if_pos hgt]
    match_scalars
    · linear_combination -hv
    · ring

end WallTangle

end Skein
