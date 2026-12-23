/-
The levels of a picture of legs and a turn.
-/
import Canon.Lemmas.Skein.BigonWallPicture.Levels
import Canon.Lemmas.Skein.BigonWallPicture.Tip

/-!
# The levels of a picture of legs and a turn

A tangle whose points near a level are the points of a picture `legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m`
(legs in order and one turn, a cup or a cap, between the legs of `E₀` and those of `E₁`) is read
level by level:

* at a level beyond the tip of the turn the level is regular, with one strand for each leg
  (`Skein.Bigon.exists_isLevelWord_of_legs_turn_of_neg`);
* at a level on the side of the turn, away from the faces of the box, the level is regular, with
  one strand for each leg and two strands for the two branches of the turn
  (`Skein.Bigon.exists_isLevelWord_of_legs_turn`);
* the level of the tip carries one node, a cup for `0 < m` and a cap for `m < 0`, with one
  strand for each leg of `E₀` on its left and one for each leg of `E₁` on its right
  (`Skein.Bigon.exists_isLayerAt_of_legs_turn`).

`Skein.Bigon.IsOrdered.of_append_cons_cons` gives the hypotheses on the places of the legs from
an ordered list `E₀ ++ e₀ :: e₁ :: E₁`.
-/

open Set Filter Autonomous.WordCat TangleB
open scoped Topology ContDiff

noncomputable section

namespace Skein.Bigon

variable {a c : ℕ} {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {z₀ m z : ℝ}

/-- In a list of points in order, the points before and after two neighbours are in order, lie
on the left of both, resp. on the right of both, and the first neighbour is on the left of the
second. -/
theorem IsOrdered.of_append_cons_cons (h : IsOrdered (E₀ ++ e₀ :: e₁ :: E₁)) :
    IsOrdered (E₀ ++ E₁) ∧ e₀.1 < e₁.1 ∧ (∀ e ∈ E₀, e.1 < min e₀.1 e₁.1) ∧
      ∀ e ∈ E₁, max e₀.1 e₁.1 < e.1 := by
  obtain ⟨h0, h1, h01⟩ := List.pairwise_append.1 h
  obtain ⟨h2, h3⟩ := List.pairwise_cons.1 h1
  obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h3
  refine ⟨List.pairwise_append.2 ⟨h0, h5, fun x hx y hy =>
    h01 x hx y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩,
    (h2 e₁ List.mem_cons_self).1, fun e he => lt_min (h01 e he e₀ List.mem_cons_self).1
      (h01 e he e₁ (List.mem_cons_of_mem _ List.mem_cons_self)).1,
    fun e he => max_lt (h2 e (List.mem_cons_of_mem _ he)).1 (h4 e he).1⟩

/-! ### The regular levels -/

/-- A level beyond the tip of the turn of a picture of legs and a turn (above a cap, below a
cup) is regular, with one strand for each leg. -/
theorem exists_isLevelWord_of_legs_turn_of_neg {T : TangleB a c} (hm : m ≠ 0)
    (hE : IsOrdered (E₀ ++ E₁)) (hu : (z - z₀) / m < 0)
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m)) :
    ∃ l, l.length = E₀.length + E₁.length ∧ T.IsLevelWord 0 T.width z l := by
  obtain ⟨l, hl, h⟩ := exists_isLevelWord_of_legs_mid (mid := []) hE hcar
    (fun γ hγ => absurd hγ List.not_mem_nil) (fun γ hγ => absurd hγ List.not_mem_nil)
    (fun γ hγ => absurd hγ List.not_mem_nil)
    (fun p hp hpz => by
      have h0 := ((mem_turn_iff_turnBranch e₀ e₁ hm).1 hp).1
      rw [hpz] at h0
      exact absurd h0 (not_le.2 hu))
    List.Pairwise.nil (fun e _ γ hγ => absurd hγ List.not_mem_nil)
    (fun e _ γ hγ => absurd hγ List.not_mem_nil)
  exact ⟨l, by simpa using hl, h⟩

/-- A level on the side of the turn of a picture of legs and a turn (below the tip of a cap,
above the tip of a cup), away from the faces of the box, is regular, with one strand for each
leg and two strands for the two branches of the turn.  The legs of `E₀` are on the left of the
two legs of the turn and those of `E₁` on their right. -/
theorem exists_isLevelWord_of_legs_turn {T : TangleB a c} (hm : m ≠ 0) (hne : e₀.1 ≠ e₁.1)
    (hE : IsOrdered (E₀ ++ E₁)) (hleft : ∀ e ∈ E₀, e.1 < min e₀.1 e₁.1)
    (hright : ∀ e ∈ E₁, max e₀.1 e₁.1 < e.1) (hz : z ∈ Icc (1 / 9 : ℝ) (8 / 9))
    (hu : 0 < (z - z₀) / m)
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m)) :
    ∃ l, l.length = E₀.length + 2 + E₁.length ∧ T.IsLevelWord 0 T.width z l := by
  have hc : boxCut z = 0 := boxCut_of_mem hz
  have hx : ∀ e : ℝ × ℝ, (legPt e z).1 = boxSigmoid e.1 := fun e => by rw [legPt_of_mem hz]
  obtain ⟨b, hb⟩ : ∃ b : Bool,
      (turnBranch e₀ e₁ z₀ m b z).1 < (turnBranch e₀ e₁ z₀ m (!b) z).1 := by
    rcases lt_or_gt_of_ne hne with he | he
    · exact ⟨false, turnBranch_fst_lt hm he hu hc⟩
    · exact ⟨true, turnBranch_fst_lt_of_gt hm he hu hc⟩
  have hbr : ∀ b' : Bool, boxSigmoid (min e₀.1 e₁.1) ≤ (turnBranch e₀ e₁ z₀ m b' z).1 ∧
      (turnBranch e₀ e₁ z₀ m b' z).1 ≤ boxSigmoid (max e₀.1 e₁.1) := fun b' => by
    have h := turnBranch_fst_mem_uIcc e₀ e₁ b' hm hu.le hc
    rw [uIcc, ← strictMono_boxSigmoid.monotone.map_min,
      ← strictMono_boxSigmoid.monotone.map_max] at h
    exact h
  have hmid : ∀ γ ∈ [turnBranch e₀ e₁ z₀ m b, turnBranch e₀ e₁ z₀ m !b],
      ∃ b', γ = turnBranch e₀ e₁ z₀ m b' := fun γ hγ => by
    rcases List.mem_pair.1 hγ with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨!b, rfl⟩
  have hev : ∀ᶠ z' in 𝓝 z, 0 ≤ (z' - z₀) / m :=
    ((continuous_id.sub continuous_const).div_const m).continuousAt.eventually
      (Ici_mem_nhds hu)
  exact exists_isLevelWord_of_legs_mid
    (mid := [turnBranch e₀ e₁ z₀ m b, turnBranch e₀ e₁ z₀ m !b]) hE hcar
    (fun γ hγ => by
      obtain ⟨b', rfl⟩ := hmid γ hγ
      exact differentiableAt_turnBranch e₀ e₁ b' hu)
    (fun γ hγ => by
      obtain ⟨b', rfl⟩ := hmid γ hγ
      exact hev.mono fun z' hz' => turnBranch_height e₀ e₁ b' hm hz')
    (fun γ hγ => by
      obtain ⟨b', rfl⟩ := hmid γ hγ
      exact Eventually.of_forall fun z' => turnBranch_mem_turn e₀ e₁ z₀ m b' z')
    (fun p hp hpz => by
      obtain ⟨-, b', hb'⟩ := (mem_turn_iff_turnBranch e₀ e₁ hm).1 hp
      rw [hpz] at hb'
      refine ⟨turnBranch e₀ e₁ z₀ m b', ?_, hb'⟩
      cases b <;> cases b' <;> simp)
    (List.pairwise_pair.2 hb)
    (fun e he γ hγ => by
      obtain ⟨b', rfl⟩ := hmid γ hγ
      rw [hx]
      exact (strictMono_boxSigmoid (hleft e he)).trans_le (hbr b').1)
    (fun e he γ hγ => by
      obtain ⟨b', rfl⟩ := hmid γ hγ
      rw [hx]
      exact (hbr b').2.trans_lt (strictMono_boxSigmoid (hright e he)))

/-! ### The level of the tip -/

/-- The first coordinate of the tip of a turn away from the faces of the box. -/
theorem turnPt_zero_fst (e₀ e₁ : ℝ × ℝ) (m : ℝ) (hz₀ : z₀ ∈ Icc (1 / 9 : ℝ) (8 / 9)) :
    (turnPt e₀ e₁ z₀ m 0).1 = boxSigmoid ((e₀.1 + e₁.1) / 2) := by
  have hc : boxCut (z₀ + m * 0 ^ 2) = 0 := by
    rw [zero_pow two_ne_zero, mul_zero, add_zero]
    exact boxCut_of_mem hz₀
  rw [turnPt_fst_of_boxCut_eq_zero e₀ e₁ hc, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    Real.smoothTransition_half]
  congr 1
  ring

/-- The level of the tip of the turn of a picture of legs and a turn, away from the faces of the
box, carries one node, the tip, a cap for `m < 0` and a cup for `0 < m`, with one strand for
each leg of `E₀` on its left and one strand for each leg of `E₁` on its right. -/
theorem exists_isLayerAt_of_legs_turn {T : TangleB a c} (hm : m ≠ 0) (hne : e₀.1 ≠ e₁.1)
    (hE : IsOrdered (E₀ ++ E₁)) (hleft : ∀ e ∈ E₀, e.1 < min e₀.1 e₁.1)
    (hright : ∀ e ∈ E₁, max e₀.1 e₁.1 < e.1) (hz₀ : z₀ ∈ Icc (1 / 9 : ℝ) (8 / 9))
    (hT : z₀ < T.height)
    (hcar : ∀ᶠ z' in 𝓝 z₀, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m)) :
    ∃ (l₀ l₁ : List Bool) (s : Bool), l₀.length = E₀.length ∧ l₁.length = E₁.length ∧
      T.IsLayerAt 0 T.width z₀
        (⟨l₀, if m < 0 then Gen.cap s else Gen.cup s, l₁⟩ : Slab RibbonCat.sig) := by
  have htz : (turnPt e₀ e₁ z₀ m 0).2.2 = z₀ := by
    rw [turnPt_height, zero_pow two_ne_zero, mul_zero, add_zero]
  have htx : (turnPt e₀ e₁ z₀ m 0).1 = boxSigmoid ((e₀.1 + e₁.1) / 2) :=
    turnPt_zero_fst e₀ e₁ m hz₀
  have hmid : min e₀.1 e₁.1 < (e₀.1 + e₁.1) / 2 ∧ (e₀.1 + e₁.1) / 2 < max e₀.1 e₁.1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      constructor <;> linarith
    · rw [min_eq_right h.le, max_eq_left h.le]
      constructor <;> linarith
  have hxl : ∀ e : ℝ × ℝ, (legPt e z₀).1 = boxSigmoid e.1 := fun e => by rw [legPt_of_mem hz₀]
  have hlegL : ∀ e ∈ E₀, (legPt e z₀).1 < (turnPt e₀ e₁ z₀ m 0).1 := fun e he => by
    rw [hxl, htx]
    exact strictMono_boxSigmoid ((hleft e he).trans hmid.1)
  have hlegR : ∀ e ∈ E₁, (turnPt e₀ e₁ z₀ m 0).1 < (legPt e z₀).1 := fun e he => by
    rw [hxl, htx]
    exact strictMono_boxSigmoid (hmid.2.trans (hright e he))
  have hlegne : ∀ e ∈ E₀ ++ E₁, (legPt e z₀).1 ≠ (turnPt e₀ e₁ z₀ m 0).1 := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact (hlegL e he).ne
    · exact (hlegR e he).ne'
  have hturnz : ∀ p ∈ turn e₀ e₁ z₀ m, p.2.2 = z₀ → p = turnPt e₀ e₁ z₀ m 0 := by
    intro p h hpz
    obtain ⟨-, b, hb⟩ := (mem_turn_iff_turnBranch e₀ e₁ hm).1 h
    rw [hb, hpz]
    exact turnBranch_tip e₀ e₁ z₀ m b
  have hcar₀ := hcar.self_of_nhds
  have htipT : turnPt e₀ e₁ z₀ m 0 ∈ T.carrier :=
    (hcar₀ _ htz).2 (Or.inr (mem_range_self 0))
  have hbox : 0 < (turnPt e₀ e₁ z₀ m 0).1 ∧ (turnPt e₀ e₁ z₀ m 0).1 < T.width := by
    obtain ⟨j, hj, e⟩ := (T.carrier_eq_image_jets ▸ htipT :
      turnPt e₀ e₁ z₀ m 0 ∈ Prod.fst '' T.jets)
    rw [← e]
    exact T.fst_mem_Ioo_of_mem_jets hj
  -- the tip is a turning point of the diagram
  have hmem : ∀ᶠ τ in 𝓝 (0 : ℝ), turnPt e₀ e₁ z₀ m τ ∈ T.carrier := by
    have hcont : Tendsto (fun τ : ℝ => (turnPt e₀ e₁ z₀ m τ).2.2) (𝓝 0) (𝓝 z₀) := by
      have h : ContinuousAt (fun τ : ℝ => (turnPt e₀ e₁ z₀ m τ).2.2) 0 :=
        ((contDiff_turnPt e₀ e₁ z₀ m).continuous.snd.snd).continuousAt
      rw [ContinuousAt, htz] at h
      exact h
    exact (hcont.eventually hcar).mono fun τ hτ => (hτ _ rfl).2 (Or.inr (mem_range_self τ))
  have hloc : ∃ U ∈ 𝓝 (turnPt e₀ e₁ z₀ m 0), T.carrier ∩ U ⊆ turn e₀ e₁ z₀ m := by
    have hcont : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) (𝓝 (turnPt e₀ e₁ z₀ m 0)) (𝓝 z₀) := by
      have h : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) (turnPt e₀ e₁ z₀ m 0) :=
        continuous_snd.snd.continuousAt
      rw [ContinuousAt, htz] at h
      exact h
    have h1 := hcont.eventually hcar
    have h2 : ∀ᶠ p in 𝓝 (turnPt e₀ e₁ z₀ m 0), p ∉ legs (E₀ ++ E₁) :=
      legs_eventually_notMem fun e he => by rw [htz]; exact hlegne e he
    refine ⟨_, h1.and h2, fun p hp => ?_⟩
    exact ((hp.2.1 p rfl).1 hp.1).resolve_left hp.2.2
  have huniq : ∀ q ∈ T.carrier, q.1 = (turnPt e₀ e₁ z₀ m 0).1 → q.2.2 = z₀ →
      q = turnPt e₀ e₁ z₀ m 0 := by
    intro q hq hqx hqz
    rcases (hcar₀ q hqz).1 hq with ⟨e, he, h⟩ | h
    · rw [hqz] at h
      exact absurd ((congrArg Prod.fst h).symm.trans hqx) (hlegne e he)
    · exact hturnz q h hqz
  obtain ⟨s, hs⟩ := exists_isTurn_of_turn hm hne hz₀ hT hmem hloc huniq
  have hnode : T.IsNode ((turnPt e₀ e₁ z₀ m 0).1, z₀) (if m < 0 then Gen.cap s else Gen.cup s) := by
    by_cases hneg : m < 0
    · rw [if_pos hneg]
      rw [decide_eq_true hneg] at hs
      exact hs
    · rw [if_neg hneg]
      rw [decide_eq_false hneg] at hs
      exact hs
  obtain ⟨l₀, l₁, h₀, h₁, hlayer⟩ := exists_isLayerAt_of_legs_node hE hcar hlegL hlegR
    (fun p hp hpz => by rw [hturnz p hp hpz]) hbox.1 hbox.2 hnode
  exact ⟨l₀, l₁, s, h₀, h₁, hlayer⟩

end Skein.Bigon
