/-
Stability of the word of a tangle diagram: in a smooth family of tangles the word read in a
window of the plane does not change for nearby times.
-/
import Canon.Lemmas.Tangle.MorseMark
import Canon.Lemmas.Tangle.MorseTurnLayer

/-!
# The word of a window is stable in a smooth family

In a smooth family `G` of tangles, a regular level, a layer and a mark of `G e` persist for the
times near `e`. A window `[x₀, x₁] × [a', b']` of the diagram of `G e` that reads as a word `w`
consists of finitely many levels that carry one item each and of regular levels; by compactness
of `[a', b']` the window of `G u` reads as the same word `w` for all `u` near `e`.

* `TangleB.IsItemAt.exists_eventually`: an item persists, its level moving continuously, and the
  levels near it are regular and carry no mark.
* `TangleB.IsWordIn.eventually`: the word of a window does not change for nearby times.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Lists and filters -/

/-- If related members of two lists are eventually related, the lists are eventually related
member by member. -/
theorem _root_.List.Forall₂.eventually {α β ι : Type*} {f : Filter ι} {R : ι → α → β → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ (fun x y => ∀ᶠ u in f, R u x y) l l') :
    ∀ᶠ u in f, List.Forall₂ (R u) l l' := by
  induction h with
  | nil => exact Eventually.of_forall fun _ => List.Forall₂.nil
  | cons h1 _ ih => exact (h1.and ih).mono fun u hu => List.Forall₂.cons hu.1 hu.2

/-- Choice along two related lists: if every pair of related members `x`, `y` has a witness `c`
with `f c = x` that is related to `y`, there is a list of witnesses over the first list that is
related to the second list member by member. -/
theorem _root_.List.Forall₂.exists_map_eq {α β γ : Type*} {R : α → β → Prop} {f : γ → α}
    {Q : γ → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (hR : ∀ x y, R x y → ∃ c, f c = x ∧ Q c y) :
    ∃ cs : List γ, cs.map f = l ∧ List.Forall₂ Q cs l' := by
  induction h with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | cons h1 _ ih =>
    obtain ⟨c, hc, hq⟩ := hR _ _ h1
    obtain ⟨cs, hcs, hQ⟩ := ih
    exact ⟨c :: cs, by rw [List.map_cons, hc, hcs], List.Forall₂.cons hq hQ⟩

/-- Finitely many real functions that are continuous at a point and whose values there increase
along the list have increasing values at all nearby points. -/
theorem eventually_pairwise_map_lt {X : Type*} [TopologicalSpace X] {e : X}
    {ζs : List (X → ℝ)} (hc : ∀ ζ ∈ ζs, ContinuousAt ζ e)
    (h : (ζs.map fun ζ => ζ e).Pairwise (· < ·)) :
    ∀ᶠ u in 𝓝 e, (ζs.map fun ζ => ζ u).Pairwise (· < ·) := by
  induction ζs with
  | nil => exact Eventually.of_forall fun _ => List.Pairwise.nil
  | cons ζ l ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    have ev : ∀ᶠ u in 𝓝 e, ∀ ζ' ∈ l, ζ u < ζ' u :=
      l.finite_toSet.eventually_all.mpr fun ζ' hζ' =>
        (hc ζ List.mem_cons_self).eventually_lt (hc ζ' (List.mem_cons_of_mem _ hζ'))
          (h.1 _ (List.mem_map_of_mem hζ'))
    filter_upwards [ev, ih (fun ζ' hζ' => hc ζ' (List.mem_cons_of_mem _ hζ')) h.2] with u hu hu'
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun z hz => ?_, hu'⟩
    obtain ⟨ζ', hζ', rfl⟩ := List.mem_map.mp hz
    exact hu ζ' hζ'

/-! ### Marks -/

/-- The height of a mark moves continuously in a smooth family of tangles. -/
theorem Mark.continuous_height {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) (m : Mark a c) :
    Continuous fun u => m.height (G u) := by
  have h : (fun u => m.height (G u)) = fun u => (familyCurve G m.comp u m.param).2.2 := by
    funext u
    unfold Mark.height
    cases m.comp <;> rfl
  rw [h]
  exact ((hG.contDiff_familyCurve m.comp).continuous.comp
    (continuous_id.prodMk continuous_const)).snd.snd

/-- In a smooth family of tangles, a property of the marks of a list that holds for those at
the height `z` at the time `e` holds for those at the height `z'` at the time `u`, for all
`(u, z')` near `(e, z)`: the other marks of the list stay away from these levels. -/
theorem eventually_forall_mark_height_eq_imp {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e z : ℝ} {M : List (Mark a c)} {P : Mark a c → Prop}
    (h : ∀ m ∈ M, m.height (G e) = z → P m) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z), ∀ m ∈ M, m.height (G p.1) = p.2 → P m := by
  refine M.finite_toSet.eventually_all.mpr fun m hm => ?_
  by_cases hmz : m.height (G e) = z
  · exact Eventually.of_forall fun _ _ => h m hm hmz
  · have ho : IsOpen {p : ℝ × ℝ | m.height (G p.1) ≠ p.2} :=
      isOpen_ne_fun ((m.continuous_height hG).comp continuous_fst) continuous_snd
    exact (ho.eventually_mem (show (e, z) ∈ {p : ℝ × ℝ | m.height (G p.1) ≠ p.2} from hmz)).mono
      fun p hp hp' => absurd hp' hp

/-! ### Items -/

/-- An item of a window persists in a smooth family: its level moves continuously, at the
nearby times it reads as the same slabs, and the levels near it are regular and carry no
mark. -/
theorem IsItemAt.exists_eventually {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e x₀ x₁ z : ℝ} {M : List (Mark a c)} {ws : List (Slab RibbonCat.sig)}
    (h : (G e).IsItemAt x₀ x₁ M z ws) (hz : 0 < z ∧ z < (G e).height) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z),
      (p.2 = ζ p.1 → (G p.1).IsItemAt x₀ x₁ M p.2 ws) ∧
      (p.2 ≠ ζ p.1 → (∃ l, (G p.1).IsLevelWord x₀ x₁ p.2 l) ∧
        ∀ m ∈ M, m.height (G p.1) ≠ p.2) := by
  rcases h with ⟨hM, s, hs, rfl⟩ | ⟨m, hm, hmark, huniq⟩
  · obtain ⟨ζ, hζ, hζe, hev⟩ := hs.exists_eventually hG hz
    refine ⟨ζ, hζ, hζe, ?_⟩
    filter_upwards [hev, eventually_forall_mark_height_eq_imp hG (P := fun _ => False) hM]
      with p hp hpM
    refine ⟨fun h1 => Or.inl ⟨hpM, s, hp.1 h1, rfl⟩, fun h1 => ⟨?_, hpM⟩⟩
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · exact ⟨_, hp.2.1 h2⟩
    · exact ⟨_, hp.2.2 h2⟩
  · obtain rfl : m.height (G e) = z := hmark.2.2.1
    obtain ⟨l, -, hev⟩ := hmark.exists_eventually hG hz
    refine ⟨fun u => m.height (G u), (m.continuous_height hG).continuousAt, rfl, ?_⟩
    filter_upwards [hev, eventually_forall_mark_height_eq_imp hG (P := (· = m)) huniq]
      with p hp hpM
    refine ⟨fun h1 => Or.inr ⟨m, hm, hp.1 h1, hpM⟩, fun h1 => ⟨⟨l, hp.2 h1⟩, fun m' hm' h' => ?_⟩⟩
    rw [hpM m' hm' h'] at h'
    exact h1 h'.symm

/-! ### The word of a window -/

/-- The word of a window is stable in a smooth family of tangles: if the window
`[x₀, x₁] × [a', b']` of the diagram of `G e` with the marks `M` reads as the word `w`, so does
the window of `G u` for every time `u` near `e`. -/
theorem IsWordIn.eventually {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e x₀ x₁ a' b' : ℝ} (_hab : a' ≤ b') (ha : 0 ≤ a') (hb : b' ≤ (G e).height)
    {M : List (Mark a c)} {w : List (Slab RibbonCat.sig)}
    (h : (G e).IsWordIn x₀ x₁ a' b' M w) : ∀ᶠ u in 𝓝 e, (G u).IsWordIn x₀ x₁ a' b' M w := by
  obtain ⟨zs, ws, hpw, hzs, hitems, rfl, hreg⟩ := h
  have h1 : List.Forall₂ (fun z ws' => (0 < z ∧ z < (G e).height) ∧
      (G e).IsItemAt x₀ x₁ M z ws') zs ws :=
    (List.forall₂_and_left _ _).mpr
      ⟨fun z hz => ⟨ha.trans_lt (hzs z hz).1, (hzs z hz).2.trans_le hb⟩, hitems⟩
  obtain ⟨ζs, rfl, hζ⟩ := h1.exists_map_eq (f := fun ζ : ℝ → ℝ => ζ e)
    (Q := fun ζ ws' => (ContinuousAt ζ e ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, ζ e), p.2 ≠ ζ p.1 →
      (∃ l, (G p.1).IsLevelWord x₀ x₁ p.2 l) ∧ ∀ m ∈ M, m.height (G p.1) ≠ p.2) ∧
      ∀ᶠ u in 𝓝 e, (G u).IsItemAt x₀ x₁ M (ζ u) ws') fun z ws' hz => by
    obtain ⟨ζ, hζc, rfl, hev⟩ := hz.2.exists_eventually hG hz.1
    refine ⟨ζ, rfl, ⟨hζc, hev.mono fun p hp => hp.2⟩, ?_⟩
    have ht : Tendsto (fun u => (u, ζ u)) (𝓝 e) (𝓝 (e, ζ e)) := continuousAt_id.prodMk hζc
    exact (ht.eventually hev).mono fun u hu => hu.1 rfl
  obtain ⟨hζS, hζitems⟩ := (List.forall₂_and_left _ _).mp hζ
  have ev1 : ∀ᶠ u in 𝓝 e, (ζs.map fun ζ => ζ u).Pairwise (· < ·) :=
    eventually_pairwise_map_lt (fun ζ hζ => (hζS ζ hζ).1) hpw
  have ev2 : ∀ᶠ u in 𝓝 e, ∀ ζ ∈ ζs, a' < ζ u ∧ ζ u < b' :=
    ζs.finite_toSet.eventually_all.mpr fun ζ hζ => (hζS ζ hζ).1.preimage_mem_nhds
      (Ioo_mem_nhds (hzs _ (List.mem_map_of_mem hζ)).1 (hzs _ (List.mem_map_of_mem hζ)).2)
  have ev3 : ∀ᶠ u in 𝓝 e, ∀ z ∈ Icc a' b', z ∈ Icc a' b' → (∀ ζ ∈ ζs, z ≠ ζ u) →
      (∃ l, (G u).IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height (G u) ≠ z := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
    by_cases hzmem : z ∈ ζs.map fun ζ => ζ e
    · obtain ⟨ζ, hζ, rfl⟩ := List.mem_map.mp hzmem
      exact (hζS ζ hζ).2.mono fun p hp _ hall => hp (hall ζ hζ)
    · obtain ⟨⟨l, hl⟩, hM⟩ := hreg z hz hzmem
      filter_upwards [hl.eventually hG,
        eventually_forall_mark_height_eq_imp hG (P := fun _ => False) hM] with p hp hpM hp2 _
      exact ⟨⟨l, hp ⟨ha.trans hp2.1, hp2.2.trans hb⟩⟩, hpM⟩
  filter_upwards [ev1, ev2, hζitems.eventually, ev3] with u hu1 hu2 hu3 hu4
  refine ⟨ζs.map fun ζ => ζ u, ws, hu1, fun z hz => ?_, List.forall₂_map_left_iff.mpr hu3, rfl,
    fun z hz hzn => hu4 z hz hz fun ζ hζ hzζ => hzn ?_⟩
  · obtain ⟨ζ, hζ, rfl⟩ := List.mem_map.mp hz
    exact hu2 ζ hζ
  · rw [hzζ]
    exact List.mem_map_of_mem hζ

end TangleB
