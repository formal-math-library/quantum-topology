import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

open Set Filter Topology

/-- Coordinates in the line near each point of `Y` that agree up to constants: a time on `Y`. -/
structure TimeAtlas (Y : Type*) [TopologicalSpace Y] where
  charts : Set (OpenPartialHomeomorph Y ℝ)
  exists_mem : ∀ y, ∃ c ∈ charts, y ∈ c.source
  eventually_sub_eq : ∀ c ∈ charts, ∀ c' ∈ charts, ∀ y ∈ c.source ∩ c'.source,
    ∀ᶠ z in 𝓝 y, c' z - c z = c' y - c y

namespace TimeAtlas

variable {Y : Type*} [TopologicalSpace Y] (A : TimeAtlas Y) (K : Set Y)

/-- The point `y` of `K` is a start: near it no point of `K` is earlier. -/
def IsStart (y : Y) : Prop :=
  y ∈ K ∧ ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, z ∈ K → c y ≤ c z

/-- The point `y` of `K` is a stop: near it no point of `K` is later. -/
def IsStop (y : Y) : Prop :=
  y ∈ K ∧ ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, z ∈ K → c z ≤ c y

/-- The path `γ` moves with unit speed into the future at the time `t`. -/
def Runs (γ : ℝ → Y) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∀ c ∈ A.charts, γ t ∈ c.source →
    ∀ᶠ s in 𝓝 t, c (γ s) = c (γ t) + (s - t)

/-- Up to the time `T` the path `γ` moves with unit speed in `K`. -/
def RunsIn (γ : ℝ → Y) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, A.Runs γ t ∧ γ t ∈ K

variable {A K} {γ δ : ℝ → Y} {t T : ℝ}

/-- It suffices to look at one chart. -/
theorem runs_of_chart {c : OpenPartialHomeomorph Y ℝ} (hc : c ∈ A.charts) (h : γ t ∈ c.source)
    (hγ : ContinuousAt γ t) (hs : ∀ᶠ s in 𝓝 t, c (γ s) = c (γ t) + (s - t)) : A.Runs γ t := by
  refine ⟨hγ, fun c' hc' h' => ?_⟩
  filter_upwards [hs, hγ.eventually (A.eventually_sub_eq c hc c' hc' _ ⟨h, h'⟩)] with s h₁ h₂
  linarith

/-- The lines of a chart move with unit speed. -/
theorem runs_symm {c : OpenPartialHomeomorph Y ℝ} (hc : c ∈ A.charts) {x : ℝ}
    (h : x + t ∈ c.target) : A.Runs (fun s => c.symm (x + s)) t := by
  have hx : ContinuousAt (fun s => x + s) t := by fun_prop
  refine runs_of_chart hc (c.map_target h)
    (ContinuousAt.comp (g := c.symm) (f := fun s => x + s) (c.continuousAt_symm h) hx) ?_
  filter_upwards [hx.eventually (c.open_target.mem_nhds h)] with s hs
  rw [c.right_inv hs, c.right_inv h]
  ring

theorem Runs.congr (h : A.Runs γ t) (he : γ =ᶠ[𝓝 t] δ) : A.Runs δ t := by
  obtain ⟨c, hc, hs⟩ := A.exists_mem (γ t)
  refine runs_of_chart hc (he.eq_of_nhds ▸ hs) (h.1.congr he) ?_
  filter_upwards [h.2 c hc hs, he] with s h₁ h₂
  rw [← h₂, h₁, he.eq_of_nhds]

theorem Runs.comp_add {a : ℝ} (h : A.Runs γ (t + a)) : A.Runs (fun s => γ (s + a)) t := by
  have ha : ContinuousAt (fun s => s + a) t := by fun_prop
  obtain ⟨c, hc, hs⟩ := A.exists_mem (γ (t + a))
  refine runs_of_chart hc hs (ContinuousAt.comp (f := fun s => s + a) (g := γ) h.1 ha) ?_
  filter_upwards [ha.eventually (h.2 c hc hs)] with s h₁
  rw [h₁]
  ring

/-- A path of unit speed takes neighbourhoods of a time to neighbourhoods of a point. -/
theorem Runs.nhds_le (h : A.Runs γ t) : 𝓝 (γ t) ≤ map γ (𝓝 t) := by
  obtain ⟨c, hc, hs⟩ := A.exists_mem (γ t)
  have h₁ : γ =ᶠ[𝓝 t] fun s => c.symm (c (γ t) + (s - t)) := by
    filter_upwards [h.2 c hc hs, h.1.eventually (c.open_source.mem_nhds hs)] with s h₁ h₂
    rw [← h₁, c.left_inv h₂]
  rw [map_congr h₁, ← Function.comp_def (g := fun s => c (γ t) + (s - t)), ← map_map]
  have h₂ : map (fun s => c (γ t) + (s - t)) (𝓝 t) = 𝓝 (c (γ t) + (t - t)) :=
    ((Homeomorph.subRight t).trans (Homeomorph.addLeft (c (γ t)))).map_nhds_eq t
  rw [sub_self, add_zero] at h₂
  rw [h₂, c.symm.map_nhds_eq (c.map_source hs), c.left_inv hs]

/-- A start is reached by no path of unit speed. -/
theorem IsStart.eventually (hy : A.IsStart K (γ t)) (h : A.Runs γ t) :
    ∀ᶠ s in 𝓝 t, γ s ∈ K → t ≤ s := by
  obtain ⟨-, c, hc, hs, hK⟩ := hy
  filter_upwards [h.2 c hc hs, h.1.eventually hK] with s h₁ h₂ h₃
  linarith [h₂ h₃]

theorem IsStop.eventually (hy : A.IsStop K (γ t)) (h : A.Runs γ t) :
    ∀ᶠ s in 𝓝 t, γ s ∈ K → s ≤ t := by
  obtain ⟨-, c, hc, hs, hK⟩ := hy
  filter_upwards [h.2 c hc hs, h.1.eventually hK] with s h₁ h₂ h₃
  linarith [h₂ h₃]

/-- Two paths of unit speed that meet at one time agree. -/
theorem eqOn_of_runs [T2Space Y] {I : Set ℝ} (hI : IsPreconnected I) (hγ : ∀ t ∈ I, A.Runs γ t)
    (hδ : ∀ t ∈ I, A.Runs δ t) (ht : t ∈ I) (h : γ t = δ t) : EqOn γ δ I := by
  intro s hs
  refine (hI.induction₂ (fun a b => (γ a = δ a ↔ γ b = δ b)) (fun a ha => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht hs).1 h
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  by_cases h : γ a = δ a
  · obtain ⟨c, hc, hs⟩ := A.exists_mem (γ a)
    have hs' : δ a ∈ c.source := h ▸ hs
    filter_upwards [(hγ a ha).2 c hc hs, (hδ a ha).2 c hc hs',
      (hγ a ha).1.eventually (c.open_source.mem_nhds hs),
      (hδ a ha).1.eventually (c.open_source.mem_nhds hs')] with b h₁ h₂ h₃ h₄
    refine ⟨fun _ => c.injOn h₃ h₄ ?_, fun _ => h⟩
    rw [h₁, h₂, h]
  · obtain ⟨U, V, hU, hV, hγU, hδV, hd⟩ := t2_separation h
    filter_upwards [(hγ a ha).1.eventually (hU.mem_nhds hγU),
      (hδ a ha).1.eventually (hV.mem_nhds hδV)] with b h₁ h₂
    exact ⟨fun e => absurd e h, fun e => absurd h₂ (disjoint_left.1 hd (e ▸ h₁))⟩

/-- A path that begins at a start never returns to itself. -/
theorem RunsIn.injOn [T2Space Y] (h : A.RunsIn K γ T) (hy : A.IsStart K (γ 0)) :
    InjOn γ (Icc 0 T) := by
  have key : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → γ a ≠ γ b := by
    intro a ha b hb hab e
    have hd : 0 < b - a := sub_pos.2 hab
    have h₁ : EqOn (fun s => γ (s + (a - b))) γ (Icc (b - a) b) := by
      refine eqOn_of_runs (A := A) (t := b) isPreconnected_Icc (fun t ht => Runs.comp_add
        (h _ ⟨?_, ?_⟩).1) (fun t ht => (h t ⟨?_, ?_⟩).1) ⟨by linarith [ha.1], le_rfl⟩ (by simpa)
      all_goals linarith [ht.1, ht.2, ha.1, ha.2, hb.1, hb.2]
    have h₂ : γ (b - a) = γ 0 := by
      rw [← h₁ ⟨le_rfl, by linarith [ha.1]⟩]
      simp
    have hm : b - a ∈ Icc 0 T := ⟨hd.le, by linarith [ha.1, hb.2]⟩
    obtain ⟨s, hs, hs₁, hs₂⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (IsStart.eventually (h₂ ▸ hy) (h _ hm).1)).and
        (Ioo_mem_nhdsLT hd)).exists
    exact absurd (hs (h s ⟨hs₁.le, hs₂.le.trans hm.2⟩).2) (not_le.2 hs₂)
  intro a ha b hb e
  by_contra hab
  exact (lt_or_gt_of_ne hab).elim (fun h => key a ha b hb h e) fun h => key b hb a ha h e.symm

/-- A compact set is covered by finitely many short lines, each in the middle of a longer one. -/
theorem exists_finite_cover (A : TimeAtlas Y) (hK : IsCompact K) :
    ∃ (F : Finset Y) (c : Y → OpenPartialHomeomorph Y ℝ) (r : Y → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ z ∈ F, c z ∈ A.charts ∧ ε ≤ r z ∧ r z ≤ 1 / 2 ∧
        Metric.ball (c z z) (r z + r z) ⊆ (c z).target) ∧
      ∀ w ∈ K, ∃ z ∈ F, w ∈ (c z).source ∧ c z w ∈ Metric.ball (c z z) (r z) := by
  have h : ∀ z, ∃ c ∈ A.charts, z ∈ c.source ∧ ∃ r > 0, r ≤ 1 / 2 ∧
      Metric.ball (c z) (r + r) ⊆ c.target := by
    intro z
    obtain ⟨c, hc, hz⟩ := A.exists_mem z
    obtain ⟨R, hR, hR'⟩ := Metric.isOpen_iff.1 c.open_target _ (c.map_source hz)
    refine ⟨c, hc, hz, min R 1 / 2, by positivity, by linarith [min_le_right R 1], ?_⟩
    rw [add_halves]
    exact (Metric.ball_subset_ball (min_le_left R 1)).trans hR'
  choose c hc hz r hr hr' hb using h
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover
    (fun z => (c z).source ∩ c z ⁻¹' Metric.ball (c z z) (r z)) fun z _ =>
    inter_mem ((c z).open_source.mem_nhds (hz z))
      ((c z).continuousAt (hz z) (Metric.ball_mem_nhds _ (hr z)))
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ F, ε ≤ r z := by
    rw [Filter.eventually_all_finset]
    exact fun z _ => eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (hr z))
  obtain ⟨ε, hε, hε₀⟩ := (hε.and self_mem_nhdsWithin).exists
  refine ⟨F, c, r, ε, hε₀, fun z hz => ⟨hc z, hε z hz, hr' z, hb z⟩, fun w hw => ?_⟩
  simpa [and_left_comm] using hF hw

/-- A path that begins at a start does not come back to the same short line. -/
theorem RunsIn.lt_add_one [T2Space Y] (h : A.RunsIn K γ T) (hy : A.IsStart K (γ 0))
    {c : OpenPartialHomeomorph Y ℝ} (hc : c ∈ A.charts) {x r a b : ℝ} (hr : r ≤ 1 / 2)
    (hx : Metric.ball x r ⊆ c.target) (ha : 1 ≤ a) (hb : b ∈ Icc 0 T) (has : γ a ∈ c.source)
    (hbs : γ b ∈ c.source) (hax : c (γ a) ∈ Metric.ball x r) (hbx : c (γ b) ∈ Metric.ball x r) :
    b < a + 1 := by
  by_contra hab
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hax hbx
  have hI : ∀ t ∈ uIcc a (a + (c (γ b) - c (γ a))), t ∈ Icc 0 T ∧ t < b ∧
      c (γ a) - a + t ∈ c.target := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, ?_, hx ?_⟩
    rotate_right
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> rcases mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]
    all_goals rcases mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2, hb.2]
  have h₁ := eqOn_of_runs (A := A) isPreconnected_uIcc (fun t ht => (h t (hI t ht).1).1)
    (fun t ht => runs_symm hc (hI t ht).2.2) left_mem_uIcc
    (by rw [sub_add_cancel, c.left_inv has]) right_mem_uIcc
  have h₂ := (hI _ right_mem_uIcc).2.1
  refine h₂.ne (h.injOn hy (hI _ right_mem_uIcc).1 hb (h₁.trans ?_))
  dsimp only
  rw [← add_assoc, sub_add_cancel, add_sub_cancel, c.left_inv hbs]

/-- A path that begins at a start and stays in a compact set is not arbitrarily long. -/
theorem exists_length_lt [T2Space Y] (A : TimeAtlas Y) (hK : IsCompact K) {y : Y}
    (hy : A.IsStart K y) : ∃ N : ℝ, ∀ γ T, γ 0 = y → A.RunsIn K γ T → T < N := by
  obtain ⟨F, c, r, ε, hε, hF, hw⟩ := A.exists_finite_cover hK
  refine ⟨F.card + 1, fun γ T h₀ h => lt_of_not_ge fun hT => ?_⟩
  have hi : ∀ i ∈ Finset.range (F.card + 1), (i + 1 : ℝ) ∈ Icc 0 T := by
    intro i hi
    have : (i : ℝ) ≤ F.card := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact ⟨by positivity, by linarith⟩
  choose! z hz hs hb using fun w (h : w ∈ K) => hw w h
  obtain ⟨i, hi', j, hj', hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (F.card + 1)) (t := F) (f := fun i => z (γ (i + 1))) (by simp)
    fun i h' => hz _ (h _ (hi i h')).2
  have key : ∀ i ∈ Finset.range (F.card + 1), ∀ j ∈ Finset.range (F.card + 1),
      z (γ (i + 1)) = z (γ (j + 1)) → (j : ℝ) + 1 < i + 1 + 1 := by
    intro i hi' j hj' e
    have hγi := (h _ (hi i hi')).2
    have hγj := (h _ (hi j hj')).2
    obtain ⟨hc, hε', hr, hb'⟩ := hF _ (hz _ hγi)
    refine h.lt_add_one (h₀ ▸ hy) hc hr
      ((Metric.ball_subset_ball (by linarith)).trans hb') (by simp) (hi j hj') (hs _ hγi)
      ?_ (hb _ hγi) ?_
    · rw [e]
      exact hs _ hγj
    · rw [e]
      exact hb _ hγj
  have h₁ := key i hi' j hj' e
  have h₂ := key j hj' i hi' e.symm
  norm_cast at h₁ h₂
  omega

/-- A path of unit speed leaves a closed set, if at all, only at a stop. -/
theorem runsIn_of_runs (hK : IsClosed K) (h' : ∀ y ∈ K, A.IsStop K y ∨
      ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, c y ≤ c z → z ∈ K) (h₀ : γ 0 ∈ K)
    (hr : ∀ t ∈ Icc 0 T, A.Runs γ t)
    (H : ∀ t ∈ Icc 0 T, A.RunsIn K γ t → ¬ A.IsStop K (γ t)) : A.RunsIn K γ T := by
  refine fun t ht => ⟨hr t ht, by_contra fun hn => ?_⟩
  let B : Set ℝ := {s | s ∈ Icc 0 T ∧ γ s ∉ K}
  have hB : B.Nonempty := ⟨t, ht, hn⟩
  have hB' : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
  have hm : sInf B ∈ Icc 0 T :=
    ⟨le_csInf hB fun s hs => hs.1.1, (csInf_le hB' ⟨ht, hn⟩).trans ht.2⟩
  have h₁ : ∀ s, 0 ≤ s → s < sInf B → γ s ∈ K := fun s hs hs' =>
    by_contra fun h => notMem_of_lt_csInf hs' hB' ⟨⟨hs, hs'.le.trans hm.2⟩, h⟩
  have h₂ : γ (sInf B) ∈ K := by
    rcases hm.1.eq_or_lt with h | h
    · rwa [← h]
    · refine hK.mem_of_frequently_of_tendsto (b := 𝓝[<] (sInf B)) (Eventually.frequently ?_)
        ((hr _ hm).1.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      exact h₁ s hs.1.le hs.2
  have h₃ : A.RunsIn K γ (sInf B) := fun s hs => ⟨hr s ⟨hs.1, hs.2.trans hm.2⟩,
    hs.2.eq_or_lt.elim (fun h => h ▸ h₂) (h₁ s hs.1)⟩
  obtain ⟨c, hc, hs, hF⟩ := (h' _ h₂).resolve_left (H _ hm h₃)
  have h₄ : ∀ᶠ s in 𝓝 (sInf B), sInf B ≤ s → γ s ∈ K := by
    filter_upwards [(hr _ hm).1.eventually hF, (hr _ hm).2 c hc hs] with s h₅ h₆ h₇
    exact h₅ (by linarith)
  obtain ⟨ε, hε, h₅⟩ := Metric.eventually_nhds_iff.1 h₄
  obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt hB (lt_add_of_pos_right (sInf B) hε)
  have hb'' := csInf_le hB' hb
  refine hb.2 (h₅ ?_ hb'')
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A path that stays in `K` up to the time `T` goes on along a chart. -/
theorem RunsIn.extend (h : A.RunsIn K γ T) (hT : 0 ≤ T) {c : OpenPartialHomeomorph Y ℝ}
    (hc : c ∈ A.charts) (hs : γ T ∈ c.source) {ε : ℝ}
    (hε : Icc (c (γ T)) (c (γ T) + ε) ⊆ c.target) :
    ∃ δ : ℝ → Y, δ 0 = γ 0 ∧ ∀ t ∈ Icc 0 (T + ε), A.Runs δ t := by
  classical
  let δ : ℝ → Y := fun t => if t ≤ T then γ t else c.symm (c (γ T) - T + t)
  have h₁ : ∀ t, T ≤ t → δ =ᶠ[𝓝 t] fun s => c.symm (c (γ T) - T + s) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · have hTT := (h T ⟨hT, le_rfl⟩).1
      filter_upwards [hTT.2 c hc hs, hTT.1.eventually (c.open_source.mem_nhds hs)] with s h₁ h₂
      by_cases hs : s ≤ T
      · simp only [δ, if_pos hs]
        rw [← c.left_inv h₂, h₁]
        congr 1
        ring
      · simp only [δ, if_neg hs]
    · filter_upwards [lt_mem_nhds ht] with s hs
      simp only [δ, if_neg (not_le.2 hs)]
  refine ⟨δ, if_pos hT, fun t ht => ?_⟩
  rcases lt_or_ge t T with h₂ | h₂
  · refine (h t ⟨ht.1, h₂.le⟩).1.congr ?_
    filter_upwards [gt_mem_nhds h₂] with s hs
    simp only [δ, if_pos hs.le]
  · refine (runs_symm hc (hε ⟨?_, ?_⟩)).congr (h₁ t h₂).symm <;> linarith [ht.2]

/-- From a start of a compact set a path of unit speed leads to a stop. -/
theorem exists_runsIn_isStop [T2Space Y] (hK : IsCompact K) (h' : ∀ y ∈ K, A.IsStop K y ∨
      ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, c y ≤ c z → z ∈ K) {y : Y}
    (hs : A.IsStart K y) :
    ∃ (γ : ℝ → Y) (T : ℝ), 0 ≤ T ∧ γ 0 = y ∧ A.RunsIn K γ T ∧ A.IsStop K (γ T) := by
  by_contra! H
  obtain ⟨F, c, r, ε, hε, hF, hw⟩ := A.exists_finite_cover hK
  obtain ⟨N, hN⟩ := A.exists_length_lt hK hs
  have key : ∀ n : ℕ, ∃ γ : ℝ → Y, γ 0 = y ∧ A.RunsIn K γ (n * ε) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c, hc, hyc⟩ := A.exists_mem y
      have h₀ : c.symm (c y + 0) = y := by rw [add_zero, c.left_inv hyc]
      refine ⟨fun s => c.symm (c y + s), h₀, fun t ht => ?_⟩
      obtain rfl : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      exact ⟨runs_symm hc (by simpa using c.map_source hyc), h₀.symm.subst hs.1⟩
    | succ n ih =>
      obtain ⟨γ, h₀, h⟩ := ih
      have hn : 0 ≤ n * ε := by positivity
      obtain ⟨z, hz, hzs, hzb⟩ := hw _ (h _ ⟨hn, le_rfl⟩).2
      obtain ⟨hc, hε', -, hb⟩ := hF z hz
      obtain ⟨δ, hδ₀, hδ⟩ := h.extend hn hc hzs (ε := ε) fun x hx => hb <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hzb ⊢
        constructor <;> linarith [hx.1, hx.2]
      rw [← add_one_mul, ← Nat.cast_succ] at hδ
      have hδy := hδ₀.trans h₀
      exact ⟨δ, hδy, runsIn_of_runs hK.isClosed h' (hδy ▸ hs.1) hδ fun t ht h => H δ t ht.1 hδy h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (N / ε)
  obtain ⟨γ, h₀, h⟩ := key n
  exact (hN γ _ h₀ h).not_ge ((div_le_iff₀ hε).1 hn.le)

/-- In a compact set that is near each point a line, a half line or a point, every component with
a start has exactly one stop, and the start is its only one. -/
theorem existsUnique_isStop [T2Space Y] (hK : IsCompact K)
    (h' : ∀ y ∈ K, A.IsStop K y ∨ ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, c y ≤ c z → z ∈ K)
    {y : Y} (hs : A.IsStart K y) :
    (∃! z, z ∈ connectedComponentIn K y ∧ A.IsStop K z) ∧
      ∀ z ∈ connectedComponentIn K y, A.IsStart K z → z = y := by
  obtain ⟨γ, T, hT, rfl, hγ, hstop⟩ := exists_runsIn_isStop hK h' hs
  have hc : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).1.1.continuousWithinAt
  have h₁ : connectedComponentIn K (γ 0) ⊆ γ '' Icc 0 T := by
    have hS : IsClosed (γ '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn hc).isClosed
    have hu : ∀ z ∈ γ '' Icc 0 T, ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ γ '' Icc 0 T := by
      rintro _ ⟨t, ht, rfl⟩
      have h₀ : ∀ᶠ s in 𝓝 t, γ s ∈ K → 0 ≤ s := by
        rcases ht.1.eq_or_lt with rfl | h
        · exact hs.eventually (hγ 0 ht).1
        · filter_upwards [lt_mem_nhds h] with s hs _ using hs.le
      have h₁ : ∀ᶠ s in 𝓝 t, γ s ∈ K → s ≤ T := by
        rcases ht.2.eq_or_lt with rfl | h
        · exact hstop.eventually (hγ t ht).1
        · filter_upwards [gt_mem_nhds h] with s hs _ using hs.le
      refine (hγ t ht).1.nhds_le (eventually_map.2 ?_)
      filter_upwards [h₀, h₁] with s h₂ h₃ h₄ using ⟨s, ⟨h₂ h₄, h₃ h₄⟩, rfl⟩
    intro z hz
    by_contra hn
    obtain ⟨w, hw, hwu, hwv⟩ := isPreconnected_connectedComponentIn
      {z | ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ γ '' Icc 0 T} (γ '' Icc 0 T)ᶜ isOpen_setOfPred_eventually_nhds
      hS.isOpen_compl (fun z _ => (em (z ∈ γ '' Icc 0 T)).imp (hu z) id)
      ⟨γ 0, mem_connectedComponentIn hs.1, hu _ ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ ⟨z, hz, hn⟩
    exact hwv (hwu.self_of_nhds (connectedComponentIn_subset _ _ hw))
  have h₂ : γ '' Icc 0 T ⊆ connectedComponentIn K (γ 0) :=
    (isPreconnected_Icc.image γ hc).subset_connectedComponentIn ⟨0, ⟨le_rfl, hT⟩, rfl⟩
      (image_subset_iff.2 fun t ht => (hγ t ht).2)
  refine ⟨⟨γ T, ⟨h₂ ⟨T, ⟨hT, le_rfl⟩, rfl⟩, hstop⟩, ?_⟩, ?_⟩
  · rintro z ⟨hz, hz'⟩
    obtain ⟨t, ht, rfl⟩ := h₁ hz
    rcases ht.2.eq_or_lt with rfl | h
    · rfl
    obtain ⟨s, hs, hs'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (hz'.eventually (hγ t ht).1)).and (Ioo_mem_nhdsGT h)).exists
    exact absurd (hs (hγ s ⟨ht.1.trans hs'.1.le, hs'.2.le⟩).2) hs'.1.not_ge
  · intro z hz hz'
    obtain ⟨t, ht, rfl⟩ := h₁ hz
    rcases ht.1.eq_or_lt with rfl | h
    · rfl
    obtain ⟨s, hs, hs'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (hz'.eventually (hγ t ht).1)).and (Ioo_mem_nhdsLT h)).exists
    exact absurd (hs (hγ s ⟨hs'.1.le, hs'.2.le.trans ht.2⟩).2) hs'.2.not_ge

/-- The same set with time reversed. -/
def reverse (A : TimeAtlas Y) : TimeAtlas Y where
  charts := (fun c => c.transHomeomorph (Homeomorph.neg ℝ)) '' A.charts
  exists_mem y := by
    obtain ⟨c, hc, hy⟩ := A.exists_mem y
    exact ⟨_, ⟨c, hc, rfl⟩, hy⟩
  eventually_sub_eq := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy
    filter_upwards [A.eventually_sub_eq c hc c' hc' y hy] with z hz
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.coe_neg]
    linarith

theorem isStart_reverse {y : Y} : A.reverse.IsStart K y ↔ A.IsStop K y := by
  simp [IsStart, IsStop, reverse]

theorem isStop_reverse {y : Y} : A.reverse.IsStop K y ↔ A.IsStart K y := by
  simp [IsStart, IsStop, reverse]

/-- In a compact set that is near each point a line, a half line or a point, every component with
a stop has exactly one start, and the stop is its only one. -/
theorem existsUnique_isStart [T2Space Y] (hK : IsCompact K)
    (h : ∀ y ∈ K, A.IsStart K y ∨ ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, c z ≤ c y → z ∈ K)
    {y : Y} (hs : A.IsStop K y) :
    (∃! z, z ∈ connectedComponentIn K y ∧ A.IsStart K z) ∧
      ∀ z ∈ connectedComponentIn K y, A.IsStop K z → z = y := by
  have := A.reverse.existsUnique_isStop hK
  simp only [isStart_reverse, isStop_reverse] at this
  refine this (fun y hy => (h y hy).imp_right ?_) hs
  rintro ⟨c, hc, hyc, hF⟩
  exact ⟨_, ⟨c, hc, rfl⟩, hyc, by simpa using hF⟩

end TimeAtlas
