/-
The passages of a circle in a strip with a crossing of given level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PieceSteps

/-!
# Passages beside a level

If a strip has a passage across at the level `j`, so has each of its translates, and a passage
with an end at a spot reaches no further than the gaps beside the point at that level on the
other side, or beside the spot on its own side. Measured by the height less `j` times the
position, such a passage moves by the fraction at the spot, or one less, and one between two
spots by the difference of the fractions.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.crossingEnds_add_two_mul`
* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.step_of_spot`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_passage`: passages between consecutive crossings.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A chord from a spot ends beside the point at a level that occurs. -/
theorem IsStripRel.mem_Ioo_of_level {S : Set (ℝ × ℝ)} (h : IsStripRel S) {j : ℤ}
    (hj : HasLevel S j) {p : ℝ × ℝ} (hp : p ∈ S) {n : ℤ} (hn : p.1 = n) :
    p.2 ∈ Ioo ((n : ℝ) - 1 + j) (n + j + 1) := by
  obtain ⟨v, hv, -, hv2, hv1, hv2'⟩ := h.exists_level_at hj (n - 1)
  obtain ⟨t, ht, ht1g, -, ht1, ht2'⟩ := h.exists_level_at hj n
  refine ⟨?_, ?_⟩
  · have := h.snd_le v hv p hp (by
      rw [hn]
      exact Int.floor_lt.1 (by omega))
    have e : ((⌊v.2⌋ : ℤ) : ℝ) = n - 1 + j := by rw [hv2']; push_cast; ring
    rw [← e]
    exact hv2.trans_le this
  · have := h.snd_le p hp t ht (by rw [hn, ← ht1]; exact ht1g)
    have e := Int.lt_floor_add_one t.2
    rw [ht2'] at e
    push_cast at e
    linarith

theorem isGap_of_notMem_spots {z : ℂ} {m : ℤ} (hm : z.re = m / 2) (hz : z ∉ spots) :
    IsGap z.im :=
  lt_of_le_of_ne (Int.floor_le _) fun e => hz ⟨m, ⌊z.im⌋, hm, e.symm⟩

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {u w : ℝ} {c : ℝ → ℂ}

/-- A passage moved by a lattice vector. -/
theorem IsPassage.add_lattice (h : F.IsPassage γ k u w c) (m n : ℤ) :
    F.IsPassage γ (k + 2 * m) u w fun t => c t + (m + n * Complex.I) := by
  have hre : ∀ t, (c t + (m + n * Complex.I)).re = (c t).re + m := fun t => by simp
  refine ⟨h.lt, h.continuousOn.add continuousOn_const, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.re_mem t ht
    rw [hre]
    push_cast
    constructor <;> linarith
  · have hn : c t + (m + n * Complex.I) ∉ spots := by
      rintro ⟨l, p, hl, -⟩
      obtain ⟨h1, h2⟩ := h.re_mem t ht
      rw [hre] at hl
      have e1 : k + 2 * m < l := by exact_mod_cast (show (k : ℝ) + 2 * m < l by linarith)
      have e2 : l < k + 2 * m + 1 := by
        exact_mod_cast (show (l : ℝ) < k + 2 * m + 1 by linarith)
      omega
    rw [← h.lift t ht, (F.chart_eq_iff _ (h.notMem_spots ht) _ hn).2 ⟨m, n, rfl⟩]
  · rcases h.left_mem with g | g
    · exact .inl (by rw [hre, g]; push_cast; ring)
    · exact .inr (by rw [hre, g]; push_cast; ring)
  · rcases h.right_mem with g | g
    · exact .inl (by rw [hre, g]; push_cast; ring)
    · exact .inr (by rw [hre, g]; push_cast; ring)

/-- Strips a period apart have the same passages across. -/
theorem crossingEnds_add_two_mul (γ : C(ℝ, L)) (k m : ℤ) :
    F.crossingEnds γ (k + 2 * m) = F.crossingEnds γ k := by
  suffices key : ∀ k m : ℤ, F.crossingEnds γ k ⊆ F.crossingEnds γ (k + 2 * m) by
    refine subset_antisymm ?_ (key k m)
    have := key (k + 2 * m) (-m)
    rwa [show k + 2 * m + 2 * -m = k by ring] at this
  rintro k m ⟨y, z⟩ ⟨u, w, c, h, hends⟩
  refine ⟨u, w, _, h.add_lattice m 0, hends.imp ?_ ?_⟩ <;>
    exact fun g => ⟨by rw [g.1]; refine Complex.ext ?_ (by simp); push_cast; simp; ring,
      by rw [g.2]; refine Complex.ext ?_ (by simp); push_cast; simp; ring⟩

/-- **The step of a passage at a spot beside the level `j`**, in the height less `j` times the
position: from the spot the fraction is left, and then nothing or one, or the next fraction. -/
theorem IsPassage.step_of_spot [T2Space M] (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target)
    {j : ℤ} (hj : HasLevel (F.crossingEnds γ k) j) (h : F.IsPassage γ k u w c)
    (hnull : c u ≠ c w) {τ τ' : ℝ} (hends : τ = u ∧ τ' = w ∨ τ = w ∧ τ' = u)
    (hs : c τ ∈ spots) (f f' : ℝ) :
    let Ψ := fun (z : ℂ) (g : ℝ) => endHeight z g - j * (2 * z.re)
    (c τ' ∈ spots → Ψ (c τ') f' - Ψ (c τ) f = f' - f) ∧
      (c τ' ∉ spots → Ψ (c τ') f' - Ψ (c τ) f + f ∈ ({0, 1} : Set ℝ)) := by
  intro Ψ
  have hS := F.isStripRel_crossingEnds hγ hcross (k := k)
  obtain ⟨m, n, -, hn⟩ := id hs
  have hmemτ : c τ ∈ stripSides k := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h.left_mem, h.right_mem]
  have hmemτ' : c τ' ∈ stripSides k := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [h.right_mem, h.left_mem]
  have hne : c τ' ≠ c τ := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hnull.symm, hnull]
  have hboth : (c τ = c u ∨ c τ = c w) ∧ (c τ' = c u ∨ c τ' = c w) := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- no witness between ends on one side
  have hsep : (c τ').re = (c τ).re → ∀ {y z : ℝ}, (y, z) ∈ F.crossingEnds γ k →
      ((c τ).re = k / 2 → (c τ').im < y → y < (c τ).im → False) ∧
      ((c τ).re = k / 2 → (c τ).im < y → y < (c τ').im → False) ∧
      ((c τ).re = (k + 1) / 2 → (c τ').im < z → z < (c τ).im → False) ∧
      ((c τ).re = (k + 1) / 2 → (c τ).im < z → z < (c τ').im → False) := by
    intro hre y z hyz
    refine ⟨fun g g1 g2 => ?_, fun g g1 g2 => ?_, fun g g1 g2 => ?_, fun g g1 g2 => ?_⟩
    · exact IsPassage.not_separated hγ hyz h hboth.2 hboth.1 (.inl ⟨hre.trans g, g1⟩)
        (.inl ⟨g, g2⟩)
    · exact IsPassage.not_separated hγ hyz h hboth.1 hboth.2 (.inl ⟨g, g1⟩)
        (.inl ⟨hre.trans g, g2⟩)
    · exact IsPassage.not_separated hγ hyz h hboth.2 hboth.1 (.inr ⟨hre.trans g, g1⟩)
        (.inr ⟨g, g2⟩)
    · exact IsPassage.not_separated hγ hyz h hboth.1 hboth.2 (.inr ⟨g, g1⟩)
        (.inr ⟨hre.trans g, g2⟩)
  -- so on one side the other end is beside the spot
  have hnear : (c τ').re = (c τ).re → (c τ').im ∈ Ioo ((n : ℝ) - 1) (n + 1) := fun hre => by
    rcases hmemτ with g | g
    · obtain ⟨⟨y, z⟩, hp, hy, -, hy1, -⟩ := hS.exists_level_at hj (n - 1)
      obtain ⟨⟨y', z'⟩, hp', hy', -, hy1', -⟩ := hS.exists_level_at hj n
      have a1 := Int.lt_floor_add_one y
      have a2 := Int.lt_floor_add_one y'
      simp only [IsGap] at hy hy'
      simp only at hy1 hy1'
      rw [hy1] at a1 hy
      rw [hy1'] at a2 hy'
      push_cast at a1 a2 hy hy'
      constructor
      · by_contra hle
        exact (hsep hre hp).1 g (lt_of_le_of_lt (not_lt.1 hle) hy) (by linarith)
      · by_contra hle
        exact (hsep hre hp').2.1 g (by linarith) (lt_of_lt_of_le a2 (not_lt.1 hle))
    · obtain ⟨⟨y, z⟩, hp, -, hz, -, hz1⟩ := hS.exists_level_at hj (n - 1 - j)
      obtain ⟨⟨y', z'⟩, hp', -, hz', -, hz1'⟩ := hS.exists_level_at hj (n - j)
      have a1 := Int.lt_floor_add_one z
      have a2 := Int.lt_floor_add_one z'
      simp only [IsGap] at hz hz'
      simp only at hz1 hz1'
      rw [hz1] at a1 hz
      rw [hz1'] at a2 hz'
      push_cast at a1 a2 hz hz'
      constructor
      · by_contra hle
        exact (hsep hre hp).2.2.1 g (by linarith) (by linarith)
      · by_contra hle
        exact (hsep hre hp').2.2.2 g (by linarith) (by linarith [not_lt.1 hle])
  -- across, the other end is beside the level
  have hfar : ∀ d : ℤ, (c τ').re = (c τ).re + d / 2 → d ≠ 0 →
      (d = 1 ∨ d = -1) ∧ (c τ').im ∈ Ioo ((n : ℝ) - 1 + j * d) (n + j * d + 1) := by
    intro d hd hd0
    have hcase : ((c τ).re = k / 2 ∧ (c τ').re = (k + 1) / 2 ∧ d = 1) ∨
        ((c τ).re = (k + 1) / 2 ∧ (c τ').re = k / 2 ∧ d = -1) := by
      rcases hmemτ with g | g <;> rcases hmemτ' with g' | g' <;> rw [g, g'] at hd
      · exact absurd (by exact_mod_cast (show (d : ℝ) = 0 by linarith)) hd0
      · exact .inl ⟨g, g', by exact_mod_cast (show (d : ℝ) = 1 by linarith)⟩
      · exact .inr ⟨g, g', by exact_mod_cast (show (d : ℝ) = -1 by linarith)⟩
      · exact absurd (by exact_mod_cast (show (d : ℝ) = 0 by linarith)) hd0
    rcases hcase with ⟨g, g', rfl⟩ | ⟨g, g', rfl⟩
    · refine ⟨.inl rfl, ?_⟩
      have hp : ((c τ).im, (c τ').im) ∈ F.crossingEnds γ k := by
        refine ⟨u, w, c, h, ?_⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨Complex.ext g rfl, Complex.ext g' rfl⟩
        · exact .inr ⟨Complex.ext g' rfl, Complex.ext g rfl⟩
      have := hS.mem_Ioo_of_level hj hp (n := n) hn
      simpa using this
    · refine ⟨.inr rfl, ?_⟩
      have hp : ((c τ').im, (c τ).im) ∈ F.crossingEnds γ k := by
        refine ⟨u, w, c, h, ?_⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨Complex.ext g rfl, Complex.ext g' rfl⟩
        · exact .inl ⟨Complex.ext g' rfl, Complex.ext g rfl⟩
      have hj' : HasLevel (Prod.swap ⁻¹' F.crossingEnds γ k) (-j) := by
        obtain ⟨q, hq, h1, h2, hl⟩ := hj
        exact ⟨q.swap, by simpa using hq, h2, h1, by simp [hl]⟩
      have := hS.swap.mem_Ioo_of_level hj' (p := ((c τ).im, (c τ').im)) hp (n := n) hn
      simpa [sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using this
  obtain ⟨d, hd⟩ : ∃ d : ℤ, (c τ').re = (c τ).re + d / 2 := by
    rcases hmemτ with g | g <;> rcases hmemτ' with g' | g'
    exacts [⟨0, by rw [g, g']; simp⟩, ⟨1, by rw [g, g']; push_cast; ring⟩,
      ⟨-1, by rw [g, g']; push_cast; ring⟩, ⟨0, by rw [g, g']; simp⟩]
  have hbox : (c τ').im ∈ Ioo ((n : ℝ) - 1 + j * d) (n + j * d + 1) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa using hnear (by simpa using hd)
    · exact (hfar d hd hd0).2
  refine ⟨fun hs' => ?_, fun hs' => ?_⟩
  · obtain ⟨m', n', -, hn'⟩ := id hs'
    rw [hn'] at hbox
    obtain ⟨b1, b2⟩ := hbox
    have e1 : n - 1 + j * d < n' := by exact_mod_cast b1
    have e2 : n' < n + j * d + 1 := by exact_mod_cast b2
    have e : (n' : ℝ) = n + j * d := by
      exact_mod_cast (show n' = n + j * d by omega)
    simp only [Ψ, endHeight_of_mem _ hs, endHeight_of_mem _ hs', hn, hn', hd, e]
    ring
  · obtain ⟨b1, b2⟩ := hbox
    have e1 : n - 1 + j * d ≤ ⌊(c τ').im⌋ :=
      Int.le_floor.2 (by push_cast; exact b1.le)
    have e2 : ⌊(c τ').im⌋ < n + j * d + 1 := Int.floor_lt.2 (by push_cast; exact b2)
    have hΨ : Ψ (c τ') f' - Ψ (c τ) f + f =
        ((⌊(c τ').im⌋ - (n - 1 + j * d) : ℤ) : ℝ) := by
      simp only [Ψ, endHeight_of_mem _ hs, endHeight_of_notMem _ hs', hn, hd]
      push_cast
      ring
    rw [hΨ]
    rcases (show ⌊(c τ').im⌋ - (n - 1 + j * d) = 0 ∨ ⌊(c τ').im⌋ - (n - 1 + j * d) = 1 by omega)
      with e | e <;> simp [e]

/-- **The passage between two consecutive crossings** with the bottom circle or the dividing
one. -/
theorem exists_passage (hγ : IsCrossingCircle (D := D) γ) {a : ℝ} (ha : (γ a : M) ∈ D)
    (huw : u < w) (hu : (γ u : M) ∈ D ∪ D') (hw : (γ w : M) ∈ D ∪ D')
    (hoff : ∀ t ∈ Ioo u w, (γ t : M) ∉ D ∪ D') :
    ∃ (k : ℤ) (c : ℝ → ℂ), F.IsPassage γ k u w c := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 huw
  obtain ⟨t₀, t₁, h0, h1, hD0, hD1, hgap⟩ := hγ.exists_gap ha fun h => hoff x hx (.inl h)
  have hu0 : t₀ ≤ u := not_lt.1 fun h => hoff t₀ ⟨h, h0.trans hx.2⟩ (.inl hD0)
  have hw1 : w ≤ t₁ := not_lt.1 fun h => hoff t₁ ⟨hx.1.trans h1, h⟩ (.inl hD1)
  obtain ⟨P, hP, hPt⟩ : ∃ P ∈ spots,
      Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] t₀) (𝓝 (latticeClass P)) := by
    obtain ⟨g, -, -, -, ⟨-, h', -⟩ | ⟨-, -, h'⟩⟩ := hγ.exists_sides_cases F zero_mem_spots hD0
    exacts [⟨_, zero_mem_spots, h'⟩, ⟨_, add_half_mem_spots zero_mem_spots, h'⟩]
  obtain ⟨c, hc, hc0, hc1, hlift⟩ := hγ.exists_lift F (h0.trans h1) hD1 hgap hPt
  have hsub : ∀ t ∈ Ioo u w, t ∈ Ioo t₀ t₁ := fun t ht =>
    ⟨hu0.trans_lt ht.1, ht.2.trans_le hw1⟩
  have hnot : ∀ t ∈ Ioo u w, ∀ m : ℤ, (c t).re ≠ m / 2 := fun t ht m e =>
    hoff t ht (.inr ((hlift t (hsub t ht)).2 ▸
      (F.chart_mem_dividing _ (hlift t (hsub t ht)).1).2 ⟨m, e⟩))
  have hcI : ContinuousOn c (Icc u w) := hc.mono (Icc_subset_Icc hu0 hw1)
  set k := ⌊2 * (c x).re⌋
  have hre : ∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
    intro t ht
    have hconn : IsPreconnected ((fun t => (c t).re) '' Ioo u w) :=
      isPreconnected_Ioo.image _
        (Complex.continuous_re.comp_continuousOn (hcI.mono Ioo_subset_Icc_self))
    have hx0 := Int.floor_le (2 * (c x).re)
    have hx1 := Int.lt_floor_add_one (2 * (c x).re)
    constructor
    · by_contra hle
      obtain ⟨s, hs, he⟩ := hconn.Icc_subset ⟨t, ht, rfl⟩ ⟨x, hx, rfl⟩
        (show (k : ℝ) / 2 ∈ Icc (c t).re (c x).re from
          ⟨not_lt.1 hle, by simp only [k] at *; linarith⟩)
      exact hnot s hs k he
    · by_contra hle
      obtain ⟨s, hs, he⟩ := hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨t, ht, rfl⟩
        (show ((k : ℝ) + 1) / 2 ∈ Icc (c x).re (c t).re from
          ⟨by simp only [k] at *; linarith, not_lt.1 hle⟩)
      exact hnot s hs (k + 1) (by simp at he ⊢; linarith)
  have hside : ∀ τ ∈ Icc u w, (γ τ : M) ∈ D ∪ D' → (τ = u ∨ τ = w) → c τ ∈ stripSides k := by
    intro τ hτ hmem hend
    have hcl : (c τ).re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := by
      have h := ((Complex.continuous_re.comp_continuousOn hcI) τ hτ).mono Ioo_subset_Icc_self
      have := h.mem_closure_image (by rw [closure_Ioo huw.ne]; exact hτ)
      have := closure_mono (show (fun t => (c t).re) '' Ioo u w ⊆ Ioo ((k : ℝ) / 2) ((k + 1) / 2) from
        image_subset_iff.2 hre) this
      rwa [closure_Ioo (by linarith)] at this
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (c τ).re = m / 2 := by
      have hspot : τ = t₀ ∨ τ = t₁ → ∃ m : ℤ, (c τ).re = m / 2 := by
        rintro (rfl | rfl)
        · obtain ⟨m, -, hm, -⟩ := hc0 ▸ hP
          exact ⟨m, hm⟩
        · obtain ⟨m, -, hm, -⟩ := hc1
          exact ⟨m, hm⟩
      by_cases hτ0 : τ = t₀ ∨ τ = t₁
      · exact hspot hτ0
      push Not at hτ0
      have hτI : τ ∈ Ioo t₀ t₁ :=
        ⟨lt_of_le_of_ne (hu0.trans hτ.1) hτ0.1.symm, lt_of_le_of_ne (hτ.2.trans hw1) hτ0.2⟩
      refine (F.chart_mem_dividing _ (hlift τ hτI).1).1 ?_
      rw [(hlift τ hτI).2]
      exact hmem.resolve_left (hgap τ hτI)
    rw [hm] at hcl
    have a1 : k ≤ m := by exact_mod_cast (show (k : ℝ) ≤ m by linarith [hcl.1])
    have a2 : m ≤ k + 1 := by exact_mod_cast (show (m : ℝ) ≤ k + 1 by linarith [hcl.2])
    rcases (show m = k ∨ m = k + 1 by omega) with rfl | rfl
    · exact .inl hm
    · exact .inr (by rw [hm]; push_cast; ring)
  exact ⟨k, c, huw, hcI, hre, fun t ht => (hlift t (hsub t ht)).2,
    hside u (left_mem_Icc.2 huw.le) hu (.inl rfl), hside w (right_mem_Icc.2 huw.le) hw (.inr rfl)⟩

end LevelFrame

end Manifold3.SeifertIsotopy
