/-
Thin tubes: coincidences of tubes with a small radius are governed by those of their cores.
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff

/-!
# Thin tubes of plumbed cores

A finite family of tubes `t i : S i × F → M` over compact spaces, each injective near every point
of its zero section, is given together with pairs of discs over which two tubes agree after
exchanging base and fibre.  If the cores meet only at the centres of these pairs of discs, then
for every small radius the tubes of that radius meet only in the exchanged squares.  A
construction of plumbed pieces has therefore to control cores alone.

## Main results

* `TopologicalFour.eventually_eq_or_plumbed`: the coincidences of thin tubes.
* `TopologicalFour.eventually_image_subset`: thin tubes lie in a given neighbourhood of the core.
-/

open Set Filter Metric Topology

namespace TopologicalFour

variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
  [∀ i, CompactSpace (S i)] {F : Type*} [NormedAddCommGroup F] {M : Type*} [TopologicalSpace M]

omit [Finite ι] [∀ i, CompactSpace (S i)] in
/-- The tubes of a family are jointly continuous. -/
theorem continuous_sigma_tube {t : ∀ i, S i × F → M} (hc : ∀ i, Continuous (t i)) :
    Continuous fun p : (Σ i, S i) × F => t p.1.1 (p.1.2, p.2) :=
  (continuous_sigma (f := fun q : Σ i, S i × F => t q.1 q.2) hc).comp (Homeomorph.sigmaProdDistrib (X := S) (Y := F)).continuous

/-- **Thin tubes meet only where their cores do.**  If the cores of finitely many locally
injective tubes meet only at the centres of pairs of exchanged discs, then for every small radius
`r` two points of the tubes of radius `r` with the same image are equal or correspond under one
of the exchanges, both coordinates being in the disc of radius `r`. -/
theorem eventually_eq_or_plumbed [T2Space M] {t : ∀ i, S i × F → M} (hc : ∀ i, Continuous (t i))
    (hloc : ∀ i s, ∃ U ∈ 𝓝 (s, (0 : F)), InjOn (t i) U) {κ : Type*} {sheet : κ → Bool → ι}
    {chart : ∀ k b, F → S (sheet k b)} (hopen : ∀ k b, IsOpenEmbedding (chart k b))
    (hswap : ∀ k, ∀ a ∈ closedBall (0 : F) 1, ∀ b ∈ closedBall (0 : F) 1,
      t (sheet k false) (chart k false a, b) = t (sheet k true) (chart k true b, a))
    (hcore : ∀ x y : Σ i, S i, t x.1 (x.2, 0) = t y.1 (y.2, 0) → x = y ∨ ∃ k b,
      x = ⟨sheet k b, chart k b 0⟩ ∧ y = ⟨sheet k (!b), chart k (!b) 0⟩) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x y : Σ i, S i × F, x.2.2 ∈ closedBall (0 : F) r →
      y.2.2 ∈ closedBall (0 : F) r → t x.1 x.2 = t y.1 y.2 → x = y ∨ ∃ k b,
        ∃ a ∈ closedBall (0 : F) r, ∃ a' ∈ closedBall (0 : F) r,
          x = ⟨sheet k b, chart k b a, a'⟩ ∧ y = ⟨sheet k (!b), chart k (!b) a', a⟩ := by
  have hswap' : ∀ k b, ∀ a ∈ closedBall (0 : F) 1, ∀ a' ∈ closedBall (0 : F) 1,
      t (sheet k b) (chart k b a, a') = t (sheet k (!b)) (chart k (!b) a', a) := by
    intro k b a ha a' ha'
    cases b
    · exact hswap k a ha a' ha'
    · exact (hswap k a' ha' a ha).symm
  let P : F × F → (Σ i, S i) × (Σ i, S i) → Prop := fun w z =>
    t z.1.1 (z.1.2, w.1) = t z.2.1 (z.2.2, w.2) → (z.1 = z.2 ∧ w.1 = w.2) ∨ ∃ k b,
      z.1 = ⟨sheet k b, chart k b w.2⟩ ∧ z.2 = ⟨sheet k (!b), chart k (!b) w.1⟩
  have hG := continuous_sigma_tube hc
  have key : ∀ z : (Σ i, S i) × (Σ i, S i),
      ∀ᶠ q in 𝓝 ((0 : F × F), z), P q.1 q.2 := by
    intro z
    -- the two points of the tubes over a nearby configuration
    have h₁ : Continuous fun q : (F × F) × ((Σ i, S i) × (Σ i, S i)) => (q.2.1, q.1.1) := by
      fun_prop
    have h₂ : Continuous fun q : (F × F) × ((Σ i, S i) × (Σ i, S i)) => (q.2.2, q.1.2) := by
      fun_prop
    by_cases hz : t z.1.1 (z.1.2, 0) = t z.2.1 (z.2.2, 0)
    swap
    · exact ((isOpen_ne_fun (hG.comp h₁) (hG.comp h₂)).eventually_mem
        (x := ((0 : F × F), z)) hz).mono fun q hq h => absurd h hq
    rcases hcore z.1 z.2 hz with hz' | ⟨k, b, hx, hy⟩
    · obtain ⟨⟨i, s⟩, y⟩ := z
      obtain rfl : (⟨i, s⟩ : Σ i, S i) = y := hz'
      obtain ⟨U, hU, hinj⟩ := hloc i s
      let e : (Σ i, S i) × F ≃ₜ Σ i, S i × F := Homeomorph.sigmaProdDistrib
      have hT : e ⁻¹' (Sigma.mk i '' U) ∈ 𝓝 ((⟨i, s⟩ : Σ i, S i), (0 : F)) :=
        e.continuous.continuousAt.preimage_mem_nhds (isOpenMap_sigmaMk.image_mem_nhds hU)
      filter_upwards [(h₁.tendsto' _ _ rfl) hT, (h₂.tendsto' _ _ rfl) hT] with
        ⟨⟨u, v⟩, ⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩ ⟨p₁, hp₁, e₁⟩ ⟨p₂, hp₂, e₂⟩ h
      cases e₁
      cases e₂
      have := hinj hp₁ hp₂ h
      exact .inl ⟨congrArg (Sigma.mk _) (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
    · obtain ⟨U, hU, hinj⟩ := hloc (sheet k b) (chart k b 0)
      have hφ : Continuous fun p : F × F => (chart k b p.1, p.2) :=
        ((hopen k b).continuous.comp continuous_fst).prodMk continuous_snd
      obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1
        ((hφ.tendsto' (0 : F × F) _ (by simp)) hU)
      set ρ := min δ 1 with hρ
      have hρ0 : 0 < ρ := lt_min hδ one_pos
      let A : Bool → Set (Σ i, S i) := fun c =>
        Sigma.mk (sheet k c) '' (chart k c '' ball (0 : F) ρ)
      have hA : ∀ c, A c ∈ 𝓝 (⟨sheet k c, chart k c 0⟩ : Σ i, S i) := fun c =>
        isOpenMap_sigmaMk.image_mem_nhds ((hopen k c).isOpenMap.image_mem_nhds
          (ball_mem_nhds (0 : F) hρ0))
      have hw : ball (0 : F × F) ρ ∈ 𝓝 (0 : F × F) := ball_mem_nhds _ hρ0
      filter_upwards [((continuous_fst.comp continuous_snd).tendsto' ((0 : F × F), z) _ hx) (hA b),
        ((continuous_snd.comp continuous_snd).tendsto' ((0 : F × F), z) _ hy) (hA (!b)),
        (continuous_fst.tendsto' ((0 : F × F), z) _ rfl) hw]
      rintro ⟨w, x', y'⟩ ⟨-, ⟨a, ha, rfl⟩, rfl⟩ ⟨-, ⟨a', ha', rfl⟩, rfl⟩ hwρ h
      simp only [mem_preimage, mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hwρ ha ha'
      have hδ' : ∀ c : F, ‖c‖ < ρ → ‖c‖ < δ ∧ c ∈ closedBall (0 : F) 1 := fun c hc =>
        ⟨hc.trans_le (min_le_left _ _),
          mem_closedBall_zero_iff.2 (hc.le.trans (min_le_right _ _))⟩
      have hmem : ∀ c c' : F, ‖c‖ < ρ → ‖c'‖ < ρ → (chart k b c, c') ∈ U := fun c c' hc hc' =>
        hδU (a := (c, c')) (by
          simp [Prod.norm_def, (hδ' c hc).1, (hδ' c' hc').1])
      have heq : t (sheet k b) (chart k b a, w.1) = t (sheet k b) (chart k b w.2, a') := by
        rw [hswap' k b w.2 (hδ' _ hwρ.2).2 a' (hδ' _ ha').2]
        exact h
      obtain ⟨hab, rfl⟩ := Prod.mk.inj (hinj (hmem _ _ ha hwρ.1) (hmem _ _ hwρ.2 ha') heq)
      obtain rfl := (hopen k b).injective hab
      exact .inr ⟨k, b, rfl, rfl⟩
  have hev : ∀ᶠ w in 𝓝 (0 : F × F), ∀ z, P w z :=
    (isCompact_univ.eventually_forall_of_forall_eventually fun z _ => key z).mono
      fun w hw z => hw z (mem_univ z)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  rintro ⟨i, s, u⟩ ⟨j, s', v⟩ hu hv h
  simp only [mem_closedBall, dist_zero_right] at hu hv
  have hw : dist (u, v) (0 : F × F) < ε := by
    simpa [Prod.norm_def] using ⟨hu.trans_lt hr.2, hv.trans_lt hr.2⟩
  rcases hεP hw (⟨i, s⟩, ⟨j, s'⟩) h with ⟨hxy, huv⟩ | ⟨k, b, hx, hy⟩
  · cases hxy
    obtain rfl : u = v := huv
    exact .inl rfl
  · cases hx
    cases hy
    exact .inr ⟨k, b, v, mem_closedBall_zero_iff.2 hv, u, mem_closedBall_zero_iff.2 hu, rfl, rfl⟩

omit [Finite ι] in
/-- Thin tubes lie in any given neighbourhood of their core. -/
theorem eventually_image_subset {t : ∀ i, S i × F → M} {i : ι} (hc : Continuous (t i))
    {U : Set M} (hU : ∀ s, U ∈ 𝓝 (t i (s, 0))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), t i '' (univ ×ˢ closedBall 0 r) ⊆ U := by
  have hev : ∀ᶠ u in 𝓝 (0 : F), ∀ s ∈ (univ : Set (S i)), t i (s, u) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      ((hc.comp continuous_swap).tendsto' ((0 : F), s) _ rfl) (hU s)
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  rintro _ ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
  exact hεU ((mem_closedBall.1 hu).trans_lt hr.2) s (mem_univ s)

end TopologicalFour
