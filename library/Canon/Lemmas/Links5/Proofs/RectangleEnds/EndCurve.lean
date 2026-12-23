/-
The ends of a curve as sequences that run out along a half line.
-/
import Canon.Lemmas.FloerAnalysis.TRI.VertexEnds

/-!
# The ends of a curve

Shrinking open sets without limit points in a space with charts in the line form an end, with a
length, exactly when the sequences that are finally in each of them are those that run out along
one half line.

## Main results

* `Links5.isGluedEnd_iff`: the two descriptions of an end.
-/

open Set Filter Topology
open FloerAnalysis FloerAnalysis.GLUB

namespace Links5

variable {M : Type*} [TopologicalSpace M]

/-- **The two descriptions of an end of a curve.** -/
theorem isGluedEnd_iff (hM : ∀ a : M, ∃ Φ : OpenPartialHomeomorph M ℝ, a ∈ Φ.source)
    {N : ℝ → Set M} (ho : ∀ ε, IsOpen (N ε)) (hm : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε')
    (hl : ∀ p : M, ∃ ε > 0, ∀ᶠ u in 𝓝 p, u ∉ N ε) :
    IsGluedEnd N ↔ ∃ γ : ℝ → M, IsOpenEmbedding γ ∧ ∀ p : ℕ → M,
      (∀ ε > 0, ∀ᶠ n in atTop, p n ∈ N ε) ↔
        ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ᶠ n in atTop, p n = γ (t n) := by
  constructor
  · intro h
    obtain ⟨L, ε₀, hε₀, hL, hlarge, hglue, ε₁, hε₁, hinj⟩ := h.exists_length
    -- the length is a coordinate on a small neighbourhood of the end
    set ε₂ := min ε₀ ε₁
    have hε₂ : 0 < ε₂ := lt_min hε₀ hε₁
    replace hL := hL.mono (hm hε₂ (min_le_left _ _))
    replace hinj := hinj.mono (hm hε₂ (min_le_right _ _))
    obtain ⟨T, hT⟩ := hglue ε₂ hε₂
    have hR : ∀ r : ℝ, ∃ Φ : OpenPartialHomeomorph ℝ ℝ, r ∈ Φ.source := fun r =>
      ⟨.refl ℝ, mem_univ r⟩
    have : Nonempty M := let ⟨u, _⟩ := hT (T + 1) (by linarith); ⟨u⟩
    have himg : ∀ t, T + Real.exp t ∈ L '' N ε₂ := fun t =>
      hT _ (by linarith [Real.exp_pos t])
    let γ : ℝ → M := fun t => Function.invFunOn L (N ε₂) (T + Real.exp t)
    have hγ : ∀ t, L (γ t) = T + Real.exp t := fun t => Function.invFunOn_eq (himg t)
    have hγN : ∀ t, γ t ∈ N ε₂ := fun t => Function.invFunOn_mem (himg t)
    have hγc : Continuous γ := (continuousOn_invFunOn_line hM hR (ho ε₂) hL hinj).comp_continuous
      (continuous_const.add Real.continuous_exp) himg
    have hγi : Function.Injective γ := fun s t hst => Real.exp_injective (by
      have := congrArg L hst
      rw [hγ, hγ] at this
      linarith)
    refine ⟨γ, .of_continuous_injective_isOpenMap hγc hγi fun V hV =>
      isOpen_image_of_injOn_line hR hM hV hγc.continuousOn hγi.injOn, fun p => ⟨fun hp => ?_, ?_⟩⟩
    · have hLp : Tendsto (fun n => L (p n)) atTop atTop := tendsto_atTop.2 fun c => by
        obtain ⟨ε, hε, hc⟩ := hlarge c
        exact (hp ε hε).mono fun n hn => (hc _ hn).le
      refine ⟨fun n => Real.log (L (p n) - T),
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-T) hLp), ?_⟩
      filter_upwards [hp ε₂ hε₂, hLp.eventually_gt_atTop T] with n hn hTn
      refine hinj hn (hγN _) ?_
      rw [hγ, Real.exp_log (by linarith)]
      ring
    · rintro ⟨t, ht, hpt⟩ ε hε
      obtain ⟨c, hc⟩ := hglue (min ε ε₂) (lt_min hε hε₂)
      filter_upwards [hpt, (tendsto_atTop_add_const_left _ T
        (Real.tendsto_exp_atTop.comp ht)).eventually_gt_atTop c] with n hn hcn
      obtain ⟨u, hu, hut⟩ := hc _ hcn
      rw [hn, ← hinj (hm (lt_min hε hε₂) (min_le_right _ _) hu) (hγN (t n)) (hut.trans (hγ _).symm)]
      exact hm (lt_min hε hε₂) (min_le_left _ _) hu
  · rintro ⟨γ, hγ, hseq⟩
    have hsmall : ∀ {P : M → Prop}, (∀ p : ℕ → M, (∀ ε > 0, ∀ᶠ n in atTop, p n ∈ N ε) →
        ∃ n, P (p n)) → ∃ ε > 0, ∀ u ∈ N ε, P u := fun {P} h => by
      by_contra! hn
      choose p hp hpP using fun n : ℕ => hn (1 / (n + 1 : ℝ)) Nat.one_div_pos_of_nat
      obtain ⟨n, hn⟩ := h p fun ε hε => by
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n h
        exact hm Nat.one_div_pos_of_nat h.le (hp n)
      exact hpP n hn
    let Φ := hγ.toOpenPartialHomeomorph γ
    have hΦ : ∀ t, Φ.symm (γ t) = t := fun t => Φ.left_inv (mem_univ t)
    obtain ⟨ε₀, hε₀, hr⟩ := hsmall (P := fun u => u ∈ range γ) fun p hp => by
      obtain ⟨t, -, h⟩ := (hseq p).1 hp
      obtain ⟨n, hn⟩ := h.exists
      exact ⟨n, t n, hn.symm⟩
    refine ⟨ho, hm, hl, Φ.symm, ε₀, hε₀, Φ.symm.continuousOn.mono fun u hu => ?_, fun T => ?_,
      fun ε hε => ?_, ε₀, hε₀, fun u hu v hv huv => ?_⟩
    · obtain ⟨t, rfl⟩ := hr u hu
      exact Φ.map_source (mem_univ t)
    · refine hsmall fun p hp => ?_
      obtain ⟨t, ht, h⟩ := (hseq p).1 hp
      obtain ⟨n, hn, hT⟩ := (h.and (ht.eventually_gt_atTop T)).exists
      exact ⟨n, by rwa [hn, hΦ]⟩
    · by_contra! hn
      choose g hg hgN using fun n : ℕ => hn n
      obtain ⟨n, h⟩ := ((hseq (γ ∘ g)).2 ⟨g, tendsto_atTop_mono (fun n => (hg n).le)
        tendsto_natCast_atTop_atTop, .of_forall fun _ => rfl⟩ ε hε).exists
      exact hgN n _ h (hΦ _)
    · obtain ⟨s, rfl⟩ := hr u hu
      obtain ⟨t, rfl⟩ := hr v hv
      rw [hΦ, hΦ] at huv
      rw [huv]

end Links5
