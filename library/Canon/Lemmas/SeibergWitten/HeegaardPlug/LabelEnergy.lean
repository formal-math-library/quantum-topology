/-
The energy of solutions near a generator, for the fields of a path.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryEnergy

/-!
# The energy near a generator, for a path of fields

For large perturbations along the fields of a path the energy of a stationary solution near a
generator of the Floer complex is nearly the action of the generator, if it is bounded. Near a
generator there are no zeros outside the plug, except near the short orbit. A current of finite
energy vanishes there, too, as the lines near the short orbit are not closed.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.vanishesAt_short`: lines near the short orbit.
* `SeibergWitten.HeegaardPlug.PathSequence.HasMultiplicities.hasMultiplicity_outside`: lines outside
  the plug.
* `SeibergWitten.HeegaardPlug.PlugField.exists_abs_energy_sub_le_of_hasLabel`: the energy.
-/

open Complex EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- **Nothing near the short orbit**: a current vanishes on the lines of the tube about the short
orbit, except this orbit, as they are not closed. -/
theorem PlugField.IsVariant.vanishesAt_short {G : ExactField o} {Λ : (M → Fin 3 → ℝ) → ℝ}
    (h : F.IsVariant A G E μ) (hT : Irrational T)
    (hΛ : G.IsCurrent (fun i => F.lower i 0) (fun i => F.upper i 0) Λ)
    (hm : ∀ x ∈ F.middle, ∃ m : ℕ, G.HasMultiplicity Λ m x) {p : ℝ × ℂ} (hp0 : p.2 ≠ 0)
    (hp : ‖p.2‖ ≤ F.short.radius / 2) : G.VanishesAt Λ (F.short p) := by
  obtain ⟨⟨w, t₀⟩, rfl⟩ := F.turnDiffeomorph.surjective p
  change (F.turn (w, t₀)).2 ≠ 0 at hp0
  change ‖(F.turn (w, t₀)).2‖ ≤ _ at hp
  rw [← norm_ne_zero_iff, F.norm_turn, norm_ne_zero_iff] at hp0
  rw [F.norm_turn] at hp
  have hr := F.short.radius_pos
  have hw (t : ℝ) : F.short (F.turn (w, t)) ∈ F.middle :=
    .inr ⟨_, (F.norm_turn (w, t)).trans_le hp, rfl⟩
  have hγ := h.isTrajectory_turn hp
  by_contra h0
  -- the line is not closed
  have h1 : Function.Injective fun t => F.short (F.turn (w, t)) := by
    intro s t hst
    obtain ⟨h1, k, h2⟩ := (F.short.eq_iff _ _ ((F.norm_turn (w, s)).trans_lt (by linarith))
      ((F.norm_turn (w, t)).trans_lt (by linarith))).1 hst
    replace h2 : t = s + k := by simpa [PlugField.turn, F.short_period] using h2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ hp0 h1)
    obtain ⟨m, hm⟩ := F.short_rotation
    have h3 : (k : ℝ) = T * ((-(n + k * m) : ℤ) : ℝ) := by
      rw [hm] at hn
      have h3 : (s : ℂ) * (2 * π * (1 / T + m) : ℝ) = t * (2 * π * (1 / T + m) : ℝ) + n * (2 * π) :=
        mul_right_cancel₀ I_ne_zero (by linear_combination hn)
      norm_cast at h3
      have := hT.ne_zero
      field_simp at h3
      push_cast
      rw [h2] at h3
      linear_combination -h3
    by_cases hk : n + k * m = 0
    · rw [hk, neg_zero, Int.cast_zero, mul_zero] at h3
      rw [h2, h3, add_zero]
    · exact absurd (eq_div_of_mul_eq (Int.cast_ne_zero.2 (neg_ne_zero.2 hk)) h3.symm)
        ((irrational_iff_ne_rational T).1 hT _ _ (neg_ne_zero.2 hk))
  -- the form is positive
  have h2 : IsCompact {x | G.field x ⬝ᵥ G.field x = 1} :=
    (isClosed_eq (G.contMDiff.continuous.dotProduct G.contMDiff.continuous)
      continuous_const).isCompact
  obtain ⟨κ, hκ, h3⟩ := h2.exists_forall_le' G.continuous_density.continuousOn (a := 0)
    fun x hx => h.hasMildZeros.density_pos x fun h0 => by simp [h0] at hx
  -- so the energy is infinite
  have h4 (d : ℝ) (hd : 0 ≤ d) : d * κ ≤ Λ fun x k => G.form x fun _ => G.frame k x := by
    refine le_trans ?_ (hΛ.integral_density_le h.hasMildZeros hγ hd h1.injOn
      (fun t _ => h.field_ne_zero (hw t)) fun t _ => ?_)
    · have h5 := intervalIntegral.integral_mono_on (μ := volume) hd intervalIntegrable_const
        ((G.continuous_density.comp hγ.continuous).intervalIntegrable 0 d)
        fun t _ => h3 _ (h.eventually_eq (hw t)).self_of_nhds.2.2.2
      simpa using h5
    · obtain ⟨m, hm⟩ := hm _ (hw t)
      refine ⟨m, fun h4 => h0 ?_, hm⟩
      exact (hΛ.isInvariant (fun i => (h.isSimpleZero_lower i).1)
        fun i => (h.isSimpleZero_upper i).1).vanishesAt_apply hγ (h4 ▸ hm).vanishesAt t₀
  have h5 := h4 ((|Λ fun x k => G.form x fun _ => G.frame k x| + 1) / κ) (by positivity)
  rw [div_mul_cancel₀ _ hκ.ne'] at h5
  linarith [le_abs_self (Λ fun x k => G.form x fun _ => G.frame k x)]

/-- **Nothing outside the plug**: limits of stationary solutions near generators vanish there. -/
theorem PathSequence.HasMultiplicities.hasMultiplicity_outside [MeasurableSpace M] [BorelSpace M]
    [RiemannSurface S] {P : PathSequence o} {G : ExactField o} {V : Set M}
    {x : ℕ → MonopoleFloer.Field M} {N : ℂ → S → ℕ∞} {B K : ℂ → ℂ → ℕ∞}
    {Λ : (M → Fin 3 → ℝ) → ℝ} (hm : P.HasMultiplicities F G V x N B K Λ)
    (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ) (hε : F.IsFine ε)
    (hL : ∀ i, ∃ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∃ k : ℕ,
      F.HasLabel P.direction ε y k (x i)) {z : M} (hz : z ∈ F.outside) :
    G.HasMultiplicity Λ 0 z := by
  obtain ⟨γ, hγ, rfl⟩ := G.exists_isTrajectory z
  obtain ⟨w, r', -, hr'⟩ := h.exists_eq_back hγ hz
  have h3 : (3 : ℝ) ∈ Ioo (5 / 2) (T + 1 / 2) := ⟨by norm_num, by linarith [hD.lt]⟩
  have h4 := PlugField.back_mem_outside (F := F) (w := w) h3
  obtain ⟨hw, hγw⟩ := hr' 3 h3
  refine ((hm.isCurrent.isInvariant (fun i => (h.isSimpleZero_lower i).1)
    fun i => (h.isSimpleZero_upper i).1).vanishesAt_apply hγ (s := 3 + r')
      (hγw ▸ ?_) 0).hasMultiplicity_zero
  rcases le_or_gt ‖F.winding (F.back (w, 3))‖ ε with h5 | h5
  · obtain ⟨p, hp, h6⟩ := hε.mem_short _ h5
    rw [← h6]
    exact h.vanishesAt_short hD.irrational hm.isCurrent hm.exists_hasMultiplicity (fun h7 =>
      F.winding_ne_zero_of_mem_outside h4 ((F.winding_eq_zero_iff _).2
        ⟨p.1, h6.symm.trans (congrArg F.short (Prod.ext rfl h7))⟩))
      ((le_of_lt hp).trans (by linarith [F.short.radius_pos]))
  · have h6 : ∀ᶠ z in 𝓝 (F.back (w, 3)), ∀ i,
        3 / 4 ≤ ‖alphaPart (G.field z) (P.direction z) ((x i).2 z)‖ ^ 2 := by
      have h7 : ∀ᶠ z in 𝓝 (F.back (w, 3)), z ∈ F.slab (11 / 4) (13 / 4) := by
        rw [← F.back.map_nhds_eq hw, eventually_map]
        filter_upwards [F.back.open_source.mem_nhds hw, continuousAt_snd.preimage_mem_nhds
          (Icc_mem_nhds (a := 11 / 4) (b := 13 / 4) (by norm_num) (by norm_num))] with q hq hq'
        exact F.mem_slab hq' (F.winding_back _ hq)
      filter_upwards [h7, F.contMDiff_winding.continuous.norm.continuousAt.eventually_const_lt h5,
        h.eventually_eq (.inl (.inr h4))] with z hz hz' hz'' i
      obtain ⟨y, hy, k, hL⟩ := hL i
      have hx : MonopoleFloer.IsSmoothFamily fun _ : ℝ => x i := hm.isStationaryOn.path_eq i ▸
        (hm.isStationaryOn.isPathAt i 0 _ (hm.middle_subset (.inl (.inr h4)))).smooth
      obtain ⟨Q, hQ, hQd, hQp⟩ := PathSequence.exists_const F.toExactField P.contMDiff_direction
        P.direction_self hx
      have h8 := (hL Q 0 0 hQ hQd (hQp ▸ hx) (by simp [hQp])).slab_notMem hD.lt hε hy hz hz'.le
      rwa [mem_smallSet_iff hQ, not_lt, hQd, hQp, ← hz''.2.2.1] at h8
    exact hm.vanishesAt_back hw h3 ((h6.prod_inr _).mono fun q hq => hq q.1)

/-- **The energy of a solution near a generator** is near its action. -/
theorem PlugField.exists_abs_energy_sub_le_of_hasLabel [MeasurableSpace M] [BorelSpace M]
    [RiemannSurface S] [CompactSpace S] {n : M → Fin 3 → ℝ} {G : ℝ → ExactField o}
    (hD : IsPlugDiagram a b c T) (hG : IsMildPath G)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    (hε : F.IsFine ε) (hδ : 0 < δ) (C : ℝ) : ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ C →
      ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ,
        F.HasLabel n ε y k x → |VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
          (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x - (F.action y + k)| ≤
            g * μ + δ := by
  by_contra! h0
  choose s hs r hr x hx hC y hy k hL hE using fun i : ℕ => h0 (i + 1)
  obtain ⟨s₀, hs₀, P, φ, -, -, rfl, N, B, K, Λ, hm, hΛ⟩ :=
    hG.exists_hasMultiplicities h hn hn1 hW hs hr hx hC
  replace hΛ := hΛ _ hG.isSmoothFunctionFamily_form
  have h1 := h s₀ hs₀
  obtain ⟨y', hy', k', -, -, h2, h3⟩ := hm.exists_hasLabel_of_outside hD h1 fun z hz =>
    hm.hasMultiplicity_outside hD h1 hε (fun i => ⟨_, hy (φ i), _, hL (φ i)⟩) hz
  obtain ⟨i, hi, hi'⟩ := (((hΛ.sub_const (F.action y' + k')).abs.eventually_lt_const
    (h2.trans_lt (lt_add_of_pos_right _ hδ))).and (Nat.hyperfilter_le_atTop (h3 ε hε))).exists
  obtain ⟨rfl, rfl⟩ := h1.eq_of_hasLabel hD hn hn1 hε (hx _).smooth (hy _) hy' (hL _) hi'
  exact (hE (φ i)).not_gt hi

end SeibergWitten.HeegaardPlug
