/-
The ribbons of the diagram of an assembly, parametrised as the pieces near their ends.
-/
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# The ends of the chains of an assembly

A chain of `L` pieces of an assembly (`RibbonGraphB.Assembly`) is a ribbon of its diagram, which
runs through each piece at `L` times the speed of the piece. Here the ribbons that are not annuli
are reparametrised so that near each of its two ends, also beyond the end, the ribbon is the
piece at that end with the parameter of the piece. The figure of the diagram does not change.

## Main results

* `RibbonGraphB.exists_contDiff_slope_ends`: a smooth increasing change of parameter with a given
  slope near the ends `0` and `1`.
* `RibbonGraphB.Assembly.exists_reparam`: the reparametrisation of the diagram of an assembly in
  which the ribbons are the pieces near the unmatched bases.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

open Chain

/-- A smooth increasing change of parameter that is `s ↦ s / L` near `0` and
`s ↦ 1 - (1 - s) / L` near `1`. -/
theorem exists_contDiff_slope_ends {L : ℝ} (hL : 1 ≤ L) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, s ≤ 1 / 3 → φ s = s / L) ∧
      ∀ s, 2 / 3 ≤ s → φ s = 1 - (1 - s) / L := by
  have hL0 : 0 < L := by linarith
  have hf : ContDiff ℝ ∞ fun s : ℝ => s / L := by fun_prop
  have hg : ContDiff ℝ ∞ fun s : ℝ => 1 - (1 - s) / L := by fun_prop
  have hf' : ∀ t : ℝ, deriv (fun s : ℝ => s / L) t = 1 / L := by
    intro t
    exact ((hasDerivAt_id t).div_const L).deriv
  have hg' : ∀ t : ℝ, deriv (fun s : ℝ => 1 - (1 - s) / L) t = 1 / L := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 := (h1.div_const L).const_sub 1
    rw [h2.deriv]
    ring
  have hpos : (0 : ℝ) < 1 / L := by positivity
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_smooth_glue_of_deriv_pos hf hg (a := 1 / 3) (a₀ := 1 / 2)
    (b₀ := 1 / 2) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t _ => by rw [hf']; exact hpos) (fun t _ => by rw [hg']; exact hpos) (by
      have e1 : (1 / 3 : ℝ) / L ≤ 1 / 3 := div_le_self (by norm_num) hL
      have e2 : (1 - 2 / 3 : ℝ) / L ≤ 1 - 2 / 3 := div_le_self (by norm_num) hL
      show (1 / 3 : ℝ) / L < 1 - (1 - 2 / 3) / L
      linarith)
  refine ⟨h, h1, fun s => ?_, h3, h4⟩
  rcases lt_or_ge s (1 / 3) with hs | hs
  · have e : h =ᶠ[𝓝 s] fun s => s / L := by
      filter_upwards [Iio_mem_nhds hs] with t ht using h3 t (le_of_lt ht)
    rw [e.deriv_eq, hf']
    exact hpos
  · rcases le_or_gt s (2 / 3) with hs' | hs'
    · exact h2 s ⟨hs, hs'⟩
    · have e : h =ᶠ[𝓝 s] fun s => 1 - (1 - s) / L := by
        filter_upwards [Ioi_mem_nhds hs'] with t ht using h4 t (le_of_lt ht)
      rw [e.deriv_eq, hg']
      exact hpos

/-- A differentiable function with positive derivative that fixes `0` and `1` is a bijection of
`[0, 1]`. -/
theorem bijOn_Icc_of_deriv_pos {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hd : ∀ s, 0 < deriv φ s)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : BijOn φ (Icc 0 1) (Icc 0 1) := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  refine ⟨fun s hs => ⟨?_, ?_⟩, hmono.injective.injOn, ?_⟩
  · rw [← h0]
    exact hmono.monotone hs.1
  · rw [← h1]
    exact hmono.monotone hs.2
  · have := intermediate_value_Icc (zero_le_one' ℝ) hφ.continuous.continuousOn
    rwa [h0, h1] at this

/-- A vertical end stays vertical under a change of parameter of `[0, 1]` that fixes the end. -/
theorem IsVerticalEnd.comp {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hm : MapsTo φ (Icc 0 1) (Icc 0 1)) (he : φ (level e) = level e) :
    IsVerticalEnd (fun s => γ (φ s)) (fun s => ν (φ s)) e top p v := by
  refine ⟨?_, ?_, ?_⟩
  · show γ (φ (level e)) = _
    rw [he]
    exact h.1
  · show ν (φ (level e)) = _
    rw [he]
    exact h.2.1
  have ht : Tendsto φ (𝓝[Icc 0 1] (level e)) (𝓝[Icc 0 1] (level e)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (hφ.continuousAt (x := level e)).tendsto
      rw [he] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using hm hs
  filter_upwards [ht.eventually h.2.2] with s hs
  show (γ (φ s)).1 = p.1 ∧ (γ (φ s)).2.1 = p.2 ∧ ν (φ s) = ν (φ (level e))
  rw [he]
  exact hs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Assembly

variable {A D : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

/-- The ribbons of the diagram of an assembly have parametrisations in which, near every
unmatched base of a piece and also beyond that base, the ribbon through the base is the piece
with its own parameter, and likewise for the framings. -/
theorem exists_reparam : ∃ Q : T.diagram.Reparam, ∀ z, T.M.mate z = z →
    ∀ᶠ t in 𝓝 (0 : ℝ),
      Q.strand (T.endMap z).1 (fromEnd (T.endMap z).2 t) = T.curve z.1 (fromEnd z.2 t) ∧
        Q.framing (T.endMap z).1 (fromEnd (T.endMap z).2 t) = T.frame z.1 (fromEnd z.2 t) := by
  have key : ∀ r : Fin (Nat.card T.M.Chain), ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ s, 0 < deriv φ s) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (T.M.IsPath (T.chain r) → (∀ s, s ≤ 1 / 3 → φ s = s / (T.M.len (T.chain r) : ℝ)) ∧
        ∀ s, 2 / 3 ≤ s → φ s = 1 - (1 - s) / (T.M.len (T.chain r) : ℝ)) ∧
      (¬T.M.IsPath (T.chain r) → φ = id) := by
    intro r
    by_cases hp : T.M.IsPath (T.chain r)
    · obtain ⟨φ, h1, h2, h3, h4⟩ := exists_contDiff_slope_ends
        (L := (T.M.len (T.chain r) : ℝ)) (by exact_mod_cast T.M.len_pos (T.chain r))
      refine ⟨φ, h1, h2, ?_, ?_, fun _ => ⟨h3, h4⟩, fun h => absurd hp h⟩
      · rw [h3 0 (by norm_num), zero_div]
      · rw [h4 1 (by norm_num), sub_self, zero_div, sub_zero]
    · exact ⟨id, contDiff_id, fun s => by rw [deriv_id]; exact one_pos, rfl, rfl,
        fun h => absurd h hp, fun _ => rfl⟩
  choose φ hφ hd h0 h1 hpath hann using key
  have hφd : ∀ r, Differentiable ℝ (φ r) := fun r => (hφ r).differentiable (by simp)
  have hbij : ∀ r, BijOn (φ r) (Icc 0 1) (Icc 0 1) := fun r =>
    bijOn_Icc_of_deriv_pos (hφd r) (hd r) (h0 r) (h1 r)
  have hlev : ∀ r (e : Bool), φ r (level e) = level e := by
    intro r e
    cases e
    · exact h0 r
    · exact h1 r
  refine ⟨
    { strand := fun r s => T.strand r (φ r s)
      framing := fun r s => T.framing r (φ r s)
      φ := φ
      strand_contDiff := fun r => (T.diagram.strand_contDiff r).comp (hφ r)
      framing_contDiff := fun r => (T.diagram.framing_contDiff r).comp (hφ r)
      bijOn := hbij
      φ_zero := h0
      φ_one := h1
      strand_eq := fun _ _ _ => rfl
      framing_eq := fun _ _ _ => rfl
      deriv_eq := fun r s _ => ⟨deriv (φ r) s, hd r s, by
        have h2 : HasDerivAt (T.strand r) (deriv (T.strand r) (φ r s)) (φ r s) :=
          (((T.diagram.strand_contDiff r).differentiable (by simp)) _).hasDerivAt
        exact (h2.scomp s (hφd r s).hasDerivAt).deriv⟩
      periodic := fun r hr => by
        have e : φ r = id := hann r ((T.annular_iff r).1 hr)
        simp only [e, id]
        exact T.diagram.annular_periodic r hr
      vertical := fun b _ top p v hv =>
        hv.comp (hφd b.1).continuous (hbij b.1).mapsTo (hlev b.1 b.2) }, ?_⟩
  intro z hz
  have hc : T.chain (T.endMap z).1 = T.M.chainOf z := T.chain_idx _
  have hLpos := T.M.len_pos (T.M.chainOf z)
  have hLr : (0 : ℝ) < (T.M.len (T.M.chainOf z) : ℝ) := by exact_mod_cast hLpos
  have hp : T.M.IsPath (T.chain (T.endMap z).1) := by
    rw [hc]
    exact T.M.isPath_of_mate_eq hz
  obtain ⟨hp0, hp1⟩ := hpath _ hp
  rw [hc] at hp0 hp1
  have hφe : ∀ᶠ t in 𝓝 (0 : ℝ), φ (T.endMap z).1 (fromEnd (T.endMap z).2 t) =
      fromEnd (T.endMap z).2 (t / (T.M.len (T.M.chainOf z) : ℝ)) := by
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / 3 := by
      have : Metric.ball (0 : ℝ) (1 / 3) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
      filter_upwards [this] with t ht
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    filter_upwards [h3] with t ht
    rw [abs_lt] at ht
    cases he : (T.endMap z).2
    · have e1 : fromEnd false t = -t := by simp [fromEnd, level, outward]
      rw [e1, hp0 _ (by linarith)]
      simp only [fromEnd, level, outward, Bool.false_eq_true, if_false]
      ring
    · have e1 : fromEnd true t = 1 + t := by simp [fromEnd, level, outward]
      rw [e1, hp1 _ (by linarith)]
      simp only [fromEnd, level, outward, if_true]
      ring
  have ht : Tendsto (fun t : ℝ => fromEnd (T.endMap z).2 (t / (T.M.len (T.M.chainOf z) : ℝ)))
      (𝓝 0) (𝓝 (level (T.endMap z).2)) := by
    have hcont : Continuous fun t : ℝ =>
        fromEnd (T.endMap z).2 (t / (T.M.len (T.M.chainOf z) : ℝ)) :=
      (continuous_fromEnd _).comp (continuous_id.div_const _)
    have := hcont.continuousAt (x := 0)
    rwa [ContinuousAt, zero_div, fromEnd_zero] at this
  filter_upwards [hφe, ht.eventually (T.strand_eventually_eq hz)] with t ht1 ht2
  have e : T.endPar z (fromEnd (T.endMap z).2 (t / (T.M.len (T.M.chainOf z) : ℝ))) =
      fromEnd z.2 t := by
    rw [endPar, toEnd_fromEnd, mul_div_cancel₀ _ hLr.ne']
  show T.strand (T.endMap z).1 (φ (T.endMap z).1 (fromEnd (T.endMap z).2 t)) = _ ∧
    T.framing (T.endMap z).1 (φ (T.endMap z).1 (fromEnd (T.endMap z).2 t)) = _
  rw [ht1, ht2.1, ht2.2, e]
  exact ⟨rfl, rfl⟩

end Assembly

end RibbonGraphB
