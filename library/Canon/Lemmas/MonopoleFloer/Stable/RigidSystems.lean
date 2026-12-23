/-
Rigid systems persist for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Stable.LimitLines
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.MonopoleFloer.Stable.Starts

/-!
# Rigid systems persist

Let a rigid system of monopoles and flow lines be given, and monopoles which tend to these for small
changes of the perturbation.  In the end there are flow lines near the given ones which form a rigid
system with them: other flow lines of flow at most one would have a limit, which is one of the given
ones.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSystem.isIsolatedSystem`: the monopoles of a rigid
  system are isolated.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSystem.exists_eventually_isRigidSystem`: **rigid
  systems persist**.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten (contMDiff_direction)
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {G ι : Type*} {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  {lower upper : ι → G} {z : ι → ℝ → MonopoleFloer.Field D.Slice}
  (h : D.IsRigidSystem A x lower upper z)
include h

/-- The monopoles of a rigid system are isolated. -/
theorem IsRigidSystem.isIsolatedSystem : D.IsIsolatedSystem A x where
  isNondegenerate m := ⟨h.isMonopole m, h.isNondegenerate m⟩
  eq_of_gaugeField := h.eq_of_gaugeField
  exists_tendsToField := h.exists_tendsToField
  one_le_flow {m m' g y} hg hy hA hne := by
    by_contra hf
    obtain ⟨i, ⟨g₁, hg₁, s, h1⟩, -⟩ := h.existsUnique hg hy hA (by omega) hne
    obtain ⟨g₂, hg₂, hz, h2⟩ := h.isFlowLine i
    have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
    have hx (m : G) := (h.isMonopole m).smooth
    have hgx := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg₂ (hx (upper i))
    have h3 := (hz.shift (hx _) hgx s).gaugeField D.contMDiff_field D.field_ne_zero D.isTame
      (hx _) hgx hg₁
    rw [← funext h1] at h3
    refine hf ?_
    rw [hy.tendsto_atBot.eq h3.tendsto_atBot, hy.tendsto_atTop.eq h3.tendsto_atTop,
      flow_gaugeField_gaugeField hg₁ (hx _) hgx, h2]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  {x' : ℕ → G → MonopoleFloer.Field D.Slice}

section Monopoles

variable [Finite G] (hs : ∀ n m, IsSmoothField (x' n m))
  (hx : ∀ m k, Tendsto (fun n => fieldNorm D.frame k (x' n m - x m)) atTop (𝓝 0))
include hs hx

omit [CompleteSpace E] in
/-- Monopoles near those of a rigid system lie in different classes. -/
private theorem IsRigidSystem.eventually_eq_of_gaugeField : ∀ᶠ n in atTop, ∀ m m',
    ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g (x' n m) = x' n m' →
      m = m' := by
  have hxs (m : G) := (h.isMonopole m).smooth
  refine eventually_all.2 fun m => eventually_all.2 fun m' => ?_
  by_contra H
  have H := not_eventually.1 H
  push Not at H
  obtain ⟨g, hg, h1⟩ := exists_gaugeField_eq_of_forall_isNearPair (he := D.isLocalFrameOn)
    D.contMDiff_field D.field_ne_zero (hxs m) (hxs m') fun ρ hρ => by
      obtain ⟨n, ⟨g, hg, h1, -⟩, h2, h3⟩ := (H.and_eventually
        (((hx m 0).eventually_le_const (half_pos hρ)).and
          ((hx m' 0).eventually_le_const (half_pos hρ)))).exists
      exact (IsNearPair.trans (he := D.isLocalFrameOn) (y := x' n m) D.contMDiff_field
        D.field_ne_zero ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
          ⟨g, hg, by rwa [h1]⟩ (hs n m) (hxs m) (hxs m')).mono le_rfl (add_halves ρ).le
  obtain ⟨n, g', -, -, h2⟩ := H.exists
  exact h2 (h.eq_of_gaugeField hg h1)

include hε

/-- The functional falls by less than `A` between monopoles near those of a rigid system, if the
flow between them is one. -/
private theorem IsRigidSystem.eventually_functional_lt : ∀ᶠ n in atTop, ∀ m m',
    ∀ g ∈ gaugeGroup D.Slice, (D.change Q (ε n)).flow (x' n m)
      (gaugeField D.isLocalFrameOn D.field g (x' n m')) = 1 →
        (D.change Q (ε n)).functional (x' n m) <
          (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field g (x' n m')) + A := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hxs (m : G) := (h.isMonopole m).smooth
  refine eventually_all.2 fun m => eventually_all.2 fun m' => ?_
  -- the functional at the gauge transform if the flow is one
  have key (D' : SliceDatum) {x y : MonopoleFloer.Field D'.Slice} (hx : IsSmoothField x)
      (hy : IsSmoothField y) {g : D'.Slice → ℂ} (hg : g ∈ gaugeGroup D'.Slice)
      (h1 : D'.flow x (gaugeField D'.isLocalFrameOn D'.field g y) = 1) :
      D'.functional (gaugeField D'.isLocalFrameOn D'.field g y) =
        D'.functional y + 2 * Real.pi ^ 2 * (1 - D'.flow x y) := by
    have h2 := flow_add hx hy (isSmoothField_gaugeField (he := D'.isLocalFrameOn)
      (contMDiff_direction _ _ D'.contMDiff_field D'.field_ne_zero) hg hy)
    have h3 := flow_gaugeField hg hy
    rw [h1, ← eq_sub_iff_add_eq'] at h2
    rw [h2] at h3
    push_cast at h3
    linarith
  have h1 := (h.isIsolatedSystem.isNondegenerate m).eventually_flow_eq (Q := Q) hε
    (h.isIsolatedSystem.isNondegenerate m') (fun n => hs n m) (fun n => hs n m') (hx m) (hx m')
  have h2 := tendsto_functional_change_sub (Q := Q) hε (fun n => hs n m) (fun n => hs n m') (hxs m)
    (hxs m') (hx m) (hx m')
  have h3 (n : ℕ) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
      (h1 : (D.change Q (ε n)).flow (x' n m) (x' n m') = D.flow (x m) (x m'))
      (h3 : (D.change Q (ε n)).flow (x' n m)
        (gaugeField D.isLocalFrameOn D.field g (x' n m')) = 1) :
      (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field g (x' n m')) =
        (D.change Q (ε n)).functional (x' n m') +
          2 * Real.pi ^ 2 * (1 - D.flow (x m) (x m')) :=
    h1 ▸ key (D.change Q (ε n)) (hs n m) (hs n m') hg h3
  by_cases hA : -A - 2 * Real.pi ^ 2 * (1 - D.flow (x m) (x m')) <
    D.functional (x m') - D.functional (x m)
  · filter_upwards [h1, h2.eventually_const_lt hA] with n h1 h2 g hg h4
    linarith [h3 n hg h1 h4]
  · filter_upwards [h1] with n h1 g hg h4
    refine absurd ?_ hA
    have h5 := functional_perturb_gaugeField_sub (D := D) (isTame_add D.contMDiff_field
      D.field_ne_zero D.isTame (Q.isTame (ε n))) (hxs m') (hs n m') hg
    rw [h3 n hg h1 h4, add_sub_cancel_left] at h5
    have h6 := flow_gaugeField hg (hxs m')
    rw [← h5] at h6
    have h7 : D.flow (x m') (gaugeField D.isLocalFrameOn D.field g (x m')) =
        1 - D.flow (x m) (x m') := by
      exact_mod_cast mul_left_cancel₀ (by positivity) h6
    have h8 := flow_add (hxs m) (hxs m') (isSmoothField_gaugeField hn hg (hxs m'))
    linarith [h.functional_lt (m := m) (m' := m') hg (by omega)]

end Monopoles

section Lines

variable {z' : ℕ → ι → ℝ → MonopoleFloer.Field D.Slice}
  (hz : ∀ i, MonopoleFloer.TendsToPath D.isLocalFrameOn D.field
    (fun n t => blowUp D.frame (z' n i t)) fun t => blowUp D.frame (z i t))
include hz

omit [CompleteSpace E] in
/-- Flow lines near those of a rigid system lie in different classes. -/
private theorem IsRigidSystem.eventually_eq_of_forall [Finite ι]
    (hz' : ∀ᶠ n in atTop, ∀ i, ∃ a b, IsMonopole D.isLocalFrameOn D.field
      (D.change Q (ε n)).perturbation a ∧ IsFlowLine D.isLocalFrameOn D.field
        (D.change Q (ε n)).perturbation a b (z' n i)) :
    ∀ᶠ n in atTop, ∀ i j, ∀ g ∈ gaugeGroup D.Slice, ∀ s : ℝ,
      (∀ t, z' n i t = gaugeField D.isLocalFrameOn D.field g (z' n j (t + s))) → i = j := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have h0 (m : G) := (h.isMonopole m).spinor_ne_zero
  have hxg (m : G) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :=
    (h.isMonopole m).gaugeField hq hu0 hn hg
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_contra H
  obtain ⟨g, hg, hi, hf⟩ := h.isFlowLine i
  obtain ⟨g', hg', hj, -⟩ := h.isFlowLine j
  have hγ {i : ι} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
      (hi : IsFlowLine D.isLocalFrameOn D.field D.perturbation (x (lower i))
        (gaugeField D.isLocalFrameOn D.field g (x (upper i))) (z i)) :=
    isTrajectory_blowUp hu hu0 hq hi (h.isMonopole _) (hxg _ hg)
      (a := Quot.mk _ ⟨_, (h.isMonopole _).isCriticalPoint⟩)
      (b := Quot.mk _ ⟨_, (hxg _ hg).isCriticalPoint⟩) ⟨_, rfl⟩ ⟨_, rfl⟩
  obtain ⟨t₀, ht₀⟩ := exists_ne_of_flow_eq_one hi hf
  have hmove : ∃ t, z i t ≠ x (lower i) := by
    by_contra! h1
    exact ht₀ ((h1 t₀).trans (h1 0).symm)
  have h1 := (mem_orbit_of_tendsToPath (hγ hg' hj) (hγ hg hi) (hz'.mono fun n hn t => by
    obtain ⟨a, b, ha, hab⟩ := hn j
    exact (isConfiguration_blowUp D.isLocalFrameOn (isSmoothField_slice hab.smooth t)
      (hab.spinor_ne_zero hu hu0 (D.change Q (ε n)).isTame ha.spinor_ne_zero t)).1) (hz j)
        (hz i)).2 (fun hc => ht₀ ((isConstantModuloGauge_blowUp_iff hu hu0 hq hi (h0 _)).1 hc t₀))
          ((not_eventually.1 H).mono fun n hn => by
            push Not at hn
            obtain ⟨k, hk, s, hks, -⟩ := hn
            exact ⟨s, k, hk, funext fun t => by rw [hks t, blowUp_gaugeField hu0 hk]⟩)
  obtain ⟨s, k, hk, h2⟩ := (unparametrisedOrbit_blowUp_eq_iff hu hu0 hq hj (h0 _) hi (h0 _)).1
    (unparametrisedOrbit_eq hu0 h1).symm
  obtain ⟨n, hn⟩ := (not_eventually.1 H).exists
  refine hn fun _ _ _ _ => (h.existsUnique hg hi (h.functional_lt hg hf).le hf.le hmove).unique
    ⟨_, const_mem_gaugeGroup norm_one, 0, fun t => by rw [gaugeField_one, add_zero]⟩ ⟨k, hk, s, h2⟩

variable [Finite G]
  (hc : ∀ n c, IsCriticalPoint D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c →
    MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c)
  (hx' : ∀ n m, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m))
  (hx : ∀ m k, Tendsto (fun n => fieldNorm D.frame k (x' n m - x m)) atTop (𝓝 0))
include hε hc hx' hx

/-- Flow lines between monopoles near those of a rigid system are near its flow lines. -/
private theorem IsRigidSystem.eventually_exists
    (hz' : ∀ᶠ n in atTop, ∀ i, ∃ a b, (D.change Q (ε n)).IsNondegenerate a ∧
      (D.change Q (ε n)).IsNondegenerate b ∧ IsFlowLine D.isLocalFrameOn D.field
        (D.change Q (ε n)).perturbation a b (z' n i)) : ∀ᶠ n in atTop, ∀ m m' (g : D.Slice → ℂ)
    (y : ℝ → MonopoleFloer.Field D.Slice), g ∈ gaugeGroup D.Slice →
      IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m)
        (gaugeField D.isLocalFrameOn D.field g (x' n m')) y →
      (D.change Q (ε n)).functional (x' n m) ≤
        (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field g (x' n m')) + A →
      (D.change Q (ε n)).flow (x' n m) (gaugeField D.isLocalFrameOn D.field g (x' n m')) ≤ 1 →
      (∃ t, y t ≠ x' n m) → ∃ i, ∃ g' ∈ gaugeGroup D.Slice, ∃ s, ∀ t,
        y t = gaugeField D.isLocalFrameOn D.field g' (z' n i (t + s)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  refine eventually_all.2 fun m => eventually_all.2 fun m' => ?_
  by_contra H
  obtain ⟨φ, hφ, H⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  push Not at H
  choose g y hg hy hA h1 hne H using H
  obtain ⟨ψ, hψ, s, g₀, w, hg₀, hw, hwA, hw1, hlim⟩ := h.isIsolatedSystem.exists_tendsToPath
    (Q := Q) (hε.comp hφ.tendsto_atTop) (fun n => hx' (φ n))
    (fun m k => (hx m k).comp hφ.tendsto_atTop) hg hy hA h1 hne
  obtain ⟨t₀, ht₀⟩ := exists_ne_of_flow_eq_one hw hw1
  -- the limit is one of the flow lines of the system
  obtain ⟨i, ⟨k, hk, r, hi⟩, -⟩ := h.existsUnique hg₀ hw hwA hw1.le <| by
    by_contra! h2
    exact ht₀ ((h2 t₀).trans (h2 0).symm)
  obtain ⟨g₁, hg₁, hzi, hf⟩ := h.isFlowLine i
  have h2 := (hlim.of_mem_gaugeOrbit (δ := fun t => blowUp D.frame (z i (t + r))) hu0
    ⟨k, hk, funext fun t => by rw [hi t, blowUp_gaugeField hu0 hk]⟩).shift (-r)
  simp only [neg_add_cancel_right] at h2
  have hχ := hφ.comp hψ
  have hN (n : ℕ) (m : G) : (D.change Q (ε n)).IsNondegenerate (x' n m) :=
    ⟨hx' n m, hc n _ (hx' n m).isCriticalPoint⟩
  have h3 (n : ℕ) : ∃ a b, (D.change Q (ε (φ (ψ n)))).IsNondegenerate a ∧
      (D.change Q (ε (φ (ψ n)))).IsNondegenerate b ∧ IsFlowLine D.isLocalFrameOn D.field
        (D.change Q (ε (φ (ψ n)))).perturbation a b fun t => y (ψ n) (t + -r + s n) := by
    have h4 := (hN (φ (ψ n)) m').gaugeField (hg (ψ n))
    refine ⟨_, _, hN _ m, h4, ?_⟩
    simpa only [add_assoc] using (hy (ψ n)).shift (hx' _ m).smooth h4.1.smooth (-r + s n)
  obtain ⟨n, l, hl, σ, h4⟩ := (eventually_exists_gaugeField_eq (Q := Q)
    (hε.comp hχ.tendsto_atTop) (h.isIsolatedSystem.isNondegenerate (lower i))
    ((h.isIsolatedSystem.isNondegenerate (upper i)).gaugeField hg₁) hzi (h.isRegularWithin i) hf
    (z' := ![fun n => z' (φ (ψ n)) i, fun n t => y (ψ n) (t + -r + s n)])
    (Fin.forall_fin_two.2 ⟨(hz i).comp hχ, h2⟩) (Fin.forall_fin_two.2
      ⟨(hχ.tendsto_atTop.eventually hz').mono fun n hn => hn i, .of_forall h3⟩)).exists
  obtain ⟨t, ht⟩ := H (ψ n) i l hl (r - s n + σ)
  have h5 : y (ψ n) (t + (r - s n) + -r + s n) = _ := h4 (t + (r - s n))
  rw [show t + (r - s n) + -r + s n = t by ring, add_assoc t] at h5
  exact ht h5

end Lines

include hε

/-- **Rigid systems persist**, near monopoles for all small changes of the perturbation. -/
theorem IsRigidSystem.exists_eventually_isRigidSystem [Finite G] [Finite ι]
    (hc : ∀ n c, IsCriticalPoint D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c →
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c)
    (hx' : ∀ n m, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m))
    (hx : ∀ m k, Tendsto (fun n => fieldNorm D.frame k (x' n m - x m)) atTop (𝓝 0)) :
    ∃ z' : ℕ → ι → ℝ → MonopoleFloer.Field D.Slice,
      (∀ i, MonopoleFloer.TendsToPath D.isLocalFrameOn D.field
        (fun n t => blowUp D.frame (z' n i t)) fun t => blowUp D.frame (z i t)) ∧
      ∀ᶠ n in atTop, (D.change Q (ε n)).IsRigidSystem A (x' n) lower upper (z' n) := by
  have hN (n : ℕ) (m : G) : (D.change Q (ε n)).IsNondegenerate (x' n m) :=
    ⟨hx' n m, hc n _ (hx' n m).isCriticalPoint⟩
  have hM := h.isIsolatedSystem
  choose g hg hz hf using h.isFlowLine
  choose z' hz' h1 using fun i => exists_tendsToPath_between (Q := Q) hε hc
    (hM.isNondegenerate (lower i)) (hM.isNondegenerate (upper i))
    (fun n => (hx' n (lower i)).toIsStationary) (fun n => (hx' n (upper i)).toIsStationary)
    (hx _) (hx _) (hg i) (hz i) (h.isRegularWithin i) (hf i)
  have h1 := eventually_all.2 h1
  have h2 : ∀ᶠ n in atTop, ∀ i, ∃ a b, (D.change Q (ε n)).IsNondegenerate a ∧
      (D.change Q (ε n)).IsNondegenerate b ∧ IsFlowLine D.isLocalFrameOn D.field
        (D.change Q (ε n)).perturbation a b (z' i n) := h1.mono fun n h i =>
    let ⟨g', hg', h2, _⟩ := (h i).2
    ⟨_, _, hN n _, (hN n _).gaugeField hg', h2⟩
  refine ⟨fun n i => z' i n, hz', ?_⟩
  filter_upwards [h1, h.eventually_eq_of_gaugeField (fun n m => (hx' n m).smooth) hx,
    h.eventually_functional_lt (Q := Q) hε (fun n m => (hx' n m).smooth) hx,
    hM.eventually_exists_tendsToField (Q := Q) hε hc hx' hx,
    h.eventually_exists (Q := Q) hε (z' := fun n i => z' i n) hz' hc hx' hx h2,
    h.eventually_eq_of_forall (Q := Q) (ε := ε) (z' := fun n i => z' i n) hz' (h2.mono fun n h i =>
      let ⟨a, b, ha, _, hab⟩ := h i
      ⟨a, b, ha.1, hab⟩)] with n h1 h2 h3 h4 h5 h6
  exact {
    isMonopole := hx' n
    isNondegenerate := fun m => (hN n m).2
    eq_of_gaugeField := fun hg => h2 _ _ _ hg
    functional_lt := fun hg => h3 _ _ _ hg
    isFlowLine := fun i => (h1 i).2
    isRegularWithin := fun i => (h1 i).1
    exists_tendsToField := fun hy hy' => h4 _ _ hy hy'
    existsUnique := fun {m m' g y} hg hy hA hf hne => by
      obtain ⟨i, k, hk, s, hi⟩ := h5 m m' g y hg hy hA hf hne
      refine ⟨i, ⟨k, hk, s, hi⟩, fun j ⟨l, hl, r, hj⟩ => ?_⟩
      have hl' := inv_mem_gaugeGroup hl
      refine h6 j i _ (mul_mem_gaugeGroup hk hl') (-r + s) fun t => ?_
      have h7 := (hj (t + -r)).symm.trans (hi (t + -r))
      rw [neg_add_cancel_right] at h7
      rw [← gaugeField_gaugeField D.field_ne_zero hl' hk, ← add_assoc, ← h7,
        gaugeField_inv_gaugeField D.field_ne_zero hl] }

end FurtherProofs.MonopoleKnot.SliceDatum
