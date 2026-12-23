/-
The trajectories through a plug that run from a zero to a zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OrbitCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# Lines through a plug

If a current vanishes on the trajectories that leave the plug, and it has a positive multiplicity in
the middle of the plug, then the trajectory runs from a zero of a curve `a` to a zero of a curve
`b`, or it is the short orbit.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsLine`: lines from zero to zero.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_isLine`: lines with a multiplicity.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.isOrbit_short`: the short orbit.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {Λ : (M → Fin 3 → ℝ) → ℝ}
  {γ : ℝ → M} {p : S} {i j : Fin g} {q : S × ℝ}

/-- The trajectory `γ` of `G` is the line of the point `p` through the plug, from the zero of the
curve `a i` to that of the curve `b j`. The integral of the one-form is that of `F` up to `μ`. -/
structure IsLine (F : PlugField o ι a b c thin T L) (G : ExactField o) (μ : ℝ) (p : S)
    (i j : Fin g) (γ : ℝ → M) : Prop where
  isTrajectory : G.IsTrajectory γ
  apply_zero : γ 0 = F.page (p, 3 / 2)
  mem_lower : p ∈ range (a i)
  mem_upper : p ∈ range (b j)
  tendsto_atBot : Tendsto γ atBot (𝓝 (F.lower i 0))
  tendsto_atTop : Tendsto γ atTop (𝓝 (F.upper j 0))
  abs_integral_sub_le : |(∫ t, G.density (γ t)) - F.lineLength p| ≤ μ
  notMem_outside (t : ℝ) : γ t ∉ F.outside
  eq_of_mem_range (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (5 / 4) (7 / 4))
    (h : F.page q ∈ range γ) : q.1 = p

theorem page_mem_middle (F : PlugField o ι a b c thin T L) (hq : q ∈ F.page.source)
    (ht : q.2 ∈ Ioo (5 / 4 : ℝ) (7 / 4)) : F.page q ∈ F.middle := .inl (.inl ⟨q, ⟨hq, ht⟩, rfl⟩)

theorem winding_page_ne_zero (F : PlugField o ι a b c thin T L) (hq : q ∈ F.page.source) :
    F.winding (F.page q) ≠ 0 := by
  rw [F.winding_page q hq]
  exact exp_ne_zero _

theorem winding_ne_zero_of_mem_outside (F : PlugField o ι a b c thin T L) {x : M}
    (hx : x ∈ F.outside) : F.winding x ≠ 0 := by
  obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
  rw [F.winding_back q (by
    rw [F.back_source]
    exact ⟨⟨by linarith [hq.1], hq.2⟩, fun h => absurd hq.1 h.not_gt⟩)]
  exact exp_ne_zero _

namespace IsVariant

variable (h : F.IsVariant A G E μ)
include h

theorem notMem {x : M} (hx : x ∈ F.middle) : x ∉ A := fun hA => disjoint_left.1 h.disjoint hA hx

theorem field_ne_zero {x : M} (hx : x ∈ F.middle) : G.field x ≠ 0 := fun h0 => by
  simpa [h0] using (h.eventually_eq hx).self_of_nhds.2.2.2

/-- The lines near the short orbit. -/
theorem isTrajectory_turn {w : ℂ} (hw : ‖w‖ ≤ F.short.radius / 2) :
    G.IsTrajectory fun t => F.short (F.turn (w, t)) := fun t => by
  have hw' : ‖w‖ < F.short.radius := by linarith [F.short.radius_pos]
  have h1 : F.short (F.turn (w, t)) ∉ A :=
    h.notMem (.inr ⟨_, by simpa [F.norm_turn] using hw, rfl⟩)
  have h2 := (F.isLocalDiffeomorphAt_turn (q := (w, t)) hw').contMDiffAt.mdifferentiableAt (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun s : ℝ => (w, s)) t
    ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) := ((hasFDerivAt_const w t).prodMk
      (hasFDerivAt_id t)).hasMFDerivAt
  refine (h2.hasMFDerivAt.comp t h3).congr_mfderiv (ContinuousLinearMap.ext_ring
    ((F.mfderiv_turn (q := (w, t)) hw').trans ?_))
  rw [← h.field_eq h1, ← h.vector_eq h1]
  exact (one_smul ℝ _).symm

/-- The lines through the middle of the plug. -/
theorem apply_add_eq_page [T2Space M] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (hγ : G.IsTrajectory γ) {s t t' : ℝ}
    (hp : p ≠ c.symm 0) (ht : t ∈ Ioo (5 / 4 : ℝ) (7 / 4)) (ht' : t' ∈ Ioo (5 / 4 : ℝ) (7 / 4))
    (h0 : γ s = F.page (p, t)) : γ (s + (t' - t)) = F.page (p, t') := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hs (r : ℝ) (hr : r ∈ Ioo (5 / 4 : ℝ) (7 / 4)) : (p, r) ∈ F.page.source :=
    mem_page_source_of_mem_Ioo hp ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h1 : IsMIntegralCurveOn (fun r => F.page (p, r)) (fun x => G.vector (G.field x) x)
      (Ioo (5 / 4) (7 / 4)) := fun r hr => by
    have h2 := (F.isSmoothChart_page.contMDiffOn.contMDiffAt
      (F.page.open_source.mem_nhds (hs r hr))).mdifferentiableAt (by simp)
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p, s)) r
      ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) := (hasMFDerivAt_const p r).prodMk (hasMFDerivAt_id r)
    have h4 : F.page (p, r) ∉ A := h.notMem (F.page_mem_middle (hs r hr) hr)
    refine (h2.hasMFDerivAt.comp r h3).hasMFDerivWithinAt.congr_mfderiv
      (ContinuousLinearMap.ext_ring
        ((h.isProductAt_page (p, r) (hs r hr) hr).mfderiv_apply.trans ?_))
    rw [← h.field_eq h4, ← h.vector_eq h4]
    exact (one_smul ℝ _).symm
  have h2 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht
    (G.contMDiff_vector.of_le (by norm_num)) (IsMIntegralCurve.isMIntegralCurveOn
      (hγ.comp_add (s - t)) _) h1 (by simpa)
  exact (congrArg γ (by ring)).trans (h2 ht')

variable [T2Space M]

/-- A line from zero to zero meets the middle of the plug in one point of the surface. -/
theorem page_mem_range_iff [IsManifold 𝓘(ℝ, ℂ) ∞ S] (hγ : F.IsLine G μ p i j γ) (hp : p ≠ c.symm 0)
    (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (5 / 4 : ℝ) (7 / 4)) :
    F.page q ∈ range γ ↔ q.1 = p :=
  ⟨hγ.eq_of_mem_range q hq ht, fun h1 => ⟨_, (h.apply_add_eq_page hγ.isTrajectory hp (by norm_num)
    ht hγ.apply_zero).trans (by rw [← h1])⟩⟩

/-- A trajectory that meets the tube about the short orbit stays there. -/
theorem exists_eq_turn (hγ : G.IsTrajectory γ) {s : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ F.short.radius / 2)
    (hs : γ s = F.short p) : ∃ w r, ‖w‖ = ‖p.2‖ ∧ ∀ t, γ t = F.short (F.turn (w, t + r)) := by
  obtain ⟨q, rfl⟩ := F.turnDiffeomorph.surjective p
  have h1 : ‖(F.turn q).2‖ = ‖q.1‖ := F.norm_turn q
  refine ⟨q.1, q.2 - s, h1.symm, fun t => ?_⟩
  have h2 := hγ.eq_of_eq (h.isTrajectory_turn (h1 ▸ hp)) (s := s) (s' := q.2) hs (t - s)
  rw [sub_add_cancel] at h2
  rw [h2]
  congr 3
  ring

/-- **The short orbit** is a closed orbit. -/
theorem isOrbit_short : G.IsOrbit (Ioc 0 1) fun t => F.short (t, 0) := by
  have hr := F.short.radius_pos
  refine ExactField.IsTrajectory.isOrbit_Ioc
    (by simpa [turn] using h.isTrajectory_turn (w := 0) (by simpa using (half_pos hr).le))
    (h.field_ne_zero (.inr ⟨_, by simpa using (half_pos hr).le, rfl⟩)) one_pos fun s t => ?_
  simpa [F.short_period] using F.short.eq_iff (s, 0) (t, 0) (by simpa) (by simpa)

/-- A line from zero to zero does not meet the tube about the short orbit. -/
theorem short_notMem_range (hγ : F.IsLine G μ p i j γ) {q : ℝ × ℂ}
    (hq : ‖q.2‖ ≤ F.short.radius / 2) : F.short q ∉ range γ := fun ⟨t, ht⟩ => by
  obtain ⟨w, r, hw, h1⟩ := h.exists_eq_turn hγ.isTrajectory hq ht
  have h2 (t : ℝ) : G.field (γ t) ⬝ᵥ G.field (γ t) = 1 := by
    rw [h1 t]
    exact (h.eventually_eq
      (.inr ⟨_, by simpa [F.norm_turn, hw] using hq, rfl⟩)).self_of_nhds.2.2.2
  have h3 : Continuous fun x => G.field x ⬝ᵥ G.field x :=
    G.contMDiff.continuous.dotProduct G.contMDiff.continuous
  have h4 := tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h2 t).symm)
    ((h3.tendsto _).comp hγ.tendsto_atTop)
  simp [(h.isSimpleZero_upper j).1] at h4

/-- **A trajectory with a positive multiplicity** in the middle of the plug is a line from zero to
zero, if the multiplicities outside the plug are zero. -/
theorem exists_isLine [CompactSpace M] (hΛ : G.IsInvariant Λ)
    (hb : ∀ x ∈ F.outside, G.HasMultiplicity Λ 0 x) (hp : p ≠ c.symm 0) {m : ℕ} (hm0 : m ≠ 0)
    (hpm : G.HasMultiplicity Λ m (F.page (p, 3 / 2))) : ∃ i j γ, F.IsLine G μ p i j γ := by
  obtain ⟨γ, hγ, h0⟩ := G.exists_isTrajectory (F.page (p, 3 / 2))
  have ht : ((p, 3 / 2) : S × ℝ).2 ∈ Ioo (5 / 4 : ℝ) (7 / 4) := by norm_num
  have hs : (p, 3 / 2) ∈ F.page.source := mem_page_source_of_mem_Ioo hp (by norm_num)
  have hx0 := h.field_ne_zero (F.page_mem_middle hs ht)
  have h1 (t : ℝ) : γ t ∉ F.outside := fun h1 => hm0 <| hpm.eq
    (h0 ▸ hΛ.vanishesAt_apply hγ (hb _ h1).vanishesAt 0).hasMultiplicity_zero hx0
  have h2 (t : ℝ) : F.winding (γ t) ≠ 0 := fun h2 => by
    obtain ⟨r, hr⟩ := (F.winding_eq_zero_iff _).1 h2
    have h3 := hγ.eq_of_eq h.isOrbit_short.isTrajectory hr (-t)
    rw [neg_add_cancel, h0] at h3
    exact F.winding_page_ne_zero hs ((F.winding_eq_zero_iff _).2 ⟨_, h3⟩)
  obtain ⟨i, j, p', hp', h3, h4, h5, h6, h7⟩ := h.exists_mem_range γ hγ (h0 ▸ hx0) h1 h2
  obtain rfl : p = p' := h4 (p, 3 / 2) hs ht ⟨0, h0⟩
  exact ⟨i, j, γ, hγ, h0, hp'.1, hp'.2, h5, h6, h7, h1, h4⟩

end IsVariant

end SeibergWitten.HeegaardPlug.PlugField
