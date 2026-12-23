/-
Pushing a thin pillar of the dented thickened surface onto the handle.
-/
import Canon.Lemmas.Skein.Relative.CocorePush.Equiv

/-!
# Thin pillars

Let `D` be a smooth embedding of the plane in a surface `F`, let `Skein.Dent.outer D` be the
complement of the open disc times `[0, 1]` in the thickened surface `F × [0, 1]` and
`Skein.Dent.dented D` its union with the handle `D (closed unit disc) × [3/4, 1]`.

For a closed disc of radius `r` about `c` inside the open unit disc the *pillar*
`Skein.Dent.pillar D c r` is the part `D (closed disc) × [3/4, 1]` of the handle over it.  The
radial push `Skein.CocorePush.pushMap D w τ` away from the point `w = (1 - r)⁻¹ c`, with the
parameter `τ = 1 - r`, carries this thin pillar exactly onto the handle, and the rest of the
dented thickened surface into `Dent.outer D`: a radial scaling about `w` by the factor `1 / r`
maps the disc of radius `r` about `c = τ w` onto the unit disc.  Hence:

* `Skein.isRelLink_image_pushMap_of_disjoint_pillar`: the push carries every relative framed
  link of the dented thickened surface that misses the thin pillar to a relative framed link of
  `Dent.outer D`;
* `Skein.relBandIsotopic_image_pushMap_of_disjoint_pillar`: the link and its image are joined
  by an isotopy of bands in the complement of the cocore over every point of the thin disc.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Dent

variable {F : Type*}

/-- The pillar over the closed disc of radius `r` about `c`: the part
`D (closed disc) × [3/4, 1]` of the thickened surface `F × [0, 1]`.  The pillar over the closed
unit disc is the handle of the dent. -/
def pillar (D : EuclideanSpace ℝ (Fin 2) → F) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (F × unitInterval) :=
  (D '' Metric.closedBall c r) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}

/-- A pillar is closed. -/
theorem isClosed_pillar [TopologicalSpace F] [T2Space F] {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Continuous D) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : IsClosed (pillar D c r) :=
  ((isCompact_closedBall c r).image hD).isClosed.prod
    (isClosed_le continuous_const continuous_subtype_val)

/-- The cocore over a point of the disc of a pillar lies in the pillar. -/
theorem cocore_subset_pillar (D : EuclideanSpace ℝ (Fin 2) → F)
    {c q : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hq : q ∈ Metric.closedBall c r) :
    cocore D q ⊆ pillar D c r :=
  fun _ hx => ⟨⟨q, hq, hx.1.symm⟩, hx.2⟩

end Dent

namespace CocorePush

/-! ### The radial push is a scaling near its centre -/

section Plane

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- On the ball of radius `2` the shrinking map is the multiplication by `1 - τ`. -/
theorem shrink_of_norm_le (τ : ℝ) {x : P} (hx : ‖x‖ ≤ 2) : shrink τ x = (1 - τ) • x := by
  have h : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
  rw [shrink, shrinkFactor_of_le τ h]

/-- The radial push away from a point `w` of the closed unit ball is, on the preimage of the
closed unit ball, the scaling about `w` by the factor `(1 - τ)⁻¹`: it sends `v` to
`(1 - τ)⁻¹ • (v - τ • w)` as soon as this point, or the image of `v`, has norm at most `1`. -/
theorem pushPlane_eq_smul_sub {w : P} (hw : ‖w‖ ≤ 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {v : P}
    (h : ‖v - τ • w‖ ≤ 1 - τ ∨ ‖pushPlane w τ v‖ ≤ 1) :
    pushPlane w τ v = (1 - τ)⁻¹ • (v - τ • w) := by
  have hpos : 0 < 1 - τ := sub_pos.2 hτ.2
  have key : ∀ u : P, ‖u‖ ≤ 1 → pullPlane w τ u = τ • w + (1 - τ) • u := by
    intro u hu
    have h2 : ‖u - w‖ ≤ 2 := (norm_sub_le u w).trans (by linarith)
    rw [pullPlane, shrink_of_norm_le τ h2]
    module
  rcases h with h | h
  · have hu : ‖(1 - τ)⁻¹ • (v - τ • w)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one]
      exact h
    have h3 := key _ hu
    rw [smul_inv_smul₀ hpos.ne', add_sub_cancel] at h3
    have h4 := pushPlane_pullPlane w hτ ((1 - τ)⁻¹ • (v - τ • w))
    rwa [h3] at h4
  · have h3 := key _ h
    rw [pullPlane_pushPlane w hτ] at h3
    rw [sub_eq_of_eq_add' h3, inv_smul_smul₀ hpos.ne']

/-- The radial push away from `w` with the parameter `τ` carries the closed ball of radius
`1 - τ` about `τ • w`, and nothing else, into the closed unit ball. -/
theorem norm_pushPlane_le_one_iff {w : P} (hw : ‖w‖ ≤ 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (v : P) : ‖pushPlane w τ v‖ ≤ 1 ↔ ‖v - τ • w‖ ≤ 1 - τ := by
  have hpos : 0 < 1 - τ := sub_pos.2 hτ.2
  constructor
  · intro h
    rw [pushPlane_eq_smul_sub hw hτ (Or.inr h), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one] at h
    exact h
  · intro h
    rw [pushPlane_eq_smul_sub hw hτ (Or.inl h), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one]
    exact h

end Plane

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F} {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

/-! ### The push of a thin pillar -/

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The push away from the cocore over `D w` with the parameter `τ` carries the pillar of radius
`1 - τ` about `τ • w` into the handle. -/
theorem pushMap_mem_pillar_of_mem_pillar (hD : Injective D) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {x : F × unitInterval}
    (hx : x ∈ Dent.pillar D (τ • w) (1 - τ)) : pushMap D w τ x ∈ Dent.pillar D 0 1 := by
  obtain ⟨⟨v, hv, hvx⟩, ht⟩ := hx
  have hx' : x = (D v, x.2) := Prod.ext hvx.symm rfl
  have ht' : 3 / 4 ≤ (x.2 : ℝ) := ht
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  rw [hx', pushMap_apply hD, heightCut_of_ge ht', mul_one]
  exact ⟨⟨_, mem_closedBall_zero_iff.2 ((norm_pushPlane_le_one_iff hw hτ v).2 hv), rfl⟩, ht⟩

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The push away from the cocore over `D w` with the parameter `τ` carries the points of the
dented thickened surface outside the pillar of radius `1 - τ` about `τ • w` into the complement
of the open disc times `[0, 1]`. -/
theorem pushMap_mem_outer_of_notMem_pillar (hD : Injective D) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {x : F × unitInterval} (hx : x ∈ Dent.dented D)
    (hxp : x ∉ Dent.pillar D (τ • w) (1 - τ)) : pushMap D w τ x ∈ Dent.outer D := by
  by_cases hout : x.1 ∈ D '' Metric.ball 0 1
  · have hout' := hout
    obtain ⟨v, -, hv⟩ := hout'
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    have ht : 3 / 4 ≤ (x.2 : ℝ) := by
      rcases Dent.mem_dent_iff.1 hx with h | h
      · exact absurd hout h
      · exact h
    have hvw : ¬ ‖pushPlane w τ v‖ ≤ 1 := by
      intro hcon
      refine hxp ⟨⟨v, ?_, hv⟩, ht⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_pushPlane_le_one_iff hw.le hτ v).1 hcon
    rw [hx', pushMap_apply hD, heightCut_of_ge ht, mul_one]
    exact ⟨(Dent.notMem_image_ball_iff hD).2 (not_le.1 hvw).le, mem_univ _⟩
  · exact pushMap_mem_outer hD hw hτ ⟨hout, mem_univ _⟩

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- A push away from the cocore over a point `D w` of a disc carries no point outside the pillar
over the disc into the cocore over a point `D q` of the disc: the point which is pushed to `D q`
lies over the segment from `q` to `w`. -/
theorem pushMap_notMem_cocore_of_notMem_pillar (hD : Injective D) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {c q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hwc : w ∈ Metric.closedBall c r) (hq : q ∈ Metric.closedBall c r) (hq1 : ‖q‖ ≤ 1)
    {x : F × unitInterval} (hx : x ∉ Dent.pillar D c r) :
    pushMap D w τ x ∉ Dent.cocore D q := by
  intro hcon
  by_cases hr : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hr
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    rw [hx', pushMap_apply hD] at hcon
    have ht : 3 / 4 ≤ (x.2 : ℝ) := hcon.2
    have hvq : pushPlane w (τ * heightCut x.2) v = q := hD hcon.1
    rw [heightCut_of_ge ht, mul_one] at hvq
    have hpos : 0 < 1 - τ := sub_pos.2 hτ.2
    have h2 := pushPlane_eq_smul_sub hw hτ (v := v) (Or.inr (hvq ▸ hq1))
    rw [hvq] at h2
    have hv' : v = τ • w + (1 - τ) • q := by
      rw [h2, smul_inv_smul₀ hpos.ne', add_sub_cancel]
    refine hx ⟨⟨v, ?_, hv⟩, ht⟩
    rw [hv']
    exact convex_closedBall c r hwc hq hτ.1 hpos.le (by ring)
  · rw [pushMap_of_notMem w τ hr] at hcon
    exact hr ⟨q, hcon.1.symm⟩

end CocorePush

open CocorePush

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  [T2Space F] [IsManifold J ∞ F]
  {D : EuclideanSpace ℝ (Fin 2) → F} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {k : ℕ}
  {ξ : Fin k → ℝ → F × unitInterval}

/-! ### Links that miss a thin pillar -/

omit [TopologicalSpace F] [ChartedSpace H' F] [T2Space F] [IsManifold J ∞ F] in
/-- The centre and the parameter of the push that carries the pillar of radius `r` about `c`
onto the handle. -/
theorem pillar_push_param (hr : 0 < r) (hc : ‖c‖ + r < 1) :
    ‖(1 - r)⁻¹ • c‖ < 1 ∧ 1 - r ∈ Ioo (0 : ℝ) 1 ∧ (1 - r) • (1 - r)⁻¹ • c = c ∧
      1 - (1 - r) = r := by
  have h1 : 0 < 1 - r := by linarith [norm_nonneg c]
  refine ⟨?_, ⟨h1, by linarith⟩, smul_inv_smul₀ h1.ne' c, sub_sub_cancel 1 r⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_lt_iff₀ h1]
  linarith

/-- **Pushing off a thin pillar.**  Let the closed disc of radius `r` about `c` lie in the open
unit disc.  The radial push away from the point `(1 - r)⁻¹ c` with the parameter `1 - r` carries
every relative framed link of the dented thickened surface which misses the pillar over this
disc to a relative framed link of the complement of the open unit disc times `[0, 1]`. -/
theorem isRelLink_image_pushMap_of_disjoint_pillar (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hr : 0 < r)
    (hc : ‖c‖ + r < 1) (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8) {K : Set (F × unitInterval)}
    (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D) ξ K)
    (hd : Disjoint K (Dent.pillar D c r)) :
    Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.outer D) ξ
      (pushMap D ((1 - r)⁻¹ • c) (1 - r) '' K) := by
  obtain ⟨hw, hτ, hcw, hrr⟩ := pillar_push_param hr hc
  have hτ' : 1 - r ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  refine hK.regionPush (isRegionPush_pushMap hJ hD hw hτ' hξh
    (Dent.isClosed_pillar hD.contMDiff.continuous c r).isOpen_compl
    (fun x hx hxp => disjoint_left.1 hd hx hxp) fun x hx => ?_) hξ.2.2.2
  refine pushMap_mem_outer_of_notMem_pillar hD.isEmbedding.injective hw hτ' hx.1 ?_
  rw [hcw, hrr]
  exact hx.2

/-- **The isotopy off a thin pillar.**  Let the closed disc of radius `r` about `c` lie in the
open unit disc and let `K` be a relative framed link of the dented thickened surface which
misses the pillar over this disc.  Then `K` is joined to its image under the radial push away
from `(1 - r)⁻¹ c` with the parameter `1 - r`, a relative framed link of the complement of the
open unit disc times `[0, 1]`, by an isotopy of bands in the complement of the cocore over any
point `q` of the disc: the pushes with smaller parameters carry into this cocore only points
over the segment from `q` to the centre of the push, which lies in the disc. -/
theorem relBandIsotopic_image_pushMap_of_disjoint_pillar (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hr : 0 < r)
    (hc : ‖c‖ + r < 1) (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (Dent.outer D) ξ)
    (hξc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K : Set (F × unitInterval)} (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (Dent.dented D) ξ K)
    (hd : Disjoint K (Dent.pillar D c r)) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.closedBall c r) :
    Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (Dent.dented D \ Dent.cocore D q) ξ K
      (pushMap D ((1 - r)⁻¹ • c) (1 - r) '' K) := by
  obtain ⟨hw, hτ, hcw, hrr⟩ := pillar_push_param hr hc
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.contMDiff.continuous
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8 := fun i t ht => by
    linarith [(hξc i t ht).2]
  set w : EuclideanSpace ℝ (Fin 2) := (1 - r)⁻¹ • c with hwdef
  -- the centre of the push lies in the thin disc
  have hwc : w ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : w - c = r • w := by
      rw [← hcw]
      module
    rw [h1, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw.le
  have hq1 : ‖q‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have h1 : ‖q‖ ≤ ‖q - c‖ + ‖c‖ := by
      have h2 := norm_add_le (q - c) c
      rwa [sub_add_cancel] at h2
    linarith
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  have hθc : ∀ u : ℝ, (1 - r) * Real.smoothTransition u ∈ Icc (0 : ℝ) (1 - r) := fun u =>
    ⟨mul_nonneg hτ.1.le (Real.smoothTransition.nonneg u),
      mul_le_of_le_one_right hτ.1.le (Real.smoothTransition.le_one u)⟩
  have key := relBandIsotopic_pushMap_image hJ hD hξh
    (isFramedPoints_dent_diff_cocore hDc hinj q hξ hξc).2.2.2 (b := b) (a := a)
    (γ := fun _ => w) contDiff_const (fun _ => hw)
    (θ := fun u => (1 - r) * Real.smoothTransition u)
    (contDiff_const.mul Real.smoothTransition.contDiff) hτ.2 hθc
    fun u _ => ⟨Dent.dented D, hp, (Dent.pillar D c r)ᶜ,
      (Dent.isClosed_pillar hDc c r).isOpen_compl,
      fun x hx hxp => disjoint_left.1 hd hx hxp, fun x hx => by
        have hτu : (1 - r) * Real.smoothTransition u ∈ Ico (0 : ℝ) 1 :=
          ⟨(hθc u).1, (hθc u).2.trans_lt hτ.2⟩
        exact ⟨(pushMap_mem_diff_cocore hinj hw hτu
          ⟨hx.1, fun hxw => hx.2 (Dent.cocore_subset_pillar D hwc hxw)⟩).1,
          pushMap_notMem_cocore_of_notMem_pillar hinj hw.le hτu hwc hq hq1 hx.2⟩⟩
  have h0 : pushMap D w ((1 - r) * Real.smoothTransition 0) '' (bandSet b ∪ arcSet a) =
      bandSet b ∪ arcSet a := by
    rw [Real.smoothTransition.zero, mul_zero]
    exact (image_congr fun x _ => pushMap_zero hinj w x).trans (image_id' _)
  have h1 : (1 - r) * Real.smoothTransition 1 = 1 - r := by
    rw [Real.smoothTransition.one, mul_one]
  rw [h0, h1] at key
  exact key

end Skein
