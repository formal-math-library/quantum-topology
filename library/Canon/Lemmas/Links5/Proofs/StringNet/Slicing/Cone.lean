/-
Maps of convex plates that are linear on the segments from a point inside.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.PlaneDiscTheorem

/-!
# The cone over the boundary values of a map of plates

Every point of a compact convex plate lies on a segment from a given point inside to the frontier.
The boundary values of a map of convex plates extend linearly on these segments. The extension is a
map of plates again: it differs from the given one by a map that fixes the frontier, and such a map
preserves the orientation.

## Main results

* `Links5.StringNet.IsPlateMap.of_eqOn_frontier`: the orientation is determined by the boundary
  values.
* `Links5.StringNet.exists_coneExtension`: the extension that is linear on the segments.
-/

open Set Filter Function Topology

noncomputable section

namespace Links5.StringNet

/-! ### Maps with the same boundary values -/

section Frontier

variable {A B : Set ℂ}

/-- An injective continuous map of a compact plate into itself that fixes the frontier extends by
the identity to a homeomorphism of the plane. -/
theorem exists_homeomorph_of_fix_frontier (hA : IsCompact A) {k : ℂ → ℂ} (hc : ContinuousOn k A)
    (hi : InjOn k A) (hm : MapsTo k A A) (hf : ∀ z ∈ frontier A, k z = z) :
    ∃ K : ℂ ≃ₜ ℂ, EqOn K k A ∧ ∀ z ∉ A, K z = z := by
  classical
  have hfix : ∀ z ∉ A, A.piecewise k id z = z := fun z hz => piecewise_eq_of_notMem _ _ _ hz
  have hKc : Continuous (A.piecewise k id) :=
    continuous_piecewise hf (by rwa [hA.isClosed.closure_eq]) continuous_id.continuousOn
  have hKi : Injective (A.piecewise k id) := (injective_piecewise_iff _).2
    ⟨hi, injective_id.injOn, fun x hx y hy e => hy (show id y ∈ A from e ▸ hm hx)⟩
  have hb := Canon.bijective_of_fix_off_compact hKc hKi hA hfix
  exact ⟨IsHomeomorph.homeomorph (A.piecewise k id) ⟨hKc, fun V hV =>
    Canon.isOpen_image_of_continuousOn_injOn hV hKc.continuousOn hb.1.injOn, hb⟩,
    fun z hz => piecewise_eq_of_mem _ _ _ hz, hfix⟩

/-- A homeomorphism of a compact plate onto itself that fixes the frontier preserves the
orientation. -/
theorem IsPlateMap.of_fix_frontier (hA : IsCompact A) {k : ℂ → ℂ} (hc : ContinuousOn k A)
    (hi : InjOn k A) (hk : k '' A = A) (hf : ∀ z ∈ frontier A, k z = z) : IsPlateMap k A A := by
  obtain ⟨K, hK, hKA⟩ := exists_homeomorph_of_fix_frontier hA hc hi (mapsTo_iff_image_subset.2 hk.le)
    hf
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall 0
  refine ⟨hc, hi, hk, fun z hz => ?_⟩
  refine (Canon.isPlaneOrientationPreservingAt_of_fix_off_compact K (r := r) (fun w hw => hKA w
    fun h => hw.not_ge (mem_closedBall_zero_iff.1 (hr h))) z).congr ?_
  exact hK.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hz)

/-- A homeomorphism of plates with the boundary values of one that preserves the orientation does so
itself. -/
theorem IsPlateMap.of_eqOn_frontier (hA : IsCompact A) {F F₀ : ℂ → ℂ} (h₀ : IsPlateMap F₀ A B)
    (hc : ContinuousOn F A) (hi : InjOn F A) (hB : F '' A = B) (he : EqOn F F₀ (frontier A)) :
    IsPlateMap F A B := by
  have hg : ContinuousOn (invFunOn F₀ A) B :=
    h₀.image_eq ▸ Jordan.continuousOn_invFunOn hA h₀.continuousOn h₀.injOn
  have hm : MapsTo F A B := mapsTo_iff_image_subset.2 hB.le
  have hr : ∀ w ∈ B, F₀ (invFunOn F₀ A w) = w := fun w hw => invFunOn_eq (h₀.image_eq.ge hw)
  have hk : IsPlateMap (invFunOn F₀ A ∘ F) A A := by
    refine .of_fix_frontier hA (hg.comp hc hm) (fun z hz w hw e => hi hz hw ?_) ?_ fun z hz => ?_
    · rw [← hr _ (hm hz), ← hr _ (hm hw)]
      exact congrArg F₀ e
    · rw [image_comp, hB, ← h₀.image_eq, h₀.injOn.leftInvOn_invFunOn.image_image]
    · rw [comp_apply, he hz]
      exact h₀.injOn.leftInvOn_invFunOn (hA.isClosed.frontier_subset hz)
  exact (h₀.comp hk).congr fun z hz => (hr _ (hm hz)).symm

end Frontier

/-! ### Segments from a point inside -/

section Cone

variable {A : Set ℂ} {a : ℂ}

/-- The place of `z` on the segment from `a` to the frontier of `A`. -/
def coneHeight (A : Set ℂ) (a z : ℂ) : ℝ := gauge ((a + ·) ⁻¹' A) (z - a)

/-- The end on the frontier of `A` of the segment from `a` through `z`. -/
def coneEnd (A : Set ℂ) (a z : ℂ) : ℂ := a + (coneHeight A a z)⁻¹ • (z - a)

/-- The plate, moved so that the point inside is at the origin. -/
theorem preimage_add_mem_nhds (ha : a ∈ interior A) : (a + ·) ⁻¹' A ∈ 𝓝 (0 : ℂ) :=
  (continuous_const_add a).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.1 ha)

theorem coneHeight_nonneg (A : Set ℂ) (a z : ℂ) : 0 ≤ coneHeight A a z := gauge_nonneg _

theorem coneHeight_self (A : Set ℂ) (a : ℂ) : coneHeight A a a = 0 := by
  simp [coneHeight]

theorem continuous_coneHeight (hA : Convex ℝ A) (ha : a ∈ interior A) :
    Continuous (coneHeight A a) :=
  (continuous_gauge (hA.translate_preimage_right a) (preimage_add_mem_nhds ha)).comp
    (continuous_sub_right a)

theorem coneHeight_eq_zero (hA : IsCompact A) (ha : a ∈ interior A) {z : ℂ} :
    coneHeight A a z = 0 ↔ z = a := by
  have hc : IsCompact ((a + ·) ⁻¹' A) := (Homeomorph.addLeft a).isCompact_preimage.2 hA
  rw [coneHeight, gauge_eq_zero (absorbent_nhds_zero (preimage_add_mem_nhds ha))
    ((NormedSpace.isVonNBounded_iff ℝ).2 hc.isBounded), sub_eq_zero]

theorem coneHeight_le_one_iff (hA : IsCompact A) (hA' : Convex ℝ A) (ha : a ∈ interior A) {z : ℂ} :
    coneHeight A a z ≤ 1 ↔ z ∈ A := by
  rw [coneHeight, gauge_le_one_iff_mem_closure (hA'.translate_preimage_right a)
    (preimage_add_mem_nhds ha), (hA.isClosed.preimage (continuous_const_add a)).closure_eq]
  simp

theorem coneHeight_eq_one_iff (hA' : Convex ℝ A) (ha : a ∈ interior A) {z : ℂ} :
    coneHeight A a z = 1 ↔ z ∈ frontier A := by
  rw [coneHeight, gauge_eq_one_iff_mem_frontier (hA'.translate_preimage_right a)
    (preimage_add_mem_nhds ha)]
  change z - a ∈ frontier (Homeomorph.addLeft a ⁻¹' A) ↔ _
  rw [← Homeomorph.preimage_frontier]
  simp

theorem coneHeight_add_smul (A : Set ℂ) (a p : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    coneHeight A a (a + t • (p - a)) = t * coneHeight A a p := by
  rw [coneHeight, add_sub_cancel_left, gauge_smul_of_nonneg ht, smul_eq_mul, coneHeight]

theorem coneEnd_mem (hA : IsCompact A) (hA' : Convex ℝ A) (ha : a ∈ interior A) {z : ℂ}
    (hz : z ≠ a) : coneEnd A a z ∈ frontier A := by
  rw [← coneHeight_eq_one_iff hA' ha, coneEnd,
    coneHeight_add_smul _ _ _ (inv_nonneg.2 (coneHeight_nonneg _ _ _)),
    inv_mul_cancel₀ (mt (coneHeight_eq_zero hA ha).1 hz)]

theorem add_smul_coneEnd (hA : IsCompact A) (ha : a ∈ interior A) (z : ℂ) :
    a + coneHeight A a z • (coneEnd A a z - a) = z := by
  rcases eq_or_ne z a with rfl | hz
  · simp [coneHeight_self]
  · rw [coneEnd, add_sub_cancel_left, smul_inv_smul₀ (mt (coneHeight_eq_zero hA ha).1 hz),
      add_sub_cancel]

theorem coneEnd_add_smul (hA' : Convex ℝ A) (ha : a ∈ interior A) {p : ℂ} (hp : p ∈ frontier A)
    {t : ℝ} (ht : 0 < t) : coneEnd A a (a + t • (p - a)) = p := by
  rw [coneEnd, coneHeight_add_smul _ _ _ ht.le, (coneHeight_eq_one_iff hA' ha).2 hp, mul_one,
    add_sub_cancel_left, inv_smul_smul₀ ht.ne', add_sub_cancel]

end Cone

/-! ### The extension -/

/-- **The cone over boundary values.** The boundary values of a map of convex plates extend so that
the segments from a point `a` inside go linearly to those from `b`. -/
theorem exists_coneExtension {A B : Set ℂ} (hA : IsCompact A) (hA' : Convex ℝ A) (hB : IsCompact B)
    (hB' : Convex ℝ B) {F₀ : ℂ → ℂ} (h₀ : IsPlateMap F₀ A B) {a b : ℂ} (ha : a ∈ interior A)
    (hb : b ∈ interior B) : ∃ F : ℂ → ℂ, IsPlateMap F A B ∧ EqOn F F₀ (frontier A) ∧
      ∀ p ∈ frontier A, ∀ t ∈ Icc (0 : ℝ) 1,
        F ((1 - t : ℝ) * a + (t : ℝ) * p) = (1 - t : ℝ) * b + (t : ℝ) * F₀ p := by
  set F : ℂ → ℂ := fun z => b + coneHeight A a z • (F₀ (coneEnd A a z) - b) with hF
  have hfr : ∀ p ∈ frontier A, F₀ p ∈ frontier B := fun p hp =>
    (h₀.mem_frontier_iff hA (hA.isClosed.frontier_subset hp)).2 hp
  have hFt : ∀ p ∈ frontier A, ∀ t : ℝ, 0 ≤ t → F (a + t • (p - a)) = b + t • (F₀ p - b) := by
    intro p hp t ht
    rcases ht.eq_or_lt with rfl | ht
    · simp [hF, coneHeight_self]
    · simp only [hF]
      rw [coneEnd_add_smul hA' ha hp ht, coneHeight_add_smul _ _ _ ht.le,
        (coneHeight_eq_one_iff hA' ha).2 hp, mul_one]
  have hFe : EqOn F F₀ (frontier A) := fun p hp => by
    simpa using hFt p hp 1 zero_le_one
  have hh : ∀ z, coneHeight B b (F z) = coneHeight A a z := fun z => by
    rcases eq_or_ne z a with rfl | hz
    · simp [hF, coneHeight_self]
    · simp only [hF]
      rw [coneHeight_add_smul _ _ _ (coneHeight_nonneg _ _ _),
        (coneHeight_eq_one_iff hB' hb).2 (hfr _ (coneEnd_mem hA hA' ha hz)), mul_one]
  have hi : InjOn F A := by
    intro z _ w _ e
    have e' : coneHeight A a z = coneHeight A a w := by rw [← hh, ← hh, e]
    rcases eq_or_ne w a with rfl | hw
    · rwa [coneHeight_self, coneHeight_eq_zero hA ha] at e'
    have hw' := mt (coneHeight_eq_zero hA ha).1 hw
    have hz : z ≠ a := fun h => hw' (by rw [← e', h, coneHeight_self])
    simp only [hF, e', add_right_inj, smul_right_inj hw', sub_left_inj] at e
    have := h₀.injOn (hA.isClosed.frontier_subset (coneEnd_mem hA hA' ha hz))
      (hA.isClosed.frontier_subset (coneEnd_mem hA hA' ha hw)) e
    rw [← add_smul_coneEnd hA ha z, ← add_smul_coneEnd hA ha w, this, e']
  have hs : F '' A = B := by
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [← coneHeight_le_one_iff hB hB' hb, hh]
      exact (coneHeight_le_one_iff hA hA' ha).2 hz
    · rcases eq_or_ne w b with rfl | hwb
      · exact ⟨a, interior_subset ha, by simp [hF, coneHeight_self]⟩
      · have hq := coneEnd_mem hB hB' hb hwb
        obtain ⟨p, hp, hpq⟩ := h₀.image_eq.ge (hB.isClosed.frontier_subset hq)
        have hp' : p ∈ frontier A := (h₀.mem_frontier_iff hA hp).1 (hpq ▸ hq)
        refine ⟨a + coneHeight B b w • (p - a), ?_, ?_⟩
        · rw [← coneHeight_le_one_iff hA hA' ha, coneHeight_add_smul _ _ _ (coneHeight_nonneg _ _ _),
            (coneHeight_eq_one_iff hA' ha).2 hp', mul_one]
          exact (coneHeight_le_one_iff hB hB' hb).2 hw
        · rw [hFt p hp' _ (coneHeight_nonneg _ _ _), hpq, add_smul_coneEnd hB hb]
  have hc : ContinuousOn F A := by
    have hg := continuous_coneHeight hA' ha
    intro z hz
    rcases eq_or_ne z a with rfl | hza
    · obtain ⟨M, hM⟩ := hB.isBounded.subset_closedBall b
      refine (tendsto_iff_norm_sub_tendsto_zero.2 ?_).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun w => coneHeight A z w * M) (𝓝 z) (𝓝 0) := by
        simpa [coneHeight_self] using (hg.tendsto z).mul_const M
      refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) h1
      have h2 : F z = b := by simp [hF, coneHeight_self]
      rw [h2]
      simp only [hF, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (coneHeight_nonneg _ _ _)]
      rcases eq_or_ne w z with rfl | hw
      · simp [coneHeight_self]
      · refine mul_le_mul_of_nonneg_left ?_ (coneHeight_nonneg _ _ _)
        exact mem_closedBall_iff_norm.1 (hM (hB.isClosed.frontier_subset
          (hfr _ (coneEnd_mem hA hA' ha hw))))
    · have hz0 := mt (coneHeight_eq_zero hA ha).1 hza
      have he : ContinuousAt (coneEnd A a) z := continuousAt_const.add
        ((hg.continuousAt.inv₀ hz0).smul (continuousAt_id.sub continuousAt_const))
      have h1 : ContinuousAt (fun w => F₀ (coneEnd A a w)) z := by
        have h2 := (h₀.continuousOn.mono hA.isClosed.frontier_subset) _ (coneEnd_mem hA hA' ha hza)
        refine (h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨he, ?_⟩) :)
        filter_upwards [isOpen_ne.mem_nhds hza] with w hw using coneEnd_mem hA hA' ha hw
      exact (continuousAt_const.add
        (hg.continuousAt.smul (h1.sub continuousAt_const))).continuousWithinAt
  refine ⟨F, h₀.of_eqOn_frontier hA hc hi hs hFe, hFe, fun p hp t ht => ?_⟩
  have e : ∀ x y : ℂ, ((1 - t : ℝ) : ℂ) * x + (t : ℝ) * y = x + t • (y - x) := fun x y => by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [e, e]
  exact hFt p hp t ht.1

end Links5.StringNet

end
