import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Counting the points that a local homeomorphism sends to each point

The count of the points of a Borel set over each point is measurable, its integral does not
depend on the set of representatives of an equivariant group action, and the hyperbolic measure
of a non-empty open set is positive.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal MatrixGroups

namespace Canon.UpperHalfSpace3

/-- A non-empty open set of hyperbolic space has positive volume. -/
theorem hyperbolicMeasure_pos_of_isOpen {U : Set UpperHalfSpace3} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < hyperbolicMeasure U := by
  obtain ⟨x, hx⟩ := hne
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hcov : ∀ y : UpperHalfSpace3, ∃ g : SL(2, ℂ), y ∈ toIsometryEquiv g ⁻¹' U := by
    intro y
    obtain ⟨a, ha⟩ := exists_smul_eq_default y
    obtain ⟨b, hb⟩ := exists_smul_eq_default x
    refine ⟨b⁻¹ * a, ?_⟩
    show (b⁻¹ * a) • y ∈ U
    rwa [mul_smul, ha, ← hb, inv_smul_smul]
  choose g hg using hcov
  obtain ⟨c, hc, hcu⟩ := TopologicalSpace.countable_cover_nhds
    fun y => (hU.preimage (toIsometryEquiv (g y)).continuous).mem_nhds (hg y)
  have h : hyperbolicMeasure (⋃ y ∈ c, toIsometryEquiv (g y) ⁻¹' U) = 0 :=
    (measure_biUnion_null_iff hc).2 fun y _ =>
      (measurePreserving_isometryEquiv _).measure_preimage hU.measurableSet.nullMeasurableSet
        |>.trans h0
  rw [hcu] at h
  exact ENNReal.zero_ne_top (h.symm.trans
    (top_le_iff.1 (hyperbolicMeasure_strip.symm.le.trans (measure_mono (subset_univ _)))))

variable {f : UpperHalfSpace3 → UpperHalfSpace3}

/-- The number of points of `A` over each point. -/
def fiberCount (f : UpperHalfSpace3 → UpperHalfSpace3) (A : Set UpperHalfSpace3)
    (y : UpperHalfSpace3) : ℝ≥0∞ :=
  (A ∩ f ⁻¹' {y}).encard

theorem fiberCount_ne_zero_iff {A : Set UpperHalfSpace3} {y : UpperHalfSpace3} :
    fiberCount f A y ≠ 0 ↔ y ∈ f '' A := by
  simp [fiberCount, ← nonempty_iff_ne_empty, Set.Nonempty]

theorem fiberCount_of_injective (hf : Function.Injective f) (A : Set UpperHalfSpace3) :
    fiberCount f A = (f '' A).indicator 1 := by
  funext y
  by_cases hy : y ∈ f '' A
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [indicator_of_mem (mem_image_of_mem f hx), fiberCount,
      show A ∩ f ⁻¹' {f x} = {x} by ext z; simp [hf.eq_iff]; rintro rfl; exact hx]
    simp
  · rw [indicator_of_notMem hy]
    by_contra h
    exact hy (fiberCount_ne_zero_iff.1 h)

/-- A count split along a countable partition of the set. -/
theorem fiberCount_eq_tsum {κ : Type*} {A : Set UpperHalfSpace3} {B : κ → Set UpperHalfSpace3}
    (hA : ∀ x, x ∈ A ↔ ∃ k, x ∈ B k) (hB : ∀ x j k, x ∈ B j → x ∈ B k → j = k)
    (y : UpperHalfSpace3) : fiberCount f A y = ∑' k, fiberCount f (B k) y := by
  simp only [fiberCount, ← ENNReal.tsum_set_one]
  rw [← ENNReal.tsum_sigma' fun _ : Σ k, (B k ∩ f ⁻¹' {y} : Set UpperHalfSpace3) => (1 : ℝ≥0∞)]
  refine (Equiv.tsum_eq (Equiv.ofBijective
    (fun p : Σ k, (B k ∩ f ⁻¹' {y} : Set UpperHalfSpace3) =>
      (⟨p.2.1, (hA _).2 ⟨p.1, p.2.2.1⟩, p.2.2.2⟩ : (A ∩ f ⁻¹' {y} : Set UpperHalfSpace3)))
    ⟨?_, ?_⟩) fun _ => (1 : ℝ≥0∞)).symm
  · rintro ⟨j, x, hx⟩ ⟨k, x', hx'⟩ h
    obtain rfl : x = x' := congrArg Subtype.val h
    obtain rfl := hB x j k hx.1 hx'.1
    rfl
  · rintro ⟨x, hx, hy⟩
    obtain ⟨k, hk⟩ := (hA x).1 hx
    exact ⟨⟨k, x, hk, hy⟩, rfl⟩

/-- The count over a Borel set is measurable. -/
theorem measurable_fiberCount (hf : IsLocalHomeomorph f) {A : Set UpperHalfSpace3}
    (hA : MeasurableSet A) : Measurable (fiberCount f A) := by
  classical
  choose e hxe hfe using hf
  obtain ⟨c, hc, hcu⟩ := TopologicalSpace.countable_cover_nhds
    fun x => (e x).open_source.mem_nhds (hxe x)
  have hne : c.Nonempty := by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simp [eq_comm (a := (∅ : Set UpperHalfSpace3))] at hcu
    · exact hne
  obtain ⟨g, rfl⟩ := hc.exists_eq_range hne
  set V : ℕ → Set UpperHalfSpace3 := fun n => (e (g n)).source with hV
  have hex : ∀ x, ∃ n, x ∈ V n := fun x => by
    obtain ⟨_, ⟨n, rfl⟩, hx⟩ := mem_iUnion₂.1 (hcu ▸ mem_univ x)
    exact ⟨n, hx⟩
  set B : ℕ → Set UpperHalfSpace3 := fun n => A ∩ disjointed V n with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun i => (e (g i)).open_source.measurableSet) n)
  have hsplit : fiberCount f A = fun y => ∑' n, fiberCount f (B n) y := funext fun y =>
    fiberCount_eq_tsum
      (fun x => ⟨fun hx => by
        obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_disjointed (f := V)).ge (mem_iUnion.2 (hex x)))
        exact ⟨n, hx, hn⟩, fun ⟨_, hx⟩ => hx.1⟩)
      (fun x j k hj hk => (disjoint_disjointed V).eq (not_disjoint_iff.2 ⟨x, hj.2, hk.2⟩)) y
  rw [hsplit]
  refine Measurable.tsum fun n => ?_
  have hsub : B n ⊆ (e (g n)).source := fun x hx => disjointed_subset V n hx.2
  have hcount : fiberCount f (B n) = (e (g n) '' B n).indicator 1 := by
    funext y
    have himg : f '' B n = e (g n) '' B n := by rw [hfe]
    by_cases hy : y ∈ e (g n) '' B n
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [indicator_of_mem (mem_image_of_mem _ hx), fiberCount,
        show B n ∩ f ⁻¹' {e (g n) x} = {x} from ?_]
      · simp
      · refine Subset.antisymm (fun z ⟨hz, hzx⟩ => (e (g n)).injOn (hsub hz) (hsub hx) ?_)
          (singleton_subset_iff.2 ⟨hx, congrFun (hfe (g n)) x⟩)
        exact (congrFun (hfe (g n)) z).symm.trans hzx
    · rw [indicator_of_notMem hy]
      by_contra h
      exact hy (himg ▸ fiberCount_ne_zero_iff.1 h)
  rw [hcount]
  refine measurable_one.indicator ?_
  rw [(e (g n)).image_eq_target_inter_inv_preimage hsub]
  have h : Measurable ((e (g n)).target.domRestrict (e (g n)).symm) :=
    (continuousOn_iff_continuous_domRestrict.1 (e (g n)).continuousOn_symm).measurable
  have := (MeasurableEmbedding.subtype_coe
    (e (g n)).open_target.measurableSet).measurableSet_image.2
    (h (hBm n))
  convert this using 1
  ext y
  simp [Set.domRestrict, and_comm]

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A set that every orbit meets once serves as well as any other for the integral of the count. -/
theorem lintegral_fiberCount_eq [Countable Γ] (hf : IsLocalHomeomorph f)
    (ρ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (hρ : ∀ γ p, f (γ • p) = ρ γ (f p))
    {s t : Set UpperHalfSpace3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs' : ∀ p, ∃! γ : Γ, γ • p ∈ s) (ht' : ∀ p, ∃! γ : Γ, γ • p ∈ t) :
    ∫⁻ y, fiberCount f s y ∂hyperbolicMeasure = ∫⁻ y, fiberCount f t y ∂hyperbolicMeasure := by
  have hm : ∀ γ : Γ, MeasurableSet (s ∩ (fun p => γ • p) ⁻¹' t) := fun γ =>
    hs.inter (ht.preimage (measurable_const_smul γ))
  have h1 : ∀ y, fiberCount f s y = ∑' γ : Γ, fiberCount f (s ∩ (fun p => γ • p) ⁻¹' t) y :=
    fun y => fiberCount_eq_tsum (B := fun γ : Γ => s ∩ (fun p => γ • p) ⁻¹' t)
      (fun x => ⟨fun hx => (ht' x).exists.elim fun γ hγ => ⟨γ, hx, hγ⟩, fun ⟨_, hx⟩ => hx.1⟩)
      (fun x j k hj hk => (ht' x).unique hj.2 hk.2) y
  have h2 : ∀ y, fiberCount f t y =
      ∑' γ : Γ, fiberCount f (s ∩ (fun p => γ • p) ⁻¹' t) ((ρ γ).symm y) := by
    intro y
    rw [fiberCount_eq_tsum (B := fun γ : Γ => (fun p => γ⁻¹ • p) ⁻¹' (s ∩ (fun p => γ • p) ⁻¹' t))]
    · refine tsum_congr fun γ => ?_
      simp only [fiberCount, ← ENNReal.tsum_set_one]
      refine (Equiv.tsum_eq (Equiv.subtypeEquiv (MulAction.toPerm γ) fun x => ?_)
        fun _ => (1 : ℝ≥0∞)).symm
      simp only [MulAction.toPerm_apply, mem_inter_iff, mem_preimage, mem_singleton_iff,
        inv_smul_smul, hρ]
      exact and_congr Iff.rfl (IsometryEquiv.eq_symm_apply _)
    · intro x
      constructor
      · intro hx
        obtain ⟨γ, hγ⟩ := (hs' x).exists
        exact ⟨γ⁻¹, by simpa [inv_inv] using hγ, by simpa using hx⟩
      · rintro ⟨γ, -, hx⟩
        simpa using hx
    · intro x j k hj hk
      exact inv_injective ((hs' x).unique hj.1 hk.1)
  simp_rw [h1, h2]
  rw [lintegral_tsum fun γ => (measurable_fiberCount hf (hm γ)).aemeasurable,
    lintegral_tsum (f := fun γ y => fiberCount f (s ∩ (fun p => γ • p) ⁻¹' t) ((ρ γ).symm y))
      fun γ => ((measurable_fiberCount hf (hm γ)).comp
        (ρ γ).symm.continuous.measurable).aemeasurable]
  exact tsum_congr fun γ =>
    ((measurePreserving_isometryEquiv (ρ γ).symm).lintegral_comp
      (measurable_fiberCount hf (hm γ))).symm

/-- The integral of the count over a set that meets every orbit is positive. -/
theorem lintegral_fiberCount_ne_zero [Countable Γ] (hf : IsLocalHomeomorph f)
    (ρ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (hρ : ∀ γ p, f (γ • p) = ρ γ (f p))
    {s : Set UpperHalfSpace3} (hs : MeasurableSet s) (hs' : ∀ p, ∃! γ : Γ, γ • p ∈ s) :
    ∫⁻ y, fiberCount f s y ∂hyperbolicMeasure ≠ 0 := by
  intro h0
  rw [lintegral_eq_zero_iff (measurable_fiberCount hf hs)] at h0
  have hnull : hyperbolicMeasure (f '' s) = 0 :=
    measure_mono_null (fun y hy => fiberCount_ne_zero_iff.2 hy) (ae_iff.1 h0)
  have hrange : range f ⊆ ⋃ γ : Γ, (ρ γ) ⁻¹' (f '' s) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨γ, hγ⟩ := (hs' x).exists
    exact mem_iUnion.2 ⟨γ, γ • x, hγ, hρ γ x⟩
  refine (hyperbolicMeasure_pos_of_isOpen hf.isOpenMap.isOpen_range
    ⟨f default, mem_range_self _⟩).ne' (measure_mono_null hrange (measure_iUnion_null fun γ => ?_))
  exact (measurePreserving_isometryEquiv _).measure_preimage
    (NullMeasurableSet.of_null hnull) |>.trans hnull

end Canon.UpperHalfSpace3
