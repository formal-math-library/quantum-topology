/-
Tests for null segments.
-/
import Canon.Lemmas.MarkedSurface.Limacon
import Canon.Lemmas.MarkedSurface.NullSegment
import Canon.Lemmas.MarkedSurface.SimpleLoops
import Canon.Lemmas.FurtherNotions.Bracelet.TautLoop
import Canon.MarkedSurface.NullSegment

/-!
# Tests for `MarkedSurface.HasNoNullSegment`

* In the plane every closed curve is a singular disc.  A generic loop without double points has no
  null segment exactly when it does not contract.
* In the plane without the origin the limaçon `z + c z²`, `|z| = 1`, has a crossing if `c > 1/2`.
  For `c < 1` its small loop is a singular monogon, while the curve itself does not contract.  For
  `c > 1` both its loops go round the origin and it has no null segment.
* The unit circle run through twice is no diagram, though it neither contracts nor crosses itself.
* The crossings of a diagram of one loop are the points that it passes twice, and its image is a
  curve diagram.
* The loop of a smooth curve diagram is a diagram, without null segments if it is taut.
* A generic loop of a surface has no null segment exactly when no piece of it, of at most one turn,
  that ends where it starts contracts: crossings are the only points to which it returns.
-/

namespace MarkedSurface.NullSegmentSanity

open Set Topology MarkedSurface.Limacon
open scoped Manifold ContDiff

/-- In the plane every closed curve has a null segment: it is a singular disc. -/
theorem not_hasNoNullSegment_plane (α : C(AddCircle (1 : ℝ), ℂ)) : ¬ HasNoNullSegment α :=
  fun h => h.2.1 ((id_nullhomotopic ℂ).comp_left α)

/-- **Example of a singular monogon.**  For `1/2 < c < 1` the limaçon has a null segment in the
plane without the origin, its small loop, though the curve itself does not contract. -/
theorem hasSingularMonogon_limaconOff {c : ℝ} (h0 : 0 < c) (hc : 1 / 2 < c) (hc1 : c < 1) :
    HasSingularMonogon (limaconOff h0 hc1.ne) ∧ ¬ HasNoNullSegment (limaconOff h0 hc1.ne) ∧
      ¬ (limaconOff h0 hc1.ne).Nullhomotopic := by
  have h : HasSingularMonogon (limaconOff h0 hc1.ne) := exists_smallLoop h0 hc hc1
  exact ⟨h, fun h1 => h1.2.2 h, not_nullhomotopic_limaconOff h0 hc1⟩

/-- **Example of a strongly positive curve with a crossing.**  For `c > 1` the limaçon has no null
segment in the plane without the origin. -/
theorem hasNoNullSegment_limaconOff {c : ℝ} (h0 : 0 < c) (hc : 1 < c) :
    HasNoNullSegment (limaconOff h0 hc.ne') ∧
      ∃ p, IsCrossing ∅ (range (limaconOff h0 hc.ne')) p := by
  obtain ⟨h1, h2⟩ := not_nullhomotopic_piece h0 hc
  have hc' : 1 / 2 < c := by linarith
  obtain ⟨s, -, -, -, h3, h4⟩ := exists_limacon_eq hc'
  refine ⟨⟨exists_chart_limaconOff h0 hc.ne' hc', h1, ?_⟩, _,
    isCrossing_limaconOff h0 hc.ne' hc' h4 h3⟩
  rintro ⟨s, t, ⟨hst, hts⟩, -, β, hβn, hβ⟩
  exact h2 s t hst hts β hβ hβn

/-- A closed curve that runs twice through another one is no diagram. -/
theorem not_hasNoNullSegment_double {X : Type*} [TopologicalSpace X]
    (α : C(AddCircle (1 : ℝ), X)) :
    ¬ HasNoNullSegment (α.comp ⟨fun θ => (2 : ℕ) • θ, by fun_prop⟩) := fun h => by
  have h0 : (2 : ℕ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [AddCircle.coe_period]
  have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h => by
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      ⟨by norm_num, by norm_num⟩).1 h
    norm_num at this
  obtain ⟨e, h2, h3⟩ := h.1 0
  obtain ⟨r, ⟨h4, h5⟩, hr⟩ := (((h2.and (h3 _ h1 (congrArg α (h0.trans (smul_zero _).symm)))
    ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℝ)))).exists
  have h6 := h4.2
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_add, smul_zero, h0] at h5 h6
  exact hr (by simpa using (congrArg Complex.im (h6.symm.trans h5)).symm)

/-- The crossings of a diagram of one loop are the points that it passes twice. -/
theorem isCrossing_iff {X : Type*} [TopologicalSpace X] [T2Space X] {α : C(AddCircle (1 : ℝ), X)}
    (hα : IsTransverseLoop α) (s : AddCircle (1 : ℝ)) :
    IsCrossing ∅ (range α) (α s) ↔ ∃ t ≠ s, α t = α s := by
  refine ⟨fun h => ?_, fun ⟨t, hts, ht⟩ => isCrossing_of_exists_chart hα hts ht⟩
  by_contra! hs
  exact not_isCrossing_of_planarAt_line (planarAt_line_of_exists_chart hα
    fun t ht => by_contra fun hts => hs t hts ht) h

/-- A diagram of one loop passes no point three times. -/
theorem ncard_preimage_le_two {X : Type*} [TopologicalSpace X] {α : C(AddCircle (1 : ℝ), X)}
    (hα : IsTransverseLoop α) (p : X) : (α ⁻¹' {p}).ncard ≤ 2 := by
  by_contra! h
  obtain ⟨r, s, t, hr, hs, ht, h1, h2, h3⟩ :=
    (two_lt_ncard_iff (finite_of_ncard_pos (by omega))).1 h
  rcases eq_or_eq_of_exists_chart hα (hr.trans hs.symm) (hs.trans ht.symm) with h | h | h
  exacts [h1 h, h3 h, h2 h]

/-- The image of a diagram of one loop is a curve diagram. -/
theorem isCurveDiagram_range {X : Type*} [TopologicalSpace X] [T2Space X]
    {α : C(AddCircle (1 : ℝ), X)} (hα : IsTransverseLoop α) : IsCurveDiagram ∅ (range α) where
  isCompact := isCompact_range α.continuous
  unmarked := by
    rintro _ ⟨s, rfl⟩ -
    by_cases hs : ∀ t, α t = α s → t = s
    · exact Or.inl (planarAt_line_of_exists_chart hα hs)
    · push Not at hs
      obtain ⟨t, ht, hts⟩ := hs
      exact Or.inr ((isCrossing_iff hα s).2 ⟨t, hts, ht⟩).2.2
  marked p _ hp := absurd hp (notMem_empty p)
  finite_marked := by simp

section Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A generic loop in an open part of the interior of a surface has no null segment exactly when no
piece of it, of at most one turn, that ends where it starts contracts. -/
theorem hasNoNullSegment_iff_generic {U : Set S} (hU : IsOpen U) (hUi : U ⊆ (𝓡∂ 2).interior S)
    {α : C(AddCircle (1 : ℝ), U)}
    (hα : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α)) :
    HasNoNullSegment α ↔ ∀ s t : ℝ, s < t → t ≤ s + 1 → ∀ P : Path (α s) (α s),
      (∀ u : unitInterval, P u = α ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))) →
        ¬ P.Homotopic (Path.refl (α s)) :=
  hasNoNullSegment_iff_of_isGenericLoop hU hUi hα

omit [T2Space S] in
/-- A generic loop without double points has no null segment exactly when it does not contract. -/
theorem hasNoNullSegment_iff_of_injective {U : Set S} (hU : IsOpen U)
    (hUi : U ⊆ (𝓡∂ 2).interior S) {α : C(AddCircle (1 : ℝ), U)}
    (hα : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α))
    (hi : Function.Injective α) : HasNoNullSegment α ↔ ¬ α.Nullhomotopic := by
  refine (and_iff_right (isTransverseLoop_of_isGenericLoop hU hUi hα)).trans (and_iff_left ?_)
  rintro ⟨s, t, ⟨hst, hts⟩, -, β, -, hβ⟩
  exact FundamentalGroup.not_injective_of_piece hst hts hβ hi

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {M : Finset S}
  {D : CurveDiagram (𝓡∂ 2) S M} (j : Fin D.nL)
  (α : C(AddCircle (1 : ℝ), ((𝓡∂ 2).interior S \ (M : Set S) : Set S)))
  (hα : ∀ r : ℝ, (α r : S) = D.path (.inr j) r)
include hα

/-- **The loops of smooth curve diagrams are diagrams.** -/
theorem isTransverseLoop_path : IsTransverseLoop α := by
  have hrep : ∀ s : AddCircle (1 : ℝ), ∃ r ∈ Ico (0 : ℝ) 1, (r : AddCircle (1 : ℝ)) = s := fun s =>
    ⟨AddCircle.equivIco 1 0 s, by simpa using (AddCircle.equivIco 1 0 s).2, AddCircle.coe_equivIco⟩
  have hα' : (fun r : ℝ => (α r : S)) = D.path (.inr j) := funext hα
  refine exists_chart_of_val (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).sdiff
    M.finite_toSet.isClosed) (exists_chart_of_pairs (α := (ContinuousMap.mk Subtype.val).comp α)
      (fun r s t hrs hst => ?_) fun s t hst => ?_)
  · obtain ⟨r, hr, rfl⟩ := hrep r
    obtain ⟨s, hs, rfl⟩ := hrep s
    obtain ⟨t, ht, rfl⟩ := hrep t
    rcases D.simple (.inr j, r) (.inr j, s) (.inr j, t) hr hs ht ((hα r).symm.trans
      (hrs.trans (hα s))) ((hα r).symm.trans ((hrs.trans hst).trans (hα t))) with h | h | h
    · exact Or.inl (congrArg _ (Prod.mk.inj h).2)
    · exact Or.inr (Or.inr (congrArg _ (Prod.mk.inj h).2))
    · exact Or.inr (Or.inl (congrArg _ (Prod.mk.inj h).2))
  · obtain ⟨s, hs, rfl⟩ := hrep s
    obtain ⟨t, ht, rfl⟩ := hrep t
    have hv : ∀ r : ℝ, Surface.loopVelocity (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α) r =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.path (.inr j)) r (1 : ℝ) := fun r => by rw [← hα']; rfl
    refine exists_pair_chart_of_contMDiff (α := (ContinuousMap.mk Subtype.val).comp α)
      (hα' ▸ contMDiffOn_univ.1 (D.contMDiffOn (.inr j))) (α s).2.1 ?_ (fun hne => ?_) hst
    · intro h
      refine D.mfderivWithin_ne_zero (.inr j) s (mem_univ s) ?_
      show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.path (.inr j)) univ s = 0
      rw [mfderivWithin_univ]
      exact ContinuousLinearMap.ext_ring ((hv s).symm.trans h)
    · rw [hv, hv]
      exact D.transverse (.inr j, s) (.inr j, t) hs ht
        (fun h => hne (congrArg _ (Prod.mk.inj h).2)) ((hα s).symm.trans (hst.trans (hα t)))

/-- **A taut diagram has neither singular discs nor singular monogons.**  For a taut diagram of one
loop, the loop in the interior of the surface off the marked points has no null segment. -/
theorem hasNoNullSegment_of_isTaut (hT : D.IsTaut) (hD : D.IsLoop) : HasNoNullSegment α := by
  refine hasNoNullSegment_of_not_homotopic_refl (isTransverseLoop_path j α hα)
    fun s t hst hts P hP hn => ?_
  have ht : α (t : AddCircle (1 : ℝ)) = α (s : AddCircle (1 : ℝ)) := by
    have h1 := hP 1
    rwa [P.target, Icc.coe_one, one_mul, add_sub_cancel, eq_comm] at h1
  let f : C(ℝ, ((𝓡∂ 2).interior S \ (M : Set S) : Set S)) :=
    ⟨fun r => α (r : AddCircle (1 : ℝ)), by fun_prop⟩
  let γ : Path s t := ⟨⟨fun u => s + u * (t - s), by fun_prop⟩, by simp, by simp⟩
  exact FurtherNotions.Bracelet.track_ne_refl_of_isTaut hT hD rfl (f := f) hα hst hts rfl ht
    ((Path.Homotopic.Quotient.track_eq_mk f rfl ht γ P hP).trans
      (Path.Homotopic.Quotient.eq.2 hn))

end Surface

end MarkedSurface.NullSegmentSanity
