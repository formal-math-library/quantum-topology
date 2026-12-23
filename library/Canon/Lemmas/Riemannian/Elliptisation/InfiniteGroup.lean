/-
Criteria for an infinite fundamental group by maps to the circle.
-/
import Canon.Lemmas.Topology.DeltaGeneratedCircle

/-!
# Infinite fundamental groups from maps to the circle

A loop whose image in the circle winds a non-zero number of times has infinite order, so the
fundamental group is infinite.

## Main results

* `Circle.isMulTorsionFree_fundamentalGroup`: the group of the circle is torsion free.
* `FundamentalGroup.infinite_of_circle_lift`: a loop with non-closed lift under a map to the
  circle gives an infinite fundamental group.
* `FundamentalGroup.infinite_of_nonseparating_collar`: a compact two-sided slice whose two sides
  are joined in the complement, as when a surgery cuts along a non-separating sphere.
-/

open Filter Set Topology
open scoped unitInterval

/-- The fundamental group of the circle is torsion free. -/
theorem Circle.isMulTorsionFree_fundamentalGroup (z : Circle) :
    IsMulTorsionFree (FundamentalGroup Circle z) :=
  Function.Injective.isMulTorsionFree (Circle.fundamentalGroupEquiv z).toMonoidHom
    (Circle.fundamentalGroupEquiv z).injective

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- If a map to the circle sends a loop to one whose lift to the line does not close up, then
the fundamental group at the base point of the loop is infinite. -/
theorem infinite_of_circle_lift (f : C(X, Circle)) {x : X} (γ : Path x x) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = f (γ t)) (hne : θ 0 ≠ θ 1) :
    Infinite (FundamentalGroup X x) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Circle.isMulTorsionFree_fundamentalGroup (f x)
  let c : FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have h1 : FundamentalGroup.map f x c = 1 :=
    (isOfFinOrder_iff_eq_one _).1 ((FundamentalGroup.map f x).isOfFinOrder (isOfFinOrder_of_finite c))
  have hom : (γ.map f.continuous).Homotopic (Path.refl (f x)) :=
    Path.Homotopic.Quotient.eq.1 h1
  have cov := Circle.isCoveringMap_exp
  have hs : (γ.map f.continuous).toContinuousMap 0 = Circle.exp (θ 0) := (hθ 0).symm
  have h2 := cov.liftPath_apply_one_eq_of_homotopicRel hom (θ 0) hs
    (by simpa using hs)
  have h3 : θ = cov.liftPath (γ.map f.continuous).toContinuousMap (θ 0) hs :=
    (cov.eq_liftPath_iff' _).mpr ⟨funext hθ, rfl⟩
  have h4 : ContinuousMap.const I (θ 0) = cov.liftPath (Path.refl (f x)).toContinuousMap (θ 0)
      (by simpa using hs) :=
    (cov.eq_liftPath_iff' _).mpr ⟨funext fun t => by simpa using hs.symm, rfl⟩
  rw [← h3, ← h4] at h2
  exact hne h2.symm

/-- Across a compact two-sided slice there is a map to the circle that turns once along the
collar inside the band of half-width `a` and is constant outside the band. -/
theorem exists_circle_map_of_collar {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space X]
    {c : S × ℝ → X} (hc : IsOpenEmbedding c) {a : ℝ} (ha : 0 < a) :
    ∃ f : C(X, Circle),
      (∀ s t, f (c (s, t)) = Circle.exp (Real.pi * (max (-1) (min 1 (t / a)) + 1))) ∧
        ∀ p, p ∉ c '' (univ ×ˢ Icc (-a) a) → f p = 1 := by
  classical
  let g : S × ℝ → Circle := fun p => Circle.exp (Real.pi * (max (-1) (min 1 (p.2 / a)) + 1))
  let f : X → Circle := Function.extend c g fun _ => 1
  have hfc : ∀ p, f (c p) = g p := fun p => hc.injective.extend_apply _ _ p
  have hout : ∀ p, p ∉ c '' (univ ×ˢ Icc (-a) a) → f p = 1 := by
    intro p hp
    by_cases hr : ∃ q, c q = p
    · obtain ⟨⟨s, t⟩, rfl⟩ := hr
      have ht : t ∉ Icc (-a) a := fun h => hp ⟨(s, t), ⟨mem_univ _, h⟩, rfl⟩
      rw [hfc]
      rcases not_and_or.1 ht with h | h <;> simp only [not_le] at h <;> dsimp only [g]
      · have h' : t / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith
        rw [min_eq_right (by linarith), max_eq_left h', neg_add_cancel, mul_zero, Circle.exp_zero]
      · have h' : 1 ≤ t / a := by rw [le_div_iff₀ ha]; linarith
        rw [min_eq_left h', max_eq_right (by norm_num), show Real.pi * ((1 : ℝ) + 1) = 2 * Real.pi
          by ring, Circle.exp_two_pi]
    · exact Function.extend_apply' g _ p hr
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hr : p ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [← hc.continuousAt_iff]
      have : f ∘ c = g := funext hfc
      rw [this]
      fun_prop
    · have hclosed : IsClosed (c '' (univ ×ˢ Icc (-a) a)) :=
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
      exact ContinuousAt.congr (continuousAt_const (y := (1 : Circle)))
        (eventually_of_mem (hclosed.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h))
          fun q hq => (hout q hq).symm)
  exact ⟨⟨f, hcont⟩, fun s t => hfc (s, t), hout⟩

/-- If the two sides of a compact two-sided slice are joined by a path that avoids the slice,
then the fundamental group is infinite: the loop closed up across the slice turns once. -/
theorem infinite_of_nonseparating_collar {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space X] {c : S × ℝ → X} (hc : IsOpenEmbedding c) {s : S}
    (hj : JoinedIn (c '' (univ ×ˢ {(0 : ℝ)}))ᶜ (c (s, 1)) (c (s, -1))) :
    Infinite (FundamentalGroup X (c (s, -1))) := by
  obtain ⟨δ, hδ⟩ := hj
  obtain ⟨a, ha, ha1, haδ⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ t, δ t ∉ c '' (univ ×ˢ Icc (-a) a) := by
    have hK : IsCompact (c ⁻¹' range δ ∩ univ ×ˢ Icc (-1 : ℝ) 1) :=
      (isCompact_univ.prod isCompact_Icc).inter_left
        ((isCompact_range δ.continuous).isClosed.preimage hc.continuous)
    rcases (c ⁻¹' range δ ∩ univ ×ˢ Icc (-1 : ℝ) 1).eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, by norm_num, by norm_num, fun t ⟨q, hq, hqt⟩ => ?_⟩
      exact h.subset ⟨⟨t, hqt.symm⟩, mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn h
        (continuous_abs.comp continuous_snd).continuousOn
      have hpos : 0 < |q₀.2| := by
        refine abs_pos.2 fun h0 => ?_
        obtain ⟨t, ht⟩ := hq₀.1
        exact hδ t ⟨q₀, ⟨mem_univ _, h0⟩, ht.symm⟩
      refine ⟨min (|q₀.2| / 2) (1 / 2), lt_min (by linarith) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun t ⟨q, hq, hqt⟩ => ?_⟩
      have h1 := min_le_left (|q₀.2| / 2) (1 / 2)
      have h2 := min_le_right (|q₀.2| / 2) (1 / 2)
      have h3 : |q₀.2| ≤ |q.2| :=
        hmin ⟨⟨t, hqt.symm⟩, mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      linarith [abs_le.2 hq.2]
  obtain ⟨f, hf, hout⟩ := exists_circle_map_of_collar hc ha
  let γ : Path (c (s, -1)) (c (s, 1)) :=
    ((⟨⟨fun t => ((s, 2 * (t : ℝ) - 1) : S × ℝ), by fun_prop⟩, rfl, rfl⟩ :
      Path ((s, 2 * ((0 : I) : ℝ) - 1) : S × ℝ) (s, 2 * ((1 : I) : ℝ) - 1)).map hc.continuous).cast
      (by norm_num) (by norm_num)
  let θ₁ : Path (0 : ℝ) (2 * Real.pi) :=
    (⟨⟨fun t => Real.pi * (max (-1) (min 1 ((2 * (t : ℝ) - 1) / a)) + 1), by fun_prop⟩,
      rfl, rfl⟩ : Path _ _).cast
      (by
        have h' : (-1 : ℝ) / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith
        norm_num [min_eq_right (show (-1 : ℝ) / a ≤ 1 by linarith), max_eq_left h'])
      (by
        have h' : (1 : ℝ) ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1.le
        norm_num [min_eq_left h']
        ring)
  have hθ : ∀ t, Circle.exp ((θ₁.trans (Path.refl (2 * Real.pi))) t) = f ((γ.trans δ) t) := by
    intro t
    simp only [Path.trans_apply]
    split
    · exact (hf _ _).symm
    · simp [hout _ (haδ _)]
  exact infinite_of_circle_lift f (γ.trans δ) (θ₁.trans (Path.refl _)).toContinuousMap hθ
    (by simp)

end FundamentalGroup
