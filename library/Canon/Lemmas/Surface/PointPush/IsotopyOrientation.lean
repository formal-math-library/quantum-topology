/-
Isotopies from the identity preserve orientation.
-/
import Canon.Lemmas.Surface.PointPush.ContinuousPush
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Surface.Homeotopy

/-!
# Isotopies preserve orientation

Let `S` be an oriented Hausdorff smooth manifold, possibly with boundary.

* `Surface.homeomorphPreserves_of_isotopy`: every stage of a continuous family of homeomorphisms
  from the identity that keeps interior points interior preserves the orientation, in the sense of
  the local degree.
* `Surface.diffeoGroup_le_homeoGroup`: orientation-preserving diffeomorphisms are
  orientation-preserving homeomorphisms.
* `Surface.mem_homeoGroup_of_isotopy`, `Surface.homeoGroup_inf_fixing`: membership in
  `Surface.homeoGroup`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  {o : Manifold.Orientation J S}

/-- An orientation-preserving diffeomorphism preserves orientation as a homeomorphism. -/
theorem homeomorphPreserves_of_mem_diffeoGroup {P : Set S} {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) : o.HomeomorphPreserves o f :=
  Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => (contMDiff_of_mem_diffeoGroup hf).mdifferentiable (by simp) x)
    fun x _ => hf.1.1.2.2 x

/-- The orientation-preserving diffeomorphisms lie among the orientation-preserving
homeomorphisms. -/
theorem diffeoGroup_le_homeoGroup (P : Set S) : diffeoGroup o P ≤ homeoGroup o P :=
  fun _ hf => ⟨homeomorphPreserves_of_mem_diffeoGroup hf, hf.1.2, hf.2⟩

variable [T2Space S]

/-- Every stage of a continuous family of homeomorphisms from the identity that keeps interior
points interior preserves orientation: at an interior point `y` the family, corrected by
diffeomorphisms dragging `y` along its track, deforms the stage to a diffeomorphism. -/
theorem homeomorphPreserves_of_isotopy {F : I → S ≃ₜ S}
    (hF : Continuous fun p : I × S => F p.1 p.2) (hF0 : F 0 = 1)
    (hint : ∀ s y, J.IsInteriorPoint y → J.IsInteriorPoint (F s y)) (t : I) :
    o.HomeomorphPreserves o (F t) := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun y hy => ?_
  obtain ⟨L, hL, hL', hLG, hL0, hLy⟩ := exists_tracking o (α := fun s => F s y)
    (hF.comp (continuous_id.prodMk continuous_const)) fun s => hint s y hy
  have hLy' : ∀ s, L s y = F s y := fun s => by
    have h := hLy s
    rwa [hF0] at h
  -- the family corrected so that it fixes `y`
  let K : I × S → S := fun p => (L p.1).symm (F p.1 p.2)
  have hK : Continuous K := hL'.comp (continuous_fst.prodMk hF)
  have hK0 : ∀ z, K (0, z) = z := fun z => by simp only [K, hL0, hF0]; rfl
  have hKy : ∀ s, K (s, y) = y := fun s => by
    simp only [K, ← hLy' s, Homeomorph.symm_apply_apply]
  have hKinj : ∀ s z, K (s, z) = y ↔ z = y := fun s z =>
    ⟨fun h => (F s).injective ((L s).symm.injective (h.trans (hKy s).symm)),
      fun h => h ▸ hKy s⟩
  have hKt : ∀ z, L t (K (t, z)) = F t z := fun z => Homeomorph.apply_symm_apply _ _
  have hdata := Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1
    (homeomorphPreserves_of_mem_diffeoGroup (hLG t)) y hy
  rw [hLy' t] at hdata
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ := hdata
  set φ := extChartAt J y with hφ
  set ψ := extChartAt J (F t y) with hψ
  have hφt : φ.target ∈ 𝓝 (φ y) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hy)
  have hW : {z | ∀ s : I, L t (K (s, z)) ∈ ψ.source} ∈ 𝓝 y := by
    refine Filter.mem_of_superset
      (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun z (s : I) => L t (K (s, z)) ∈ ψ.source) fun s _ => ?_)
      fun z hz s => hz s (mem_univ s)
    have hc : Continuous fun p : S × I => L t (K (p.2, p.1)) :=
      (L t).continuous.comp (hK.comp (continuous_snd.prodMk continuous_fst))
    have h1 : L t (K (s, y)) = F t y := by rw [hKy, hLy']
    exact hc.continuousAt.preimage_mem_nhds (h1 ▸ extChartAt_source_mem_nhds (F t y))
  let τ : ℝ → I := fun r => projIcc 0 1 zero_le_one ((1 - 2 * r) * t)
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτ0 : τ 0 = t := by simp [τ]
  have hτh : ∀ r : ℝ, 1 / 2 ≤ r → τ r = 0 := fun r hr =>
    projIcc_of_le_left zero_le_one
      (mul_nonpos_iff.2 (Or.inr ⟨by linarith, unitInterval.nonneg t⟩))
  refine ⟨A, U ∩ (φ.target ∩ φ.symm ⁻¹' {z | ∀ s : I, L t (K (s, z)) ∈ ψ.source}),
    fun p => G (p.1, max (2 * p.2 - 1) 0) +
      (ψ (L t (K (τ p.2, φ.symm p.1))) - ψ (L t (φ.symm p.1))),
    hA, Filter.inter_mem hU (Filter.inter_mem hφt (extChartAt_preimage_mem_nhds hW)), ?_, ?_⟩
  · refine ContinuousOn.add ?_ (ContinuousOn.sub ?_ ?_)
    · exact hG.comp (by fun_prop) fun p hp =>
        ⟨hp.1.1, le_max_right _ _, max_le (by linarith [hp.2.2]) zero_le_one⟩
    · refine (continuousOn_extChartAt (F t y)).comp ?_ fun p hp => hp.1.2.2 (τ p.2)
      exact ((L t).continuous.comp hK).comp_continuousOn
        ((hτ.comp continuous_snd).continuousOn.prodMk
          ((continuousOn_extChartAt_symm y).comp continuousOn_fst fun p hp => hp.1.2.1))
    · refine (continuousOn_extChartAt (F t y)).comp ?_ fun p hp => by
        have h := hp.1.2.2 0
        rwa [hK0] at h
      exact (L t).continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm y).comp continuousOn_fst fun p hp => hp.1.2.1)
  · rintro v ⟨hvU, hvt, hvW⟩
    obtain ⟨h0, h1, -⟩ := hv v hvU
    refine ⟨?_, ?_, fun r hr => ?_⟩
    · have e : max (2 * (0 : ℝ) - 1) 0 = 0 := by norm_num
      simp only [e, hτ0, hKt, h0]
      abel
    · have e : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
      simp only [e, hτh 1 (by norm_num), hK0, sub_self, add_zero]
      exact h1
    · rcases le_total r (1 / 2) with h | h
      · have e : max (2 * r - 1) 0 = 0 := max_eq_right (by linarith)
        simp only [e, h0]
        rw [add_sub_cancel]
        constructor
        · intro h2
          have h3 := ψ.injOn (hvW _) (mem_extChartAt_source (F t y)) h2
          rw [← hLy' t] at h3
          have h4 := (hKinj _ _).1 ((L t).injective h3)
          rw [← φ.right_inv hvt, h4]
        · rintro rfl
          rw [φ.left_inv (mem_extChartAt_source y), hKy, hLy']
      · simp only [hτh r h, hK0, sub_self, add_zero]
        exact (hv v hvU).2.2 _ ⟨le_max_right _ _, max_le (by linarith [hr.2]) zero_le_one⟩

/-- Every stage of an isotopy from the identity that fixes the boundary lies in
`Surface.homeoGroup o ∅`. -/
theorem mem_homeoGroup_of_isotopy {F : I → S ≃ₜ S}
    (hF : Continuous fun p : I × S => F p.1 p.2) (hF0 : F 0 = 1)
    (hfix : ∀ s, F s ∈ Homeomorph.fixing (J.boundary S)) (t : I) :
    F t ∈ homeoGroup o ∅ :=
  ⟨homeomorphPreserves_of_isotopy hF hF0
    (fun s _ hy => isInteriorPoint_of_mem_fixing_boundary (hfix s) hy) t, hfix t,
    Set.image_empty _⟩

omit [T2Space S] in
/-- The members of `Surface.homeoGroup o ∅` that fix `x` form `Surface.homeoGroup o {x}`. -/
theorem homeoGroup_inf_fixing (x : S) :
    homeoGroup o ∅ ⊓ Homeomorph.fixing {x} = homeoGroup o {x} := by
  ext f
  refine ⟨fun h => ⟨h.1.1, h.1.2.1, ?_⟩, fun h => ⟨homeoGroup_le_empty h, ?_⟩⟩
  · show f '' {x} = {x}
    rw [image_singleton, h.2 x rfl]
  · have h' : f '' {x} = {x} := h.2.2
    rw [image_singleton, singleton_eq_singleton_iff] at h'
    rintro y rfl
    exact h'

end Surface

end
