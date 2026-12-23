/-
A surface in a 3-manifold near its boundary, in the coordinates given by a flow.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimLines

/-!
# A surface near the boundary of a 3-manifold

Near its boundary a properly embedded surface is a graph over a part of the boundary of the
3-manifold, along the lines of a flow which enters through the boundary.

## Main results

* `Manifold3.IsRimFlow.exists_coordinates`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

/-- A map which is lifted through an injective local diffeomorphism is smooth. -/
private theorem contMDiffAt_of_injOn {E E' E'' H H' H'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    {X M S : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M]
    [ChartedSpace H' M] [TopologicalSpace S] [ChartedSpace H'' S] {n : ℕ∞ω} {Θ : X → M}
    {c : S → X} {x : S} (hΘ : IsLocalDiffeomorphAt I J n Θ (c x)) {D : Set X} (hD : IsOpen D)
    (hinj : InjOn Θ D) (hc : ∀ᶠ y in 𝓝 x, c y ∈ D) (hg : ContMDiffAt K J n (Θ ∘ c) x) :
    ContMDiffAt K I n c x := by
  have h1 : hΘ.localInverse ((Θ ∘ c) x) = c x :=
    hΘ.localInverse_left_inv hΘ.localInverse_mem_target
  have h2 : ContMDiffAt K I n (hΘ.localInverse ∘ Θ ∘ c) x :=
    hΘ.localInverse_contMDiffAt.comp x hg
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ y in 𝓝 x, hΘ.localInverse ((Θ ∘ c) y) ∈ D :=
    h2.continuousAt.eventually (hD.mem_nhds (by
      rw [comp_apply, h1]
      exact hc.self_of_nhds))
  have h4 : ∀ᶠ y in 𝓝 x, (Θ ∘ c) y ∈ hΘ.localInverse.source :=
    hg.continuousAt.eventually (hΘ.localInverse_open_source.mem_nhds hΘ.localInverse_mem_source)
  filter_upwards [hc, h3, h4] with y hy1 hy2 hy3
  exact (hinj hy2 hy1 (hΘ.localInverse_right_inv hy3)).symm

namespace Manifold3

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {i : S → M} {R : Set M} {e : M → M} {φ : ℝ → M → M} {ε : ℝ}

namespace IsRimFlow

local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.boundaryChartedSpace 3 M

local instance : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.isManifold_boundary 3 M

/-- **A properly embedded surface is a graph near the boundary.**  Near its boundary the surface has
a height `v` over the boundary of the 3-manifold, and a projection `δ` to it, along the lines of a
flow which crosses both.  (The map `d₀` only says that the boundary is not empty.) -/
theorem exists_coordinates (hf : IsRimFlow i R e φ ε)
    (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) (hiR : range i ⊆ R)
    (d₀ : S → (𝓡∂ 3).boundary M) :
    ∃ (U : Set S) (v : S → ℝ) (δ : S → (𝓡∂ 3).boundary M), IsOpen U ∧ (𝓡∂ 2).boundary S ⊆ U ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ v U ∧ ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ δ U ∧
      (∀ x ∈ U, e (i x) = φ (v x) (e (δ x))) ∧ (∀ x ∈ U, 0 ≤ v x ∧ v x < ε / 2) ∧
      (∀ x ∈ U, v x = 0 ↔ x ∈ (𝓡∂ 2).boundary S) ∧ (∀ x ∈ U, (δ x : M) ∈ R) ∧
      (∀ x ∈ (𝓡∂ 2).boundary S, (δ x : M) = i x) ∧
      ∀ x ∈ U, Injective (mfderiv (𝓡∂ 2) (𝓡 2) δ x) := by
  have hib : ∀ x, i x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary S :=
    Set.ext_iff.1 hi.preimage_boundary
  let Θ : ℝ × (𝓡∂ 3).boundary M → M := fun q => φ q.1 (e q.2)
  let D : Set (ℝ × (𝓡∂ 3).boundary M) := {q | |q.1| < ε / 2}
  have hD : IsOpen D := isOpen_lt continuous_fst.abs continuous_const
  have hΘD : IsOpen (Θ '' D) := hf.isLocalDiffeomorph_boundary.isOpenMap _ hD
  have hei : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ fun x => e (i x) :=
    hf.contMDiff_push.comp hi.isSmoothEmbedding.isImmersion.contMDiff
  let U : Set S := (fun x => e (i x)) ⁻¹' (Θ '' D)
  have hU : IsOpen U := hΘD.preimage hei.continuous
  have hε : 0 < ε / 2 := half_pos hf.pos
  classical
  let c : S → ℝ × (𝓡∂ 3).boundary M := fun x => if hx : x ∈ U then hx.choose else (0, d₀ x)
  have hc : ∀ x ∈ U, c x ∈ D ∧ Θ (c x) = e (i x) := fun x hx => by
    simp only [c, dif_pos hx]
    exact hx.choose_spec
  have hcD : ∀ x ∈ U, |(c x).1| < ε / 2 := fun x hx => (hc x hx).1
  have hcs : ∀ x ∈ U, ContMDiffAt (𝓡∂ 2) (𝓘(ℝ).prod (𝓡 2)) ∞ c x := fun x hx => by
    refine contMDiffAt_of_injOn (hf.isLocalDiffeomorph_boundary (c x)) hD hf.injOn_boundary ?_ ?_
    · filter_upwards [hU.mem_nhds hx] with y hy using (hc y hy).1
    · refine hei.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with y hy using (hc y hy).2
  have hc0 : ∀ x (hx : i x ∈ (𝓡∂ 3).boundary M), x ∈ U ∧ c x = (0, ⟨i x, hx⟩) := fun x hx => by
    have h0 : ((0, ⟨i x, hx⟩) : ℝ × (𝓡∂ 3).boundary M) ∈ D := by simpa [D] using hε
    have h1 : Θ (0, ⟨i x, hx⟩) = e (i x) := hf.flow_zero _
    have h2 : x ∈ U := ⟨_, h0, h1⟩
    exact ⟨h2, hf.injOn_boundary (hc x h2).1 h0 ((hc x h2).2.trans h1.symm)⟩
  have hv0 : ∀ x ∈ U, 0 ≤ (c x).1 := fun x hx => by
    by_contra! h
    refine hf.flow_neg_boundary (c x).2 (c x).2.2 (-(c x).1) ⟨neg_pos.2 h, ?_⟩ ?_
    · linarith [(abs_lt.1 (hcD x hx)).1]
    · rw [neg_neg]
      exact ⟨i x, (hc x hx).2.symm⟩
  have hvb : ∀ x ∈ U, (c x).1 = 0 ↔ x ∈ (𝓡∂ 2).boundary S := fun x hx => by
    refine ⟨fun h => ?_, fun h => by rw [(hc0 x ((hib x).2 h)).2]⟩
    have h1 : φ (c x).1 (e (c x).2) = e (i x) := (hc x hx).2
    rw [h, hf.flow_zero] at h1
    rw [← hib, ← hf.injective_push h1]
    exact (c x).2.2
  refine ⟨U, fun x => (c x).1, fun x => (c x).2, hU, fun x hx => (hc0 x ((hib x).2 hx)).1,
    fun x hx => (contMDiff_fst.contMDiffAt.comp x (hcs x hx)).contMDiffWithinAt,
    fun x hx => (contMDiff_snd.contMDiffAt.comp x (hcs x hx)).contMDiffWithinAt,
    fun x hx => (hc x hx).2.symm, fun x hx => ⟨hv0 x hx, (abs_lt.1 (hcD x hx)).2⟩, hvb,
    fun x hx => ?_, fun x hx => ?_, fun x hx => (injective_iff_map_eq_zero _).2 fun w hw => ?_⟩
  · show ((c x).2 : M) ∈ R
    rcases (hv0 x hx).eq_or_lt' with h | h
    · rw [(hc0 x ((hib x).2 ((hvb x hx).1 h))).2]
      exact hiR (mem_range_self x)
    · have h1 : φ (-(c x).1) (e (i x)) = e (c x).2 := by
        rw [← (hc x hx).2, ← hf.flow_add, neg_add_cancel, hf.flow_zero]
      obtain ⟨q, hq, hqe⟩ := hf.flow_neg_surface x (c x).1
        ⟨h, by linarith [(abs_lt.1 (hcD x hx)).2]⟩ ⟨_, h1.symm⟩
      rw [h1] at hqe
      rw [← hf.injective_push hqe]
      exact hq.1
  · show ((c x).2 : M) = i x
    rw [(hc0 x ((hib x).2 hx)).2]
  · -- along the lines the surface is the graph of the height
    have hv := ((contMDiff_fst.contMDiffAt.comp x (hcs x hx)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hδ := ((contMDiff_snd.contMDiffAt.comp x (hcs x hx)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h2 := hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) ((0, x) : ℝ × S)
    have h1 := hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) ((0, x) : ℝ × S)
    have hP := (h1.add (hv.comp ((0, x) : ℝ × S) h2)).prodMk (hδ.comp ((0, x) : ℝ × S) h2)
    have hΛ : (fun q : ℝ × S => φ q.1 (e (i q.2))) =ᶠ[𝓝 (0, x)]
        Θ ∘ fun q => (q.1 + (c q.2).1, (c q.2).2) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)] with q hq
      show φ q.1 (e (i q.2)) = φ (q.1 + (c q.2).1) (e (c q.2).2)
      rw [hf.flow_add]
      exact congrArg (φ q.1) (hc q.2 hq).2.symm
    have h3 := hf.injective_mfderiv_surface (0, x)
    rw [((((hf.isLocalDiffeomorph_boundary _).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp ((0, x) : ℝ × S) hP).congr_of_eventuallyEq hΛ).mfderiv] at h3
    have key : ∀ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (T : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        Injective (T.comp ((ContinuousLinearMap.fst ℝ ℝ _ +
          A.comp (ContinuousLinearMap.snd ℝ ℝ _)).prod (B.comp (ContinuousLinearMap.snd ℝ ℝ _)))) →
        ∀ w, B w = 0 → w = 0 := fun A B T hT w hw =>
      congrArg Prod.snd (@hT (-A w, w) 0 (by simp [hw]))
    exact key _ _ _ h3 w hw

end IsRimFlow

end Manifold3
