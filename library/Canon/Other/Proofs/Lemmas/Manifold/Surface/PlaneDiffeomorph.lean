import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open planes in surfaces with corners

An open subset of a two-dimensional manifold with any model with corners which is homeomorphic to
the plane consists of interior points and is diffeomorphic to the plane.

## Main results

* `Canon.isInteriorPoint_of_homeomorph_plane`, `Canon.nonempty_diffeomorph_plane`.
-/

noncomputable section

open Set Filter Metric Function TopologicalSpace Topology
open scoped Manifold ContDiff

namespace Canon

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open plane in a surface with corners has no boundary points. -/
theorem isInteriorPoint_of_homeomorph_plane {D : Opens M}
    (h : Nonempty ((D : Set M) ≃ₜ EuclideanSpace ℝ (Fin 2))) {x : M} (hx : x ∈ D) :
    I.IsInteriorPoint x := by
  obtain ⟨e⟩ := h
  set γ : EuclideanSpace ℝ (Fin 2) → M := fun v ↦ (e.symm v).1
  set c := extChartAt I x
  have hγ : Continuous γ := continuous_subtype_val.comp e.symm.continuous
  have hV : IsOpen (γ ⁻¹' c.source) := (isOpen_extChartAt_source x).preimage hγ
  have hW : IsOpen ((c ∘ γ) '' (γ ⁻¹' c.source)) :=
    isOpen_image_of_continuousOn_injOn hV
      ((continuousOn_extChartAt x).comp hγ.continuousOn fun v hv ↦ hv)
      fun v hv w hw hvw ↦ e.symm.injective (Subtype.ext (c.injOn hv hw hvw))
  have hx' : γ (e ⟨x, hx⟩) = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  refine ModelWithCorners.isInteriorPoint_iff.2 (mem_interior.2
    ⟨_, ?_, hW, e ⟨x, hx⟩, ?_, congrArg c hx'⟩)
  · rintro _ ⟨v, hv, rfl⟩
    exact c.map_source hv
  · show γ (e ⟨x, hx⟩) ∈ c.source
    rw [hx']
    exact mem_extChartAt_source x

/-- An open subset of a surface with corners homeomorphic to the plane is diffeomorphic to it. -/
theorem nonempty_diffeomorph_plane [T2Space M] [IsManifold I ∞ M] {D : Opens M}
    (h : Nonempty ((D : Set M) ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    Nonempty (Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (EuclideanSpace ℝ (Fin 2)) D ∞) := by
  obtain ⟨e⟩ := h
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let b := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have hbt : b.target = ball 0 1 := OpenPartialHomeomorph.univBall_target 0 one_pos
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source 0 1
  let G : ℂ → D := fun z ↦ e.symm (L.symm (b.symm z))
  have hGc : ContinuousOn G (ball 0 1) :=
    (e.symm.continuous.comp L.symm.continuous).comp_continuousOn (hbt ▸ b.continuousOn_symm)
  have hGb : BijOn G (ball 0 1) univ := by
    refine ((e.symm.bijective.comp L.symm.bijective).bijOn_univ).comp ?_
    exact hbt ▸ hbs ▸ b.symm.bijOn
  have hint : MapsTo G (ball 0 1) (I.interior (D : Opens M)) := fun z _ ↦
    I.isInteriorPoint_iff_isInteriorPoint_val.2
      (isInteriorPoint_of_homeomorph_plane ⟨e⟩ (G z).2)
  obtain ⟨τ, -, -, -, hτb, hτd⟩ := exists_disc_reparametrisation hGc hGb.injOn hint
  let P : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv := b.toPartialEquiv
      open_source := b.open_source
      open_target := b.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := hbt ▸
        (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : ℂ)) (r := 1)).contMDiffOn }
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ fun v ↦ G (τ (b (L v))) :=
    fun v ↦ by
      have hm : b (L v) ∈ ball (0 : ℂ) 1 := hbt ▸ b.map_source (hbs ▸ mem_univ _)
      have hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b (L v) :=
        ⟨P, show L v ∈ b.source from hbs ▸ mem_univ _, fun _ _ ↦ rfl⟩
      exact ((L.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) hP).comp
        (K := I) (P := D) (hτd _ hm)
  refine ⟨hψ.diffeomorphOfBijective ?_⟩
  have hbL : BijOn (fun v ↦ b (L v)) univ (ball 0 1) :=
    (hbt ▸ hbs ▸ b.bijOn).comp L.bijective.bijOn_univ
  exact bijOn_univ.1 ((hGb.comp hτb).comp hbL)

end Canon

end
