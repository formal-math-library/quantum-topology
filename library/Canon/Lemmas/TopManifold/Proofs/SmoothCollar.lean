/-
Smooth structures on three-manifolds with given collars.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.TopManifold.BoundaryCharts
import Canon.Lemmas.TopManifold.ExtendBoundaryIsotopy
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Smooth structures with given boundary

A compact three-manifold whose boundary is a smooth surface is smooth, and the surface has a smooth
collar.

## Main results

* `TopManifold.IsTopologicalManifold.exists_smoothStructure_collar`.
-/

open Set Function Manifold Topology
open scoped Manifold ContDiff unitInterval

/-- Local diffeomorphisms for the charts pulled back along a homeomorphism. -/
theorem Homeomorph.isLocalDiffeomorph_symm_comp {E H F G M M' N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {K : ModelWithCorners ℝ E H} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace G N]
    {n : WithTop ℕ∞} (e : M' ≃ₜ M) {c : N → M} (hc : IsLocalDiffeomorph J K n c) :
    letI := e.chartedSpacePullback (H := H)
    IsLocalDiffeomorph J K n (e.symm ∘ c) :=
  letI := e.chartedSpacePullback (H := H)
  (e.diffeomorphPullback K n).symm.isLocalDiffeomorph_diffeomorph_comp_iff.2 hc

namespace TopManifold

/-- **Smooth structures with given boundary.**  If a smooth surface is the boundary of a compact
three-manifold, this has a smooth structure and the surface a smooth collar in it. -/
theorem IsTopologicalManifold.exists_smoothStructure_collar {X F : Type} [TopologicalSpace X]
    [CompactSpace X] (hX : IsTopologicalManifold 3 X) [TopologicalSpace F] [CompactSpace F]
    [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (b : F ≃ₜ TopManifold.boundary 3 X) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X)
      (c : EuclideanHalfSpace 1 × F → X),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ Injective c ∧
        ∀ y, c (halfLineMk 0, y) = b y := by
  have : T2Space X := hX.t2Space
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hX
  have hb : TopManifold.boundary 3 X = (𝓡∂ 3).boundary X := boundary_eq_modelBoundary
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary X) :=
    BoundaryChart.boundaryChartedSpace 3 X
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary X) := BoundaryChart.isManifold_boundary 3 X
  obtain ⟨c, hc, hci, hc0, -⟩ := exists_collar_boundary_halfSpace (m := 2) (M := X)
  let b' := b.trans (Homeomorph.setCongr hb)
  obtain ⟨Φ, ⟨R⟩⟩ := Port.exists_diffeomorph_isotopic_of_surface b'
  have : CompactSpace ((𝓡∂ 3).boundary X) := b'.compactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hk : Continuous fun p : (𝓡∂ 3).boundary X × I => c (halfLineMk p.2, p.1) :=
    hci.continuous.comp (by have := continuous_halfLineMk; fun_prop)
  have hcoord : ∀ t : I, halfLineCoord (halfLineMk t) = t := fun t =>
    halfLineCoord_mk_of_nonneg t.2.1
  obtain ⟨θ, -, -, hθ, -⟩ := exists_isotopy_extending (k := ⟨_, hk⟩) (Z := ∅)
    (f := fun t => b'.symm.trans ((R.prop t).homeomorph _))
    (hk.isClosedEmbedding fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hci.injective h)
      exact Prod.ext h2 (Subtype.ext (by rw [← hcoord, h1, hcoord])))
    hc0 (by
      convert hci.isOpenMap {q | halfLineCoord q.1 < 1}
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const) using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, (hcoord p.2).trans_lt hp, rfl⟩
      · rintro ⟨⟨t, y⟩, ht, rfl⟩
        exact ⟨(y, ⟨halfLineCoord t, halfLineCoord_nonneg t, ht.le⟩), ht,
          congrArg (fun t => c (t, y)) (halfLineMk_coord t)⟩)
    isClosed_empty (R.continuous.comp (by fun_prop : Continuous fun p : I × _ =>
      (p.1, b'.symm p.2))) (fun y => (R.apply_zero _).trans (b'.apply_symm_apply y))
    fun _ _ h => h.elim
  refine ⟨(θ 1).chartedSpacePullback, (θ 1).isManifold_pullback _ _,
    (θ 1).symm ∘ c ∘ ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr Φ),
    (θ 1).isLocalDiffeomorph_symm_comp
      ((Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff _).2 hc),
    (θ 1).symm.injective.comp (hci.injective.comp (Diffeomorph.toEquiv _).injective), fun y => ?_⟩
  refine (θ 1).symm_apply_eq.2 ((hc0 _).trans ?_)
  rw [show (b y : X) = b' y from rfl, hθ]
  show _ = (R (1, b'.symm (b' y)) : X)
  rw [b'.symm_apply_apply]
  exact congrArg Subtype.val (R.apply_one y).symm

end TopManifold
