import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.TuraevViro.FilledModel
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective

/-!
# The boundary tori of a manifold without Seifert fibration are injective

An irreducible, compact 3-manifold bounded by tori has injective boundary tori unless it is a
solid torus, and the solid torus has a Seifert fibration.  This is the first reduction in the
proof of the cyclic surgery theorem.

## Main results

* `Manifold3.BoundaryTori.injective_map_torus`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Manifold3.BoundaryTori

/-- The boundary tori of an irreducible manifold of the lowest universe are injective on
fundamental groups when it has no Seifert fibration. -/
private theorem injective_map_torus_type {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hirr : IsIrreducible M) (hsf : IsEmpty (SeifertFibration M)) {k : ℕ} (T : BoundaryTori M k)
    (i : Fin k) (x : Circle × Circle) :
    Injective (FundamentalGroup.map
      (⟨T.torus i, (T.isEmbedding i).continuous⟩ : C(Circle × Circle, M)) x) := by
  classical
  have hirr' : Canon.IsIrreducible M :=
    hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace
  have hB : Canon.manifoldBoundary 3 M = ⋃ l, range (T.torus l) :=
    (Canon.manifoldBoundary_eq_boundary).trans T.iUnion_range.symm
  have hbd : ∀ y ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) y ≃ₜ Circle × Circle) := by
    intro y hy
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hB.subset hy)
    rw [← TopManifold.boundary_eq_other_of_chartedSpace, T.connectedComponentIn_eq hl]
    exact ⟨(T.isEmbedding l).toHomeomorph.symm⟩
  rcases NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus hirr' hbd
    with h | ⟨⟨e⟩⟩
  swap
  · exact (hsf.false (nonempty_seifertFibration_solidTorus.some.map
      ((Homeomorph.prodComm _ _).trans e.symm))).elim
  -- the boundary retracts to each of its tori
  let B : Set (Canon.manifoldBoundary 3 M) := Subtype.val ⁻¹' range (T.torus i)
  have hcl : ∀ l, IsClosed (range (T.torus l)) := fun l =>
    (isCompact_range (T.isEmbedding l).continuous).isClosed
  have hBclopen : IsClopen B := by
    refine ⟨(hcl i).preimage continuous_subtype_val, ?_⟩
    rw [show B = (Subtype.val ⁻¹' ⋃ l : {l // l ≠ i}, range (T.torus l))ᶜ from ?_]
    · exact ((isClosed_iUnion_of_finite fun l : {l // l ≠ i} => hcl l.1).preimage
        continuous_subtype_val).isOpen_compl
    ext ⟨y, hy⟩
    refine ⟨fun hyi hyo => ?_, fun hyo => ?_⟩
    · obtain ⟨⟨l, hl⟩, hyl⟩ := mem_iUnion.1 hyo
      exact disjoint_left.1 (T.disjoint hl) hyl hyi
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hB.subset hy)
      by_cases hli : l = i
      · subst hli; exact hl
      · exact absurd (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩) hyo
  let g : C(B, Circle × Circle) :=
    ⟨fun y => (T.isEmbedding i).toHomeomorph.symm ⟨y.1.1, y.2⟩, by fun_prop⟩
  obtain ⟨r, hr⟩ : ∃ r : C(Canon.manifoldBoundary 3 M, Circle × Circle),
      ∀ y (hy : y ∈ B), r y = g ⟨y, hy⟩ := by
    refine ⟨⟨fun y => if hy : y ∈ B then g ⟨y, hy⟩ else x, ?_⟩, fun y hy => dif_pos hy⟩
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ B
    · refine ContinuousOn.continuousAt ?_ (hBclopen.isOpen.mem_nhds hy)
      refine continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun z => ?_)
      simp only [Set.domRestrict_apply]
      rw [dif_pos z.2]
    · refine ContinuousAt.congr (f := fun _ => x) continuousAt_const <| Filter.eventuallyEq_of_mem
        (hBclopen.isClosed.isOpen_compl.mem_nhds hy) fun z hz => ?_
      rw [dif_neg hz]
  let j : C(Circle × Circle, Canon.manifoldBoundary 3 M) :=
    ⟨fun p => ⟨T.torus i p, hB.superset (mem_iUnion.2 ⟨i, p, rfl⟩)⟩,
      (T.isEmbedding i).continuous.subtype_mk _⟩
  have hrj : r.comp j = ContinuousMap.id _ := ContinuousMap.ext fun p => by
    refine (hr (j p) ⟨p, rfl⟩).trans ?_
    exact (T.isEmbedding i).toHomeomorph.symm_apply_apply p
  have hj : Injective (FundamentalGroup.map j x) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := r) (by
      rw [hrj]
      refine (Canon.fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk γ => exact hq)
  intro a b hab
  apply hj
  apply h (j x)
  rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
  exact hab

universe u

/-- **The boundary tori are incompressible.** In a compact, connected, irreducible 3-manifold that
is bounded by tori and has no Seifert fibration each boundary torus is injective on fundamental
groups. -/
theorem injective_map_torus {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hirr : IsIrreducible M) (hsf : IsEmpty (SeifertFibration M)) {k : ℕ} (T : BoundaryTori M k)
    (i : Fin k) (x : Circle × Circle) :
    Injective (FundamentalGroup.map
      (⟨T.torus i, (T.isEmbedding i).continuous⟩ : C(Circle × Circle, M)) x) := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) := e.chartedSpacePullback
  have : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) := e.isManifold_pullback (𝓡∂ 3) ∞
  let d : Shrink.{0} M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := e.diffeomorphPullback (𝓡∂ 3) ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  let T₀ : BoundaryTori (Shrink.{0} M) k :=
    { torus := fun l => e.symm ∘ T.torus l
      isEmbedding := fun l => e.symm.isEmbedding.comp (T.isEmbedding l)
      disjoint := fun l l' h => by
        simp only [Function.onFun, range_comp]
        exact disjoint_image_of_injective e.symm.injective (T.disjoint h)
      iUnion_range := by
        rw [← d.isLocalDiffeomorph.preimage_boundary (by simp), ← T.iUnion_range]
        simp only [range_comp, ← image_iUnion]
        exact e.toEquiv.image_symm_eq_preimage _ }
  refine Canon.fundamentalGroup_map_injective_of_comp (g := (e.symm : C(M, Shrink.{0} M))) ?_
  exact injective_map_torus_type (forall_bicollar_exists_ball_of_homeomorph e.symm hirr)
    ⟨fun S => hsf.false (S.map e)⟩ T₀ i x

end Manifold3.BoundaryTori
