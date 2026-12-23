/-
The linear map that moves the ends of tangles off the marked points exists.
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcMain
import Canon.Lemmas.Links5.Proofs.EndShift.Unique
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# Existence of the map that moves the ends

An isotopy of a marked surface that moves the marked points slightly along the boundary induces a
homomorphism of skein algebras of marked surfaces, and with all states `+` the tangles over the
moved points give one into the stated skein algebra of the surface without the marked points.  Its
values are combinations of tangles whose states are all `+`.  So the linear map
`Published5.IsShiftHom` exists.

## Main results

* `Links5.exists_algHom_of_movesForward`: the homomorphism, in both directions of the boundary.
* `Links5.exists_isShiftHom`: the map `Published5.IsShiftHom` exists.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RelFibred MixedLemmas.Skein Published5 Published5.EndShift

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SecondCountableTopology S] {P : Set S}
  {U : TopologicalSpace.Opens S}

/-- **Moving the ends off the marked points is a homomorphism**, for every marked surface and both
directions of the boundary. -/
theorem exists_algHom_of_movesForward (hU : IsPunctured P U) (o o' : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ f : MullerSkein o P R (r ^ 2) →ₐ[R] StatedSkein (o.restrictOpens U) R r,
      ∀ Ψ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S), MovesForward o' P Ψ →
        ∀ T T', Export.IsPlusStated T' →
          (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
            (fun p : S × ℝ => ((Ψ (1, p.1)).2, p.2)) '' T.1.1 →
          f (MullerSkein.mk o P R (r ^ 2) T) = StatedSkein.mk _ R r T' := by
  obtain ⟨Φ, hΦ, hT⟩ := exists_push o' hU
  have hf := movesForward_of_isEndPush hΦ
  obtain ⟨n, κ, hκ⟩ := exists_isEndCharts o' hU.finite fun x hx =>
    hU.mem_boundary x (hU.notMem x hx)
  set χ := SurfaceDiagram.timeDiffeo Φ hf.fst_eq 1
  -- each moved point is on the edge after its marked point
  have hi : ∀ x ∈ P, ∃ i, (κ i).symm (halfPoint 0 0) = x := fun x hx => by
    rwa [← hκ.range_eq] at hx
  have he : ∀ i, χ ((κ i).symm (halfPoint 0 0)) ∈ edgeAfter U κ i := fun i =>
    forward_mem_edgeAfter hU hκ hf i ⟨one_pos, le_rfl⟩
  have hm : ∀ y ∈ χ '' P, y ∈ (U : Set S) ∩ (𝓡∂ 2).boundary S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := hi x hx
    exact edgeAfter_subset U κ i (he i)
  have hsep : ∀ {A : Set S}, A.Finite → ∀ x ∈ A, connectedComponentIn A x = {x} :=
    fun {A} hA x hx => Subset.antisymm (fun y hy =>
      isPreconnected_connectedComponentIn.constant_of_mapsTo hA.isDiscrete continuousOn_id
        (connectedComponentIn_subset _ _) hy (mem_connectedComponentIn hx))
      (singleton_subset_iff.2 (mem_connectedComponentIn hx))
  have hQ := hsep (hU.finite.image χ)
  have hemb : IsMarkedEmbedding o o P (χ '' P) χ :=
    ⟨χ.contMDiff, χ.injective, o.preserves_of_diffeomorph_family
      (fun t => SurfaceDiagram.timeDiffeo Φ hf.fst_eq t) (contMDiff_snd.comp Φ.contMDiff)
      (Diffeomorph.ext fun p => congrArg Prod.snd (hf.zero p)) 1,
      fun x hx => (SurfaceDiagram.isBoundaryPoint_homeomorph_iff χ.toHomeomorph x).2 hx,
      fun x hx => mem_image_of_mem _ hx, fun x hx y hy h => by
        rw [hQ _ (mem_image_of_mem _ hx), hQ _ (mem_image_of_mem _ hy),
          singleton_eq_singleton_iff] at h
        rw [χ.injective h]⟩
  have hcomp : ∀ x y : U, (x : S) ∈ χ '' P → (y : S) ∈ χ '' P →
      connectedComponentIn ((𝓡∂ 2).boundary U) x = connectedComponentIn ((𝓡∂ 2).boundary U) y →
        connectedComponentIn (χ '' P) (x : S) = connectedComponentIn (χ '' P) (y : S) := by
    intro x y hx hy h
    have h1 := connectedComponentIn_inter_boundary_eq (hm _ hx) (hm _ hy) h
    obtain ⟨x', hx', hxe⟩ := hx
    obtain ⟨y', hy', hye⟩ := hy
    obtain ⟨i, rfl⟩ := hi x' hx'
    obtain ⟨j, rfl⟩ := hi y' hy'
    rw [← hxe, ← hye] at h1 ⊢
    rw [eq_of_mem_edgeAfter hU hκ (he i) (j := j)]
    rw [edgeAfter, connectedComponentIn_eq (he j), ← h1]
    exact mem_connectedComponentIn (edgeAfter_subset U κ i (he i))
  obtain ⟨F, hF⟩ := MullerSkein.exists_algHom_mapEmbedding hemb R (r ^ 2)
  obtain ⟨G, hG⟩ := MullerSkein.exists_algHom_plusLift (o := o) hU.mem_of_isInteriorPoint
    (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2) hcomp R r
    (MullerSkein.mk_plusLift_eq_zero_of_isContractibleArcUnion o hU.mem_of_isInteriorPoint
      (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2) hQ hcomp R r)
  refine ⟨G.comp F, fun Ψ hΨ T T' hp he => ?_⟩
  obtain ⟨T₁, h₁, e₁⟩ := hT T
  change G (F _) = _
  rw [hF, hG _ T₁ (isPlusLift_of_isPlusStated h₁ e₁.symm)]
  exact StatedSkein.mk_eq_of_isotopic (hf.isotopicB hU hΨ (.refl T) h₁ hp e₁ he)

/-- **The map that moves the ends off the marked points exists**, for every marked surface. -/
theorem exists_isShiftHom (hU : IsPuncturedSurface P U) (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ f : MullerSkein o P R (r ^ 2) →ₗ[R] plusSubalgebra (o.restrictOpens U) R r,
      IsShiftHom o f := by
  obtain ⟨f, hf⟩ := exists_algHom_of_movesForward (isPunctured_of_isPuncturedSurface hU) o o R r
  have key : ∀ T T', IsEndShift o T T' → f (MullerSkein.mk o P R (r ^ 2) T) =
      StatedSkein.mk _ R r T' := fun T T' ⟨_, hp, Φ, hΦ, he⟩ =>
    hf Φ (movesForward_of_isEndPush hΦ) T T' hp he
  have hmem : ∀ x, f x ∈ plusSubalgebra (o.restrictOpens U) R r := fun x => by
    induction x using MullerSkein.induction_on with
    | hmk T =>
      obtain ⟨T', hT'⟩ := exists_isEndShift o hU T
      rw [key T T' hT']
      exact Submodule.subset_span ⟨T', hT'.2.1, rfl⟩
    | hzero => exact map_zero f ▸ zero_mem _
    | hadd x y hx hy => exact map_add f x y ▸ add_mem hx hy
    | hsmul c x hx => exact map_smul f c x ▸ Subalgebra.smul_mem _ hx c
  exact ⟨(f.codRestrict _ hmem).toLinearMap, hU, key⟩

end Links5
