/-
The doubled annuli of a least mirror surface are injective.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.AnnulusDouble
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DeleteRegion
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubledCut
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TubeRegion
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Doubled annuli of a least surface

The preimage in the double of an annulus of a mirror surface is a bicollared torus.  It lies in no
ball, as the fold of the core of the annulus is essential; and it bounds no solid torus, as the
fold of the solid torus would be a region to delete.  So it is injective.

## Main results

* `LowDimensionalTopology.Chambers.isCyclic_range_annulus`: an embedded annulus has cyclic image on
  fundamental groups.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.isPi1Injective_preimage`: the torus is injective.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open Canon (Labelling TwoSidedCut manifoldBoundary)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- The fundamental group of the circle times an interval is cyclic. -/
theorem isCyclic_fundamentalGroup_circle_interval (p : Circle × I) :
    IsCyclic (FundamentalGroup (Circle × I) p) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := Circle) p.1 1
  refine isCyclic_of_injective (G := FundamentalGroup (Circle × I) p) (G' := Multiplicative ℤ)
    (Circle.degreeEquiv.toMonoidHom.comp (e.toMonoidHom.comp
      (FundamentalGroup.map (⟨Prod.fst, continuous_fst⟩ : C(Circle × I, Circle)) p)))
    (Circle.degreeEquiv.injective.comp (e.injective.comp fun a b hab => ?_))
  obtain ⟨z, s⟩ := p
  have hl : Path.Homotopic.projLeft (FundamentalGroup.toPath a) =
      Path.Homotopic.projLeft (FundamentalGroup.toPath b) := hab
  show FundamentalGroup.toPath a = FundamentalGroup.toPath b
  rw [← Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath a),
    ← Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath b), hl,
    Subsingleton.elim (Path.Homotopic.projRight (FundamentalGroup.toPath a))
      (Path.Homotopic.projRight (FundamentalGroup.toPath b))]

/-- The fundamental group of an annulus has cyclic image. -/
theorem isCyclic_range_annulus {M : Type*} [TopologicalSpace M] (j : C(Circle × I, M))
    (hj : IsEmbedding j) (u : range j) : IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range j, M)) u).range := by
  have : IsCyclic (FundamentalGroup (range j) u) := by
    let e := hj.toHomeomorph
    have := isCyclic_fundamentalGroup_circle_interval (e.symm u)
    refine isCyclic_of_injective
      (FundamentalGroup.map (e.symm : C(range j, Circle × I)) u) ?_
    refine Canon.fundamentalGroup_map_injective_of_comp (g := (e : C(Circle × I, range j))) ?_
    rw [show ((e : C(Circle × I, range j)).comp (e.symm : C(range j, Circle × I))) =
      ContinuousMap.id _ from ContinuousMap.ext fun x => e.apply_symm_apply x]
    exact Canon.fundamentalGroup_map_id_injective u
  exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : X} {V : Type*}
  [MulAction (FundamentalGroup X x₀) V] {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- **Doubled annuli of a least surface are injective.**  In an irreducible double of a manifold
none of whose boundary components has cyclic image in the fundamental group, the preimage of an
annulus of a least mirror surface is injective on fundamental groups. -/
theorem IsLeast.isPi1Injective_preimage {S : MirrorSurface T B} (hS : S.IsLeast)
    (D : Doubling X M) (hseam : D.seam = manifoldBoundary 3 X) (hirr : Manifold3.IsIrreducible M)
    (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
    {y₀ : X} (hy₀ : y₀ ∈ S.surface) (j : C(Circle × I, X)) (hj : Injective j)
    (hrange : range j = connectedComponentIn S.surface y₀)
    (hrim : ∀ p, j p ∈ manifoldBoundary 3 X ↔ p.2 = 0 ∨ p.2 = 1) :
    Manifold3.IsPi1Injective (D.fold ⁻¹' connectedComponentIn S.surface y₀) := by
  classical
  obtain ⟨C, hC, hCb⟩ := S.exists_cut
  have hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam :=
    fun s t => by rw [hseam]; exact hCb s t
  set a := connectedComponentIn S.surface y₀ with hadef
  have hjS : range j ⊆ C.surface := by
    rw [hrange, hC]; exact connectedComponentIn_subset _ _
  obtain ⟨h, hh, hhr, hfold⟩ := D.exists_torus_preimage j hj (by rw [hseam]; exact hrim)
  rw [hrange] at hhr
  -- the bicollar
  let DC := D.doubledCut hCs
  have hhmem : ∀ p, h p ∈ DC.surface := fun p => by
    show D.fold (h p) ∈ C.surface
    exact hjS ⟨(p.1, Doubling.circleHeight p.2), (hfold p.1 p.2).symm⟩
  let κ : Canon.Torus → DC.surface := fun p => ⟨h p, hhmem p⟩
  have hκ : IsOpenEmbedding κ := by
    refine ⟨hh.codRestrict _ hhmem, ?_⟩
    have hr : range κ = Subtype.val ⁻¹' (D.fold ⁻¹' (S.surface \ a))ᶜ := by
      ext s
      constructor
      · rintro ⟨p, rfl⟩ hp
        exact hp.2 (hhr.le (mem_range_self p))
      · intro hs
        have hsS : D.fold s ∈ S.surface := hC.le s.2
        obtain ⟨p, hp⟩ := hhr.ge (show D.fold (s : M) ∈ a from by_contra fun h' => hs ⟨hsS, h'⟩)
        exact ⟨p, Subtype.ext hp⟩
    rw [hr]
    exact ((S.isSurface.isClosed_component y₀).2.preimage
      D.fold.continuous).isOpen_compl.preimage continuous_subtype_val
  let e : Canon.Torus × ℝ → M := fun q => DC.collar (κ q.1, q.2)
  have he : IsOpenEmbedding e := DC.isOpenEmbedding.comp (hκ.prodMap IsOpenEmbedding.id)
  have he0 : (fun p => e (p, 0)) = h := funext fun p => DC.collar_zero _
  have hea : range (fun p => e (p, 0)) = D.fold ⁻¹' a := by rw [he0, hhr]
  rcases NormalSurfaces.CompressedTorus.exists_tube_or_nullhomotopic hirr he with
    hinj | ⟨τ, ⟨f, hf, hfτ⟩, hτ⟩ | hnull
  · rwa [hea] at hinj
  · -- a solid torus: its fold is deleted
    exfalso
    have hfa : f '' (univ ×ˢ sphere 0 1) = D.fold ⁻¹' a := by
      rw [← hea, ← hτ]
      ext y
      constructor
      · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
        refine ⟨_, mem_range_self (z, ⟨w, hw⟩), ?_⟩
        exact hfτ _
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨(p.1, (p.2 : ℂ)), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 p.2.norm_coe⟩,
          (hfτ (Canon.SolidTorus.boundaryMap p)).symm⟩
    have hz : ∀ t, D.flip (e ((1, 1), t)) = e ((1, 1), t) := fun t => by
      have h1 : Doubling.circleHeight 1 = 0 := by
        ext; simp [Doubling.circleHeight]
      have hseamh : D.flip (h (1, 1)) = h (1, 1) := by
        refine D.flip_eq_self_iff.2 ⟨D.fold (h (1, 1)), ?_, ?_⟩
        · rw [hfold, h1, hseam]
          exact (hrim _).2 (.inl rfl)
        · obtain ⟨b, x, hb⟩ := D.exists_copy (h (1, 1))
          rw [← hb, D.fold_copy]
          refine D.copy_seam ?_ _ _
          rw [← D.fold_copy b x, hb, hfold, h1, hseam]
          exact (hrim _).2 (.inl rfl)
      refine (D.flip_doubledCollar hCs (κ (1, 1)) t).trans ?_
      show DC.collar (_, t) = DC.collar (κ (1, 1), t)
      congr 2
      exact Subtype.ext hseamh
    obtain ⟨K, hK, haK, hW, hcl, hint, h₁, h₂⟩ := D.exists_region_of_tube hf hfa he hea (1, 1) hz
    have hjc : IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
    have hcyc := isCyclic_range_annulus j hjc
    rw [hrange] at hcyc
    exact hS.false_of_region C hC hCb hy₀ hcyc hnc hK haK hW hcl hint h₁ h₂
  · -- a ball: the core would be inessential
    exfalso
    let γ : C(Circle, M) := ⟨fun z => h (z, 1), by fun_prop⟩
    obtain ⟨y, hy⟩ := hnull γ (by rw [he0]; exact range_subset_iff.2 fun z => mem_range_self (z, 1))
    let γ' : C(Circle, a) := ⟨fun z => ⟨D.fold (γ z), hhr.le (mem_range_self (z, 1))⟩, by fun_prop⟩
    have hnull' : γ'.Nullhomotopic := Canon.nullhomotopic_of_injective
      ⟨Subtype.val, continuous_subtype_val⟩ γ' ((S.isPi1Injective.connectedComponentIn y₀) _)
      ⟨D.fold y, (ContinuousMap.Homotopic.refl D.fold).comp hy⟩
    let ej : range j ≃ₜ Circle × I :=
      ((j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph).symm
    let p : C(a, Circle) := ⟨fun x => (ej ⟨x, hrange.ge x.2⟩).1, by fun_prop⟩
    have hid : p.comp γ' = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
      show (ej ⟨D.fold (h (z, 1)), _⟩).1 = z
      rw [show ej ⟨D.fold (h (z, 1)), _⟩ = (z, Doubling.circleHeight 1) from
        ej.symm.injective (by
          rw [ej.symm_apply_apply]
          exact Subtype.ext (hfold z 1))]
    have := hnull'.comp_right p
    rw [hid] at this
    exact Canon.not_nullhomotopic_id_sphere (E := ℂ) this

end MirrorSurface

end LowDimensionalTopology.Chambers

end
