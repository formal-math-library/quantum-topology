/-
A disc with fewest crossings meets the cusps as a normal cut does.
-/
import Canon.Lemmas.Port.Manifold.Hierarchy.DiscExtension
import Canon.Lemmas.Topology.CircleMaps
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.LevelStage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Shortcut

/-!
# Discs with fewest crossings as stages

A banded disc of a level, the rim bounding no disc in the boundary and transverse to the frontier
of the cusp part, that no simple closed curve of the boundary, null in the manifold and not in the
boundary, beats in crossings, is a stage: it has no shortcuts, and its bigons along the boundary
are trivial as it lifts to copies of itself.  What follows for its rim is proved for all stages.

## Main results

* `Manifold3.Hyperbolisation.boundsDiscIn_of_nullhomotopic`
* `Manifold3.Hyperbolisation.IsTowerShape.exists_discStage`
-/

noncomputable section

open Set Function Metric Topology TopManifold
open NormalSurfaces.Haken.Hierarchy

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E]

/-- A simple closed curve that is null in the boundary bounds a disc there. -/
theorem boundsDiscIn_of_nullhomotopic {A : Set E} (hM : IsTopologicalManifold 3 A)
    (c : C(Circle, setBoundary A)) (hc : Injective c) (hn : c.Nullhomotopic) :
    Canon.BoundsDiscIn (setBoundary A) (range fun u => (c u : E)) := by
  classical
  obtain ⟨f, hf, hfA, hfc⟩ := Port.Chartwise.exists_disc_of_nullhomotopic c hn
  let F : ℂ → setBoundary A := fun z => if h : f z ∈ setBoundary A then ⟨f z, h⟩ else c 1
  have hFf : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : E) = f z := fun z hz => by
    simp only [F, dif_pos (hfA hz)]
  have hF : ContinuousOn F (closedBall 0 1) :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 (hf.congr hFf)
  have hFs : ∀ z (hz : z ∈ sphere (0 : ℂ) 1), F z = c ⟨z, hz⟩ := fun z hz =>
    Subtype.ext ((hFf z (sphere_subset_closedBall hz)).trans (hfc ⟨z, hz⟩))
  obtain ⟨D, hD, hDs⟩ := Canon.exists_isDiscMap_of_injOn_sphere (hasPlaneCharts_setBoundary hM) hF
    fun u hu v hv h => by
      rw [hFs u hu, hFs v hv] at h
      exact congrArg (fun w : Circle => (w : ℂ)) (hc h)
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm p ∈ closedBall (0 : ℂ) 1 :=
    fun p => mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 p.2)
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → E := fun p => (D (L.symm p) : E)
  have hg : Continuous g := continuous_subtype_val.comp
    (hD.continuousOn.comp_continuous (L.symm.continuous.comp continuous_subtype_val) hL)
  refine ⟨g, (hg.isClosedEmbedding fun p q h => Subtype.ext (L.symm.injective
    (hD.injOn (hL p) (hL q) (Subtype.ext h)))).isEmbedding,
    range_subset_iff.2 fun p => (D _).2, ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hzD⟩ := hDs.le (mem_image_of_mem D
      (show L.symm p ∈ sphere (0 : ℂ) 1 by simpa using hp))
    exact ⟨⟨z, hz⟩, congrArg Subtype.val ((hFs z hz).symm.trans hzD)⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw, hwD⟩ := hDs.ge (mem_image_of_mem F
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))
    refine ⟨⟨L w, by simpa using sphere_subset_closedBall hw⟩, by simpa using hw, ?_⟩
    show (D (L.symm (L w)) : E) = c u
    rw [L.symm_apply_apply, hwD, hFs _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))]
    rfl

variable [NormedSpace ℝ E] {A C L P S H : Set E}

/-- **A disc with fewest crossings is a stage.** -/
theorem IsTowerShape.exists_discStage (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    (hb : IsPolyhedralBand A S H)
    (hQ : IsTransverseBand S H (C ∩ outerBoundary A C))
    (hdisc : Nonempty ((Subtype.val ⁻¹' S : Set A) ≃ₜ closedBall (0 : ℂ) 1))
    (hrim : ¬ Canon.BoundsDiscIn (setBoundary A) (S ∩ setBoundary A))
    (hle : ∀ (k : C(Circle, setBoundary A)) (D : ℂ → E), Injective k → ¬ k.Nullhomotopic →
      ContinuousOn D (closedBall 0 1) → MapsTo D (closedBall 0 1) A → (∀ u : Circle, D u = k u) →
      ((C ∩ outerBoundary A C) ∩ range fun u => (k u : E)).Finite →
      ((C ∩ outerBoundary A C) ∩ S).ncard ≤
        ((C ∩ outerBoundary A C) ∩ range fun u => (k u : E)).ncard) :
    ∃ T : Canon.TwoSidedCut A, T.surface = Subtype.val ⁻¹' S ∧
      IsRimStage T (boundary 3 A) (Subtype.val ⁻¹' C)
        (Subtype.val ⁻¹' (C ∩ outerBoundary A C)) (Subtype.val ⁻¹' L) := by
  have hA : IsCompact A := Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron
  have hCb : C ∩ outerBoundary A C ⊆ setBoundary A := inter_subset_left.trans h.cusp_subset
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  obtain ⟨T, hT, hTB, hTH⟩ := hb.exists_twoSidedCut hA
  obtain ⟨ψ⟩ := hdisc
  -- the rim circle
  have hmem : ∀ w : closedBall (0 : ℂ) 1, (ψ.symm w : A) ∈ boundary 3 A ↔ ‖(w : ℂ)‖ = 1 := by
    intro w
    rw [← hb.witness.1.mem_boundary_subtype_iff (ψ.symm w), ← TopManifold.image_boundary ψ.symm,
      ψ.symm.injective.mem_set_image, boundary_complexClosedBall]
    rfl
  let cA : C(Circle, A) := ⟨fun u => ψ.symm ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
    by fun_prop⟩
  have hcAi : Injective cA := fun u v huv => Circle.coe_injective
    (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (ψ.symm.injective (Subtype.ext huv)))
  have hcAr : range cA = (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A := by
    refine Subset.antisymm (range_subset_iff.2 fun u =>
      ⟨(ψ.symm _).2, (hmem _).2 (Circle.norm_coe u)⟩) ?_
    rintro y ⟨hyS, hyb⟩
    have hy : ‖(ψ ⟨y, hyS⟩ : ℂ)‖ = 1 := (hmem _).1 (by rwa [ψ.symm_apply_apply])
    refine ⟨⟨ψ ⟨y, hyS⟩, mem_sphere_zero_iff_norm.2 hy⟩, ?_⟩
    exact congrArg Subtype.val (ψ.symm_apply_apply ⟨y, hyS⟩)
  let c : C(Circle, setBoundary A) := ⟨fun u => ⟨cA u, mem_image_of_mem _
    (hcAr.le (mem_range_self u)).2⟩, by fun_prop⟩
  have hc : Injective c := fun u v huv => hcAi (Subtype.ext (congrArg Subtype.val huv :))
  have hcS : range (fun u => (c u : E)) = S ∩ setBoundary A := by
    show range (Subtype.val ∘ cA) = _
    rw [range_comp, hcAr, setBoundary, image_preimage_inter]
  have hcn : ¬ c.Nullhomotopic := fun hn => hrim (hcS ▸ boundsDiscIn_of_nullhomotopic h.isManifold c hc hn)
  have hcomp : ∀ z ∈ T.surface ∩ boundary 3 A,
      range cA = connectedComponentIn (T.surface ∩ boundary 3 A) z := fun z hz => by
    rw [hT] at hz ⊢
    refine Subset.antisymm ((isPreconnected_range cA.continuous).subset_connectedComponentIn
      (hcAr.ge hz) hcAr.le) ((connectedComponentIn_subset _ _).trans hcAr.ge)
  have := hA
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hrimmed : IsRimmedCut T (boundary 3 A) := by
    refine ⟨hTB, fun z hz => ⟨cA, (cA.continuous.isClosedEmbedding hcAi).isEmbedding, hcomp z hz,
      univ, isOpen_univ, by rw [inter_univ, hT, hcAr]⟩, fun e he heS hn => hcn ?_⟩
    let k : C(boundary 3 A, setBoundary A) :=
      ⟨fun x => ⟨(x : A), mem_image_of_mem _ x.2⟩, by fun_prop⟩
    have hki : Injective (k.comp e) := fun u v huv => he.injective
      (Subtype.ext (Subtype.ext (congrArg Subtype.val huv :)))
    have hsub : range (fun u => ((k.comp e) u : E)) ⊆ range fun u => (c u : E) := by
      rintro _ ⟨u, rfl⟩
      exact hcS.ge ⟨hT.le (heS u), ((k.comp e) u).2⟩
    -- an embedded circle in the rim is all of it
    have hsub' : range (k.comp e) ⊆ range c := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hsub ⟨u, rfl⟩
      exact ⟨v, Subtype.ext hv⟩
    let he' := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
    let f : C(Circle, Circle) := ⟨fun u => he'.symm ⟨k (e u), hsub' (mem_range_self u)⟩,
      he'.symm.continuous.comp ((k.comp e).continuous.subtype_mk _)⟩
    have hf : ∀ u, c (f u) = k (e u) := fun u =>
      congrArg Subtype.val (he'.apply_symm_apply ⟨k (e u), hsub' (mem_range_self u)⟩)
    have hfi : Injective f := fun u v huv => hki (by
      show k (e u) = k (e v)
      rw [← hf u, ← hf v, huv])
    let g : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f ⟨hfi,
        Circle.surjective_of_continuous_of_injective f.continuous hfi⟩) f.continuous
    have heq : c = (k.comp e).comp ⟨g.symm, g.symm.continuous⟩ := ContinuousMap.ext fun u => by
      show c u = k (e (g.symm u))
      rw [← hf, show f (g.symm u) = u from g.apply_symm_apply u]
    rw [heq]
    exact (hn.comp_right k).comp_left _
  have hfin : ((C ∩ outerBoundary A C) ∩ S).Finite := hQ.1
  have hshort : HasNoShortcut T.surface (Subtype.val ⁻¹' (C ∩ outerBoundary A C)) := by
    rw [hT]
    let θ : S ≃ₜ closedBall (0 : ℂ) 1 := Homeomorph.trans
      { toFun := fun x => (⟨⟨x, hSA x.2⟩, x.2⟩ : (Subtype.val ⁻¹' S : Set A))
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } ψ
    exact hasNoShortcut_of_circles h.isManifold hCb hSA hfin ⟨θ⟩ c hc hcS hcn
      (hs.exists_frontier_circle h) hle
  have hbigons : HasRimBigons T.surface (boundary 3 A) := by
    rw [hT]
    intro W _ p hp Γ hΓ t t' htt' _ hB _ hS hcomp'
    have := h.isManifold.toOther.locallyPathConnectedSpace
    have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
      Metric.simplyConnectedSpace_closedBall 0 zero_le_one
    have : SimplyConnectedSpace (Subtype.val ⁻¹' S : Set A) :=
      ψ.toHomotopyEquiv.simplyConnectedSpace
    have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    have : LocallyPathConnectedSpace (Subtype.val ⁻¹' S : Set A) :=
      ψ.isOpenEmbedding.locallyPathConnectedSpace
    obtain ⟨σ, hσp, -, hσr⟩ := exists_section_component hp.isCoveringMap (w := Γ t) hS
    have hmem' : ∀ u, cA u ∈ (Subtype.val ⁻¹' S : Set A) := fun u => (hcAr.le (mem_range_self u)).1
    have hin : ∀ y ∈ range σ, p y ∈ boundary 3 A → y ∈ range fun u => σ ⟨cA u, hmem' u⟩ := by
      rintro _ ⟨x, rfl⟩ hy
      rw [hσp] at hy
      obtain ⟨u, hu⟩ := hcAr.ge (show (x : A) ∈ _ from ⟨x.2, hy⟩)
      exact ⟨u, congrArg σ (Subtype.ext hu)⟩
    refine (isPreconnected_range (σ.continuous.comp (cA.continuous.subtype_mk _))
      ).subset_connectedComponentIn ?_ ?_
      (hin _ (hσr.ge hcomp') (hB (right_mem_Icc.2 htt'.le)))
    · exact hin _ (hσr.ge (mem_connectedComponentIn hS)) (hB (left_mem_Icc.2 htt'.le))
    · rintro _ ⟨u, rfl⟩
      show p (σ ⟨cA u, hmem' u⟩) ∈ (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A
      rw [hσp]
      exact hcAr.le (mem_range_self u)
  have hcusp : (Subtype.val ⁻¹' C : Set A) ⊆ boundary 3 A := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := h.cusp_subset hx
    exact Subtype.ext hyx ▸ hy
  refine ⟨T, hT, hrimmed, hbigons, ⟨hs.exists_frontier_circle h, ?_, hQ.both_sides
      (hCb.trans (setBoundary_subset A)) hT hTH⟩, hshort, exists_boundary_chart h.isManifold,
    (Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed.preimage
      continuous_subtype_val, hcusp, preimage_frontier_eq, hs.injective, hs.hasCuspCases h,
    h.isOpen_inner, preimage_mono (hs.sides_subset_frontier h.sides_subset), hs.annulus_sides h⟩
  rw [hT, ← preimage_inter]
  exact hfin.preimage Subtype.val_injective.injOn

end Manifold3.Hyperbolisation

end
