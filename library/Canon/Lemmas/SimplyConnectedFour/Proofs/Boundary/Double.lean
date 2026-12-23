/-
The double of a simply connected four-manifold with boundary.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.InteriorMove
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Tubes
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.Topology.CollaredPieces

/-!
# The double of a simply connected four-manifold with boundary

A gluing of two simply connected pieces along a connected common end is simply connected, and it
stays so when a closed set is removed from the first piece whose complement in that piece is
simply connected.  So the double of a simply connected four-manifold with connected boundary is a
simply connected closed four-manifold, in which a sphere tube of the piece with simply connected
complement keeps a simply connected complement.

## Main results

* `SimplyConnectedFour.isSimplyConnected_compl_image_glueInl`: gluings.
* `SimplyConnectedFour.simplyConnectedSpace_double`: the double.
* `SimplyConnectedFour.IsSphereTubeIn.isSphereTube_glueInl`: tubes in a closed gluing.
* `SimplyConnectedFour.isSimplyConnected_compl_sphereCore_double`: their complements.
* `SimplyConnectedFour.exists_homeomorph_of_support`: moves of the closed gluing come from the
  piece.
-/

open Set Function Filter Topology
open BordismB (glue glueInl glueInr IsGluing)
open HandleCalculus.Wall (SphereModel IsSphereTube sphereCore)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {m : ℕ} {A L C : BordismB.ClosedOrientedManifold m}

/-- A collar shorter than a given length deforms into its zero level. -/
theorem deformsInto_halfLine_lt (P : Type*) [TopologicalSpace P] {ε : ℝ} :
    {p : EuclideanHalfSpace 1 × P | Manifold.halfLineCoord p.1 < ε}.DeformsInto
      (range fun y : P => (Manifold.halfLineMk 0, y)) := by
  refine ⟨⟨fun p => (Manifold.halfLineMk ((1 - (p.1 : ℝ)) * Manifold.halfLineCoord p.2.1.1),
    p.2.1.2), ?_⟩, fun x => ?_, fun p => ?_, fun t x hx => ?_, fun x => ?_⟩
  · have := Manifold.continuous_halfLineMk
    have := Manifold.continuous_halfLineCoord
    fun_prop
  · simp [Manifold.halfLineMk_coord]
  · have h1 : (1 - (p.1 : ℝ)) * Manifold.halfLineCoord p.2.1.1 ≤
        Manifold.halfLineCoord p.2.1.1 :=
      mul_le_of_le_one_left (Manifold.halfLineCoord_nonneg _) (by linarith [p.1.2.1])
    show Manifold.halfLineCoord (Manifold.halfLineMk _) < ε
    rw [Manifold.halfLineCoord_mk_of_nonneg
      (mul_nonneg (by linarith [p.1.2.2]) (Manifold.halfLineCoord_nonneg _))]
    exact h1.trans_lt p.2.2
  · obtain ⟨y, hy⟩ := hx
    simp [← hy, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  · exact ⟨x.1.2, by simp⟩

/-- A closed set off the outgoing end misses a short collar. -/
theorem exists_collar_disjoint (X : BordismB A L) {S : Set X.carrier} (hS : IsClosed S)
    (h : ∀ y, X.outEnd y ∉ S) :
    ∃ ε : ℝ, 0 < ε ∧ Disjoint S (X.outCollar '' {p | Manifold.halfLineCoord p.1 < ε}) := by
  have hO : IsOpen (X.outCollar ⁻¹' Sᶜ) :=
    hS.isOpen_compl.preimage X.isOpenEmbedding_outCollar.continuous
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := Manifold.halfLineMk 0)) isCompact_univ hO (by
      rintro ⟨t, y⟩ ⟨ht, -⟩
      obtain rfl := mem_singleton_iff.1 ht
      exact h y)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hu.preimage Manifold.continuous_halfLineMk).mem_nhds (hu0 rfl))
  refine ⟨ε, hε, disjoint_left.2 ?_⟩
  rintro _ hs ⟨⟨t, y⟩, ht, rfl⟩
  refine huv (mk_mem_prod (?_ : t ∈ u) (hv (mem_univ y))) hs
  rw [← Manifold.halfLineMk_coord t]
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (Manifold.halfLineCoord_nonneg t)]
  exact ht

/-- **Gluings of simply connected pieces**: a closed set away from the seam with simply connected
complement in the first piece has simply connected complement in the gluing. -/
theorem isSimplyConnected_compl_image_glueInl (X : BordismB A L) (Y : BordismB L C)
    [ConnectedSpace L.carrier] [SimplyConnectedSpace Y.carrier] {S : Set X.carrier}
    (hS : IsClosed S) (hend : ∀ y, X.outEnd y ∉ S) (hS1 : IsSimplyConnected Sᶜ) :
    IsSimplyConnected (X := (glue X Y).carrier) (glueInl X Y '' S)ᶜ := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 m) L.carrier
  obtain ⟨ε, hε, hdisj⟩ := exists_collar_disjoint X hS hend
  have hop : ∀ P : BordismB.ClosedOrientedManifold m,
      IsOpen {p : EuclideanHalfSpace 1 × P.carrier | Manifold.halfLineCoord p.1 < ε} := fun P =>
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have h0 : ∀ (P : BordismB.ClosedOrientedManifold m) (y : P.carrier),
      (Manifold.halfLineMk 0, y) ∈
        {p : EuclideanHalfSpace 1 × P.carrier | Manifold.halfLineCoord p.1 < ε} := fun P y => by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
    rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact isSimplyConnected_compl_image_of_pieces (s₁ := X.outEnd) (s₂ := Y.inEnd)
    ((BordismB.continuous_glueInl X Y).isClosedEmbedding (BordismB.injective_glueInl X Y))
    ((BordismB.continuous_glueInr X Y).isClosedEmbedding (BordismB.injective_glueInr X Y))
    (BordismB.range_glueInl_union_range_glueInr X Y) X.outEnd.continuous
    (fun x y => (BordismB.glueInl_eq_glueInr_iff X Y x y).trans
      ⟨fun ⟨p, hx, hy⟩ => ⟨p, hx.symm, hy.symm⟩, fun ⟨p, hx, hy⟩ => ⟨p, hx.symm, hy.symm⟩⟩)
    (X.isOpenEmbedding_outCollar.isOpenMap _ (hop L))
    (Y.isOpenEmbedding_inCollar.isOpenMap _ (hop L))
    (range_subset_iff.2 fun y => mem_image_of_mem X.outCollar (h0 L y))
    (range_subset_iff.2 fun y => mem_image_of_mem Y.inCollar (h0 L y))
    ((show range X.outEnd = X.outCollar '' range fun y => (Manifold.halfLineMk 0, y) from
      range_comp X.outCollar _) ▸
        (deformsInto_halfLine_lt L.carrier).image X.isOpenEmbedding_outCollar.isEmbedding)
    ((show range Y.inEnd = Y.inCollar '' range fun y => (Manifold.halfLineMk 0, y) from
      range_comp Y.inCollar _) ▸
        (deformsInto_halfLine_lt L.carrier).image Y.isOpenEmbedding_inCollar.isEmbedding)
    hS hdisj hS1

/-- A simply connected whole set is a simply connected space. -/
theorem simplyConnectedSpace_of_univ {X : Type*} [TopologicalSpace X]
    (h : IsSimplyConnected (univ : Set X)) : SimplyConnectedSpace X :=
  have : SimplyConnectedSpace (univ : Set X) := h
  (Homeomorph.Set.univ X).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **A gluing of two simply connected pieces** along a connected end is simply connected. -/
theorem simplyConnectedSpace_glue (X : BordismB A L) (Y : BordismB L C) [ConnectedSpace L.carrier]
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] :
    SimplyConnectedSpace (glue X Y).carrier := by
  refine simplyConnectedSpace_of_univ ?_
  have h := isSimplyConnected_compl_image_glueInl X Y (S := ∅) isClosed_empty
    (fun y => notMem_empty _) (by
      rw [compl_empty]
      exact (Homeomorph.Set.univ X.carrier).toHomotopyEquiv.simplyConnectedSpace)
  exact ((congrArg compl (image_empty (glueInl X Y))).trans compl_empty) ▸ h

variable {L : BordismB.ClosedOrientedManifold 3}

/-- A sphere tube of the first piece is one of a closed gluing. -/
theorem IsSphereTubeIn.isSphereTube_glueInl
    {X : BordismB (BordismB.ClosedOrientedManifold.empty 3) L}
    (Y : BordismB L (BordismB.ClosedOrientedManifold.empty 3)) {F : SphereModel → X.carrier}
    (hF : IsSphereTubeIn X F) : IsSphereTube (glue X Y) (glueInl X Y ∘ F) := by
  have hn : ∀ q, F q ∉ X.outCollar '' {p | p.1.1 0 = 0} := fun q hq =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hF.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint)
      (show F q ∈ (𝓡∂ 4).boundary X.carrier by rw [X.boundary_eq]; exact Or.inr hq)
  exact ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (hF.isLocalDiffeomorph q)
      (BordismB.isLocalDiffeomorphAt_glueInl X Y _ (hn q)),
    (BordismB.injective_glueInl X Y).comp hF.injective,
    fun q => Manifold.Orientation.PreservesAt.comp (BordismB.preservesAt_glueInl X Y _ (hn q))
      (hF.preserves q)
      ((BordismB.isLocalDiffeomorphAt_glueInl X Y _ (hn q)).contMDiffAt.mdifferentiableAt (by simp))
      ((hF.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The core of a tube carried into a gluing. -/
theorem sphereCore_glueInl {X : BordismB (BordismB.ClosedOrientedManifold.empty 3) L}
    (Y : BordismB L (BordismB.ClosedOrientedManifold.empty 3)) (F : SphereModel → X.carrier) :
    sphereCore (W := glue X Y) (glueInl X Y ∘ F) =
      glueInl X Y '' range fun s => F (s, 0) := by
  refine (image_comp (glueInl X Y) F _).trans (congrArg _ (Subset.antisymm ?_ ?_))
  · rintro _ ⟨⟨s, w⟩, (rfl : w = 0), rfl⟩
    exact mem_range_self s
  · rintro _ ⟨s, rfl⟩
    exact ⟨(s, 0), rfl, rfl⟩

variable (M : BordismB (BordismB.ClosedOrientedManifold.empty 3) L) [ConnectedSpace L.carrier]
  [SimplyConnectedSpace M.carrier]

/-- **The double** of a simply connected four-manifold with connected boundary is simply
connected. -/
theorem simplyConnectedSpace_double : SimplyConnectedSpace (glue M M.reverse).carrier :=
  have : SimplyConnectedSpace M.reverse.carrier := ‹SimplyConnectedSpace M.carrier›
  simplyConnectedSpace_glue M M.reverse

/-- A sphere tube with simply connected complement keeps one in the double. -/
theorem isSimplyConnected_compl_sphereCore_double {F : SphereModel → M.carrier}
    (hF : IsSphereTubeIn M F) (h : IsSimplyConnected (range fun s => F (s, 0))ᶜ) :
    IsSimplyConnected (sphereCore (W := glue M M.reverse) (glueInl M M.reverse ∘ F))ᶜ := by
  have : SimplyConnectedSpace M.reverse.carrier := ‹SimplyConnectedSpace M.carrier›
  rw [sphereCore_glueInl]
  refine isSimplyConnected_compl_image_glueInl M M.reverse
    (isCompact_range (hF.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed ?_ h
  rintro y ⟨s, hs⟩
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (((hF.isLocalDiffeomorph (s, 0)).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint)
    (show F (s, 0) ∈ (𝓡∂ 4).boundary M.carrier by
      rw [show F (s, 0) = M.outEnd y from hs]
      exact BordismB.outEnd_mem_boundary M y)

/-- Such a complement has no first homology. -/
theorem subsingleton_integralH1_compl_sphereCore_double {F : SphereModel → M.carrier}
    (hF : IsSphereTubeIn M F) (h : IsSimplyConnected (range fun s => F (s, 0))ᶜ) :
    Subsingleton (SingularHomology.integralH1
      ↥(sphereCore (W := glue M M.reverse) (glueInl M M.reverse ∘ F))ᶜ) :=
  have : SimplyConnectedSpace ↥(sphereCore (W := glue M M.reverse) (glueInl M M.reverse ∘ F))ᶜ :=
    isSimplyConnected_compl_sphereCore_double M hF h
  Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv

omit [ConnectedSpace L.carrier] [SimplyConnectedSpace M.carrier] in
/-- **A topological move of the piece**: a homeomorphism of a gluing which rests outside the
interior of the first piece comes from one of the piece which rests on the boundary. -/
theorem exists_homeomorph_of_support {Y : BordismB L (BordismB.ClosedOrientedManifold.empty 3)}
    (φ : (glue M Y).carrier ≃ₜ (glue M Y).carrier)
    (hfix : ∀ z ∉ glueInl M Y '' (𝓡∂ 4).interior M.carrier, φ z = z) :
    ∃ ψ : M.carrier ≃ₜ M.carrier, (∀ x, glueInl M Y (ψ x) = φ (glueInl M Y x)) ∧
      ∀ y, ψ (M.outEnd y) = M.outEnd y := by
  set O : Set (glue M Y).carrier := glueInl M Y '' (𝓡∂ 4).interior M.carrier
  have hj := ((BordismB.continuous_glueInl M Y).isClosedEmbedding
    (BordismB.injective_glueInl M Y)).isEmbedding
  have hmaps : ∀ z, z ∈ range (glueInl M Y) ↔ φ z ∈ range (glueInl M Y) := fun z => by
    by_cases hz : z ∈ O
    · have hz' : φ z ∈ O := by
        by_contra h
        have e : φ z = z := φ.injective (hfix _ h)
        exact h (e.symm ▸ hz)
      exact ⟨fun _ => image_subset_range _ _ hz', fun _ => image_subset_range _ _ hz⟩
    · exact iff_of_eq (congrArg (fun w => w ∈ range (glueInl M Y)) (hfix z hz).symm)
  let ψ : M.carrier ≃ₜ M.carrier := hj.toHomeomorph.trans
    ((φ.subtype hmaps).trans hj.toHomeomorph.symm)
  have hψ : ∀ x, glueInl M Y (ψ x) = φ (glueInl M Y x) := fun x =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
  refine ⟨ψ, hψ, fun y => BordismB.injective_glueInl M Y ((hψ _).trans (hfix _ ?_))⟩
  rintro ⟨w, hw, he⟩
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
    (BordismB.injective_glueInl M Y he ▸ BordismB.outEnd_mem_boundary M y)

end SimplyConnectedFour

end
