import Canon.Lemmas.RibbonDiagram.Sweep.Planar

/-!
# Regions and faces of a connected picture

If only the last cap of a finished picture joined a region to itself, the regions are the faces
of its link diagram.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

open CombinatorialMapB Module in
/-- A counting bound for a combinatorial map whose darts see regions: if the coboundary of every
function on the faces is the coboundary of a function of the regions, then the number of faces
is less than the number of regions plus the number of connected pieces. -/
theorem numOrbits_faces_lt_of_region_potential {D Q : Type*} [Fintype D] [Fintype Q]
    [Nonempty Q] (σ α : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (κ : D → Q)
    (h : ∀ g ∈ fixedFunctions ℚ ({σ * α} : Set (Equiv.Perm D)),
      ∃ w : Q → ℚ, ∀ d, g d - g (α d) = w (κ d) - w (κ (α d))) :
    numOrbits ({σ * α} : Set (Equiv.Perm D)) <
      Fintype.card Q + numOrbits ({σ, α} : Set (Equiv.Perm D)) := by
  classical
  -- the coboundary of the functions of the regions
  let G : (Q → ℚ) →ₗ[ℚ] (D → ℚ) :=
    { toFun := fun w d => w (κ d) - w (κ (α d))
      map_add' := by
        intro a b
        funext d
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c a
        funext d
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hsub : LinearMap.range (faceCoboundary ℚ σ α) ≤ LinearMap.range G := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨w, hw⟩ := h g.1 g.2
    refine ⟨w, ?_⟩
    funext d
    rw [faceCoboundary_apply]
    exact (hw d).symm
  have h1 := Submodule.finrank_mono hsub
  have h2 := LinearMap.finrank_range_add_finrank_ker (faceCoboundary ℚ σ α)
  have h3 := finrank_ker_faceCoboundary_le (K := ℚ) (σ := σ) hα
  have h4 := LinearMap.finrank_range_add_finrank_ker G
  have h5 : finrank ℚ (Q → ℚ) = Fintype.card Q := Module.finrank_fintype_fun_eq_card ℚ
  have hF : finrank ℚ (fixedFunctions ℚ ({σ * α} : Set (Equiv.Perm D))) =
      numOrbits ({σ * α} : Set (Equiv.Perm D)) := finrank_fixedFunctions ℚ _
  -- the constant functions of the regions have coboundary zero
  have h6 : 0 < finrank ℚ (LinearMap.ker G) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨fun _ => 1, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      funext d
      exact sub_self 1
    · intro h0
      have h7 := congrFun (congrArg Subtype.val h0) (Classical.arbitrary Q)
      exact one_ne_zero h7
  omega

/-- The region seen by a dart of a picture drawn by events that fit is the name of a numbered
region. -/
theorem Reach.kappa_mem {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (d : Fin x.2.crossings.length × ZMod 4) :
    r.kappa d ∈ (Finset.range r.fresh).image r.name := by
  have hd : (d.1 : ℕ) < r.corners.length := by
    rw [h.length_corners]
    exact d.1.2
  refine Finset.mem_image.2 ⟨r.corner d.1 d.2, Finset.mem_range.2 ?_, rfl⟩
  unfold RegionState.corner
  rw [List.getD_eq_getElem _ _ hd]
  exact h.wf.corners_lt _ (List.getElem_mem hd) d.2

/-- If only the last cap joined a region to itself, the diagram has `numCrossings + 2` faces. -/
theorem Reach.numFaces_eq {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (hs : s.crossings ≠ [])
    (hself : r.selfMerges = 1) : (s.diagram h₁ h₂ hχ).numFaces = s.crossings.length + 2 := by
  classical
  have hcard := h.card_names
  simp only [List.length_nil, hself] at hcard
  have hne : ((Finset.range r.fresh).image r.name).Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty ↥((Finset.range r.fresh).image r.name) := hne.to_subtype
  have hpl : (s.diagram h₁ h₂ hχ).numFaces =
      s.crossings.length + 2 * (s.diagram h₁ h₂ hχ).numPieces := (s.diagram h₁ h₂ hχ).numFaces_eq
  have hle := h.le_numFaces h₁ h₂ hχ hs
  have key := numOrbits_faces_lt_of_region_potential (s.diagram h₁ h₂ hχ).rotPerm
    (s.diagram h₁ h₂ hχ).edgePerm (s.diagram h₁ h₂ hχ).edge_edge
    (fun d => (⟨r.kappa d, h.kappa_mem d⟩ : ↥((Finset.range r.fresh).image r.name))) ?_
  · rw [← Diagram.numCycles_eq_numOrbits, Diagram.PD.numOrbits_rotPerm_edgePerm,
      Fintype.card_coe] at key
    have hF : (s.diagram h₁ h₂ hχ).numFaces =
        Diagram.numCycles ((s.diagram h₁ h₂ hχ).rotPerm * (s.diagram h₁ h₂ hχ).edgePerm) := rfl
    omega
  · intro g hg
    -- the coboundary of a function on the faces is a flow
    have hrot : ∀ d : Fin s.crossings.length × ZMod 4, g (s.edge d) = g (d.1, d.2 + 1) :=
      fun d => (CombinatorialMapB.apply_eq_of_mem_fixedFunctions_faces
        (s.diagram h₁ h₂ hχ).edge_edge hg d).symm
    obtain ⟨u, hu⟩ := h.exists_region_potential (fun d => g d - g (s.edge d))
      (fun d => by rw [h₁ d]; ring) (fun c => by
        simp only [hrot, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun i => g (c, i)).symm)
    exact ⟨fun q => u q.1, hu⟩

end RibbonDiagramB
