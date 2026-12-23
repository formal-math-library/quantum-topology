import Canon.Lemmas.RibbonDiagram.Sweep.Connected

/-!
# Regions are faces in a connected picture

If only the last cap of a finished picture joined a region to itself, darts that see one region
lie on one face of its link diagram.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The region seen by a dart of a finished picture is the name of a numbered region. -/
theorem Reach.kappa_mem_names {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (d : Fin s.crossings.length × ZMod 4) :
    r.kappa d ∈ (Finset.range r.fresh).image r.name := by
  have hc : (d.1 : ℕ) < r.corners.length := by
    rw [h.length_corners]
    exact d.1.2
  refine Finset.mem_image.2 ⟨r.corner d.1 d.2, Finset.mem_range.2 ?_, rfl⟩
  unfold RegionState.corner
  rw [List.getD_eq_getElem _ _ hc]
  exact h.wf.corners_lt _ (List.getElem_mem hc) d.2

/-- If only the last cap joined a region to itself, darts that see one region lie on one
face. -/
theorem Reach.sameFace_of_kappa_eq {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (hself : r.selfMerges = 1)
    {d e : Fin s.crossings.length × ZMod 4} (hde : r.kappa d = r.kappa e) :
    LinkPoly.SameFace (s.diagram h₁ h₂ hχ) d e := by
  by_cases hs : s.crossings = []
  · have hl : s.crossings.length = 0 := by rw [hs, List.length_nil]
    exact absurd d.1.2 (by omega)
  -- the map from the faces to the names of the regions
  let σ : Equiv.Perm (s.diagram h₁ h₂ hχ).Dart :=
    (s.diagram h₁ h₂ hχ).rotPerm * (s.diagram h₁ h₂ hχ).edgePerm
  let N : Finset ℕ := (Finset.range r.fresh).image r.name
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) → N :=
    Quotient.lift (fun d => (⟨r.kappa d, h.kappa_mem_names d⟩ : N))
      (fun a b hab => Subtype.ext (h.kappa_eq_of_sameFace h₁ h₂ hχ hab))
  -- it is onto, and there are as many faces as names
  have hsurj : Function.Surjective f := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨c, hc⟩ := h.exists_kappa_eq hs (Finset.mem_range.1 hb)
    exact ⟨Quotient.mk _ c, Subtype.ext hc⟩
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = Nat.card N := by
    have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = s.crossings.length + 2 := by
      rw [← h.numFaces_eq h₁ h₂ hχ hs hself]
      exact (Diagram.numCycles_eq_natCard σ).symm
    have h2 := h.card_names
    rw [hself] at h2
    have h3 : Nat.card N = N.card := Nat.card_eq_finsetCard N
    have h4 : 2 * N.card = 2 + 2 * s.crossings.length + 0 + 2 * 1 := h2
    omega
  obtain ⟨eqv⟩ := Finite.card_eq.1 hcard
  have hinj : Function.Injective f := (Finite.injective_iff_surjective_of_equiv eqv).2 hsurj
  exact Quotient.exact (hinj (Subtype.ext hde))

end RibbonDiagramB
