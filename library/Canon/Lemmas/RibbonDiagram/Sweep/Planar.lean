import Canon.Lemmas.RibbonDiagram.Sweep.Code
import Canon.Lemmas.RibbonDiagram.Sweep.Count
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.LinkPoly.ConwayPotential

/-!
# The link diagram of a finished picture

The crossings and the arcs of a finished picture satisfy Euler's formula
(`RibbonDiagramB.Reach.isPlanarPairing`) and make a link diagram; its faces lie in regions, and it
has at least as many faces as regions.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The region seen by a dart is the region seen by the next dart around its face. -/
theorem Reach.kappa_rotPerm_mul_edgePerm {s : LinkState C} {r : RegionState}
    (h : Reach ([], s) r) (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (d : Fin s.crossings.length × ZMod 4) :
    r.kappa (((s.diagram h₁ h₂ hχ).rotPerm * (s.diagram h₁ h₂ hχ).edgePerm) d) = r.kappa d :=
  h.kappa_rot_edge d

/-- Darts on one face see one region. -/
theorem Reach.kappa_eq_of_sameFace {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    {d e : Fin s.crossings.length × ZMod 4}
    (hde : LinkPoly.SameFace (s.diagram h₁ h₂ hχ) d e) : r.kappa d = r.kappa e :=
  CombinatorialMapB.eq_of_sameCycle (h.kappa_rotPerm_mul_edgePerm h₁ h₂ hχ) hde

/-- There are at least as many faces as regions. -/
theorem Reach.le_numFaces {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (hs : s.crossings ≠ []) :
    s.crossings.length + 1 + r.selfMerges ≤ (s.diagram h₁ h₂ hχ).numFaces := by
  classical
  -- the regions are the values of `kappa`, which is a function of the faces
  let σ : Equiv.Perm (Fin s.crossings.length × ZMod 4) :=
    (s.diagram h₁ h₂ hχ).rotPerm * (s.diagram h₁ h₂ hχ).edgePerm
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ :=
    Quotient.lift (fun d => r.kappa d) fun d e hde => h.kappa_eq_of_sameFace h₁ h₂ hχ hde
  have hsub : (Finset.range r.fresh).image r.name ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd⟩ := h.exists_kappa_eq hs (Finset.mem_range.mp hb)
    exact Finset.mem_image.mpr ⟨Quotient.mk _ d, Finset.mem_univ _, hd⟩
  have hcard : ((Finset.range r.fresh).image r.name).card ≤ (s.diagram h₁ h₂ hχ).numFaces := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ]
    exact le_of_eq (by unfold Diagram.PD.numFaces Diagram.numCycles; congr!)
  have hnames := h.card_names
  simp only [List.length_nil, add_zero] at hnames
  omega

end RibbonDiagramB
