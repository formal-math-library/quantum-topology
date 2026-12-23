/-
Coordinate discs of a stable curve at critical points, branches and marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Piece
import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# The discs of a branched cover

`CoverDiscs C` records coordinates of radius `2` with disjoint closed discs at the critical points
of a cover of the sphere by `C`, at the branches and at the marks.  The discs at critical points
and branches are cut out at radius `1`; what is left is `CoverDiscs.core`, and the annuli
`1 < ‖z‖ < 2` are the collars along which the models are glued.

## Main definitions

* `CoverDiscs C`, `CoverDiscs.center`, `CoverDiscs.core`, `CoverDiscs.collar`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- Coordinates of radius `2` at `crit` critical points, at all branches and at all marks of a
stable curve, with disjoint closed discs. -/
structure CoverDiscs (C : StableNodalCurve g n) where
  /-- The number of critical points. -/
  crit : ℕ
  /-- There is a critical point. -/
  crit_pos : 0 < crit
  /-- The coordinates. -/
  coord : Cut crit C.nodes ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ
  coord_mem : ∀ s, coord s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier
  closedBall_subset : ∀ s, closedBall 0 2 ⊆ (coord s).target
  /-- The coordinates at branches are centred at them. -/
  coord_branch : ∀ k b,
    (coord (.inl (.inr (k, b)))).symm 0 = if b then (C.node k).2 else (C.node k).1
  /-- The coordinates at marks are centred at them. -/
  coord_mark : ∀ i, (coord (.inr i)).symm 0 = C.mark i
  pairwise_disjoint : Pairwise fun s s' =>
    Disjoint ((coord s).symm '' closedBall 0 2) ((coord s').symm '' closedBall 0 2)

namespace CoverDiscs

variable {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The centre of a disc. -/
def center (s : Cut F.crit C.nodes ⊕ Fin n) : C.carrier :=
  (F.coord s).symm 0

/-- A point of the closed disc of radius `2` is in the chart, with the given coordinate. -/
theorem coord_symm {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (F.coord s).symm z ∈ (F.coord s).source ∧ F.coord s ((F.coord s).symm z) = z :=
  have h := F.closedBall_subset s (mem_closedBall_zero_iff.2 hz)
  ⟨(F.coord s).map_target h, (F.coord s).right_inv h⟩

/-- Closed discs of different sites share no point. -/
theorem eq_of_symm_eq {s s' : Cut F.crit C.nodes ⊕ Fin n} {z z' : ℂ} (hz : ‖z‖ ≤ 2)
    (hz' : ‖z'‖ ≤ 2) (h : (F.coord s).symm z = (F.coord s').symm z') : s = s' ∧ z = z' := by
  obtain rfl : s = s' := by
    by_contra hne
    exact Set.disjoint_left.1 (F.pairwise_disjoint hne)
      ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ ⟨z', mem_closedBall_zero_iff.2 hz', h.symm⟩
  exact ⟨rfl, by rw [← (F.coord_symm hz).2, h, (F.coord_symm hz').2]⟩

/-- The centres of different discs differ. -/
theorem center_injective : Injective F.center := fun _ _ h =>
  (F.eq_of_symm_eq (by simp) (by simp) h).1

/-- The image of a closed disc is compact. -/
theorem isCompact_closedDisc (s : Cut F.crit C.nodes ⊕ Fin n) {r : ℝ} (hr : r ≤ 2) :
    IsCompact ((F.coord s).symm '' closedBall 0 r) :=
  (isCompact_closedBall 0 r).image_of_continuousOn ((F.coord s).continuousOn_symm.mono
    ((closedBall_subset_closedBall hr).trans (F.closedBall_subset s)))

/-- The image of an open part of the disc is open. -/
theorem isOpen_image_symm (s : Cut F.crit C.nodes ⊕ Fin n) {S : Set ℂ} (hS : IsOpen S)
    (h : S ⊆ closedBall 0 2) : IsOpen ((F.coord s).symm '' S) :=
  (F.coord s).isOpen_image_symm_of_subset_target hS (h.trans (F.closedBall_subset s))

/-- What is left when the closed unit discs at critical points and branches are cut out. -/
def core : TopologicalSpace.Opens C.carrier :=
  ⟨(⋃ s : Cut F.crit C.nodes, (F.coord (.inl s)).symm '' closedBall 0 1)ᶜ,
    (isClosed_iUnion_of_finite fun _ =>
      (F.isCompact_closedDisc _ one_le_two).isClosed).isOpen_compl⟩

/-- The annulus `1 < ‖z‖ < 2` at a cut disc. -/
def collar (s : Cut F.crit C.nodes) : Set C.carrier :=
  (F.coord (.inl s)).symm '' (ball 0 2 \ closedBall 0 1)

/-- The collars are open. -/
theorem isOpen_collar (s : Cut F.crit C.nodes) : IsOpen (F.collar s) :=
  F.isOpen_image_symm _ (isOpen_ball.sdiff isClosed_closedBall)
    (sdiff_subset.trans ball_subset_closedBall)

/-- A point of a disc of radius `2` is in the core exactly when it is off the cut unit disc. -/
theorem symm_mem_core_iff {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (F.coord s).symm z ∈ F.core ↔ s.isLeft → 1 < ‖z‖ := by
  change (F.coord s).symm z ∉ ⋃ _, _ ↔ _
  simp only [mem_iUnion, mem_image, mem_closedBall_zero_iff]
  constructor
  · intro h hs
    obtain ⟨c, rfl⟩ := Sum.isLeft_iff.1 hs
    by_contra hle
    exact h ⟨c, z, not_lt.1 hle, rfl⟩
  · rintro h ⟨c, z', hz', he⟩
    obtain ⟨rfl, rfl⟩ := F.eq_of_symm_eq (hz'.trans one_le_two) hz he
    exact (h rfl).not_ge hz'

/-- The collars lie in the core. -/
theorem collar_subset_core (s : Cut F.crit C.nodes) : F.collar s ⊆ F.core := by
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  rw [mem_ball_zero_iff] at hz
  rw [mem_closedBall_zero_iff, not_le] at hz'
  exact (F.symm_mem_core_iff hz.le).2 fun _ => hz'

/-- A point of a collar has coordinate of norm between `1` and `2`. -/
theorem mem_collar {s : Cut F.crit C.nodes} {x : C.carrier} (hx : x ∈ F.collar s) :
    x ∈ (F.coord (.inl s)).source ∧ 1 < ‖F.coord (.inl s) x‖ ∧ ‖F.coord (.inl s) x‖ < 2 ∧
      (F.coord (.inl s)).symm (F.coord (.inl s) x) = x := by
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hx
  rw [mem_ball_zero_iff] at hz
  rw [mem_closedBall_zero_iff, not_le] at hz'
  obtain ⟨h₁, h₂⟩ := F.coord_symm (s := .inl s) hz.le
  rw [h₂]
  exact ⟨h₁, hz', hz, rfl⟩

/-- A coordinate between `1` and `2` gives a point of the collar. -/
theorem symm_mem_collar {s : Cut F.crit C.nodes} {z : ℂ} (h₁ : 1 < ‖z‖) (h₂ : ‖z‖ < 2) :
    (F.coord (.inl s)).symm z ∈ F.collar s :=
  ⟨z, ⟨mem_ball_zero_iff.2 h₂, by simpa using h₁⟩, rfl⟩

/-- A point lies in at most one collar. -/
theorem collar_unique {s s' : Cut F.crit C.nodes} {x : C.carrier} (hx : x ∈ F.collar s)
    (hx' : x ∈ F.collar s') : s = s' := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', hz', he⟩ := hx'
  exact Sum.inl_injective (F.eq_of_symm_eq (mem_ball_zero_iff.1 hz.1).le
    (mem_ball_zero_iff.1 hz'.1).le he.symm).1

/-- The core is not empty. -/
theorem nonempty_core : Nonempty F.core :=
  have : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  ⟨⟨_, F.collar_subset_core (.inl ⟨0, F.crit_pos⟩)
    (F.symm_mem_collar (z := 3 / 2) (by rw [this]; norm_num) (by rw [this]; norm_num))⟩⟩

/-- The coordinates are analytic on their sources. -/
theorem contMDiffOn_coord (s : Cut F.crit C.nodes ⊕ Fin n) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (F.coord s) (F.coord s).source :=
  contMDiffOn_of_mem_maximalAtlas (F.coord_mem s)

/-- The inverse coordinates are analytic on their targets. -/
theorem contMDiffOn_coord_symm (s : Cut F.crit C.nodes ⊕ Fin n) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (F.coord s).symm (F.coord s).target :=
  contMDiffOn_symm_of_mem_maximalAtlas (F.coord_mem s)

end CoverDiscs

end StableMappingClass.Moduli
