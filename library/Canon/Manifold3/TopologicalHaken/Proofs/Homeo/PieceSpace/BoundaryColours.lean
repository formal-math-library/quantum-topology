/-
The colour of a boundary point of a piece.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.Transports
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Loops
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic

/-!
# Colours of the boundary

Two sides through one boundary point share a label of positive coordinate, so they have one
colour: every boundary point has a colour, which is constant on the components.  A homeomorphism
keeps the colours exactly when it carries each point to one of its colour.  Composites keep the
colours and multiply the signs.

## Main definitions

* `LowDimensionalTopology.IsPiece.boundaryColour`: the colour of a boundary point.

## Main results

* `LowDimensionalTopology.IsPiece.boundaryColour_eq_of_mem_connectedComponent`.
* `LowDimensionalTopology.keepsColours_iff_boundaryColour`.
* `LowDimensionalTopology.KeepsColours.trans`, `LowDimensionalTopology.HasSign.trans`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

namespace IsPiece

variable {x : PieceInput}

/-- Two sides through one point have one colour. -/
theorem colourOf_eq_of_mem (hx : IsPiece x) {u u' : List ℕ} (hu : u ∈ sideList x.1)
    (hu' : u' ∈ sideList x.1) {p : Fin (x.1.1 + 1) → ℝ}
    (hp : p ∈ tetrahedraSpace (x.1.1, [u])) (hp' : p ∈ tetrahedraSpace (x.1.1, [u'])) :
    x.colourOf u = x.colourOf u' := by
  simp only [mem_tetrahedraSpace, List.mem_singleton, exists_eq_left] at hp hp'
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h i).symm.trans hp.1.2)
  rw [← hx.colour_side u hu i (by_contra fun h => hi (hp.2 i h)),
    hx.colour_side u' hu' i (by_contra fun h => hi (hp'.2 i h))]

/-- A boundary point lies in a side. -/
theorem exists_side (hx : IsPiece x) (p : manifoldBoundary 3 x.space) :
    ∃ u ∈ sideList x.1, (p.1 : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u]) := by
  obtain ⟨u, hu, h⟩ := mem_tetrahedraSpace.1 (hx.boundaryEquiv p).2
  exact ⟨u, hu, mem_tetrahedraSpace.2 ⟨u, List.mem_singleton_self u, h⟩⟩

/-- The colour of a boundary point: that of the sides through it. -/
def boundaryColour (hx : IsPiece x) (p : manifoldBoundary 3 x.space) : ℕ :=
  x.colourOf (hx.exists_side p).choose

theorem boundaryColour_eq (hx : IsPiece x) {p : manifoldBoundary 3 x.space} {u : List ℕ}
    (hu : u ∈ sideList x.1)
    (hp : (p.1 : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u])) :
    hx.boundaryColour p = x.colourOf u :=
  hx.colourOf_eq_of_mem (hx.exists_side p).choose_spec.1 hu (hx.exists_side p).choose_spec.2 hp

/-- The colour is locally constant. -/
theorem isLocallyConstant_boundaryColour (hx : IsPiece x) :
    IsLocallyConstant hx.boundaryColour := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun k => isClosed_compl_iff.1 ?_
  have hset : (hx.boundaryColour ⁻¹' {k})ᶜ = ⋃ u ∈ {u | u ∈ sideList x.1 ∧ x.colourOf u ≠ k},
      {p : manifoldBoundary 3 x.space |
        (p.1 : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u])} := by
    ext p
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
    exact ⟨fun h => ⟨_, ⟨(hx.exists_side p).choose_spec.1, h⟩, (hx.exists_side p).choose_spec.2⟩,
      fun ⟨u, ⟨hu, hk⟩, hp⟩ => by rwa [hx.boundaryColour_eq hu hp]⟩
  rw [hset]
  exact ((sideList x.1).finite_toSet.subset fun u hu => hu.1).isClosed_biUnion fun u _ =>
    ([u].finite_toSet.isCompact_biUnion fun m _ =>
      AbstractSimplicialComplex.isCompact_closedFace _).isClosed.preimage
      (continuous_subtype_val.comp continuous_subtype_val)

/-- The colour is constant on components. -/
theorem boundaryColour_eq_of_mem_connectedComponent (hx : IsPiece x)
    {p q : manifoldBoundary 3 x.space} (h : q ∈ connectedComponent p) :
    hx.boundaryColour q = hx.boundaryColour p :=
  hx.isLocallyConstant_boundaryColour.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    h mem_connectedComponent

/-- The colour of each side is the colour of a boundary point. -/
theorem exists_boundaryColour_eq (hx : IsPiece x) {u : List ℕ} (hu : u ∈ sideList x.1) :
    ∃ p, hx.boundaryColour p = x.colourOf u := by
  obtain ⟨a, b, e, ⟨ha, -, -⟩, -, hue⟩ := mem_sideList.1 hu
  have hau : a ∈ u := hue ▸ List.mem_cons_self
  have h1 : NormalSurfaces.Conjugacy.labelPoint x.1.1 a ∈ tetrahedraSpace (x.1.1, [u]) :=
    NormalSurfaces.Conjugacy.faceSet_subset (c := (x.1.1, [u])) (List.mem_singleton_self u)
      (List.Subset.refl u) (NormalSurfaces.Conjugacy.labelPoint_mem ha hau)
  exact ⟨hx.boundaryEquiv.symm ⟨_, tetrahedraSpace_subset (c := x.sides) (L := [u])
    (fun m hm => ⟨u, hu, (List.mem_singleton.1 hm) ▸ List.Subset.refl _⟩) h1⟩,
    hx.boundaryColour_eq hu h1⟩

end IsPiece

variable {x y z : PieceInput}

/-- The image of a boundary point under a homeomorphism of pieces. -/
def boundaryImage (h : x.space ≃ₜ y.space) (p : manifoldBoundary 3 x.space) :
    manifoldBoundary 3 y.space :=
  ⟨h p, by rw [← Canon.image_manifoldBoundary h]; exact mem_image_of_mem h p.2⟩

/-- **A homeomorphism keeps the colours exactly when it keeps the colour of each point.** -/
theorem keepsColours_iff_boundaryColour (hx : IsPiece x) (hy : IsPiece y)
    (h : x.space ≃ₜ y.space) :
    KeepsColours x y h ↔
      ∀ p, hy.boundaryColour (boundaryImage h p) = hx.boundaryColour p := by
  refine ⟨fun hk p => ?_, fun hk q u hu u' hu' hq hq' => ?_⟩
  · obtain ⟨u, hu, hp⟩ := hx.exists_side p
    obtain ⟨u', hu', hp'⟩ := hy.exists_side (boundaryImage h p)
    rw [hx.boundaryColour_eq hu hp, hy.boundaryColour_eq hu' hp', hk p.1 u hu u' hu' hp hp']
  · let p : manifoldBoundary 3 x.space := ⟨q, hx.mem_manifoldBoundary_iff.2
      (tetrahedraSpace_subset (c := x.sides) (L := [u])
        (fun m hm => ⟨u, hu, (List.mem_singleton.1 hm) ▸ List.Subset.refl _⟩) hq)⟩
    rw [← hx.boundaryColour_eq (p := p) hu hq, ← hk p, hy.boundaryColour_eq hu' hq']

/-- Composites keep the colours. -/
theorem KeepsColours.trans (hx : IsPiece x) (hy : IsPiece y) (hz : IsPiece z)
    {h : x.space ≃ₜ y.space} {h' : y.space ≃ₜ z.space} (hk : KeepsColours x y h)
    (hk' : KeepsColours y z h') : KeepsColours x z (h.trans h') := by
  rw [keepsColours_iff_boundaryColour hx hz]
  exact fun p => ((keepsColours_iff_boundaryColour hy hz h').1 hk' (boundaryImage h p)).trans
    ((keepsColours_iff_boundaryColour hx hy h).1 hk p)

/-- Composites multiply the signs. -/
theorem HasSign.trans (hx : IsPiece x) (hy : IsPiece y) (hz : IsPiece z)
    {h : x.space ≃ₜ y.space} {h' : y.space ≃ₜ z.space} {e e' : Bool} (hs : HasSign x y h e)
    (hs' : HasSign y z h' e') : HasSign x z (h.trans h') (e == e') := by
  intro g hg σ τ σ' τ' hσ hτ
  let g₁ : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) := hx.sideMap hy h
  let g₂ : C(tetrahedraSpace y.sides, tetrahedraSpace z.sides) := hy.sideMap hz h'
  have hgg : ∀ p, g p = g₂ (g₁ p) := fun p => Subtype.ext ((hg p ⟨p.1, hx.sides_subset p.2⟩ rfl
    ).symm.trans (hy.coe_sideMap hz h' (g₁ p) _ (hx.coe_sideMap hy h p _ rfl)))
  have key : ∀ (ρ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ))
      (ρ' : PathTransport (tetrahedraSpace z.sides) (Multiplicative ℤ)),
      (∀ {a b} (γ : Path a b), ρ.toFun γ = ρ'.toFun (γ.map g.continuous)) →
      ∀ {a b} (γ : Path a b), ρ.toFun γ = (ρ'.comap g₂).toFun (γ.map g₁.continuous) :=
    fun ρ ρ' hρ a b γ => (hρ γ).trans (BoundarySign.toFun_congr ρ' _ _ fun t => hgg (γ t))
  rw [hs g₁ (fun p q hpq => hx.coe_sideMap hy h p q hpq) σ τ (σ'.comap g₂) (τ'.comap g₂)
      (key σ σ' hσ) (key τ τ' hτ),
    hs' g₂ (fun p q hpq => hy.coe_sideMap hz h' p q hpq) (σ'.comap g₂) (τ'.comap g₂) σ' τ'
      (fun γ => rfl) fun γ => rfl, ← mul_assoc]
  cases e <;> cases e' <;> simp [signOf]

end LowDimensionalTopology

end
