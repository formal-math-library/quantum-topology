/-
The topology of a cobordism with corners with its outgoing side collapsed.
-/
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# The collapsed cobordism away from its sides

For a cobordism with corners between surfaces whose incoming end is empty, the collapse of the
outgoing side is injective on the interior and open there, and it carries the boundary onto the
images of the source and of the target.

## Main results

* `ShortProofs.TVInvariance.eq_of_mk_eq_mk`: the fibre over an interior point.
* `ShortProofs.TVInvariance.collapseInterior`: the interior as an open subspace of the collapse.
* `ShortProofs.TVInvariance.mk_mem_ends_iff`: the image of the boundary.
-/

open Set Function BordismB
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TVInvariance

variable {N : ClosedOrientedManifold 1} {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  (W : TwoBordism S S')

/-- The interior of a cobordism with corners. -/
abbrev interior : Set W.carrier := ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier

/-- The start of the half line. -/
abbrev start : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩

theorem eq_start {t : EuclideanHalfSpace 1} (h : t.1 0 = 0) : t = start :=
  Subtype.ext (PiLp.ext fun i => by rw [Fin.fin_one_eq_zero i, h]; rfl)

/-- A point of the collar of the outgoing side at `0` is not interior. -/
theorem outCollar_notMem_interior (q : (cylinder N).carrier) :
    W.outCollar (start, q) ∉ interior W := fun h => by
  have hb : W.outCollar (start, q) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)
  rw [← ModelWithCorners.compl_interior] at hb
  exact hb h

/-- **The fibre over an interior point is a point.** -/
theorem eq_of_mk_eq_mk {p q : W.carrier} (hp : p ∈ interior W)
    (h : Quot.mk W.SameSegment q = Quot.mk W.SameSegment p) : q = p := by
  classical
  let f : W.carrier → Option W.carrier := fun x => if x ∈ interior W then some x else none
  have hf : ∀ a b, W.SameSegment a b → f a = f b := by
    rintro a b ⟨u, u', y, rfl, rfl⟩
    simp [f, outCollar_notMem_interior W]
  have he : f q = f p := congrArg (Quot.lift f hf) h
  simp only [f, hp, if_true] at he
  split_ifs at he with hq
  exact Option.some_injective _ he

/-- The collapse is open on the interior. -/
theorem isOpen_image_mk {V : Set W.carrier} (hV : IsOpen V) (hVi : V ⊆ interior W) :
    IsOpen (Quot.mk W.SameSegment '' V) := by
  rw [isOpen_coinduced]
  suffices Quot.mk W.SameSegment ⁻¹' (Quot.mk W.SameSegment '' V) = V by rwa [this]
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro q ⟨p, hp, h⟩
  rwa [eq_of_mk_eq_mk W (hVi hp) h.symm]

/-- The interior is open. -/
theorem isOpen_interior : IsOpen (interior W) :=
  ModelWithCorners.isOpen_interior (n := ∞) (by simp)

/-- The interior as an open subspace of the collapsed cobordism. -/
def collapseInterior : interior W ≃ₜ Quot.mk W.SameSegment '' interior W :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (fun p => ⟨Quot.mk _ p.1, mem_image_of_mem _ p.2⟩)
      ⟨fun p q h => Subtype.ext (eq_of_mk_eq_mk W q.2 (congrArg Subtype.val h)),
        fun ⟨_, p, hp, rfl⟩ => ⟨⟨p, hp⟩, rfl⟩⟩)
    ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _)
    (fun V hV => by
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
      refine isOpen_induced_iff.2 ⟨_, isOpen_image_mk W (hO.inter (isOpen_interior W))
        inter_subset_right, ?_⟩
      ext ⟨x, p, hp, rfl⟩
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨q, ⟨hqO, hq⟩, e⟩
        exact ⟨⟨q, hq⟩, hqO, Subtype.ext e⟩
      · rintro ⟨q, hqO, e⟩
        exact ⟨q.1, ⟨hqO, q.2⟩, congrArg Subtype.val e⟩)

theorem coe_collapseInterior (p : interior W) :
    (collapseInterior W p : W.Collapsed) = Quot.mk W.SameSegment p.1 := rfl

/-- The images of the source and of the target in the collapsed cobordism. -/
def ends : Set W.Collapsed :=
  range (fun s : S.carrier => Quot.mk W.SameSegment (W.sourceCollar (start, s))) ∪
    range fun s : S'.carrier => Quot.mk W.SameSegment (W.targetCollar (start, s))

theorem cylinder_inCollar_start (y : N.carrier) :
    (cylinder N).inCollar (start, y) = (cylinderDiffeomorph N).symm (⟨0, by simp⟩, y) := by
  show cylinderInCollar N.carrier (start, y) = (_, y)
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [cylinderInCollar, collarProfile, Manifold.halfLineCoord]

/-- **The collapse carries exactly the boundary to the two ends.** -/
theorem mk_mem_ends_iff (p : W.carrier) :
    Quot.mk W.SameSegment p ∈ ends W ↔ p ∉ interior W := by
  constructor
  · intro h hp
    have hd : p ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier := by
      rw [← ModelWithCorners.compl_interior]
      exact fun hn => hn hp
    rw [W.boundary_eq] at hd
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hd (Or.inl (Or.inl ⟨_, rfl, eq_of_mk_eq_mk W hp hs⟩))
    · exact hd (Or.inl (Or.inr ⟨_, rfl, eq_of_mk_eq_mk W hp hs⟩))
  · intro hp
    have hb : p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint p).resolve_left hp
    rw [W.boundary_eq] at hb
    rcases hb with (⟨⟨t, s⟩, ht, rfl⟩ | ⟨⟨t, s⟩, ht, rfl⟩) | (⟨⟨t, q⟩, ht, rfl⟩ | ⟨⟨t, q⟩, ht, rfl⟩)
    · exact Or.inl ⟨s, by rw [eq_start (t := t) ht]⟩
    · exact Or.inr ⟨s, by rw [eq_start (t := t) ht]⟩
    · exact isEmptyElim (show (ClosedOrientedManifold.empty 1).carrier from q.2)
    · obtain ⟨ε, hε, hglue⟩ := W.exists_sourceCollar_outCollar
      refine Or.inl ⟨S.outCollar (start, q.2), ?_⟩
      rw [eq_start (t := t) ht]
      refine Quot.sound ⟨⟨0, by simp⟩, q.1, q.2, ?_, rfl⟩
      rw [hglue start start q.2 hε hε, cylinder_inCollar_start]

end ShortProofs.TVInvariance
