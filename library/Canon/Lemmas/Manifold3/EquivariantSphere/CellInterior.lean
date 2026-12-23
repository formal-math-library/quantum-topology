/-
The open tetrahedra of the polyhedron in radial coordinates.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellMaps

/-!
# Radial coordinates inside the tetrahedra

The inside of a tetrahedron without its barycentre is open in the polyhedron and is the product of
an interval with the boundary of the tetrahedron.  The triangles meet a tetrahedron in its
boundary, and a compact set of the polyhedron meets only finitely many tetrahedra.

## Main results

* `EquivariantSphere.isOpenEmbedding_radial`: the product structure.
* `EquivariantSphere.mem_skeleton_three_iff`: the triangles in a tetrahedron.
* `EquivariantSphere.finite_cells_of_isCompact`: finiteness over compact sets.
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {s s' : Finset V} {p x x' : V → ℝ} {t t' : ℝ}

/-- A tetrahedron lies in the polyhedron. -/
theorem cell_subset_polyhedron (hs : s ∈ T) : cell s ⊆ polyhedron T :=
  fun _ hp => mem_iUnion₂.2 ⟨s, hs, hp⟩

/-- Off the boundary all coordinates are positive. -/
theorem pos_of_notMem_rim (hp : p ∈ cell s) (hr : p ∉ rim s) {v : V} (hv : v ∈ s) : 0 < p v :=
  (hp.2.1 v).lt_of_ne fun h => hr ⟨hp, v, hv, h.symm⟩

/-- A tetrahedron containing an inner point of another one is that one. -/
theorem eq_of_mem_cell_of_notMem_rim (hT : IsManifoldComplex T) (hs : s ∈ T) (hs' : s' ∈ T)
    (hp : p ∈ cell s) (hr : p ∉ rim s) (hp' : p ∈ cell s') : s = s' := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hT.card_eq s hs, hT.card_eq s' hs'])
  by_contra h
  exact (pos_of_notMem_rim hp hr hv).ne' (hp'.1 v h)

/-- The boundary of a tetrahedron lies on its triangles. -/
theorem rim_subset_skeleton (hT : IsManifoldComplex T) (hs : s ∈ T) :
    rim s ⊆ skeleton T 3 := fun p hp =>
  ⟨carrier p, Nat.le_of_lt_succ (by simpa [hT.card_eq s hs] using card_carrier_lt hp),
    ⟨s, hs, carrier_subset hp.1⟩, mem_cell_carrier hp.1⟩

/-- The triangles meet a tetrahedron in its boundary. -/
theorem mem_skeleton_three_iff (hT : IsManifoldComplex T) (hs : s ∈ T) (hp : p ∈ cell s) :
    p ∈ skeleton T 3 ↔ p ∈ rim s := by
  refine ⟨fun ⟨F, hF, _, hpF⟩ => by_contra fun hr => ?_, fun h => rim_subset_skeleton hT hs h⟩
  have := Finset.card_le_card (carrier_subset hpF)
  rw [carrier_eq_of_notMem_rim hp hr, hT.card_eq s hs] at this
  omega

/-- A point of the triangles lies on the boundary of some tetrahedron. -/
theorem exists_mem_rim_of_mem_skeleton (hT : IsManifoldComplex T) (hp : p ∈ skeleton T 3) :
    ∃ s ∈ T, p ∈ rim s := by
  obtain ⟨F, hF, ⟨s, hs, hFs⟩, hpF⟩ := id hp
  exact ⟨s, hs, (mem_skeleton_three_iff hT hs (cell_mono hFs hpF)).1 hp⟩

/-- A point of a ray below the boundary is not on the boundary. -/
theorem radial_notMem_rim (hx : x ∈ rim s) (h0 : 0 ≤ t) (h1 : t < 1) :
    radial s t x ∉ rim s := fun h => h1.ne <| by
  rw [← radius_eq_one_of_mem_rim h, radius_radial (nonempty_of_mem_cell hx.1) h0,
    radius_eq_one_of_mem_rim hx, mul_one]

/-- A point of a ray below the boundary is off the triangles. -/
theorem radial_notMem_skeleton (hT : IsManifoldComplex T) (hs : s ∈ T) (hx : x ∈ rim s)
    (h0 : 0 ≤ t) (h1 : t < 1) : radial s t x ∉ skeleton T 3 :=
  fun h => radial_notMem_rim hx h0 h1
    ((mem_skeleton_three_iff hT hs (radial_mem_cell hx.1 h0 h1.le)).1 h)

/-- The point of a ray in the polyhedron. -/
def radialPoint (hs : s ∈ T) (p : Ioo (0 : ℝ) 1 × rim s) : polyhedron T :=
  ⟨radial s p.1 p.2, cell_subset_polyhedron hs (radial_mem_cell p.2.2.1 p.1.2.1.le p.1.2.2.le)⟩

/-- **The product structure** of a tetrahedron without its barycentre and boundary, which is open
in the polyhedron. -/
theorem isOpenEmbedding_radial (hT : IsManifoldComplex T) (hs : s ∈ T) :
    IsOpenEmbedding (radialPoint hs) := by
  have hcs : Continuous (radialPoint hs) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
  set U : Set (polyhedron T) :=
    {w | 0 < radius s (w : V → ℝ)} ∩ ⋂ v ∈ s, {w | 0 < (w : V → ℝ) v} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const
    ((continuous_radius s).comp continuous_subtype_val)).inter
      (isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
        ((continuous_apply v).comp continuous_subtype_val))
  have hUc : ∀ w : U, (w.1 : V → ℝ) ∈ cell s ∧ (w.1 : V → ℝ) ∉ rim s := by
    intro w
    have hw := w.2
    simp only [hU, mem_inter_iff, mem_iInter₂, mem_ofPred_eq] at hw
    obtain ⟨s', hs', hws'⟩ := mem_iUnion₂.1 w.1.2
    obtain rfl : s = s' := Finset.eq_of_subset_of_card_le (fun v hv => by
      by_contra h
      exact (hw.2 v hv).ne' (hws'.1 v h)) (by rw [hT.card_eq s hs, hT.card_eq s' hs'])
    exact ⟨hws', fun ⟨_, v, hv, h0⟩ => (hw.2 v hv).ne' h0⟩
  have hUr : ∀ w : U, 0 < radius s (w.1 : V → ℝ) := fun w => w.2.1
  have hUt : ∀ w : U, radius s (w.1 : V → ℝ) < 1 := fun w => by
    refine (radius_le_one (hUc w).1).lt_of_ne fun h => ?_
    have hp := rimPoint_mem_rim (hUc w).1 (hUr w).ne'
    have := radial_rimPoint (hUc w).1
    rw [h, radial, one_smul, sub_self, zero_smul, add_zero] at this
    exact (hUc w).2 (this ▸ hp)
  let g : U → Ioo (0 : ℝ) 1 × rim s := fun w =>
    (⟨_, hUr w, hUt w⟩, ⟨_, rimPoint_mem_rim (hUc w).1 (hUr w).ne'⟩)
  have hg : Continuous g :=
    (Continuous.subtype_mk ((continuous_radius s).comp
      (continuous_subtype_val.comp continuous_subtype_val)) _).prodMk
      (Continuous.subtype_mk (continuous_const.add
        ((((continuous_radius s).comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          fun w => (hUr w).ne').smul
            ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))) _)
  have hmem : ∀ p, radialPoint hs p ∈ U := fun p => by
    refine ⟨?_, mem_iInter₂.2 fun v hv => pos_of_notMem_rim
      (radial_mem_cell p.2.2.1 p.1.2.1.le p.1.2.2.le) (radial_notMem_rim p.2.2 p.1.2.1.le p.1.2.2)
      hv⟩
    show 0 < radius s (radial s p.1 p.2)
    rw [radius_radial (nonempty_of_mem_cell p.2.2.1) p.1.2.1.le, radius_eq_one_of_mem_rim p.2.2,
      mul_one]
    exact p.1.2.1
  let e : Ioo (0 : ℝ) 1 × rim s ≃ₜ U :=
    { toFun := fun p => ⟨radialPoint hs p, hmem p⟩
      invFun := g
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (rimPoint_radial p.2.2 p.1.2.1))
        show radius s (radial s p.1 p.2) = p.1
        rw [radius_radial (nonempty_of_mem_cell p.2.2.1) p.1.2.1.le,
          radius_eq_one_of_mem_rim p.2.2, mul_one]
      right_inv := fun w => Subtype.ext (Subtype.ext (radial_rimPoint (hUc w).1))
      continuous_toFun := hcs.subtype_mk _
      continuous_invFun := hg }
  exact hUo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- A compact set of the polyhedron meets finitely many tetrahedra. -/
theorem finite_cells_of_isCompact (hT : IsManifoldComplex T) {K : Set (V → ℝ)} (hK : IsCompact K)
    (hKT : K ⊆ polyhedron T) : {s ∈ T | (cell s ∩ K).Nonempty}.Finite := by
  refine (((locallyFinite_cell hT.finite_star).finite_nonempty_inter_compact
    (IsInducing.subtypeVal.isCompact_preimage' hK fun p hp => ⟨⟨p, hKT hp⟩, rfl⟩)).image
      Subtype.val).subset ?_
  rintro s ⟨hs, p, hp, hpK⟩
  exact ⟨⟨s, hs⟩, ⟨⟨p, hKT hpK⟩, hp, hpK⟩, rfl⟩

end EquivariantSphere
