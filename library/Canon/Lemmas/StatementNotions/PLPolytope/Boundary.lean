import Canon.Lemmas.StatementNotions.PLPolytope.Ball

/-!
# The boundary of a convex set

The boundary points of a compact convex set are those that lie on a supporting hyperplane not
containing the whole set.

## Main results

* `PLBlob.mem_boundarySet_iff_of_convex`: supporting hyperplanes.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V}
  {k : ℕ} {x : V}

/-- The boundary points of a compact convex set are those that lie on a supporting hyperplane not
containing the whole set. -/
theorem mem_boundarySet_iff_of_convex (hP : Convex ℝ P) (hc : IsCompact P)
    (h : Module.finrank ℝ (vectorSpan ℝ P) = k + 1) (hx : x ∈ P) :
    x ∈ boundarySet (k + 1) P ↔
      ∃ l : V →ᵃ[ℝ] ℝ, l x = 0 ∧ (∀ y ∈ P, 0 ≤ l y) ∧ ∃ y ∈ P, 0 < l y := by
  obtain ⟨a, b, hab, hba⟩ := exists_affineMap_of_finrank_eq (mem_affineSpan ℝ hx)
    (AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin (k + 1))) 0) (by
      rw [direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin])
  have hba (y : EuclideanSpace ℝ (Fin (k + 1))) : b y ∈ affineSpan ℝ P ∧ a (b y) = y :=
    hba y (AffineSubspace.mem_top ..)
  have hab (x : V) (hx : x ∈ P) : b (a x) = x := (hab x (subset_affineSpan ℝ P hx)).2
  have ha := a.continuous_of_finiteDimensional
  have hb := b.continuous_of_finiteDimensional
  let e : PLHomeo P (b ⁻¹' P) := .ofAffine a b ha hb (fun x hx => by rwa [mem_preimage, hab x hx])
    (fun y hy => hy) hab fun y _ => (hba y).2
  have hmem := mem_boundarySet_iff_of_germ (k := k + 1) subset_rfl subset_rfl e.toHomeomorph ⟨x, hx⟩
    self_mem_nhdsWithin self_mem_nhdsWithin
  have hP' : Convex ℝ (b ⁻¹' P) := hP.affine_preimage b
  have himage : b ⁻¹' P = a '' P := by
    ext y
    exact ⟨fun hy => ⟨b y, hy, (hba y).2⟩, by rintro ⟨x, hx, rfl⟩; rwa [mem_preimage, hab x hx]⟩
  have hne : (interior (b ⁻¹' P)).Nonempty := by
    rw [hP'.interior_nonempty_iff_affineSpan_eq_top, himage, ← AffineSubspace.map_span, eq_top_iff]
    exact fun y _ => AffineSubspace.mem_map.2 ⟨b y, hba y⟩
  have hcl : IsClosed (b ⁻¹' P) := hc.isClosed.preimage hb
  have hfr := TopManifold.boundary_of_convex hP' hne
    (himage ▸ (hc.image ha).isBounded) hcl
  rw [← Subtype.coe_mk x hx, hmem, mem_boundarySet_iff, hfr]
  change a x ∈ frontier (b ⁻¹' P) ↔ _
  rw [hcl.frontier_eq]
  constructor
  · rintro ⟨-, hx'⟩
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hP'.interior isOpen_interior hx'
    refine ⟨.const ℝ V (f (a x)) - f.toLinearMap.toAffineMap.comp a, by simp, fun y hy => ?_, ?_⟩
    · have h : b ⁻¹' P ⊆ {z | f z ≤ f (a x)} := by
        rw [← hcl.closure_eq, ← hP'.closure_interior_eq_closure_of_nonempty_interior hne]
        exact closure_minimal (fun z hz => (hf z hz).le) (isClosed_Iic.preimage f.continuous)
      simpa using h (show b (a y) ∈ P by rwa [hab y hy])
    · obtain ⟨z, hz⟩ := hne
      have hzP : z ∈ b ⁻¹' P := interior_subset hz
      exact ⟨b z, hzP, by simpa [(hba z).2] using hf z hz⟩
  · rintro ⟨l, hlx, hl, y, hy, hly⟩
    refine ⟨by rwa [mem_preimage, hab x hx], fun hx' => ?_⟩
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), a x + t • (a x - a y) ∈ b ⁻¹' P :=
      nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually
        (mem_interior_iff_mem_nhds.1 hx'))
    obtain ⟨t, ht, ht0 : 0 < t⟩ := (h.and self_mem_nhdsWithin).exists
    have := hl _ ht
    rw [← AffineMap.comp_apply, affineMap_add_smul, ← vsub_eq_sub (a x), AffineMap.linearMap_vsub,
      AffineMap.comp_apply, AffineMap.comp_apply, hab x hx, hab y hy, hlx, vsub_eq_sub] at this
    linarith [mul_pos ht0 hly]

end PLBlob

end
