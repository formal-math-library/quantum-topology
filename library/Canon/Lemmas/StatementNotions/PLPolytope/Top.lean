import Canon.Lemmas.StatementNotions.PLPolytope.Boundary

/-!
# The top of a polytope

The points from which a polytope is left at once in a given direction form a ball: it projects
homeomorphically to the shadow of the polytope.

## Main definitions

* `PLBlob.top w P`: the points from which `P` is left in the direction `w`.

## Main results

* `PLBlob.IsPolytope.nonempty_plHomeo_top`: the top of a polytope is a ball.
* `PLBlob.IsPolytope.mem_boundarySet_top`: boundary points of the top.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {w : V} {k : ℕ}

/-- The points from which the set `P` is left at once in the direction `w`. -/
def top (w : V) (P : Set V) : Set V := {x ∈ P | ∀ t : ℝ, 0 < t → x + t • w ∉ P}

/-- The projection along `w` to the kernel of `φ`, if `φ w = 1`. -/
def projection (φ : V →ₗ[ℝ] ℝ) (w : V) : V →ₗ[ℝ] V := .id - φ.smulRight w

theorem projection_apply (φ : V →ₗ[ℝ] ℝ) (w x : V) : projection φ w x = x - φ x • w := rfl

namespace IsPolytope

variable [FiniteDimensional ℝ V] {φ : V →ₗ[ℝ] ℝ}

open DefectTQFT (IsPiecewiseAffine)

/-- The top of a polytope projects homeomorphically to the shadow. -/
theorem exists_plHomeo_top (hP : IsPolytope P) (hne : P.Nonempty) (hφ : φ w = 1) :
    ∃ e : PLHomeo (top w P) (projection φ w '' P), ∀ x, (e x : V) = projection φ w x := by
  have hw : w ≠ 0 := by rintro rfl; simp at hφ
  obtain ⟨τ, hτ, hτw, hτP⟩ := hP.isPolyhedron.exists_top hP.isCompact.isBounded hne hw
  have h0 : ∀ x ∈ P, 0 ≤ τ x := fun x hx => (hτP x hx 0 le_rfl).1 (by simpa)
  have hg (z : V) : projection φ w z + τ (projection φ w z) • w = z + τ z • w := by
    have : projection φ w z = z + (-φ z) • w := by rw [projection_apply]; module
    rw [this, hτw]
    module
  refine ⟨.ofPiecewiseAffine (f := projection φ w) (g := fun y => y + τ y • w)
    (IsPiecewiseAffine.of_affine (projection φ w).toAffineMap
      (projection φ w).continuous_of_finiteDimensional)
    (IsPiecewiseAffine.id.add ((IsPiecewiseAffine.of_clm (.toSpanSingleton ℝ w)).comp hτ))
    (fun x hx => mem_image_of_mem _ hx.1) ?_ (fun x hx => ?_) ?_, fun x => rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    simp only [hg]
    refine ⟨(hτP z hz _ (h0 z hz)).2 le_rfl, fun t ht h => ?_⟩
    rw [add_assoc, ← add_smul, hτP z hz _ (add_nonneg (h0 z hz) ht.le)] at h
    linarith
  · have hx0 : τ x = 0 := by
      by_contra h
      exact hx.2 (τ x) ((h0 x hx.1).lt_of_ne' h) ((hτP x hx.1 _ (h0 x hx.1)).2 le_rfl)
    simp only [hg, hx0, zero_smul, add_zero]
  · rintro _ ⟨z, hz, rfl⟩
    simp only [hg, map_add, map_smul]
    simp [projection_apply, hφ]

theorem finrank_vectorSpan_projection (hφ : φ w = 1) (hw : w ∈ vectorSpan ℝ P) :
    Module.finrank ℝ (vectorSpan ℝ (projection φ w '' P)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ P) := by
  have h : vectorSpan ℝ (projection φ w '' P) = (vectorSpan ℝ P).map (projection φ w) :=
    ((projection φ w).toAffineMap.map_vectorSpan).symm
  have hwP : w ∉ (vectorSpan ℝ P).map (projection φ w) := by
    rintro ⟨x, -, hx⟩
    have := congrArg φ hx
    simp [projection_apply, hφ] at this
  have hsup : (vectorSpan ℝ P).map (projection φ w) ⊔ ℝ ∙ w = vectorSpan ℝ P := by
    refine le_antisymm (sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 hw)) fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact sub_mem hx (Submodule.smul_mem _ _ hw)
    · rw [← sub_add_cancel x (φ x • w)]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  rw [h, ← Submodule.finrank_sup_span_singleton hwP, hsup]

/-- The top of a polytope is a ball. -/
theorem nonempty_plHomeo_top (hP : IsPolytope P) (hne : P.Nonempty)
    (h : Module.finrank ℝ (vectorSpan ℝ P) = k + 1) (hw : w ∈ vectorSpan ℝ P) (hw0 : w ≠ 0) :
    Nonempty (PLHomeo (top w P) (cube k)) := by
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw0
  obtain ⟨e, -⟩ := hP.exists_plHomeo_top hne (φ := φ.toLinearMap) hφ
  have hk := finrank_vectorSpan_projection (φ := φ.toLinearMap) hφ hw
  have hQ : IsPolytope (projection φ.toLinearMap w '' P) := hP.image (projection _ w).toAffineMap
  obtain ⟨f⟩ := hQ.nonempty_plHomeo_cube (k := k) (hne.image _) (by omega)
  exact ⟨e.trans f⟩

/-- A point of the top is a boundary point if it lies on a supporting hyperplane parallel to the
given direction. -/
theorem mem_boundarySet_top (hP : IsPolytope P) (h : Module.finrank ℝ (vectorSpan ℝ P) = k + 2)
    (hw : w ∈ vectorSpan ℝ P) (hw0 : w ≠ 0) {x y : V} (hx : x ∈ top w P) {l : V →ᵃ[ℝ] ℝ}
    (hlw : l.linear w = 0) (hl : ∀ z ∈ P, 0 ≤ l z) (hlx : l x = 0) (hy : y ∈ P) (hly : 0 < l y) :
    x ∈ boundarySet (k + 1) (top w P) := by
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw0
  obtain ⟨e, he⟩ := hP.exists_plHomeo_top ⟨x, hx.1⟩ (φ := φ.toLinearMap) hφ
  have hk := finrank_vectorSpan_projection (φ := φ.toLinearMap) hφ hw
  have hlπ (z : V) : l (projection φ.toLinearMap w z) = l z := by
    have : projection φ.toLinearMap w z = z + (-φ z) • w := by
      rw [projection_apply, neg_smul, ← sub_eq_add_neg]
      rfl
    rw [this, affineMap_add_smul, hlw, mul_zero, add_zero]
  have hQ : IsPolytope (projection φ.toLinearMap w '' P) := hP.image (projection _ w).toAffineMap
  refine (mem_boundarySet_iff_of_germ (k := k + 1) subset_rfl subset_rfl e.toHomeomorph ⟨x, hx⟩
    self_mem_nhdsWithin self_mem_nhdsWithin).2 ?_
  refine (mem_boundarySet_iff_of_convex hQ.convex hQ.isCompact (by omega) (e ⟨x, hx⟩).2).2
    ⟨l, (congrArg l (he ⟨x, hx⟩)).trans ((hlπ x).trans hlx), ?_, _, mem_image_of_mem _ hy,
      (hlπ y).symm ▸ hly⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hlπ z).symm ▸ hl z hz

end IsPolytope

end PLBlob

end
