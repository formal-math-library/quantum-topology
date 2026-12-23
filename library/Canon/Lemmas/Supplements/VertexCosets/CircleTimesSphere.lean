/-
Decorations on the triangulation of the product of a circle and a sphere by two tetrahedra.
-/
import Canon.Lemmas.Supplements.VertexCosets.Labels
import Canon.Lemmas.Supplements.VertexCosets.Plane

/-!
# Decorations on the triangulated product of a circle and a sphere

Two tetrahedra are glued to each other along the faces opposite the vertices `1` and `2`, and in
each of them the face opposite `3` is glued to the face opposite `0`, all with the orders of the
vertices kept. This triangulates the product of a circle and a 2-sphere with one vertex. The loop
through the glued faces of one tetrahedron goes to any given matrix `α` under a representation that
has a decoration: the vertices of a lifted tetrahedron get the cosets of `1, α, α², α³`, up to a
power of `α`. For matrices of size two the Ptolemy coordinates are the lower left entries of
`α, α², α³`.

Route: the vertices of the lifted triangulation are labelled by the integers.

## Main results

* `Supplements.VertexCosets.CircleTimesSphere.exists_decoration`.
* `Supplements.VertexCosets.CircleTimesSphere.exists_decoration_two`.
-/

noncomputable section

open Matrix TetrahedralGluing Ptolemy

namespace Supplements.VertexCosets.CircleTimesSphere

/-- The gluing. -/
def gluing : TetrahedralGluing Bool where
  partner f := ![(f.1, 3), (!f.1, 1), (!f.1, 2), (f.1, 0)] f.2
  vertexMap f := ![(finRotate 4)⁻¹, 1, 1, finRotate 4] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

lemma gluing_isOrdered : gluing.IsOrdered := by
  unfold TetrahedralGluing.IsOrdered
  decide

/-- The vertices of each tetrahedron labelled `0, 1, 2, 3`, up to translations. -/
def frames : gluing.FrameSystem (Multiplicative ℤ) ℤ where
  frame _ i := (i : ℕ)
  isOrdered := gluing_isOrdered
  exists_match f := ⟨.ofAdd (![1, 0, 0, -1] f.2), by revert f; decide⟩
  free _ i _ _ h hi _ := by
    have : h.toAdd + ((i : ℕ) : ℤ) = (i : ℕ) := hi
    exact Multiplicative.toAdd.injective (by simpa using this)

/-- The holonomy of the labels. -/
def holonomy : PathTransport ↥(gluing.idealVerticesᶜ) (Multiplicative ℤ) where
  toFun γ := frames.primitives.hol γ
  map_trans γ γ' := frames.primitives.hol_trans γ γ'
  map_homotopic h := frames.primitives.hol_eq_of_homotopic h

/-- The base point: the barycentre of one tetrahedron. -/
abbrev base : ↥(gluing.idealVerticesᶜ) := gluing.centre false

variable {n : ℕ}

/-- The representation taking the loop to `α`, decorated by the cosets of the powers of `α`. -/
def decoration (α : SpecialLinearGroup (Fin n) ℂ) :
    DecoratedRepresentation gluing (ContinuousMap.id _) base n :=
  decorationOf holonomy frames (fun _ => congrArg _ (Path.ext rfl)) (zpowersHom _ α)
    (fun k => ((α ^ k : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) fun h k => by
    show ((α ^ (h.toAdd + k) : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) =
        ((α ^ h.toAdd * α ^ k : SpecialLinearGroup (Fin n) ℂ) : _)
    rw [_root_.zpow_add]

/-- The loop through the faces of one tetrahedron that are glued to each other, from the face
opposite `3` to the face opposite `0`. -/
def loop : FundamentalGroup ↥(gluing.idealVerticesᶜ) base :=
  FundamentalGroup.fromPath (.mk (gluing.crossing (false, 3)))

lemma hol_loop : frames.primitives.hol (gluing.crossing (false, 3)) = .ofAdd (-1) := by
  rw [hol_crossing frames (false, 3) (m := .ofAdd (-1)) (by decide), change_centrePoint,
    change_centrePoint]
  simp

lemma decoration_rep_loop (α : SpecialLinearGroup (Fin n) ℂ) : (decoration α).rep loop = α := by
  have h : (decoration α).rep loop⁻¹ = α⁻¹ := by
    show zpowersHom _ α (classTransport holonomy (FundamentalGroup.toPath loop⁻¹⁻¹)) = _
    rw [inv_inv, show classTransport holonomy (FundamentalGroup.toPath loop) =
      frames.primitives.hol (gluing.crossing (false, 3)) from rfl, hol_loop]
    simp
  rw [map_inv] at h
  exact inv_injective h

/-- The cosets at the vertices of a lifted tetrahedron. -/
lemma coset_decoration (α : SpecialLinearGroup (Fin n) ℂ) (t : Bool)
    (ξ : Path.Homotopic.Quotient base (gluing.centre t)) (i : Fin 4) :
    (decoration α).coset t ξ i =
      (α ^ (classTransport holonomy ξ).toAdd * α ^ (i : ℕ) : SpecialLinearGroup (Fin n) ℂ) := by
  have h : label (ι := ContinuousMap.id _) holonomy frames t ξ i =
      (classTransport holonomy ξ).toAdd + (i : ℕ) := by
    show (classTransport holonomy ξ * frames.change (centrePoint t)) • frames.frame t i = _
    rw [change_centrePoint, mul_one]
    rfl
  show ((α ^ label (ι := ContinuousMap.id _) holonomy frames t ξ i :
    SpecialLinearGroup (Fin n) ℂ) : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = _
  rw [h, _root_.zpow_add, zpow_natCast]

/-- **The decoration of the source.**  Every matrix `α` is the value on the loop of a representation
with a decoration that has the cosets of `1, α, α², α³` at the vertices of the tetrahedron at the
base point, and these multiplied by a power of `α` at those of any other lifted tetrahedron. -/
theorem exists_decoration (α : SpecialLinearGroup (Fin n) ℂ) :
    ∃ d : DecoratedRepresentation gluing (ContinuousMap.id ↥(gluing.idealVerticesᶜ)) base n,
      d.rep loop = α ∧
      (∀ i : Fin 4, d.coset false (.refl _) i =
        (α ^ (i : ℕ) : SpecialLinearGroup (Fin n) ℂ)) ∧
      ∀ t ξ, ∃ k : ℤ, ∀ i : Fin 4, d.coset t ξ i =
        (α ^ k * α ^ (i : ℕ) : SpecialLinearGroup (Fin n) ℂ) := by
  refine ⟨decoration α, decoration_rep_loop α, fun i => ?_,
    fun t ξ => ⟨_, coset_decoration α t ξ⟩⟩
  rw [coset_decoration, classTransport_refl, toAdd_one, zpow_zero, one_mul]

/-- The Ptolemy coordinates of the source's decoration for a matrix of size two: `x`, the lower left
entry of `α`, at the edges of successive vertices, then `x tr α` and `x ((tr α)² - 1)`. -/
def coordinates (α : SpecialLinearGroup (Fin 2) ℂ) (p : Index 2) : ℂ :=
  α 1 0 * (p.1 0 * p.1 1 + p.1 1 * p.1 2 + p.1 2 * p.1 3 +
    (p.1 0 * p.1 2 + p.1 1 * p.1 3) * α.1.trace + p.1 0 * p.1 3 * (α.1.trace ^ 2 - 1))

lemma pow_apply_two (α : SpecialLinearGroup (Fin 2) ℂ) :
    (α ^ 2 : SpecialLinearGroup (Fin 2) ℂ) 1 0 = α 1 0 * α.1.trace := by
  rw [Matrix.SpecialLinearGroup.coe_pow]
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  ring

lemma pow_apply_three (α : SpecialLinearGroup (Fin 2) ℂ) :
    (α ^ 3 : SpecialLinearGroup (Fin 2) ℂ) 1 0 = α 1 0 * (α.1.trace ^ 2 - 1) := by
  have h : α.1 0 0 * α.1 1 1 - α.1 0 1 * α.1 1 0 = 1 := (det_fin_two α.1).symm.trans α.2
  rw [Matrix.SpecialLinearGroup.coe_pow]
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  linear_combination (-α.1 1 0) * h

lemma cosetDet_decoration (α : SpecialLinearGroup (Fin 2) ℂ) (t : Bool)
    (ξ : Path.Homotopic.Quotient base (gluing.centre t)) {i j : Fin 4} (hij : i < j) :
    cosetDet ((decoration α).coset t ξ) (Pi.single i 1 + Pi.single j 1) =
      (α ^ (j - i : ℕ) : SpecialLinearGroup (Fin 2) ℂ) 1 0 := by
  refine (cosetDet_pair (fun i => (coset_decoration α t ξ i).symm) hij).trans
    (congrArg (fun A : SpecialLinearGroup (Fin 2) ℂ => A 1 0) ?_)
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_eq_iff_eq_mul, ← pow_add,
    Nat.add_sub_cancel' (Fin.val_fin_le.2 hij.le)]

/-- **The Ptolemy coordinates of the source.** -/
theorem exists_decoration_two (α : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ d : DecoratedRepresentation gluing (ContinuousMap.id ↥(gluing.idealVerticesᶜ)) base 2,
      d.rep loop = α ∧
      (∀ i : Fin 4, d.coset false (.refl _) i =
        (α ^ (i : ℕ) : SpecialLinearGroup (Fin 2) ℂ)) ∧
      d.HasCoordinates (fun _ => coordinates α) ∧
      (d.IsGeneric ↔ α 1 0 ≠ 0 ∧ α.1.trace ≠ 0 ∧ α.1.trace ≠ 1 ∧ α.1.trace ≠ -1) := by
  refine ⟨decoration α, decoration_rep_loop α, fun i => ?_,
    DecoratedRepresentation.hasCoordinates_iff.2 fun t ξ p => ?_, ?_⟩
  · rw [coset_decoration, classTransport_refl, toAdd_one, zpow_zero, one_mul]
  · obtain ⟨i, h⟩ | ⟨i, j, hij, h⟩ := eq_single_or_pair p.2.1
    · exact absurd (by simp [h]) (p.2.2 i)
    · rw [h, cosetDet_decoration α t ξ hij, coordinates, h]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [pow_apply_two, pow_apply_three]
  · have hs : ∀ i j : Fin 4, ∑ l, (Pi.single i 1 + Pi.single j 1 : Fin 4 → ℕ) l = 2 := fun i j => by
      simp [Finset.sum_add_distrib]
    rw [DecoratedRepresentation.isGeneric_iff]
    constructor
    · intro h
      have h' := fun j (hj : 0 < j) => cosetDet_decoration α false (.refl _) hj ▸
        h false (.refl _) _ (hs 0 j)
      have h1 := h' 1 (by decide)
      have h2 := h' 2 (by decide)
      have h3 := h' 3 (by decide)
      simp [pow_apply_two, pow_apply_three, sub_eq_zero] at h1 h2 h3
      exact ⟨h1, h2.2, h3.2⟩
    · rintro ⟨h1, h2, h3, h4⟩ t ξ p hp
      obtain ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ := eq_single_or_pair hp
      · rw [cosetDet_single]
        exact one_ne_zero
      · rw [cosetDet_decoration α t ξ hij]
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | simp [pow_apply_two, pow_apply_three, h1, h2, h3, h4, sub_eq_zero]

end Supplements.VertexCosets.CircleTimesSphere

end
