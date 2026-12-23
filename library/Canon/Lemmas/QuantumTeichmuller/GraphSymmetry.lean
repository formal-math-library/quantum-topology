/-
Symmetries of the Farey set that carry an ideal triangulation to a re-indexing of itself.
-/
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization
import Canon.Lemmas.FareySet.SquareSymmetry

/-!
# Symmetries of a triangulation

A symmetry `φ` of the Farey set of a surface (`FareySet.orderNormalizer`) is a symmetry of an
ideal triangulation `T` with indexed edges when it carries `T` to itself up to the indices:
`φ • T = T.reindex π` for a permutation `π` of the indices.  In the dual picture of Chekhov and
Fock these are the symmetries of the marked fat graph dual to `T`.  This file collects what is
needed to compute with them, without any new definition.

## Main results

* `FareySet.IdealTriangulation.label_map_of_smul_eq_reindex`: `φ` carries the edge of index `i`
  to the edge of index `π i`.
* `FareySet.IdealTriangulation.smul_eq_reindex_mul`, `inv_smul_eq_reindex_inv`: the symmetries
  of `T` form a group, and `φ ↦ π` is multiplicative.
* `FareySet.IdealTriangulation.exists_homeomorph_image_edgeSet_of_smul_eq_reindex`: a
  homeomorphism of the surface which induces `φ` on the cusps maps the edge of index `i` of the
  triangulation onto its edge of index `π i`.
* `FareySet.Polygon.triangleRotation_smul`, `FareySet.Polygon.squareRotation_sq_smul`,
  `FareySet.Polygon.squareRotation_smul_ne_reindex`: the rotation of the triangle by one vertex and
  the half-turn of the square cut by a diagonal are symmetries, the quarter-turn of the square is
  not.
-/

open Filter Topology

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

variable {T : IdealTriangulation G p cusp ι} {φ ψ : orderNormalizer G C} {π ρ : Equiv.Perm ι}

/-- A symmetry which carries `T` to `T.reindex π` carries the edge of index `i` to the edge of
index `π i`. -/
theorem label_map_of_smul_eq_reindex (h : φ • T = T.reindex π) {s : Sym2 C} {i : ι}
    (hs : T.label s = some i) : T.label (Sym2.map (φ : Equiv.Perm C) s) = some (π i) := by
  have h1 : (φ • T).label (Sym2.map (φ : Equiv.Perm C) s) = some i := by
    rw [smul_label_map]
    exact hs
  rw [h] at h1
  exact (label_reindex_eq_some_iff T π _ i).mp h1

/-- The product of two symmetries of a triangulation is a symmetry, and it permutes the indices
by the product of the two permutations. -/
theorem smul_eq_reindex_mul (h : φ • T = T.reindex π) (h' : ψ • T = T.reindex ρ) :
    (φ * ψ) • T = T.reindex (π * ρ) := by
  rw [mul_smul, h', smul_reindex, h, reindex_reindex]

/-- The inverse of a symmetry of a triangulation is a symmetry, and it permutes the indices by
the inverse permutation. -/
theorem inv_smul_eq_reindex_inv (h : φ • T = T.reindex π) : φ⁻¹ • T = T.reindex π⁻¹ := by
  have h1 : (φ⁻¹ • T).reindex π = T := by
    rw [← smul_reindex, ← h, inv_smul_smul]
  calc φ⁻¹ • T = ((φ⁻¹ • T).reindex π).reindex π⁻¹ := by
        rw [reindex_reindex, mul_inv_cancel, reindex_one]
    _ = T.reindex π⁻¹ := by rw [h1]

/-- **A symmetry of a triangulation is a homeomorphism of the surface that permutes its edges.**
Let the symmetry `φ` of the Farey set carry the ideal triangulation `T` to `T.reindex π`.  Then
`T` is the lift of an ideal triangulation `T₀` of the surface, through a map of corners and with
lifts of the faces under all corners, such that a homeomorphism `Φ` of the surface, covered by a
homeomorphism of the universal cover which carries every cusp `x` to the cusp `φ x`, maps the
edge of index `i` of `T₀` onto the edge of index `π i` of `T₀`, for every `i`. -/
theorem exists_homeomorph_image_edgeSet_of_smul_eq_reindex (h : φ • T = T.reindex π) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (c : C × C × C → Fin n × Fin 3),
      IsCornerMap G T.label T₀.side c ∧ HasFaceLifts p cusp T.label T₀ c ∧
      ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
        (∀ x : C, (Filter.map Φ' (cusp x) ⊓ cusp ((φ : Equiv.Perm C) x)).NeBot) ∧
        ∀ i : ι, Φ '' T₀.edgeSet i = T₀.edgeSet (π i) := by
  obtain ⟨n, T₀, c, h1, h2, h3, h4, h5⟩ := T.exists_surface
  have hlabel : (φ • T).label = fun s => (T.label s).map π.symm := by
    rw [h]
    rfl
  have hcor : ∀ v x y : C, IsCorner (φ • T).label v x y ↔ IsCorner T.label v x y := by
    intro v x y
    rw [hlabel]
    simp only [IsCorner, Option.isSome_map]
  have k : IsCornerMap G (φ • T).label (T₀.relabel π.symm).side c := by
    refine ⟨fun v x y hc => ?_, fun v x y hc => h2 v x y ((hcor v x y).mp hc), fun q => ?_,
      fun v x y v' x' y' hc hc' => h4 v x y v' x' y' ((hcor v x y).mp hc) ((hcor v' x' y').mp hc')⟩
    · rw [hlabel]
      change (T.label s(v, x)).map π.symm = _
      rw [h1 v x y ((hcor v x y).mp hc)]
      rfl
    · obtain ⟨v, x, y, hc, hq⟩ := h3 q
      exact ⟨v, x, y, (hcor v x y).mpr hc, hq⟩
  have k5 : HasFaceLifts p cusp (φ • T).label (T₀.relabel π.symm) c :=
    fun v x y hc => h5 v x y ((hcor v x y).mp hc)
  obtain ⟨Φ, Φ', a, -, b, d, -⟩ := T.exists_homeomorph_of_orderNormalizer_of_isCornerMap φ
    ⟨h1, h2, h3, h4⟩ h5 k k5
  refine ⟨n, T₀, c, ⟨h1, h2, h3, h4⟩, h5, Φ, Φ', a, b, fun i => ?_⟩
  rw [d i]
  have h6 := T₀.relabel_edgeSet π.symm (π i)
  rwa [Equiv.symm_apply_apply] at h6

end IdealTriangulation

/-! ### The rotations of the triangle and of the square -/

namespace Polygon

open IdealTriangulation

attribute [local instance] btwDecidable sbtwDecidable

/-- For a polygon, where the group is trivial, a bijection of the vertices that preserves the
cyclic order is a symmetry of the Farey set. -/
theorem mem_orderNormalizer_bot {N : ℕ} {φ : Equiv.Perm (Fin N)}
    (h : ∀ a b c : Fin N, btw (φ a) (φ b) (φ c) ↔ btw a b c) :
    φ ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin N))) (Fin N) :=
  ⟨h, fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩,
    fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩⟩

/-- The rotation of the triangle by one vertex preserves the cyclic order. -/
theorem btw_finRotate_three_iff (a b c : Fin 3) :
    btw (finRotate 3 a) (finRotate 3 b) (finRotate 3 c) ↔ btw a b c := by
  revert a b c
  decide

/-- The rotation of the triangle by one vertex, a symmetry of its Farey set. -/
def triangleRotation : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) :=
  ⟨finRotate 3, mem_orderNormalizer_bot btw_finRotate_three_iff⟩

/-- The rotation of the square by one vertex, a symmetry of its Farey set. -/
def squareRotation : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) :=
  ⟨finRotate 4, mem_orderNormalizer_bot btw_finRotate_iff⟩

/-- The rotation of the triangle by one vertex carries the side of index `k` to the side of
index `k + 1`: it is a symmetry of the triangle, which permutes the indices cyclically. -/
theorem triangleRotation_smul : triangleRotation • triangle = triangle.reindex (finRotate 3) := by
  apply ext_label
  funext s
  induction s using Sym2.ind with
  | _ a b =>
    change triangle.label s((finRotate 3).symm a, (finRotate 3).symm b) =
      (triangle.label s(a, b)).map (finRotate 3).symm
    rw [triangle_label, triangle_label]
    revert a b
    decide

/-- The half-turn of the square cut by a diagonal carries every side to the opposite side and
the diagonal to itself: it is a symmetry of the triangulation, which exchanges the indices of
opposite sides. -/
theorem squareRotation_sq_smul (d : Bool) :
    (squareRotation * squareRotation) • square d =
      (square d).reindex (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3) := by
  apply ext_label
  funext s
  induction s using Sym2.ind with
  | _ a b =>
    change (square d).label
        s((finRotate 4 * finRotate 4).symm a, (finRotate 4 * finRotate 4).symm b) =
      ((square d).label s(a, b)).map (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3).symm
    rw [square_label, square_label]
    revert d a b
    decide

/-- The quarter-turn of the square cut by a diagonal carries the diagonal to the other diagonal:
it is not a symmetry of the triangulation, whatever the indices. -/
theorem squareRotation_smul_ne_reindex (d : Bool) (π : Equiv.Perm (Fin 5)) :
    squareRotation • square d ≠ (square d).reindex π := by
  intro h
  have h1 : ∀ a b : Fin 4, (squareRotation • square d).IsEdge s(a, b) ↔
      (square d).IsEdge s(a, b) := fun a b => by
    rw [h]
    exact isEdge_reindex_iff _ _ _
  have h2 : ∀ a b : Fin 4,
      ((square d).label s((finRotate 4).symm a, (finRotate 4).symm b)).isSome ↔
        ((square d).label s(a, b)).isSome := h1
  simp only [square_label] at h2
  have key : ∀ d : Bool, ¬ ∀ a b : Fin 4,
      ((squareLabel d ((finRotate 4).symm a) ((finRotate 4).symm b)).isSome ↔
        (squareLabel d a b).isSome) := by
    decide
  exact key d h2

/-- The half-turn moves the triangulation of the square: the indices of opposite sides differ. -/
theorem squareRotation_sq_smul_ne (d : Bool) :
    (squareRotation * squareRotation) • square d ≠ square d := by
  intro h
  have h1 : (square d).label
      s((finRotate 4 * finRotate 4).symm 0, (finRotate 4 * finRotate 4).symm 1) =
      (square d).label s((0 : Fin 4), 1) :=
    congrArg (fun U => U.label s((0 : Fin 4), 1)) h
  rw [square_label, square_label] at h1
  have key : ∀ d : Bool, squareLabel d ((finRotate 4 * finRotate 4).symm 0)
      ((finRotate 4 * finRotate 4).symm 1) ≠ squareLabel d 0 1 := by
    decide
  exact key d h1

end Polygon

end FareySet
