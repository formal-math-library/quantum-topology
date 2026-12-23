/-
The paths of the punctured disc in the layout of two glued triangles.
-/
import Canon.QuantumGroup.ClusterRealisation
import Canon.Lemmas.QuantumGroup.ClusterRealisation.BarycentricPaths
import Canon.Lemmas.QuantumGroup.ClusterRealisation.PathSumForm
import Canon.Lemmas.QuantumTorus.QuotientLattice

/-!
# Partial exponents of the paths of the disc

The vertex map from raw barycentric vertices to the vertices of the `D_n`-quiver identifies only
glued vertices, so the partial exponents of the two path systems have path coordinates and a
weight that grows along the paths and vanishes on the sums of paired full paths.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster TypeAStraightening

variable {n : ℕ} [NeZero n]

/-- The class in the disc of a raw vertex; vertices outside the triangulation go to a fixed one. -/
noncomputable def discRawLabel (n : ℕ) [NeZero n] (x : RawVertex) : DiscVertex n :=
  if h : x.2.1 + x.2.2.1 + x.2.2.2 = n + 1 ∧ x.2.1 < n + 1 ∧ x.2.2.1 < n + 1 ∧ x.2.2.2 < n + 1 then
    discLabel n x.1 (.of x.2.1 x.2.2.1 x.2.2.2 h)
  else pathVertex false ⟨0, Nat.pos_of_neZero n⟩ ⟨0, by omega⟩

/-- Raw vertices with the same class are glued. -/
theorem isGlued_of_discRawLabel_eq (x y : RawVertex) (hx : x.IsValid n) (hy : y.IsValid n)
    (h : discRawLabel n x = discRawLabel n y) : x.IsGlued y := by
  obtain ⟨s, a, b, c⟩ := x
  obtain ⟨t, a', b', c'⟩ := y
  simp only [RawVertex.IsValid] at hx hy
  simp only [discRawLabel] at h
  rw [dif_pos (by omega), dif_pos (by omega)] at h
  unfold discLabel at h
  unfold RawVertex.IsGlued
  simp only at h ⊢
  split_ifs at h <;>
    simp only [DiscVertex.ext_iff, TriangleVertex.ext_iff] at h <;>
    obtain ⟨h0, h1, h2, h3⟩ := h <;> cases s <;> cases t <;> simp [Prod.ext_iff] at h0 ⊢ <;>
      omega

/-- The partial exponents of the paths of the disc, indexed by integers. -/
noncomputable def discPartial (n : ℕ) [NeZero n] (s : Bool) : ℕ → ℤ → DiscVertex n → ℤ :=
  layoutExponent (fun l p => discRawLabel n (rawPath n s l p))

/-- The class of a raw path vertex is the path vertex. -/
theorem discRawLabel_rawPath (s : Bool) {l p : ℕ} (hl : l < n) (hp : p ≤ 2 * l + 2) :
    discRawLabel n (rawPath n s l p) = pathVertex s ⟨l, hl⟩ ⟨p, by simp only; omega⟩ := by
  have hv := rawPath_isValid (n := n) s hl hp
  simp only [RawVertex.IsValid] at hv
  rw [discRawLabel, dif_pos (by omega)]
  unfold discLabel pathVertex rawPath
  by_cases h : p ≤ l + 1
  · simp only [h, if_true, dif_pos]
    rw [dif_pos (show 0 < n - l by omega)]
  · simp only [h, if_false]
    rw [dif_pos (show 0 < p - l - 1 by omega), dif_neg not_false]
    simp only [DiscVertex.ext_iff, TriangleVertex.ext_iff, true_and, and_true]
    omega

/-- The partial exponents are the exponents of initial segments of the paths. -/
theorem discPartial_eq (s : Bool) {l : ℕ} (hl : l < n) {r : ℤ} (hr : r ≤ l + 1) :
    discPartial n s l r = pathExponent s ⟨l, hl⟩ (r + l + 2).toNat := by
  unfold discPartial layoutExponent
  rw [pathExponent]
  refine Finset.sum_bij' (fun p hp => ⟨p, by rw [Finset.mem_range] at hp; simp only; omega⟩)
    (fun x _ => (x : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa using hp
  · intro x hx
    simpa using hx
  · intro p hp
    rfl
  · intro x hx
    rfl
  · intro p hp
    rw [Finset.mem_range] at hp
    simp only
    rw [discRawLabel_rawPath s hl (p := p) (by omega)]

/-- The paths of the disc have path coordinates. -/
noncomputable def discCoordinates (n : ℕ) [NeZero n] (s : Bool) :
    HasPathCoordinates (discPartial n s) (discPartial n (!s)) n :=
  (isHalfLayout_rawPath _ isGlued_of_discRawLabel_eq s).pathCoordinates

/-- The weight of the disc: positive on the unfrozen vertices of the paths. -/
noncomputable def discWeight (n : ℕ) [NeZero n] : (DiscVertex n → ℤ) →+ ℤ :=
  latticeWeight n (discRawLabel n)

/-- The weight grows along each path. -/
theorem discWeight_lt (s : Bool) {l : ℕ} (hl : l < n) {r r' : ℤ} (hr : r ∈ pathRange l)
    (hr' : r' ∈ pathRange l) (h : r < r') :
    discWeight n (discPartial n s l r) < discWeight n (discPartial n s l r') :=
  latticeWeight_layoutExponent_lt isGlued_of_discRawLabel_eq s hl hr hr' h

/-- The subgroup of the exponents of the `K i K' i`. -/
def discRelations (n : ℕ) : AddSubgroup (DiscVertex n → ℤ) :=
  AddSubgroup.closure (Set.range fun i : Fin n => exponentK i + exponentK' i)

/-- The exponents of the `K i K' i` generate the paired sums of full paths. -/
theorem discRelations_eq :
    discRelations n = endRelations (discPartial n false) (discPartial n true)
      (Fin.revPerm : Equiv.Perm (Fin n)) := by
  unfold discRelations endRelations
  congr 2
  funext i
  rw [discPartial_eq false i.isLt (by omega),
    discPartial_eq true (Fin.revPerm i).isLt (by omega)]
  simp only [exponentK, exponentK', Fin.revPerm_apply, Fin.eta]
  congr 2 <;> omega

/-- The weight vanishes on the exponents of the `K i K' i`. -/
theorem discWeight_discRelations {a : DiscVertex n → ℤ} (ha : a ∈ discRelations n) :
    discWeight n a = 0 := by
  rw [discRelations_eq] at ha
  exact latticeWeight_endRelations isGlued_of_discRawLabel_eq false ha

end QuantumGroup.ClusterRealisation
