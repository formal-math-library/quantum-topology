/-
Two small simple polyhedra as triangle models.
-/
import Canon.Lemmas.TensorCat.Shadow.PointedModels
import Canon.Lemmas.Topology.PiecewiseLinear.TriangleListModel
import Mathlib.Algebra.Field.ZMod

/-!
# Three cones on a circle, and a suspended tetrahedral graph

The first is three discs, the cones from the vertices `3, 4, 5`, along the circle `0 1 2`.  The
second is the suspension from `0` and `5` of the graph of the edges of a tetrahedron with corners
`1, …, 4`: two true vertices, four edges, six regions.

* `Geometry.SimplicialComplex.ShadowModels.coneComplex₃`: the first, with an orientation of its
  regions and a frame that lists two germs in changed orders.
* `Geometry.SimplicialComplex.ShadowModels.suspension`: the second, with the same.
-/

noncomputable section

namespace Geometry.SimplicialComplex.ShadowModels

open TriangleModel

/-- The nine triangles of three cones on the circle `0 1 2`. -/
def coneTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 4}, {1, 2, 4}, {0, 2, 4}, {0, 1, 5}, {1, 2, 5},
    {0, 2, 5}}

theorem card_coneTriangles : ∀ t ∈ coneTriangles, t.card = 3 := by decide

/-- The number of the cone, and the sign that makes every cone induce `0 → 1 → 2`. -/
def coneSign (a : Fin 3 → Fin 6) : ℤ :=
  if 3 ≤ a 0 then (if (a 2).val = ((a 1).val + 1) % 3 then 1 else -1)
  else if 3 ≤ a 1 then (if (a 0).val = ((a 2).val + 1) % 3 then 1 else -1)
  else (if (a 1).val = ((a 0).val + 1) % 3 then 1 else -1)

/-- The cones on the circle. -/
abbrev coneComplex₃ : SimplicialComplex ℝ (Fin 6 →₀ ℝ) :=
  TriangleModel.complex coneTriangles

theorem coneSign_comp_perm : ∀ a : Fin 3 → Fin 6, ∀ π : Equiv.Perm (Fin 3), Function.Injective a →
    (∃ t ∈ coneTriangles, Finset.univ.image a ⊆ t) →
      coneSign (a ∘ π) = (Equiv.Perm.sign π : ℤ) * coneSign a := by
  decide +kernel

theorem coneSign_opposite : ∀ a b x y : Fin 6, a ≠ b →
    (∀ c ∈ [a, b], Function.Injective ![c, x, y] ∧
      ∃ t ∈ coneTriangles, Finset.univ.image ![c, x, y] ⊆ t) →
      (coneTriangles.filter fun u => x ∈ u ∧ y ∈ u).card < 3 →
        coneSign ![a, x, y] = -coneSign ![b, x, y] := by
  decide +kernel

/-- All cones oriented so that their boundaries run `0 → 1 → 2`. -/
def coneOrientation : coneComplex₃.RegionOrientation :=
  TriangleModel.orientation card_coneTriangles coneSign
    (fun a _ _ => by unfold coneSign; split_ifs <;> simp)
    coneSign_comp_perm coneSign_opposite

/-- The listings of the germs on the circle. -/
def coneSide : Fin 6 → Fin 6 → Fin 3 → Fin 6
  | 0, 1 => ![3, 4, 5]
  | 0, 2 => ![5, 4, 3]
  | 1, 0 => ![5, 4, 3]
  | 1, 2 => ![3, 4, 5]
  | 2, 0 => ![4, 5, 3]
  | 2, 1 => ![3, 5, 4]
  | _, _ => ![0, 0, 0]

/-- The first ends `0` of `01`, `02` and `1` of `12`. -/
def coneFirst (i j : Fin 6) : Bool :=
  decide (i < j)

/-- The two germs at a point of the circle. -/
def conePair : Fin 6 → Fin 2 → Fin 6
  | 0 => ![1, 2]
  | 1 => ![0, 2]
  | _ => ![0, 1]

/-- A frame of the cones. -/
def coneFrame : coneComplex₃.GermFrame :=
  TriangleModel.frame card_coneTriangles coneSide coneFirst conePair (fun _ _ => 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The twelve triangles of the suspension. -/
def suspensionTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {5, 1, 2}, {5, 1, 3},
    {5, 1, 4}, {5, 2, 3}, {5, 2, 4}, {5, 3, 4}}

theorem card_suspensionTriangles : ∀ t ∈ suspensionTriangles, t.card = 3 := by decide

/-- The sign that makes `0 i j` positive for `i < j`. -/
def suspensionSign (a : Fin 3 → Fin 6) : ℤ :=
  let s : Fin 6 → Fin 6 → Fin 6 → ℤ := fun p x y =>
    (if p = 0 then 1 else -1) * if x < y then 1 else -1
  if a 0 = 0 ∨ a 0 = 5 then s (a 0) (a 1) (a 2)
  else if a 1 = 0 ∨ a 1 = 5 then s (a 1) (a 2) (a 0)
  else s (a 2) (a 0) (a 1)

/-- The suspension of the tetrahedral graph. -/
abbrev suspension : SimplicialComplex ℝ (Fin 6 →₀ ℝ) :=
  TriangleModel.complex suspensionTriangles

theorem suspensionSign_comp_perm : ∀ a : Fin 3 → Fin 6, ∀ π : Equiv.Perm (Fin 3),
    Function.Injective a → (∃ t ∈ suspensionTriangles, Finset.univ.image a ⊆ t) →
      suspensionSign (a ∘ π) = (Equiv.Perm.sign π : ℤ) * suspensionSign a := by
  decide +kernel

theorem suspensionSign_opposite : ∀ a b x y : Fin 6, a ≠ b →
    (∀ c ∈ [a, b], Function.Injective ![c, x, y] ∧
      ∃ t ∈ suspensionTriangles, Finset.univ.image ![c, x, y] ⊆ t) →
      (suspensionTriangles.filter fun u => x ∈ u ∧ y ∈ u).card < 3 →
        suspensionSign ![a, x, y] = -suspensionSign ![b, x, y] := by
  decide +kernel

/-- An orientation of the six regions. -/
def suspensionOrientation : suspension.RegionOrientation :=
  TriangleModel.orientation card_suspensionTriangles suspensionSign
    (fun a _ _ => by
      unfold suspensionSign
      dsimp only
      split_ifs <;> simp)
    suspensionSign_comp_perm suspensionSign_opposite

/-- The listings of the germs: at `0` and `5` by the planar tetrahedral graph with `i` as node
`i - 1`, at `i` opposite to that of `0`, then to its own. -/
def suspensionSide (i j : Fin 6) (l : Fin 3) : Fin 6 :=
  if i = 0 ∨ i = 5 then ⟨(planarTarget ⟨(j.val - 1) % 4, Nat.mod_lt _ (by omega)⟩ l).val + 1,
    by omega⟩
  else ⟨(planarTarget ⟨(i.val - 1) % 4, Nat.mod_lt _ (by omega)⟩
    (if j = 0 then l.rev else l)).val + 1, by omega⟩

/-- The first ends: `0` on the edges `0 i` and `i` on the edges `i 5`. -/
def suspensionFirst (i j : Fin 6) : Bool :=
  decide (i < j)

/-- The numbering of the four germs at a true vertex. -/
def suspensionQuad (_ : Fin 6) (p : Fin 4) : Fin 6 :=
  ⟨p.val + 1, by omega⟩

/-- A frame of the suspension. -/
def suspensionFrame : suspension.GermFrame :=
  TriangleModel.frame card_suspensionTriangles suspensionSide suspensionFirst
    (fun _ => ![0, 5]) suspensionQuad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The colours of the cones `3`, `4`, `5` are the three degrees. -/
def coneColour (t : Finset (Fin 6 →₀ ℝ)) : ZMod 3 :=
  open Classical in if pt 4 ∈ t then 0 else if pt 3 ∈ t then 1 else 2

/-- Degree `1` on the regions of the cycle `1 2 3`, `0` on the three others. -/
def cycleColour (t : Finset (Fin 6 →₀ ℝ)) : ZMod 2 :=
  open Classical in if pt 4 ∈ t then 0 else 1

end Geometry.SimplicialComplex.ShadowModels
