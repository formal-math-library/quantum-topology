/-
The parity of exponents on the sides of the faces, for n = 3.
-/
import Canon.QuantumTrace.SLn.TriangleMap
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# The side parity of an exponent vector for `n = 3`

For `n = 3` each side of a face carries two small vertices.  The side parity of an integer
function `a` of the small vertices is the number, modulo two, of the pairs of a face and one of
its sides at which one of the two values of `a` is odd.  Modulo two it is a quadratic form whose
polar form is the skew form of the triangulation, it is invariant under pull-back along cuts, it
vanishes on the exponents of all corner values, and on a surface without boundary it is zero,
since the sides are glued in pairs.  It is the sign by which `ω^(1/2) ↦ -ω^(1/2)` acts on the
monomials in the descent of the `SL₃` trace to `ℤ[ω, ω⁻¹]`.
-/

open scoped Manifold
open Finset

noncomputable section

namespace Surface

/-- The two small vertices of the side `k` for `n = 3`, the one nearer to the vertex `k` first. -/
def SmallVertex.onSide (k : Fin 3) (i : Bool) : SmallVertex 3 :=
  ⟨fun m => if m = k then (bif i then 1 else 2) else if m = k + 1 then (bif i then 2 else 1)
    else 0, by revert k i; decide⟩

/-- The barycentric coordinates of the small vertices on a side. -/
theorem SmallVertex.point_onSide (k : Fin 3) (i : Bool) :
    ((SmallVertex.onSide k i).point : Fin 3 → ℝ) k = (bif i then 1 else 2) / 3 ∧
      ((SmallVertex.onSide k i).point : Fin 3 → ℝ) (k + 1) = (bif i then 2 else 1) / 3 ∧
      ((SmallVertex.onSide k i).point : Fin 3 → ℝ) (k + 2) = 0 := by
  simp only [SmallVertex.point, SmallVertex.onSide]
  fin_cases k <;> cases i <;> simp

/-- The parity that says whether one of two numbers is odd. -/
def pairParity (x y : ℤ) : ZMod 2 :=
  x + y + x * y

/-- The parity of a pair is symmetric. -/
theorem pairParity_comm (x y : ℤ) : pairParity x y = pairParity y x := by
  unfold pairParity
  ring

/-- The parity of a pair is quadratic with the symmetric cross term as polar form. -/
theorem pairParity_add (x x' y y' : ℤ) :
    pairParity (x + x') (y + y') =
      pairParity x y + pairParity x' y' + ((x : ZMod 2) * y' + x' * y) := by
  unfold pairParity
  push_cast
  ring

/-- The quiver of the triangle for `n = 3`, modulo two, joins exactly the two small vertices of
each side. -/
theorem triangleQuiver_cast_zmod_two : ∀ v w : SmallVertex 3,
    ((triangleQuiver v w : ℤ) : ZMod 2) =
      ∑ k : Fin 3, ((if v = .onSide k false ∧ w = .onSide k true then (1 : ZMod 2) else 0) +
        if v = .onSide k true ∧ w = .onSide k false then 1 else 0) := by
  decide +kernel

/-- The parities on the three sides of one triangle have the quiver as polar form, modulo two. -/
theorem sum_pairParity_add (c d : SmallVertex 3 → ℤ) :
    ∑ k : Fin 3, pairParity ((c + d) (.onSide k false)) ((c + d) (.onSide k true)) =
      (∑ k : Fin 3, pairParity (c (.onSide k false)) (c (.onSide k true))) +
        (∑ k : Fin 3, pairParity (d (.onSide k false)) (d (.onSide k true))) +
        ((∑ v, ∑ w, triangleQuiver v w * c v * d w : ℤ) : ZMod 2) := by
  simp only [Int.cast_sum, Int.cast_mul, triangleQuiver_cast_zmod_two, Finset.sum_mul]
  rw [sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)]
  simp only [Pi.add_apply, pairParity_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp [add_mul, sum_add_distrib, ite_and, ite_mul]
  ring

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- The parity on the side `p.2` of the face `p.1`. -/
def sideTerm (a : lam.smallVertices 3 → ℤ) (p : F × Fin 3) : ZMod 2 :=
  pairParity (a (lam.smallVertex p.1 (.onSide p.2 false)))
    (a (lam.smallVertex p.1 (.onSide p.2 true)))

variable [Fintype F]

/-- The sum over all faces and sides of the parities on them. -/
def sideParity (a : lam.smallVertices 3 → ℤ) : ZMod 2 :=
  ∑ p : F × Fin 3, lam.sideTerm a p

/-- The zero exponent has even side parity. -/
theorem sideParity_zero : lam.sideParity 0 = 0 := by
  simp [sideParity, sideTerm, pairParity]

/-- The skew form modulo two is the polar form of the side parity. -/
theorem sideParity_add (a b : lam.smallVertices 3 → ℤ) :
    lam.sideParity (a + b) =
      lam.sideParity a + lam.sideParity b + ((lam.nForm 3 a b : ℤ) : ZMod 2) := by
  simp only [sideParity, Fintype.sum_prod_type, nForm, AddMonoidHom.mk'_apply, Int.cast_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  simpa [sideTerm, Int.cast_sum, sum_add_distrib] using sum_pairParity_add
    (fun v => a (lam.smallVertex f v)) (fun v => b (lam.smallVertex f v))

omit [Fintype F] in
/-- The point of a small vertex of one side, carried to the other side of its edge. -/
theorem smallVertex_onSide_eq {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (h : lam.side f k = lam.side f' l) (i : Bool) :
    lam.smallVertex f (SmallVertex.onSide k i) = lam.smallVertex f' (.onSide l (!i)) := by
  refine Subtype.ext (lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hne, h, ?_, ?_, ?_, ?_⟩))
  · simp [SmallVertex.point_onSide]
  · simp [SmallVertex.point_onSide]
  · cases i <;> simp [SmallVertex.point_onSide]
  · cases i <;> simp [SmallVertex.point_onSide]

omit [Fintype F] in
/-- On a surface without boundary each side has a partner: the other side of its edge. -/
theorem exists_partner [ChartedSpace (EuclideanHalfSpace 2) S]
    (hb : (𝓡∂ 2).boundary S = ∅) :
    ∃ g : F × Fin 3 → F × Fin 3,
      (∀ p, g p ≠ p ∧ lam.side (g p).1 (g p).2 = lam.side p.1 p.2) ∧ ∀ p, g (g p) = p := by
  have hex : ∀ p : F × Fin 3, ∃ q : F × Fin 3, q ≠ p ∧ lam.side q.1 q.2 = lam.side p.1 p.2 := by
    intro p
    by_contra hcon
    push Not at hcon
    have hbd : lam.IsBoundaryEdge (lam.side p.1 p.2) :=
      ⟨p, rfl, fun q hq => by_contra fun hqp => hcon q hqp hq⟩
    obtain ⟨s, hs⟩ := lam.edgeSet_nonempty (lam.side p.1 p.2)
    have hmem : s ∈ (𝓡∂ 2).boundary S := by
      rw [lam.boundary_eq_iUnion_edgeSet]
      exact Set.mem_iUnion₂.2 ⟨_, hbd, hs⟩
    rw [hb] at hmem
    exact hmem
  choose g hg using hex
  refine ⟨g, hg, fun p => ?_⟩
  rcases lam.side_le_two p (g p) (g (g p)) (hg p).2.symm (hg (g p)).2.symm with h | h | h
  · exact absurd h.symm (hg p).1
  · exact absurd h.symm (hg (g p)).1
  · exact h.symm

/-- On a surface without boundary the side parity is zero. -/
theorem sideParity_eq_zero [ChartedSpace (EuclideanHalfSpace 2) S]
    (hb : (𝓡∂ 2).boundary S = ∅) (a : lam.smallVertices 3 → ℤ) : lam.sideParity a = 0 := by
  classical
  obtain ⟨g, hg, hgg⟩ := lam.exists_partner hb
  refine sum_involution (fun p _ => g p) (fun p _ => ?_) (fun p _ _ => (hg p).1)
    (fun p _ => mem_univ _) fun p _ => hgg p
  have h₁ := lam.smallVertex_onSide_eq (hg p).1.symm (hg p).2.symm false
  have h₂ := lam.smallVertex_onSide_eq (hg p).1.symm (hg p).2.symm true
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rw [sideTerm, sideTerm, h₁, h₂, pairParity_comm]
  exact CharTwo.add_self_eq_zero _

end IdealTriangulation

end Surface

namespace Skein.FockGoncharovTorus

open Surface

/-- The side parity is invariant under pull-back along a cut. -/
theorem sideParity_projectVertex {S S₀ : Type*} [TopologicalSpace S] [TopologicalSpace S₀]
    {F E E₀ : Type*} [Fintype F] {lam : IdealTriangulation S F E}
    {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (a : lam.smallVertices 3 → ℤ) :
    lam₀.sideParity (fun v => a (projectVertex h v)) = lam.sideParity a := by
  have hv : ∀ (f : F) (b : SmallVertex 3),
      projectVertex h (lam₀.smallVertex f b) = lam.smallVertex f b :=
    fun f b => Subtype.ext (h f b.point)
  simp only [IdealTriangulation.sideParity, IdealTriangulation.sideTerm, hv]

end Skein.FockGoncharovTorus
