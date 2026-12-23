/-
The incidence determinant of the edges outside a set of basic edges.
-/
import Canon.Lemmas.SpineCalculus.OneCusped
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

/-!
# The incidence determinant of omitted edges

The weights of edges that the rows of a quad choice kill are halves of sums of labels at the ends
of the edges, and the labels of such a weight have one parity when the triangulation is connected.
So for as many omitted edges as cusps, outside a set of basic edges, the matrix of their ends at
the cusps has determinant `2` or `-2`: replacing one column by half the sum of the columns gives a
unimodular matrix.
-/

noncomputable section

open Finset Matrix
open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- An integer combination of the rows of the incidence matrix, at an edge between two vertices
of a tetrahedron. -/
theorem sum_mul_cuspIncidence (u : T.Cusp → ℤ) (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
    ∑ h, u h * (T.cuspIncidence h (T.joinEdge t a b) : ℤ) =
      u (T.cuspAt t a) + u (T.cuspAt t b) := by
  classical
  rw [← Finset.sum_pair (f := fun a => u (T.cuspAt t a)) hab,
    ← Finset.sum_fiberwise ({a, b} : Finset (Fin 4)) (T.cuspAt t) fun a => u (T.cuspAt t a)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  show ((((TetEdge.join a b).1.filter fun c => T.cuspAt t c = h).card : ℕ) : ℤ) = _
  rw [show (TetEdge.join a b).1 = {a, b} by simp [TetEdge.join, hab, TetEdge.mk']]

/-- Every edge has two ends. -/
theorem sum_cuspIncidence_eq_two (e : T.Edge) : ∑ h, (T.cuspIncidence h e : ℤ) = 2 := by
  obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
  simpa using sum_mul_cuspIncidence T (fun _ => 1) t hab

open Classical in
/-- **The incidence determinant**: if all cusps are linked through tetrahedra, as many edges as
cusps, outside a set of basic edges, have incidence determinant `2` up to sign. -/
theorem det_cuspIncidence_eq_two_or {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (c : κ ≃ T.Cusp) (x : κ → T.Edge) (hx : Function.Injective x) {Q : T.Tet → Fin 3}
    {B : Finset T.Edge} (hB : T.IsBasicEdges Q B) (hxB : ∀ i, x i ∉ B)
    (hconn : ∀ w : T.Cusp → ZMod 2, (∀ t a b, w (T.cuspAt t a) = w (T.cuspAt t b)) →
      ∀ h h', w h = w h') :
    (Matrix.of fun i j => (T.cuspIncidence (c j) (x i) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (x i) : ℤ)).det = -2 := by
  set C : Matrix κ κ ℤ := Matrix.of fun i j => (T.cuspIncidence (c j) (x i) : ℤ) with hC
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  set N : Matrix κ κ ℤ := C.updateCol j₀ fun _ => 1 with hN
  have hrow (i : κ) : ∑ j, C i j = 2 := by
    simp only [C, of_apply]
    rw [c.sum_comp fun h => (T.cuspIncidence h (x i) : ℤ)]
    exact sum_cuspIncidence_eq_two T (x i)
  have hdet : C.det = 2 * N.det := by
    have h1 := Matrix.det_updateCol_sum C j₀ fun _ => 1
    simp only [one_smul, hrow] at h1
    rw [← h1, hN, ← Matrix.det_updateCol_smul]
    congr 2
  have hsurj : Function.Surjective N.mulVec := by
    intro y
    -- the redundant weight with the given values on the omitted edges
    let k₀ : T.Edge → ℤ := Function.extend x y 0
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (Submodule.sum_smul_mem _ k₀ fun e (_ : e ∈ univ) => hB.2.2 e)
    let k : T.Edge → ℤ := k₀ - T.extendWeights B g
    have hk : k ∈ T.redundantWeights := by
      rw [← T.sum_smul_edgeEquationRow_eq_zero_iff Q]
      simp only [k, Pi.sub_apply, sub_smul, sum_sub_distrib, T.sum_extendWeights_smul, hg,
        sub_self]
    have hkx (i : κ) : k (x i) = y i := by
      simp [k, k₀, GluedTetrahedra.extendWeights, hxB i, hx.extend_apply]
    obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff k).1 hk
    -- its labels have one parity
    have hpar : ∀ h h' : T.Cusp, ((w h : ℤ) : ZMod 2) = (w h' : ZMod 2) :=
      hconn (fun h => (w h : ZMod 2)) fun t a b => by
        rcases eq_or_ne a b with rfl | hab
        · rfl
        have h2 : (((2 * k (T.joinEdge t a b) : ℤ)) : ZMod 2) = 0 := by
          push_cast
          rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
        rw [hw t a b hab, Int.cast_add, CharTwo.add_eq_zero] at h2
        exact h2
    have hdvd (h : T.Cusp) : (2 : ℤ) ∣ w h - w (c j₀) := by
      have e := hpar h (c j₀)
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      exact (dvd_sub_comm).1 e
    choose u hu using hdvd
    refine ⟨fun j => if j = j₀ then w (c j₀) else u (c j), funext fun i => ?_⟩
    have hj : ∀ j, N i j * (if j = j₀ then w (c j₀) else u (c j)) =
        C i j * u (c j) + (if j = j₀ then w (c j₀) - C i j * u (c j) else 0) := by
      intro j
      rcases eq_or_ne j j₀ with rfl | hj
      · simp [hN]
      · simp [hN, hj]
    simp only [mulVec, dotProduct, hj, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have hu0 : u (c j₀) = 0 := by
      have := hu (c j₀)
      omega
    rw [hu0, mul_zero, sub_zero]
    obtain ⟨t, a, b, hab, he⟩ := T.exists_joinEdge (x i)
    have h2 : ∑ j, C i j * u (c j) = u (T.cuspAt t a) + u (T.cuspAt t b) := by
      rw [← sum_mul_cuspIncidence T u t hab, ← he, ← c.sum_comp]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have h3 : 2 * y i = w (T.cuspAt t a) + w (T.cuspAt t b) := by
      rw [← hkx i, he]
      exact hw t a b hab
    have ha := hu (T.cuspAt t a)
    have hb := hu (T.cuspAt t b)
    rw [h2]
    omega
  obtain ⟨A, hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hsurj
  rcases Int.isUnit_iff.1 (Matrix.isUnit_det_of_right_inverse hA) with h | h <;>
    rw [hdet, h] <;> simp

/-- With one cusp every edge has both ends there. -/
theorem cuspIncidence_eq_two_of_isOneCusped (hT : T.IsOneCusped) (h : T.Cusp) (e : T.Edge) :
    T.cuspIncidence h e = 2 := by
  obtain ⟨v, hv⟩ := exists_eqvGen_of_isOneCusped hT
  have key : ∀ h' : T.Cusp, h' = Quot.mk _ v := fun h' => by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective h'
    exact (Quot.eqvGen_sound (hv y)).symm
  have : Subsingleton T.Cusp := ⟨fun a b => (key a).trans (key b).symm⟩
  have := sum_cuspIncidence_eq_two T e
  rw [Fintype.sum_subsingleton _ h] at this
  exact_mod_cast this

end SpineCalculus.OneLoop

end
