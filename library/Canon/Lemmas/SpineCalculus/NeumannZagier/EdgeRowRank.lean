/-
The rank of the edge rows of a one-cusped triangulation with a curve row.
-/
import Canon.Lemmas.SpineCalculus.CuspDuality
import Canon.Lemmas.SpineCalculus.OneCusped
import Canon.Lemmas.SpineCalculus.ShapePairing
import Canon.SpineCalculus.NeumannZagier
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The rank of the Neumann–Zagier matrix

With a single vertex class, the edge weights that give equal values to the three pairs of opposite
edges in every tetrahedron are constant.  So the edge rows other than one are independent modulo
the constants in every tetrahedron, and a further row is independent of them as soon as it pairs
nontrivially with a row to which all edge rows are orthogonal.  For the row of a loop whose flux
is not a boundary such a row is the turning row of a cycle, the pairing on the cusps being
nondegenerate.  Hence `A Bᵀ` is symmetric and `(A | B)` has full rank.

## Main results

* `SpineCalculus.NeumannZagier.sideFlux_loopWeight_eq_neg`: the flux of the corner weights of a
  loop is the flux of the loop reversed.
* `SpineCalculus.NeumannZagier.isSymm_neumannZagier`: `A Bᵀ` is symmetric.
* `SpineCalculus.NeumannZagier.rank_neumannZagier`: `(A | B)` has rank the number of tetrahedra.
-/

noncomputable section

open Finset Matrix

namespace SpineCalculus.NeumannZagier

open TuraevViro TuraevViro.GluedTetrahedra

/-- A matrix over an ordered ring with no relation between its rows has as rank the number of
its rows. -/
theorem rank_eq_card_of_vecMul_injective {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n R) (h : ∀ v, v ᵥ* A = 0 → v = 0) : A.rank = Fintype.card m := by
  refine le_antisymm (rank_le_card_height A) ?_
  have hdet : (A * Aᵀ).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_vecMul_eq_zero_iff.2 h0
    refine hv (h v (dotProduct_self_eq_zero.1 ?_))
    have h1 : (v ᵥ* (A * Aᵀ)) ⬝ᵥ v = 0 := by rw [hv0, zero_dotProduct]
    rwa [← vecMul_vecMul, ← dotProduct_mulVec, mulVec_transpose] at h1
  exact (rank_of_det_ne_zero hdet).ge.trans (rank_mul_le_left A Aᵀ)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- With a single vertex class redundant weights are constant. -/
theorem redundantWeights_eq_const (hV : Subsingleton T.VertexClass) {k : T.Edge → ℤ}
    (hk : k ∈ T.redundantWeights) (e e' : T.Edge) : k e = k e' := by
  obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff k).1 hk
  obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
  obtain ⟨t', a', b', hab', rfl⟩ := T.exists_joinEdge e'
  have h1 := hw t a b hab
  have h2 := hw t' a' b' hab'
  rw [Subsingleton.elim (Quot.mk T.VertexStep (t, a)) (Quot.mk _ (t', a')),
    Subsingleton.elim (Quot.mk T.VertexStep (t, b)) (Quot.mk _ (t', b'))] at h1
  omega

/-- A one-cusped triangulation has a single vertex class. -/
theorem subsingleton_vertexClass (hT : T.IsOneCusped) : Subsingleton T.VertexClass := by
  obtain ⟨x, hx⟩ := exists_eqvGen_of_isOneCusped hT
  refine ⟨fun a b => ?_⟩
  obtain ⟨y, rfl⟩ := Quot.mk_surjective a
  obtain ⟨z, rfl⟩ := Quot.mk_surjective b
  exact (Quot.eqvGen_sound (hx y)).symm.trans (Quot.eqvGen_sound (hx z))

/-- The corner numbers of the rows of the gluing matrices: the edges listed by `e`, with the row
of `t₀` given to the loop `L`. -/
def gluingRow (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop) (i : T.Tet) (t : T.Tet)
    (j : Fin 3) : ℤ :=
  T.gluingMatrix e ⟨fun _ : Unit => t₀, Function.injective_of_subsingleton _⟩ (fun _ => L) j i t

/-- The row of the deleted edge is that of the loop. -/
theorem gluingRow_self (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop) :
    gluingRow e t₀ L t₀ = L.cornerCount := by
  funext t j
  exact congrFun ((Function.injective_of_subsingleton fun _ : Unit => t₀).extend_apply
    (fun _ : Unit => fun s => L.cornerCount s j)
    (fun i s => (T.edgeCount (e i) s j : ℤ)) ()) t

/-- The other rows are those of their edges. -/
theorem gluingRow_of_ne (e : T.Tet ≃ T.Edge) (L : T.CuspLoop) {i t₀ : T.Tet} (h : i ≠ t₀) :
    gluingRow e t₀ L i = fun t j => (T.edgeCount (e i) t j : ℤ) := by
  funext t j
  exact congrFun (Function.extend_apply' (f := fun _ : Unit => t₀)
    (fun _ : Unit => fun s => L.cornerCount s j) (fun i s => (T.edgeCount (e i) s j : ℤ)) i
    fun ⟨_, hu⟩ => h hu.symm) t

/-- A cyclic renaming of the three types in every tetrahedron preserves the pairing. -/
theorem shapePairing_add {ι : Type*} [Fintype ι] (Q : ι → Fin 3) (x y : ι → Fin 3 → ℤ) :
    shapePairing (fun t k => x t (Q t + k)) (fun t k => y t (Q t + k)) = shapePairing x y := by
  refine sum_congr rfl fun t _ => ?_
  beta_reduce
  generalize Q t = q
  fin_cases q <;> simp <;> ring

/-- The flux of the corner weights of a loop is the flux of the loop reversed. -/
theorem sideFlux_loopWeight_eq_neg (L : T.CuspLoop) :
    T.sideFlux (loopWeight L) = -loopFlux L := by
  classical
  funext t a b
  simp only [sideFlux_loopWeight, Pi.neg_apply, loopFlux, entrySide, exitSide, ← sum_neg_distrib,
    neg_sub]
  exact sum_congr rfl fun i _ => by congr

/-- The flux of the corner weights of a loop is a cycle. -/
theorem sideFlux_loopWeight_mem (L : T.CuspLoop) :
    T.sideFlux (loopWeight L) ∈ T.peripheralCycles := by
  rw [sideFlux_loopWeight_eq_neg]
  exact neg_mem (loopFlux_mem_peripheralCycles L)

/-- A loop with non-zero class pairs nontrivially with the turning row of a cycle. -/
theorem exists_shapePairing_cornerCount_ne_zero (hO : T.IsOrientedIdeal) (L : T.CuspLoop)
    (hL : loopClass L ≠ 0) : ∃ w, T.sideFlux w ∈ T.peripheralCycles ∧
      shapePairing L.cornerCount (turningRow w) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hL ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_))
  rw [← neg_mem_iff, ← sideFlux_loopWeight_eq_neg]
  refine mem_peripheralBoundaries_of_sum_mul_eq_zero hO (sideFlux_loopWeight_mem L)
    fun w hw => ?_
  have h := hcon w hw
  rw [shapePairing_swap, neg_eq_zero, ← turningRow_loopWeight,
    shapePairing_turningRow_turningRow hO.2 hw (sideFlux_loopWeight_mem L), neg_eq_zero] at h
  rw [← h]
  exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _

/-- The gluing rows pair to zero with each other. -/
theorem shapePairing_gluingRow (hO : T.IsOrientedIdeal) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet)
    (L : T.CuspLoop) (i k : T.Tet) :
    shapePairing (gluingRow e t₀ L i) (gluingRow e t₀ L k) = 0 := by
  by_cases hi : i = t₀ <;> by_cases hk : k = t₀
  · rw [hi, hk, shapePairing_self]
  · rw [hi, gluingRow_self, gluingRow_of_ne e L hk, shapePairing_swap, ← turningRow_loopWeight,
      shapePairing_edgeCount_turningRow _ (sideFlux_loopWeight_mem L), neg_zero]
  · rw [hk, gluingRow_self, gluingRow_of_ne e L hi, ← turningRow_loopWeight,
      shapePairing_edgeCount_turningRow _ (sideFlux_loopWeight_mem L)]
  · rw [gluingRow_of_ne e L hi, gluingRow_of_ne e L hk, shapePairing_edgeCount hO]

/-- **`A Bᵀ` is symmetric** for every loop, pair choice and deleted edge. -/
theorem isSymm_neumannZagier (hO : T.IsOrientedIdeal) (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge)
    (t₀ : T.Tet) (L : T.CuspLoop) :
    (neumannZagierA T Q e t₀ L * (neumannZagierB T Q e t₀ L)ᵀ).IsSymm := by
  refine Matrix.IsSymm.ext fun i k => sub_eq_zero.1 ?_
  refine Eq.trans ?_ (shapePairing_gluingRow hO e t₀ L k i)
  rw [← shapePairing_add Q, shapePairing, mul_apply, mul_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [transpose_apply, neumannZagierA, neumannZagierB, shapeIncidence, gluingRow,
    Matrix.sub_apply, of_apply]
  ring

/-- **Full rank**: the rows `(A | B)` are independent for a one-cusped triangulation and a loop
with non-zero class. -/
theorem vecMul_neumannZagier_injective (hT : T.IsOneCusped) (Q : T.Tet → Fin 3)
    (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop) (hL : loopClass L ≠ 0) (v : T.Tet → ℤ)
    (hv : v ᵥ* fromCols (neumannZagierA T Q e t₀ L) (neumannZagierB T Q e t₀ L) = 0) :
    v = 0 := by
  classical
  obtain ⟨w, hw, hne⟩ := exists_shapePairing_cornerCount_ne_zero
    (isOrientedIdeal_of_isOneCusped hT) L hL
  rw [vecMul_fromCols] at hv
  have hd : ∀ t i j, ∑ x, v x * (gluingRow e t₀ L x t i - gluingRow e t₀ L x t j) = 0 := by
    intro t
    have hA := congrFun hv (Sum.inl t)
    have hB := congrFun hv (Sum.inr t)
    simp only [Sum.elim_inl, Sum.elim_inr, vecMul, dotProduct, Pi.zero_apply, neumannZagierA,
      neumannZagierB, shapeIncidence, Matrix.sub_apply, of_apply, mul_sub, sum_sub_distrib,
      sub_eq_zero] at hA hB
    have hall : ∀ i, ∑ x, v x * gluingRow e t₀ L x t i =
        ∑ x, v x * gluingRow e t₀ L x t (Q t + 1) := by
      intro i
      obtain rfl | rfl | rfl : i = Q t + 0 ∨ i = Q t + 1 ∨ i = Q t + 2 :=
        (by decide : ∀ i q : Fin 3, i = q + 0 ∨ i = q + 1 ∨ i = q + 2) i (Q t)
      exacts [hA, rfl, hB]
    intro i j
    simp only [mul_sub, sum_sub_distrib, hall i, hall j, sub_self]
  have hsum : ∑ x, v x * shapePairing (gluingRow e t₀ L x) (turningRow w) = 0 := by
    simp only [shapePairing, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have h01 := hd t 0 1
    have h21 := hd t 2 1
    simp only [mul_sub, sum_sub_distrib] at h01 h21
    simp only [mul_sub (v _), ← mul_assoc, sum_sub_distrib, ← sum_mul]
    rw [h01, h21, zero_mul, zero_mul, sub_zero]
  have hv0 : v t₀ = 0 := by
    rw [Fintype.sum_eq_single t₀ fun x hx => by
      rw [gluingRow_of_ne e L hx, shapePairing_edgeCount_turningRow _ hw, mul_zero],
      gluingRow_self] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right hne
  have hrow : ∀ t i, ∑ x, v x * gluingRow e t₀ L x t i = T.pairWeight (v ∘ e.symm) t i := by
    intro t i
    rw [← GluedTetrahedra.sum_mul_edgeCount, ← e.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, e.symm_apply_apply]
    by_cases hx : x = t₀
    · rw [hx, hv0, zero_mul, zero_mul]
    · rw [gluingRow_of_ne e L hx]
  have hk : v ∘ e.symm ∈ T.redundantWeights := fun t j => by
    rw [← hrow, ← hrow, ← sub_eq_zero, ← sum_sub_distrib, ← hd t j 1]
    exact sum_congr rfl fun x _ => by ring
  funext x
  have h := redundantWeights_eq_const (subsingleton_vertexClass hT) hk (e x) (e t₀)
  simpa [hv0] using h

/-- **`(A | B)` has rank the number of tetrahedra.** -/
theorem rank_neumannZagier (hT : T.IsOneCusped) (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge)
    (t₀ : T.Tet) (L : T.CuspLoop) (hL : loopClass L ≠ 0) :
    (fromCols (neumannZagierA T Q e t₀ L) (neumannZagierB T Q e t₀ L)).rank =
      Fintype.card T.Tet := by
  classical
  exact rank_eq_card_of_vecMul_injective _ (vecMul_neumannZagier_injective hT Q e t₀ L hL)

end SpineCalculus.NeumannZagier

end
