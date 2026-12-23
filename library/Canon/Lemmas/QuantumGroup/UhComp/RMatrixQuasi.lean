/-
The root part of the universal R-matrix of the h-adic quantum group under a map that kills the
generators outside a union of components of the Dynkin diagram.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.Lemmas.Hadic.RMatrixProduct
import Canon.Lemmas.QuantumGroup.BraidSubstComponent
import Canon.Lemmas.QuantumGroup.UhTensorRep

/-!
# The root part of the universal R-matrix and the components of the Dynkin diagram

The root part `R̃` of the universal R-matrix of the `h`-adic quantum group along a word `w` is an
ordered product with one factor for each position of `w`.  This file contains the two facts
that split it along the connected components of the Dynkin diagram.

* `List.prod_map_prod_of_commute`: an ordered product of factors that are sorted into classes,
  factors of different classes commuting, is the product over the classes of the ordered
  products of the factors of each class.
* `QuantumGroup.UhB.completedTensorMap_quasiFactor_of_kill`: an algebra map `φ` from the
  quantum group that kills the generators `E_j`, `F_j` and sends `K_j` to `1` for the nodes `j`
  outside a set of nodes closed under adjacency carries the factor of `R̃` at a position of `w`
  to the same expression in the images of the generators if the letter at that position lies
  in the set, and to `1` if not.
-/

/-- **Regrouping an ordered product by classes.**  Let `y j a` be elements of a monoid, for `j`
in a set of classes and `a` in an index set, such that `y j a = 1` unless `j` is the class
`c a` of `a`, and such that elements with different `j` commute.  Then, for a list `l` of
classes without repetitions that contains the classes of all members of a list `L` of indices,
the product over `l` of the ordered products `∏_{a ∈ L} y j a` is the ordered product
`∏_{a ∈ L} y (c a) a`. -/
theorem List.prod_map_prod_of_commute {M J α : Type*} [Monoid M] (y : J → α → M) (c : α → J)
    (hy : ∀ j a, c a ≠ j → y j a = 1)
    (hcomm : ∀ j j', j ≠ j' → ∀ a b, Commute (y j a) (y j' b)) (l : List J) (hl : l.Nodup)
    (L : List α) (hL : ∀ a ∈ L, c a ∈ l) :
    (l.map fun j => (L.map (y j)).prod).prod = (L.map fun a => y (c a) a).prod := by
  -- a product over `l` with a single factor different from `1`
  have single : ∀ (l : List J), l.Nodup → ∀ a : α, c a ∈ l →
      (l.map fun j => y j a).prod = y (c a) a := by
    intro l hl a ha
    induction l with
    | nil => exact absurd ha List.not_mem_nil
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons]
      by_cases hj : c a = j
      · have h1 : (l.map fun j => y j a).prod = 1 :=
          List.prod_eq_one fun x hx => by
            obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hx
            exact hy j' a fun h => hl.1 (hj ▸ h ▸ hj')
        rw [h1, mul_one, hj]
      · rw [hy j a hj, one_mul, ih hl.2 ((List.mem_cons.1 ha).resolve_left hj)]
  induction L with
  | nil => simp
  | cons a L ih =>
    have hc : ∀ j ∈ l, ∀ j' ∈ l, j ≠ j' → Commute (L.map (y j)).prod (y j' a) :=
      fun j _ j' _ hjj' => Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact hcomm j j' hjj' b a
    simp only [List.map_cons, List.prod_cons]
    rw [Hadic.list_prod_map_mul_of_commute (fun j => y j a) (fun j => (L.map (y j)).prod) l hl hc,
      single l hl a (hL a List.mem_cons_self),
      ih fun b hb => hL b (List.mem_cons_of_mem _ hb)]

namespace QuantumGroup

namespace UhB

open PowerSeries

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I}
  {τ : k⟦X⟧} {P : I → Prop} [DecidablePred P] {B' : Type*} [Ring B'] [Algebra k⟦X⟧ B']

/-- **A factor of the root part under a projection to a component.**  Let `P` be a property of
the nodes closed under adjacency and `φ` an algebra map from the `h`-adic quantum group that
sends the generators `E_j`, `F_j`, `K_j⁻¹`, `K_j` to `e' j`, `f' j`, `g' j`, `ginv' j` for the
nodes with `P`, and to `0`, `0`, `1`, `1` for the other nodes.  Then `φ ⊗̂ φ` sends the factor
`exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` of the root part of the universal R-matrix at a
position `r` of a word to the same expression in the root vectors formed with the primed
families when the letter at `r` has `P`, and to `1` otherwise. -/
theorem completedTensorMap_quasiFactor_of_kill (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0)
    (φ : UhB k C τ →ₐ[k⟦X⟧] B') {e' f' g' ginv' : I → B'}
    (hE : ∀ j, φ (E k C τ j) = if P j then e' j else 0)
    (hF : ∀ j, φ (F k C τ j) = if P j then f' j else 0)
    (hKinv : ∀ j, φ (((K k C τ j)⁻¹ : (UhB k C τ)ˣ) : UhB k C τ) = if P j then g' j else 1)
    (hK : ∀ j, φ (K k C τ j : UhB k C τ) = if P j then ginv' j else 1) (w : List I)
    (r : Fin w.length) :
    Hadic.completedTensorMap k φ φ
        (Hadic.qExp k (((q k (-τ) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-τ) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (-τ) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (posRootVectorInv k C τ w r) (negRootVectorInv k C τ w r))) =
      if P (w.get r) then
        Hadic.qExp k (((q k (-τ) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-τ) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (-τ) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (rootVectorE (q k (-τ)) C e' f' g' ginv' w r)
              (rootVectorF (q k (-τ)) C e' f' g' ginv' w r))
      else 1 := by
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k (-τ) (C.d (w.get r))
  rw [Hadic.map_qExp k (Hadic.completedTensorMap k φ φ) _
      (isUnit_prod_sum_range_q_pow k (-τ) _) ⟨c • _, by rw [hc, mul_smul]⟩,
    map_smul, Hadic.completedTensorMap_tmul, posRootVectorInv, negRootVectorInv,
    map_rootVectorE_of_kill hP φ (q k (-τ)) hE hF hKinv hK w r,
    map_rootVectorF_of_kill hP φ (q k (-τ)) hE hF hKinv hK w r]
  by_cases hr : P (w.get r)
  · rw [if_pos hr, if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr, if_neg hr, Hadic.zero_tmul, smul_zero, Hadic.qExp_zero]

end UhB

end QuantumGroup
