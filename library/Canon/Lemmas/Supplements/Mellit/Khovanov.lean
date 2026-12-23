import Canon.Lemmas.Soergel.MellitHomology
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Mellit's homology and Khovanov's construction

Mellit recalls the construction of the triply graded homology from Khovanov's paper. There the
Hochschild homology is taken over the ring that the differences `x_i - x_{i+1}` of the variables
generate, a polynomial ring in one variable less. On a complex of bimodules on which the symmetric
polynomials act in the same way from both sides, as they do on the complex of a braid, this gives
Mellit's homology, with the Hochschild degrees counted from the other end.

The bimodules are those of Mellit, over the polynomials in all the variables. Khovanov's own are
over the ring of the differences, and Mellit's are their tensor products with the polynomials in one
variable, so that on one strand Khovanov's homology is `ℚ` and Mellit's is `ℚ[x]`.

## Main definitions

* `Soergel.BimoduleComplex.differences M`: the complex `M` over the ring of the differences.

## Main results

* `Soergel.BimoduleComplex.nonempty_linearEquiv_mellitHHH_differences`: Mellit's homology of `M` is
  the triply graded homology over the ring of the differences.
* `Soergel.BimoduleComplex.nonempty_linearEquiv_mellitHHH_rouquierHM_differences`: the case of a
  braid.
* `Soergel.BimoduleComplex.nonempty_linearEquiv_mellitHHH_rouquierHM_tripleHomology`: the same with
  Hochschild homology, as Khovanov has it.
-/

open Soergel

noncomputable section

namespace Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The index after `i`. -/
def nextIndex (i : Fin (n - 1)) : Fin n :=
  ⟨i + 1, by omega⟩

/-- A complex of bimodules over `k[x_1, …, x_n]` as a complex of bimodules over the ring that the
differences of the variables generate: the `i`-th of its `n - 1` variables acts as `x_i - x_{i+1}`
on either side. -/
def differences (M : BimoduleComplex k n) : BimoduleComplex k (n - 1) where
  carrier := M.carrier
  xl i := M.xl (Fin.castLE (Nat.sub_le n 1) i) - M.xl (nextIndex i)
  xr i := M.xr (Fin.castLE (Nat.sub_le n 1) i) - M.xr (nextIndex i)
  xl_comm i j := by
    simp only [LinearMap.comp_sub, LinearMap.sub_comp, M.xl_comm (nextIndex j),
      M.xl_comm (Fin.castLE _ j)]
    abel
  xr_comm i j := by
    simp only [LinearMap.comp_sub, LinearMap.sub_comp, M.xr_comm (nextIndex j),
      M.xr_comm (Fin.castLE _ j)]
    abel
  xl_xr_comm i j := by
    simp only [LinearMap.comp_sub, LinearMap.sub_comp, M.xl_xr_comm]
    abel
  piece := M.piece
  isInternal := M.isInternal
  xl_mem i a b m hm := sub_mem (M.xl_mem _ a b m hm) (M.xl_mem _ a b m hm)
  xr_mem i a b m hm := sub_mem (M.xr_mem _ a b m hm) (M.xr_mem _ a b m hm)
  d := M.d
  d_xl i := by rw [LinearMap.comp_sub, LinearMap.sub_comp, M.d_xl, M.d_xl]
  d_xr i := by rw [LinearMap.comp_sub, LinearMap.sub_comp, M.d_xr, M.d_xr]
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

/-- The class of `e_i - e_{i+1}` in `V`. -/
def differenceVector (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) : mellitSpace k n :=
  Submodule.Quotient.mk (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1 - Pi.single (nextIndex i) 1)

/-- Over the rational numbers the classes of the differences `e_i - e_{i+1}` generate `V`. -/
theorem span_differenceVector (n : ℕ) :
    ⊤ ≤ Submodule.span ℚ (Set.range (differenceVector ℚ n)) := by
  set W := Submodule.span ℚ (Set.range (differenceVector ℚ n))
  let π : (Fin n → ℚ) →ₗ[ℚ] mellitSpace ℚ n := Submodule.mkQ _
  have h1 (i : ℕ) (hi : i < n) : π (Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨i, hi⟩ 1) ∈ W := by
    induction i with
    | zero => rw [sub_self, map_zero]; exact zero_mem W
    | succ i ih =>
      rw [← sub_add_sub_cancel _ (Pi.single ⟨i, by omega⟩ 1), map_add]
      exact add_mem (ih _) (Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩)
  intro v _
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Subsingleton.elim c 0]
    exact zero_mem W
  -- a tuple is a multiple of `(1, …, 1)` plus a combination of the differences `e_1 - e_i`
  have hc : c = ((∑ i, c i) / n) • (fun _ => 1) -
      ∑ i, (c i - (∑ i, c i) / n) • (Pi.single ⟨0, hn⟩ 1 - Pi.single i 1) := by
    have h0 : ∑ i, (c i - (∑ i, c i) / n) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul]
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hc]
  refine (congrArg (· ∈ W) (map_sub π _ _)).mpr (sub_mem ?_ ?_)
  · have h : π (fun _ => 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
    rw [map_smul, h, smul_zero]
    exact zero_mem W
  · rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact W.smul_mem _ (h1 i i.2)

/-- Over the rational numbers the classes of the differences `e_i - e_{i+1}` form a basis of `V`. -/
def differenceBasis (n : ℕ) : Module.Basis (Fin (n - 1)) ℚ (mellitSpace ℚ n) :=
  basisOfTopLeSpanOfCardEqFinrank _ (span_differenceVector n) <| by
    rw [(mellitSpaceEquiv ℚ n).finrank_eq, Module.finrank_fin_fun, Fintype.card_fin]

/-- The class of `e_i - e_{i+1}` acts on the elements on which the symmetric polynomials act alike
from both sides as the `i`-th variable of the ring of the differences. -/
theorem coe_mellitTheta_differenceBasis (M : BimoduleComplex ℚ n) (i : Fin (n - 1))
    (x : M.balancedPart) :
    (M.mellitTheta (differenceBasis n i) x : M.carrier) = (differences M).theta i x.1 := by
  rw [differenceBasis, coe_basisOfTopLeSpanOfCardEqFinrank, differenceVector, coe_mellitTheta_mk]
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change M.theta _ x.1 - M.theta _ x.1 = (M.xl _ - M.xl _) x.1 - (M.xr _ - M.xr _) x.1
  simp only [theta, LinearMap.sub_apply]
  abel

/-- The values of an alternating map from `V` at the increasing tuples of differences. -/
def differenceValues (M : BimoduleComplex ℚ n) :
    M.MellitCochains →ₗ[ℚ] (Finset (Fin (n - 1)) → (differences M).carrier) where
  toFun φ I := (φ I.card fun q => differenceBasis n (I.orderEmbOfFin rfl q) : M.balancedPart).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value at a set with `p` elements is a value of the component of degree `p`. -/
theorem differenceValues_apply_of_card (M : BimoduleComplex ℚ n) (φ : M.MellitCochains)
    (I : Finset (Fin (n - 1))) {p : ℕ} (h : I.card = p) :
    differenceValues M φ I =
      (φ p fun q => differenceBasis n (I.orderEmbOfFin h q) : M.balancedPart).1 := by
  subst h
  rfl

/-- The differential of the alternating maps becomes the Koszul differential of the variables of the
ring of the differences. -/
theorem koszulD_differenceValues (M : BimoduleComplex ℚ n) (φ : M.MellitCochains) :
    (differences M).koszulD (differenceValues M φ) = differenceValues M (M.mellitD φ) := by
  funext I
  rw [koszulD_apply]
  rcases Nat.eq_zero_or_eq_succ_pred I.card with h0 | hp
  · obtain rfl := Finset.card_eq_zero.mp h0
    rw [differenceValues_apply_of_card _ _ ∅ Finset.card_empty]
    rfl
  · rw [differenceValues_apply_of_card _ _ I hp]
    change _ = ((∑ q : Fin (I.card.pred + 1), (-1) ^ (q : ℕ) •
      M.mellitTheta (differenceBasis n (I.orderEmbOfFin hp q)) (φ I.card.pred
        (q.removeNth fun q => differenceBasis n (I.orderEmbOfFin hp q))) : M.balancedPart) :
      M.carrier)
    rw [Submodule.coe_sum]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ I hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h' : (I.erase (I.orderEmbOfFin hp q)).card = I.card.pred := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hp q)]; rfl
    rw [Finset.map_orderEmbOfFin_univ I hp]
    change koszulSign I (I.orderEmbOfFin hp q) •
      (differences M).theta (I.orderEmbOfFin hp q)
        (differenceValues M φ (I.erase (I.orderEmbOfFin hp q))) = _
    rw [koszulSign_orderEmbOfFin I hp q, differenceValues_apply_of_card M φ _ h',
      Submodule.coe_smul_of_tower, coe_mellitTheta_differenceBasis]
    congr 4
    funext x
    change _ = differenceBasis n (I.orderEmbOfFin hp (q.succAbove x))
    rw [orderEmbOfFin_succAbove I hp q h' x]

/-- Composition with the automorphism of `V` that sends the basis `e_1, …, e_{n-1}` to the
differences. -/
def toDifferences (M : BimoduleComplex ℚ n) :
    M.MellitCochains ≃ₗ[ℚ] M.MellitCochains :=
  LinearEquiv.piCongrRight fun p => AlternatingMap.domLCongr ℚ M.balancedPart (Fin p) ℚ
    ((differenceBasis n).equiv (mellitBasis ℚ n) (Equiv.refl _))

/-- After this automorphism the values at the basis `e_1, …, e_{n-1}` are those at the
differences. -/
theorem mellitEval_toDifferences (M : BimoduleComplex ℚ n) (φ : M.MellitCochains) :
    M.mellitEval (toDifferences M φ) = differenceValues M φ := by
  funext I
  refine congrArg (fun v => (φ I.card v : M.balancedPart).1) (funext fun q => ?_)
  exact Module.Basis.equiv_apply (mellitBasis ℚ n) _ (differenceBasis n) (Equiv.refl _)

/-- The automorphism preserves the tridegree. -/
theorem toDifferences_mem_iff (M : BimoduleComplex ℚ n) (φ : M.MellitCochains) (a j b : ℤ) :
    toDifferences M φ ∈ M.mellitCochain a j b ↔ φ ∈ M.mellitCochain a j b := by
  let e := (differenceBasis n).equiv (mellitBasis ℚ n) (Equiv.refl _)
  have he (p : ℕ) (v : Fin p → mellitSpace ℚ n) :
      toDifferences M φ p v = φ p fun q => e.symm (v q) := rfl
  refine forall_congr' fun p => and_congr ⟨fun h v => ?_, fun h v => h _⟩ <|
    imp_congr_right fun _ => (AlternatingMap.domLCongr ℚ M.balancedPart (Fin p) ℚ e).map_eq_zero_iff
  simpa only [he, LinearEquiv.symm_apply_apply] using h fun q => e (v q)

/-- **Mellit's homology is Khovanov's.** Let `M` be a complex of bimodules over the polynomial ring
in `n` variables on which every symmetric polynomial acts in the same way from the left and from the
right, as in Mellit's category of bimodules. Then Mellit's triply graded homology of `M` is the
triply graded homology over the ring that the differences `x_i - x_{i+1}` of the variables generate:
the homology of the complex that the Hochschild cohomology over this ring makes of `M`. -/
theorem nonempty_linearEquiv_mellitHHH_differences (M : BimoduleComplex ℚ n)
    (hM : ∀ f : MvPolynomial (Fin n) ℚ, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[ℚ] HHH (differences M) a j b) := by
  have hS : Function.Bijective (differenceValues M) := by
    have h : ⇑(differenceValues M) = M.mellitEval ∘ toDifferences M :=
      funext fun φ => (mellitEval_toDifferences M φ).symm
    rw [h]
    exact ⟨M.mellitEval_injective.comp (toDifferences M).injective,
      (M.mellitEval_surjective hM).comp (toDifferences M).surjective⟩
  have hmem (φ : M.MellitCochains) (j b : ℤ) :
      differenceValues M φ ∈ (differences M).hochschildCochain a j b ↔
        φ ∈ M.mellitCochain a j b := by
    rw [← mellitEval_toDifferences, ← toDifferences_mem_iff]
    exact M.mellitEval_mem_hochschildCochain_iff _ a j b
  let E : M.MellitCochains ≃ₗ[ℚ] (Finset (Fin (n - 1)) → (differences M).carrier) :=
    LinearEquiv.ofBijective _ hS
  have hC (j b : ℤ) : (M.mellitCochain a j b).map E.toLinearMap =
      (differences M).hochschildCochain a j b := by
    refine le_antisymm ?_ fun ψ hψ => ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (hmem φ j b).2 hφ
    · obtain ⟨φ, rfl⟩ := E.surjective ψ
      exact ⟨φ, (hmem φ j b).1 hψ, rfl⟩
  have hZ (b : ℤ) : (M.mellitCocycle a j b).map E.toLinearMap =
      (differences M).hochschildCocycle a j b := by
    rw [mellitCocycle, hochschildCocycle, Submodule.map_inf _ E.injective, hC,
      map_ker_of_comm E E M.mellitD _ (koszulD_differenceValues M)]
  have hB (b : ℤ) : (M.mellitCoboundary a j b).map E.toLinearMap =
      (differences M).hochschildCoboundary a j b := by
    rw [mellitCoboundary, hochschildCoboundary, ← hC, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _)
      (LinearMap.ext fun φ => (koszulD_differenceValues M φ).symm)
  let C (b : ℤ) := subquotientEquiv E _ _ _ _ (hZ b) (hB b)
  have hd (b b' : ℤ) (h : b + 1 = b') (x : M.mellitHochschildCohomology a j b) :
      (differences M).hochschildMap a j b b' h (C b x) =
        C b' (M.mellitHochschildMap a j b b' h x) := by
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  exact ⟨(mellitHHHHomologyEquiv M a j b).trans (subquotientEquiv (C b) _ _ _ _
    (map_ker_of_comm (C b) (C (b + 1)) _ _ (hd b (b + 1) rfl))
    (map_range_of_comm (C (b - 1)) (C b) _ _ (hd (b - 1) b (sub_add_cancel b 1))))⟩

/-- Mellit's triply graded homology of the Rouquier complex of a braid word is its triply graded
homology over the ring that the differences of the variables generate. -/
theorem nonempty_linearEquiv_mellitHHH_rouquierHM_differences (w : List (Fin (n - 1) × Bool))
    (a j b : ℤ) :
    Nonempty (mellitHHH (rouquierHM ℚ n w) a j b ≃ₗ[ℚ] HHH (rouquierHM ℚ n w).differences a j b) :=
  nonempty_linearEquiv_mellitHHH_differences _ (fun _ => lact_eq_ract_rouquierHM ℚ n w) a j b

/-- **Mellit's homology of a braid by Khovanov's construction.** Mellit's triply graded homology of
the Rouquier complex of a braid word is the homology of the complex that the Hochschild homology
over the ring of the differences of the variables makes of it. This is the construction of Khovanov,
which Mellit recalls; only the Hochschild degrees are counted from the other end. -/
theorem nonempty_linearEquiv_mellitHHH_rouquierHM_tripleHomology
    (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (mellitHHH (rouquierHM ℚ n w) a j b ≃ₗ[ℚ]
      tripleHomology (rouquierHM ℚ n w).differences (((n - 1 : ℕ) : ℤ) - j) (a + 2 * j) b) :=
  (nonempty_linearEquiv_mellitHHH_rouquierHM_differences w a j b).map
    (·.trans (HHH.equivTripleHomology _ a j b))

end Soergel.BimoduleComplex

end
