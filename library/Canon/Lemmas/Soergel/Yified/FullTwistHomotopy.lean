import Canon.Lemmas.Soergel.Yified.CrossingUnknot
import Canon.Lemmas.Soergel.Yified.ElementaryTensor

/-!
# The second homotopy of the full twist and the differential of a crossing

On the complex of the full twist on two strands the higher homotopy `u 2` is twice the product
of the maps back of the two crossings. On the Hochschild cohomology in all variables of a single
crossing the differential induced by that of the complex is not zero.

## Main results

* `Soergel.rouquierAction_u_two_fullTwist`, `Soergel.rouquierAction_u_two_fullTwist_ne_zero`.
* `Soergel.hochschildDifferential_positiveEH_ne_zero`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex

variable {k : Type} [CommRing k]

/-- The element `f` of the term `R(1)` of a positive crossing of two strands. -/
def topTerm (f : MvPolynomial (Fin 2) k) : (positiveEH k 2 0).carrier :=
  ((0 : (soergel k 2 0).carrier), (unshift (regular k 2) (-1) 1).symm (ofPoly f))

/-- The image in `B` of `f` under the map back of a positive crossing of two strands. -/
def backTerm (f : MvPolynomial (Fin 2) k) : (positiveEH k 2 0).carrier :=
  ((unitMap k 2 0 f : (soergel k 2 0).carrier), (0 : ((regular k 2).shift (-1) 1).carrier))

/-- On the polynomial ring, concentrated in degree zero, the sign operator is the identity. -/
theorem regular_sign_apply {n : ℕ} (m : (regular k n).carrier) : (regular k n).sign m = m := by
  refine LinearMap.congr_fun (f := (regular k n).sign) (g := LinearMap.id) ?_ m
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (regular k n).piece p.1 p.2)
    (regular k n).isInternal ?_
  rintro ⟨a, b⟩ m hm
  rw [(regular k n).sign_of_mem hm, LinearMap.id_apply]
  by_cases hb : b = 0
  · subst hb
    simp
  · change m ∈ (if b = 0 then polyPiece k n a else ⊥) at hm
    rw [if_neg hb] at hm
    have hm' : m = (0 : (regular k n).carrier) :=
      (Submodule.mem_bot k (M := MvPolynomial (Fin n) k)).1 hm
    rw [hm']
    exact smul_zero _

/-- The term `R(1)` of a positive crossing is in odd degree. -/
theorem sign_topTerm (f : MvPolynomial (Fin 2) k) :
    (positiveEH k 2 0).sign (topTerm f) = -topTerm f := by
  refine (cone_sign_apply _ _ _ _ _ (topTerm f)).trans ?_
  refine Prod.ext ?_ ?_
  · change (soergel k 2 0).sign 0 + 0 = -(0 : (soergel k 2 0).carrier)
    rw [map_zero, add_zero, neg_zero]
  · refine (unshift (regular k 2) (-1) 1).injective ?_
    change unshift (regular k 2) (-1) 1 (0 + ((regular k 2).shift (-1) 1).sign
      ((unshift (regular k 2) (-1) 1).symm (ofPoly f))) =
      unshift (regular k 2) (-1) 1 (-((unshift (regular k 2) (-1) 1).symm (ofPoly f)))
    rw [zero_add, unshift_sign, map_neg, LinearEquiv.apply_symm_apply, regular_sign_apply]
    simp

/-- The homotopies of a positive crossing of two strands on `R(1)`: opposite on the strands. -/
theorem positive_ξ_topTerm (f : MvPolynomial (Fin 2) k) :
    (TwistedAction.positive k 2 0).ξ 0 (topTerm f) = backTerm f ∧
      (TwistedAction.positive k 2 0).ξ 1 (topTerm f) = -backTerm f := by
  have h0 : crossingCoeff (n := 2) 0 0 = 1 := by decide
  have h1 : crossingCoeff (n := 2) 0 1 = -1 := by decide
  constructor
  · simp only [TwistedAction.positive, TwistedAction.ofCone, h0, one_smul]
    rfl
  · simp only [TwistedAction.positive, TwistedAction.ofCone, h1, neg_one_smul]
    rfl

/-- The second higher homotopy of the complex of the full twist on two strands, on the term of
top degree, is twice the product of the maps back of the crossings. -/
theorem rouquierAction_u_two_fullTwist (f g h : MvPolynomial (Fin 2) k) :
    (rouquierAction k 2 [(0, true), (0, true)]).u 2
        (tmul (positiveEH k 2 0) ((positiveEH k 2 0).tensor (regular k 2)) (topTerm f)
          (tmul (positiveEH k 2 0) (regular k 2) (topTerm g) (ofPoly h))) =
      (2 : k) • tmul (positiveEH k 2 0) ((positiveEH k 2 0).tensor (regular k 2)) (backTerm f)
        (tmul (positiveEH k 2 0) (regular k 2) (backTerm g) (ofPoly h)) := by
  let P := positiveEH k 2 0
  let R := regular k 2
  let S := TwistedAction.positive k 2 0
  let T := S.tensor (TwistedAction.regular k 2)
  change (S.tensor T).u 2 (tmul P (P.tensor R) (topTerm f) (tmul P R (topTerm g) (ofPoly h))) = _
  have hT : T.u 2 (tmul P R (topTerm g) (ofPoly h)) = 0 := by
    refine (S.tensor_u_two_tmul _ _ _).trans ?_
    rw [show S.u 2 = 0 from rfl, show (TwistedAction.regular k 2).u 2 = 0 from rfl]
    refine ((congrArg (_ + ·) (Finset.sum_eq_zero fun i _ =>
      BimoduleComplex.tmul_zero P R _)).trans (add_zero _)).trans ?_
    exact (congrArg₂ (· + ·) (BimoduleComplex.zero_tmul P R _)
      (BimoduleComplex.tmul_zero P R _)).trans (add_zero 0)
  have hξ : ∀ i, T.ξ i (tmul P R (topTerm g) (ofPoly h)) =
      tmul P R (S.ξ i (topTerm g)) (ofPoly h) := fun i =>
    (show T.ξ i (tmul P R (topTerm g) (ofPoly h)) = tmul P R (S.ξ i (topTerm g)) (ofPoly h) +
      tmul P R (P.sign (topTerm g)) 0 from rfl).trans
        ((congrArg (_ + ·) (BimoduleComplex.tmul_zero P R _)).trans (add_zero _))
  have hs0 : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) (0 : Fin 2) = 1 := by decide
  have hs1 : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) (1 : Fin 2) = 0 := by decide
  rw [S.tensor_u_two_tmul T, hT, show S.u 2 = 0 from rfl, LinearMap.zero_apply,
    BimoduleComplex.zero_tmul, BimoduleComplex.tmul_zero, zero_add, zero_add, Fin.sum_univ_two,
    hs0, hs1, hξ, hξ,
    show P.sign (topTerm f) = -topTerm f from sign_topTerm f, map_neg, map_neg,
    (positive_ξ_topTerm f).1, (positive_ξ_topTerm f).2, (positive_ξ_topTerm g).1,
    (positive_ξ_topTerm g).2]
  simp only [BimoduleComplex.neg_tmul, BimoduleComplex.tmul_neg, neg_neg]
  rw [two_smul]

/-- It is not zero when two is not zero. -/
theorem rouquierAction_u_two_fullTwist_ne_zero [IsDomain k] (h2 : (2 : k) ≠ 0) :
    (rouquierAction k 2 [(0, true), (0, true)]).u 2 ≠ 0 := by
  let P := positiveEH k 2 0
  let R := regular k 2
  let low : P.carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    (mulMap k 2 0 : (soergel k 2 0).carrier →ₗ[k] MvPolynomial (Fin 2) k) ∘ₗ
      coneFst _ _ _ _ _
  have hlow : ∀ i a, low (P.xr i a) = MvPolynomial.X i * low a := fun i a =>
    LinearMap.congr_fun (mulMap_comp_xr k 2 0 i) (coneFst _ _ _ _ _ a)
  have hlow' : ∀ i a, low (P.xl i a) = MvPolynomial.X i * low a := fun i a =>
    LinearMap.congr_fun (mulMap_comp_xl k 2 0 i) (coneFst _ _ _ _ _ a)
  let L₂ : (P.tensor R).carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    tensorLift P R ((LinearMap.mul k _).compl₁₂ low ofPoly.symm.toLinearMap) fun i a f => by
      change low (P.xr i a) * ofPoly.symm f = low a * (MvPolynomial.X i * ofPoly.symm f)
      rw [hlow]
      ring
  let L : (P.tensor (P.tensor R)).carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    tensorLift P (P.tensor R) ((LinearMap.mul k _).compl₁₂ low L₂) fun i a t => by
      have ht : L₂ ((P.tensor R).xl i t) = MvPolynomial.X i * L₂ t := by
        induction t using tensor_induction with
        | tmul c f =>
          change low (P.xl i c) * ofPoly.symm f = MvPolynomial.X i * (low c * ofPoly.symm f)
          rw [hlow', mul_assoc]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
      change low (P.xr i a) * L₂ t = low a * L₂ ((P.tensor R).xl i t)
      rw [hlow, ht]
      ring
  intro h0
  have h1 : (0 : MvPolynomial (Fin 2) k) = _ :=
    (map_zero L).symm.trans ((congrArg L ((LinearMap.congr_fun h0 _).symm.trans
      (rouquierAction_u_two_fullTwist (k := k) 1 1 1))).trans (map_smul L _ _))
  change 0 = (2 : k) • (mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)) *
    (mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)) * 1)) at h1
  rw [mulMap_unitMap, mul_one, mul_one] at h1
  rcases smul_eq_zero.1 h1.symm with h | h
  · exact h2 h
  · exact absurd (MvPolynomial.X_injective (sub_eq_zero.1 (mul_self_eq_zero.1 h))) (by decide)

/-- On the Hochschild cohomology of a positive crossing of two strands in all variables the
induced differential is not zero: it does not kill the class of the image of `1` in `B`. -/
theorem hochschildDifferential_positiveEH_ne_zero [Nontrivial k] :
    (positiveEH k 2 0).hochschildDifferential Finset.univ ≠ 0 := by
  let P := positiveEH k 2 0
  have hm : ∀ j, P.xl j (backTerm 1) = P.xr j (backTerm 1) := fun j => by
    refine Prod.ext ?_ ((map_zero (((regular k 2).shift (-1) 1).xl j)).trans
      (map_zero (((regular k 2).shift (-1) 1).xr j)).symm)
    exact ((LinearMap.congr_fun (unitMap_comp_xl k 2 0 j) (1 : MvPolynomial (Fin 2) k)).symm.trans
      (LinearMap.congr_fun (unitMap_comp_xr k 2 0 j) (1 : MvPolynomial (Fin 2) k)) :)
  obtain ⟨z, hz⟩ := P.exists_hochschildClass_of_xl_eq_xr (backTerm 1) hm
  intro h0
  have h1 := (hz ⟨P.d, mem_leftCentralizer.mpr P.d_xl, mem_rightCentralizer.mpr P.d_xr⟩).mp
    (LinearMap.congr_fun h0 z)
  have hd : ((regular k 2).shift (-1) 1).d = 0 := shift_d_eq_zero _ _ _ rfl
  have h3 := congrArg Prod.snd h1
  change (unshift (regular k 2) (-1) 1).symm
      (ofPoly (mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)))) +
      ((regular k 2).shift (-1) 1).d 0 =
    (0 : ((regular k 2).shift (-1) 1).carrier) at h3
  rw [hd, LinearMap.zero_apply] at h3
  have h4 : mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)) =
      (0 : MvPolynomial (Fin 2) k) := (add_zero _).symm.trans h3
  change mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)) + 0 = 0 at h3
  rw [mulMap_unitMap, mul_one, sub_eq_zero] at h4
  exact absurd (MvPolynomial.X_injective h4) (by decide)

end Soergel
