import Canon.Lemmas.Soergel.Yified.TautologicalConjugation
import Canon.Lemmas.Soergel.Yified.TautologicalStabilisation
import Canon.Lemmas.Soergel.Yified.UnlinkValue

/-!
# The y-ified homology of one crossing and of two crossings

The closure of a single crossing on two strands is the unknot, so by stabilisation its y-ified
homology is `k[x, y, θ]`, with the tridegree shifted. Its differential does not vanish. For two
crossings of two strands, whose closure has two components, the part of the differential linear
in `y` does not vanish either.

## Main results

* `Soergel.exists_crossingEquiv_unknot`: the y-ified homology of a crossing is that of the unknot.
* `Soergel.crossing_homologyPiece_ne_bot`: it is not zero in the degree of the unit.
* `Soergel.yifiedDifferential_crossing_ne_zero`, `Soergel.exists_yifiedDifferential_fullTwist_ne`:
  differentials that do not vanish.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- An element on which the two actions agree gives a Hochschild class of exterior degree zero,
which an operator commuting with both actions kills only if it kills the element. -/
theorem exists_hochschildClass_of_xl_eq_xr (M : BimoduleComplex k n) (m : M.carrier)
    (hm : ∀ j, M.xl j m = M.xr j m) :
    ∃ z : M.HochschildTotal Finset.univ, ∀ f : M.biCentralizer,
      M.hochschildEnd Finset.univ f z = 0 ↔ f.1 m = 0 := by
  classical
  let φ : M.KoszulCochains Finset.univ := Pi.single ⟨∅, Finset.empty_subset _⟩ m
  have hθ : ∀ j, M.theta j m = 0 := fun j => sub_eq_zero.mpr (hm j)
  have hker : M.koszulOn Finset.univ φ = 0 := by
    rw [koszulOn, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(M.commute_componentwise_wedge Finset.univ _ j).eq, Module.End.mul_apply,
      show M.componentwise Finset.univ (M.theta j) φ = 0 from funext fun I => ?_, map_zero]
    rw [componentwise_apply]
    by_cases h : I = ⟨∅, Finset.empty_subset _⟩
    · rw [h]; simpa [φ] using hθ j
    · simp [φ, h]
  refine ⟨Submodule.Quotient.mk ⟨φ, hker⟩, fun f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    have h₀ := (congrFun hw ⟨∅, Finset.empty_subset _⟩).symm
    have hzero : M.koszulOn Finset.univ w ⟨∅, Finset.empty_subset _⟩ = 0 := by
      rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply,
        if_neg (Finset.notMem_empty j), map_zero]
    exact (by simpa [φ] using h₀.trans hzero :)
  · refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, ?_⟩
    rw [map_zero]
    refine funext fun I => ?_
    change 0 = f.1 (φ I)
    by_cases hI : I = ⟨∅, Finset.empty_subset _⟩
    · rw [hI]; simp [φ, h]
    · simp [φ, hI]

end BimoduleComplex

namespace TwistedAction

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {N : ℕ∞} (T : TwistedAction M σ N)

/-- If the two actions agree on an element that two variables of one cycle multiply differently,
the y-ified differential is not zero. -/
theorem yifiedDifferential_ne_zero_of_apply (i : Fin n) (m : M.carrier)
    (hm : ∀ j, M.xl j m = M.xr j m) (h : M.xl i m ≠ M.xl (σ i) m) :
    T.yifiedDifferential ≠ 0 := by
  intro h₀
  obtain ⟨z, hz⟩ := M.exists_hochschildClass_of_xl_eq_xr m hm
  have hd : M.hochschildDifferential Finset.univ = 0 := LinearMap.ext fun w => by
    have h1 := congrArg (constantPart _ _) (LinearMap.congr_fun h₀
      ((1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k) ⊗ₜ[k] w))
    change constantPart _ _ (T.yifiedD _) = constantPart _ _ (0 : _) at h1
    rw [yifiedD, extensionDifferential, LinearMap.add_apply, map_add, scalarEnd_tmul,
      constantPart_tmul, map_one, one_smul, LinearMap.sum_apply, map_sum,
      Finset.sum_eq_zero fun j _ => by rw [Module.End.mul_apply, constantPart_coeffMulX],
      add_zero, map_zero] at h1
    exact h1
  let D : M.biCentralizer :=
    ⟨M.d, mem_leftCentralizer.mpr M.d_xl, mem_rightCentralizer.mpr M.d_xr⟩
  let Ξ : M.biCentralizer := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩
  have hD : M.hochschildEnd Finset.univ D = 0 := hd
  have h2 : M.hochschildEnd Finset.univ (D * Ξ + Ξ * D) z = 0 := by
    rw [map_add, map_mul, map_mul, hD, zero_mul, mul_zero, add_zero, LinearMap.zero_apply]
  have h3 : (D * Ξ + Ξ * D).1 = M.xl i - M.xr (σ i) := T.isTwistedAction.d_ξ i
  have h4 := (hz _).mp h2
  rw [h3, LinearMap.sub_apply, sub_eq_zero, ← hm] at h4
  exact h h4

/-- If the two actions agree on an element that the homotopy of a strand fixed by the permutation
does not kill, the differential has a part linear in the variable of that strand. -/
theorem exists_yifiedDifferential_tmul_ne (i : Fin n) (hi : σ i = i) (m : M.carrier)
    (hm : ∀ j, M.xl j m = M.xr j m) (h : T.ξ i m ≠ 0) :
    ∃ z : M.HochschildTotal Finset.univ,
      T.yifiedDifferential
          ((1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k) ⊗ₜ[k] z)
        ≠ (1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k) ⊗ₜ[k]
          M.hochschildDifferential Finset.univ z := by
  classical
  obtain ⟨z, hz⟩ := M.exists_hochschildClass_of_xl_eq_xr m hm
  refine ⟨z, fun h₀ => h ((hz ⟨T.ξ i, T.xi_mem_biCentralizer i⟩).mp ?_)⟩
  have h1 := congrArg (fun t => constantPart _ _ (coeffDeriv _
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) t)) h₀
  change constantPart _ _ (coeffDeriv _ _ (T.yifiedD _)) =
    constantPart _ _ (coeffDeriv _ _ _) at h1
  have hc : ∀ j, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j ↔ i = j := fun j =>
    ⟨fun hj => by
      obtain ⟨l, hl⟩ := Quotient.exact hj
      rwa [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hi] at hl,
    fun hj => hj ▸ rfl⟩
  have hD : ∀ (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) (v : M.HochschildTotal Finset.univ),
      coeffDeriv _ c ((1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k) ⊗ₜ[k] v) =
        0 :=
    fun c v => by
      rw [coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe, MvPolynomial.pderiv_one,
        TensorProduct.zero_tmul]
  rw [yifiedD, extensionDifferential, LinearMap.add_apply, scalarEnd_tmul, map_add, hD, zero_add,
    map_zero, LinearMap.sum_apply, map_sum, map_sum, Finset.sum_eq_single i (fun j _ hji => ?_)
      (fun hni => absurd (Finset.mem_univ i) hni)] at h1
  · rw [Module.End.mul_apply, scalarEnd_tmul, ← Module.End.mul_apply (coeffDeriv _ _),
      coeffDeriv_mul_coeffMulX, if_pos rfl, LinearMap.add_apply, map_add, Module.End.mul_apply,
      constantPart_coeffMulX, zero_add, Module.End.one_apply, constantPart_tmul, map_one,
      one_smul] at h1
    exact h1
  · rw [Module.End.mul_apply, scalarEnd_tmul, ← Module.End.mul_apply (coeffDeriv _ _),
      coeffDeriv_mul_coeffMulX, if_neg fun hj => hji ((hc j).mp hj).symm, add_zero,
      Module.End.mul_apply, constantPart_coeffMulX]

end TwistedAction

/-- On a tensor product with the polynomial ring it is enough to find such an element in the first
factor. -/
theorem yifiedDifferential_ne_zero_of_tensor_regular {P : BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (T : TwistedAction (P.tensor (regular k n)) σ) (i : Fin n)
    (v : P.carrier) (hv : ∀ j, P.xl j v = P.xr j v) (h : P.xl i v ≠ P.xl (σ i) v) :
    T.yifiedDifferential ≠ 0 := by
  have hE := rightUnitEquiv_isBimodHom P
  exact T.yifiedDifferential_ne_zero_of_apply i (rightUnitEquiv P v)
    (fun j => ((hE.xl j v).symm.trans (congrArg _ (hv j))).trans (hE.xr j v))
    fun h' => h ((rightUnitEquiv P).injective ((hE.xl i v).trans (h'.trans (hE.xl _ v).symm)))

/-- On a shift of the polynomial ring the two actions agree. -/
private theorem shift_regular_xl_eq_xr (a b : ℤ) (j : Fin n)
    (f : ((regular k n).shift a b).carrier) :
    ((regular k n).shift a b).xl j f = ((regular k n).shift a b).xr j f :=
  rfl

/-- The y-ified differential of a crossing of two strands is not zero. -/
theorem yifiedDifferential_crossing_ne_zero [Nontrivial k] (b : Bool) :
    (rouquierAction k 2 [(0, b)]).yifiedDifferential ≠ 0 := by
  have hσ : (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), b)])))⁻¹ (0 : Fin 2) = 1 := by
    rw [← Braid.strandPerm_eq_toPerm_inv]
    cases b <;> decide
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * 1 ≠ MvPolynomial.X 1 * 1 := fun h =>
    absurd (MvPolynomial.X_injective (((mul_one _).symm.trans h).trans (mul_one _))) (by decide)
  cases b with
  | true =>
    let ι := coneInr (soergel k 2 0) ((regular k 2).shift (-1) 1) (mulMap k 2 0)
    refine yifiedDifferential_ne_zero_of_tensor_regular (P := positiveEH k 2 0)
      (rouquierAction k 2 [(0, true)]) 0
      (ι _ _ ((unshift (regular k 2) (-1) 1).symm (ofPoly 1))) (fun j => ?_) fun h => ?_
    · have hι := isBimodHom_coneInr (soergel k 2 0) ((regular k 2).shift (-1) 1) (mulMap k 2 0)
      exact ((hι _ _).xl j _).symm.trans ((congrArg _ (shift_regular_xl_eq_xr _ _ j _)).trans
        ((hι _ _).xr j _))
    · rw [hσ] at h
      exact hX (congrArg (fun m => ofPoly.symm (unshift (regular k 2) (-1) 1
        (coneSnd _ _ _ _ _ m))) h)
  | false =>
    let ι := coneInl ((regular k 2).shift 1 (-1)) (soergel k 2 0) (unitMap k 2 0)
    refine yifiedDifferential_ne_zero_of_tensor_regular (P := negativeEH k 2 0)
      (rouquierAction k 2 [(0, false)]) 0
      (ι _ _ ((unshift (regular k 2) 1 (-1)).symm (ofPoly 1))) (fun j => ?_) fun h => ?_
    · have hι := isBimodHom_coneInl ((regular k 2).shift 1 (-1)) (soergel k 2 0) (unitMap k 2 0)
      exact ((hι _ _).xl j _).symm.trans ((congrArg _ (shift_regular_xl_eq_xr _ _ j _)).trans
        ((hι _ _).xr j _))
    · rw [hσ] at h
      exact hX (congrArg (fun m => ofPoly.symm (unshift (regular k 2) 1 (-1)
        (coneFst _ _ _ _ _ m))) h)

/-- The y-ified differential of two positive crossings of two strands has a part linear
in `y`. -/
theorem exists_yifiedDifferential_fullTwist_ne [Nontrivial k] :
    ∃ z : (rouquierEH k 2 [(0, true), (0, true)]).HochschildTotal Finset.univ,
      (rouquierAction k 2 [(0, true), (0, true)]).yifiedDifferential
          ((1 : MvPolynomial _ k) ⊗ₜ[k] z) ≠
        (1 : MvPolynomial _ k) ⊗ₜ[k]
          (rouquierEH k 2 [(0, true), (0, true)]).hochschildDifferential Finset.univ z := by
  let P := positiveEH k 2 0
  let R := regular k 2
  let v : P.carrier := ((0 : (soergel k 2 0).carrier), ofPoly 1)
  let top : P.carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    (ofPoly.symm.toLinearMap ∘ₗ (unshift (regular k 2) (-1) 1).toLinearMap) ∘ₗ
      coneSnd _ _ _ _ _
  let low : P.carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    (mulMap k 2 0 : (soergel k 2 0).carrier →ₗ[k] MvPolynomial (Fin 2) k) ∘ₗ
      coneFst _ _ _ _ _
  let L₂ : (P.tensor R).carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    tensorLift P R ((LinearMap.mul k _).compl₁₂ top ofPoly.symm.toLinearMap)
      fun i a f => by
        change (MvPolynomial.X i * top a) * ofPoly.symm f =
          top a * (MvPolynomial.X i * ofPoly.symm f)
        ring
  let L : (P.tensor (P.tensor R)).carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    tensorLift P (P.tensor R) ((LinearMap.mul k _).compl₁₂ low L₂) fun i a t => by
      have ha : low (P.xr i a) = MvPolynomial.X i * low a :=
        LinearMap.congr_fun (mulMap_comp_xr k 2 0 i) (coneFst _ _ _ _ _ a)
      have ht : L₂ ((P.tensor R).xl i t) = MvPolynomial.X i * L₂ t := by
        induction t using tensor_induction with
        | tmul c f => exact mul_assoc (MvPolynomial.X i) (top c) (ofPoly.symm f)
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
      change low (P.xr i a) * L₂ t = low a * L₂ ((P.tensor R).xl i t)
      rw [ha, ht]
      ring
  let u := tmul P R v (ofPoly 1)
  let m := tmul P (P.tensor R) v u
  have hv : ∀ j, P.xl j v = P.xr j v := fun j =>
    Prod.ext ((map_zero ((soergel k 2 0).xl j)).trans (map_zero ((soergel k 2 0).xr j)).symm) rfl
  have hu : ∀ j, (P.tensor R).xl j u = (P.tensor R).xr j u := fun j => by
    simp only [u, tensor_xl_tmul, tensor_xr_tmul, hv, xr_tmul]
    rfl
  have hm : ∀ j, (P.tensor (P.tensor R)).xl j m = (P.tensor (P.tensor R)).xr j m := fun j => by
    simp only [m, tensor_xl_tmul, tensor_xr_tmul, hv, xr_tmul, hu]
  refine TwistedAction.exists_yifiedDifferential_tmul_ne _ 0 ?_ m hm fun h => ?_
  · rw [← Braid.strandPerm_eq_toPerm_inv]
    decide
  have h1 : L ((rouquierAction k 2 [(0, true), (0, true)]).ξ 0 m) = L 0 := congrArg L h
  rw [map_zero] at h1
  have hs : low (P.sign v) = 0 := by
    have hf : coneFst _ _ _ _ _ (P.sign v) = (0 : (soergel k 2 0).carrier) := by
      rw [show P.sign v = _ from cone_sign_apply _ _ _ _ _ v]
      exact ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((coneFst_coneInl _ _ _ _ _ _).trans (map_zero ((soergel k 2 0).sign)))
        (coneFst_coneInr _ _ _ _ _ _))).trans (add_zero 0)
    exact (congrArg (mulMap k 2 0) hf).trans (map_zero _)
  change low ((TwistedAction.positive k 2 0).ξ 0 v) * L₂ u + low (P.sign v) * _ = 0 at h1
  rw [hs, zero_mul, add_zero, show L₂ u = 1 from mul_one (1 : MvPolynomial (Fin 2) k),
    mul_one] at h1
  have h2 : low ((TwistedAction.positive k 2 0).ξ 0 v) =
      MvPolynomial.X 0 - MvPolynomial.X 1 := by
    have hc : crossingCoeff (n := 2) 0 0 = 1 := by decide
    simp only [TwistedAction.positive, TwistedAction.ofCone, hc, one_smul]
    change mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)) = _
    rw [mulMap_unitMap, mul_one]
    rfl
  rw [h2, sub_eq_zero] at h1
  exact absurd (MvPolynomial.X_injective h1) (by decide)

/-- A twisted action for an equal permutation of one strand has the same y-ified homology. -/
private theorem exists_castEquiv_regular {τ : Equiv.Perm (Fin 1)} (h : 1 = τ) :
    ∃ e : ((TwistedAction.regular k 1).cast h).YifiedHomology ≃ₗ[k]
        (TwistedAction.regular k 1).YifiedHomology,
      (∀ a j c : ℤ,
        (((TwistedAction.regular k 1).cast h).homologyPiece a j c).map e.toLinearMap =
        (TwistedAction.regular k 1).homologyPiece a j c) ∧
      e.toLinearMap ∘ₗ ((TwistedAction.regular k 1).cast h).xAct 0 =
        (TwistedAction.regular k 1).xAct 0 ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ ((TwistedAction.regular k 1).cast h).yAct (Quotient.mk _ 0) =
        (TwistedAction.regular k 1).yAct (Quotient.mk _ 0) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ ((TwistedAction.regular k 1).cast h).thetaAct 0 =
        (TwistedAction.regular k 1).thetaAct 0 ∘ₗ e.toLinearMap := by
  subst h
  exact ⟨LinearEquiv.refl k _, fun a j c => Submodule.map_id _, rfl, rfl, rfl⟩

/-- The empty word on one strand has the y-ified homology of the unknot. -/
private theorem exists_rouquierActionEquiv_nil :
    let T := rouquierAction k (0 + 1) ([] : List (Fin (0 + 1 - 1) × Bool))
    ∃ e : T.YifiedHomology ≃ₗ[k] (TwistedAction.regular k 1).YifiedHomology,
      (∀ a j c : ℤ, (T.homologyPiece a j c).map e.toLinearMap =
        (TwistedAction.regular k 1).homologyPiece a j c) ∧
      e.toLinearMap ∘ₗ T.xAct 0 = (TwistedAction.regular k 1).xAct 0 ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T.yAct (Quotient.mk _ 0) =
        (TwistedAction.regular k 1).yAct (Quotient.mk _ 0) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T.thetaAct 0 =
        (TwistedAction.regular k 1).thetaAct 0 ∘ₗ e.toLinearMap := by
  delta rouquierAction
  exact exists_castEquiv_regular (Braid.strandPerm_eq_toPerm_inv (n := 0 + 1) [])

/-- The y-ified homology of the stabilised empty word on one strand is that of the unknot. -/
private theorem exists_stabilisedNilEquiv_unknot (b : Bool) :
    let T := rouquierAction k (0 + 1 + 1) (stabilisedWord 0 b [])
    let U := TwistedAction.regular k 1
    ∃ e : T.YifiedHomology ≃ₗ[k] U.YifiedHomology,
      (∀ a j c : ℤ, (T.homologyPiece a j c).map e.toLinearMap = U.homologyPiece
        (a + if b then 1 else 3) (j + if b then 0 else -1) (c + if b then -1 else 0)) ∧
      (∀ i, e.toLinearMap ∘ₗ T.xAct i = U.xAct 0 ∘ₗ e.toLinearMap) ∧
      (∀ c, e.toLinearMap ∘ₗ T.yAct c = U.yAct (Quotient.mk _ 0) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T.thetaAct i = U.thetaAct 0 ∘ₗ e.toLinearMap := by
  intro T U
  have hσ : ∀ i, ((Braid.BraidGroup.toPerm (0 + 1) (Braid.BraidGroup.mk (0 + 1)
      (FreeGroup.mk ([] : List (Fin (0 + 1 - 1) × Bool)))))⁻¹).SameCycle
      ((Braid.BraidGroup.toPerm (0 + 1) (Braid.BraidGroup.mk (0 + 1)
        (FreeGroup.mk ([] : List (Fin (0 + 1 - 1) × Bool)))))⁻¹ (Fin.last 0)) i := fun i => by
    rw [Subsingleton.elim (α := Fin 1) i _]
  obtain ⟨h0, ha, hb⟩ := stabilisedWord_perm (m := 0) b []
  have hσ' := (sameCycle_of_inserted h0 ha hb).1 hσ
  obtain ⟨e₁, hp, hx, hy, hθ, -⟩ :=
    exists_tautologicalEquiv_stabilisedWord (k := k) (m := 0) b [] hσ hσ'
  obtain ⟨e₂, hp₂, hx₂, hy₂, hθ₂⟩ :=
    exists_rouquierActionEquiv_nil (k := k)
  refine ⟨e₁.trans e₂, fun a j c => map_trans_of_map (hp a j c) (hp₂ _ _ _), fun i => ?_,
    fun c => ?_, fun i => ?_⟩
  · rw [T.xAct_eq_of_sameCycle (hσ' i)]
    exact intertwine_trans k _ _ hx hx₂
  · rw [← TwistedAction.mk_eq_of_forall_sameCycle hσ' c]
    exact intertwine_trans k _ _ hy hy₂
  · rw [show T.thetaAct i = _ from thetaAct_rouquierAction_eq _ hσ' i]
    exact intertwine_trans k _ _ hθ hθ₂

/-- The y-ified homology of a crossing of two strands is that of the unknot, with every `x`, `y`
and `θ` acting as the one of the unknot and the tridegree shifted by `(1, 0, -1)` for a positive
and by `(3, -1, 0)` for a negative crossing. -/
theorem exists_crossingEquiv_unknot (b : Bool) :
    let T := rouquierAction k 2 [(0, b)]
    let U := TwistedAction.regular k 1
    ∃ e : T.YifiedHomology ≃ₗ[k] U.YifiedHomology,
      (∀ a j c : ℤ, (T.homologyPiece a j c).map e.toLinearMap = U.homologyPiece
        (a + if b then 1 else 3) (j + if b then 0 else -1) (c + if b then -1 else 0)) ∧
      (∀ i, e.toLinearMap ∘ₗ T.xAct i = U.xAct 0 ∘ₗ e.toLinearMap) ∧
      (∀ c, e.toLinearMap ∘ₗ T.yAct c = U.yAct (Quotient.mk _ 0) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T.thetaAct i = U.thetaAct 0 ∘ₗ e.toLinearMap := by
  have h : [((0 : Fin (2 - 1)), b)] = stabilisedWord 0 b [] := rfl
  rw [h]
  exact exists_stabilisedNilEquiv_unknot b

/-- The y-ified homology of the unknot is not zero in degree `(0, 0, 0)`. -/
theorem TwistedAction.homologyPiece_regular_one_ne_bot [Nontrivial k] :
    (TwistedAction.regular k 1).homologyPiece 0 0 0 ≠ ⊥ := by
  classical
  intro h
  set U := TwistedAction.regular k 1
  let φ : (Soergel.regular k 1).KoszulCochains Finset.univ :=
    Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly 1)
  have hφ : (Soergel.regular k 1).koszulOn Finset.univ φ = 0 :=
    LinearMap.congr_fun (koszulOn_regular_eq_zero Finset.univ) φ
  let z : (Soergel.regular k 1).HochschildTotal Finset.univ := Submodule.Quotient.mk ⟨φ, hφ⟩
  have hz : z ∈ (Soergel.regular k 1).hochschildPiece Finset.univ 0 0 0 := by
    refine ⟨⟨φ, hφ⟩, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩
    change φ I ∈ (Soergel.regular k 1).piece (0 + 2 * 0) 0 ∧
      ((I.1.card : ℤ) ≠ 0 → φ I = 0)
    by_cases hI : I = ⟨∅, Finset.empty_subset _⟩
    · refine ⟨?_, fun hc => absurd (by rw [hI]; rfl) hc⟩
      rw [hI, show φ ⟨∅, _⟩ = ofPoly 1 from Pi.single_eq_same _ _]
      change (1 : MvPolynomial (Fin 1) k) ∈ polyPiece k 1 (0 + 2 * 0)
      simpa using one_mem_polyPiece k 1
    · rw [show φ I = 0 from Pi.single_eq_of_ne hI _]
      exact ⟨zero_mem _, fun _ => rfl⟩
  let t : U.YifiedComplex :=
    (1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 1)))) k)
      ⊗ₜ[k] z
  have ht : t ∈ LinearMap.ker U.yifiedDifferential :=
    LinearMap.congr_fun TwistedAction.yifiedDifferential_regular_eq_zero t
  have hmem : (Submodule.Quotient.mk ⟨t, ht⟩ : U.YifiedHomology) ∈ U.homologyPiece 0 0 0 :=
    ⟨⟨t, ht⟩, Submodule.subset_span ⟨0, z, by simpa using hz, rfl⟩, rfl⟩
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    ((Submodule.mem_bot k).mp (h.le hmem))
  have h1 : (0 : U.YifiedComplex) = t :=
    (LinearMap.congr_fun TwistedAction.yifiedDifferential_regular_eq_zero w).symm.trans hw
  have h2 : z = 0 := by
    have h3 := congrArg (constantPart _ ((Soergel.regular k 1).HochschildTotal Finset.univ)) h1.symm
    simp only [t, constantPart_tmul, map_one, one_smul] at h3
    exact h3.trans (map_zero _)
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h2
  have h4 := congrFun ((LinearMap.congr_fun (koszulOn_regular_eq_zero Finset.univ) w).symm.trans hw)
    ⟨∅, Finset.empty_subset _⟩
  have h5 : φ ⟨∅, Finset.empty_subset _⟩ = ofPoly 1 := Pi.single_eq_same _ _
  exact zero_ne_one (α := MvPolynomial (Fin 1) k) (h4.trans h5)

/-- The y-ified homology of a crossing of two strands is not zero in the degree of the unit. -/
theorem crossing_homologyPiece_ne_bot [Nontrivial k] (b : Bool) :
    (rouquierAction k 2 [(0, b)]).homologyPiece (if b then -1 else -3) (if b then 0 else 1)
      (if b then 1 else 0) ≠ ⊥ := by
  obtain ⟨e, hp, -, -, -⟩ := exists_crossingEquiv_unknot (k := k) b
  intro h
  have h1 := hp (if b then -1 else -3) (if b then 0 else 1) (if b then 1 else 0)
  rw [h, Submodule.map_bot] at h1
  refine TwistedAction.homologyPiece_regular_one_ne_bot (k := k) ?_
  cases b <;> exact h1.symm

end Soergel
