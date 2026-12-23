/-
The pairing of `O_q(SL_n)` with the restricted quantum group of type A.
-/
import Canon.Lemmas.QuantumMatrix.OqM
import Canon.Lemmas.Tilting.TypeA.InvariantLine
import Canon.Lemmas.VerlindeSL.TiltingModules.Exchange
import Canon.Lemmas.VerlindeSL.TiltingModules.Translation

/-!
# The pairing of `O_q(SL_n)` with the restricted quantum group

At every unit `q` of a field the coefficients of the vector representation of the restricted
quantum group of type `A_m` form a quantum matrix of quantum determinant `1` for the convolution
product, so they give a homomorphism from `O_q(SL_(m+1))` to the functionals.

## Main results

* `QuantumGroup.TypeAVector.coord`: the coefficients, with their weights `coord_mem_weightSpace`.
* `QuantumGroup.TypeAVector.isQMatrix_coord`, `QuantumGroup.TypeAVector.qdet_coord`.
* `QuantumGroup.TypeAVector.toFunctional`: the homomorphism, with the value at a product in the
  quantum group in `toFunctional_apply_mul` and at `1` in `toFunctional_apply_one`.
-/

open TensorProduct WithConv Bialgebra

noncomputable section

namespace QuantumGroup.TypeAVector

variable {m : ℕ} {k : Type*} [Field k] [Algebra ℚ k] (q : kˣ)

/-- The coefficient `(a, b)` of the vector representation, as a functional. -/
def coord (a b : Fin (m + 1)) :
    WithConv (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q →ₗ[k] k) :=
  FRT.coordFun (restrictedRep m k q) a b

/-- The values of a coefficient. -/
theorem coord_apply (a b : Fin (m + 1))
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q) :
    coord q a b u = restrictedAction m k q u (Pi.single b 1) a := by
  change restrictedRep m k q u a b = Matrix.toLinAlgEquiv' (restrictedRep m k q u) (Pi.single b 1) a
  simp [Matrix.toLinAlgEquiv'_apply]

/-- The values of a product of two coefficients. -/
theorem coord_mul_coord_apply (a b c d : Fin (m + 1))
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q) :
    (coord q a b * coord q c d) u =
      LinearMap.mul' k k (TensorProduct.map (LinearMap.proj a) (LinearMap.proj c)
        (Hopf.tensorRep (restrictedAction m k q) (restrictedAction m k q) u
          (Pi.single b 1 ⊗ₜ[k] Pi.single d 1))) := by
  rw [LinearMap.convMul_apply, Hopf.tensorRep_apply]
  induction Coalgebra.comul (R := k) u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => simp [Module.endTensorEndAlgHom_apply, coord_apply]

/-- The coefficients of the vector representation form a quantum matrix for convolution. -/
theorem isQMatrix_coord : IsQMatrix q (coord q : Fin (m + 1) → Fin (m + 1) → _) := by
  refine isQMatrix_iff_forall.2 fun i j a b => WithConv.ext (LinearMap.ext fun u => ?_)
  let e := Pi.basisFun k (Fin (m + 1))
  let φ : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → k) ⊗[k] (Fin (m + 1) → k) →ₗ[k] k :=
    fun i j => LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)
  have hφ : φ i j ∘ₗ vectorBraiding e 1 (q : k) =
      (if i = j then (q : k) else 1) • φ j i + (if j < i then (q : k) - ↑q⁻¹ else 0) • φ i j := by
    refine (e.tensorProduct e).ext fun p => ?_
    obtain ⟨c, d⟩ := p
    rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, vectorBraiding_apply]
    simp only [φ, e, one_smul, map_add, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.proj_apply, Pi.basisFun_apply, LinearMap.mul'_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, Pi.single_apply, Units.val_inv_eq_inv_val]
    grind
  have two : ∀ a b c d : Fin (m + 1), φ a c (Hopf.tensorRep (restrictedAction m k q)
      (restrictedAction m k q) u (e b ⊗ₜ[k] e d)) = (coord q a b * coord q c d) u :=
    fun a b c d => by
      rw [coord_mul_coord_apply]
      simp only [e, Pi.basisFun_apply]
      rfl
  have h := congrArg (φ i j) ((isRepHom_vectorBraiding q).apply u (e a ⊗ₜ[k] e b))
  rw [vectorBraiding_apply, ← LinearMap.comp_apply, hφ, one_smul, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    two, two, two, ← Units.val_inv_eq_inv_val] at h
  exact h

/-- Right translation of a coefficient moves its column. -/
theorem translateRight_coord (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q)
    (a b : Fin (m + 1)) :
    translateRight k _ u (coord q a b) =
      ∑ c, restrictedAction m k q u (Pi.single b 1) c • coord q a c := by
  refine (translateRight_coordFun (restrictedRep m k q) u a b).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  rw [← coord_apply]
  rfl

/-- The coefficient `(a, b)` has the weight `ε_b` under right translation. -/
theorem coord_mem_weightSpace (a b : Fin (m + 1)) :
    coord q a b ∈ RestrictedUq.weightSpace (translateRight k _)
      (CartanDatum.typeAWeight m (Pi.single b 1)) := by
  have h := single_mem_weightSpace k q b
  refine fun i => ⟨?_, fun t => ?_⟩
  · rw [translateRight_coord, (h i).1]
    simp [Pi.single_apply]
  · rw [translateRight_coord, (h i).2]
    simp [Pi.single_apply]

/-- A product of coefficients has the sum of the weights of its columns. -/
theorem prod_coord_mem_weightSpace (w : List (Fin (m + 1) × Fin (m + 1))) :
    (w.map fun p => coord q p.1 p.2).prod ∈ RestrictedUq.weightSpace (translateRight k _)
      (w.map fun p => CartanDatum.typeAWeight m (Pi.single p.2 1)).sum := by
  induction w with
  | nil =>
    have h : Hopf.IsRepHom (Hopf.trivialRep k _) (translateRight k (RestrictedUq
        (RootDatum.rootLattice (CartanDatum.typeA m)) k q)) (LinearMap.toSpanSingleton k _ 1) :=
      fun u => LinearMap.ext_ring (by simp [translateRight_one])
    have h1 := RestrictedUq.map_weightSpace_le h 0
      ⟨1, (Tilting.weightSpace_trivialRep_zero _ k q).ge Submodule.mem_top, rfl⟩
    simpa using h1
  | cons p w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact RestrictedUq.map_weightSpace_le isRepHom_mul'_translateRight _
      ⟨_, RestrictedUq.tmul_mem_weightSpace (coord_mem_weightSpace q p.1 p.2) ih, rfl⟩

/-- The quantum determinant of the coefficients is the unit. -/
theorem qdet_coord : qdet q (coord q : Fin (m + 1) → Fin (m + 1) → _) = 1 := by
  let f := OqM.lift (coord q : Fin (m + 1) → Fin (m + 1) → _) (isQMatrix_coord q)
  have hf : f (OqM.det k q (m + 1)) = qdet q (coord q : Fin (m + 1) → Fin (m + 1) → _) :=
    OqM.lift_det _ _
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) (OqM k q (m + 1)) := Matrix.of OqM.x
  obtain ⟨P, hP⟩ := FRT.exists_isDualPairing (ρ := restrictedRep m k q) (T := T) f
    fun i j => OqM.lift_x _ _ i j
  have hT : IsComatrix (k := k) T := ⟨OqM.coalgebra_comul_x, OqM.coalgebra_counit_x⟩
  have hgen := OqM.adjoin_range_x (R := k) (q := q) (n := m + 1)
  have hPf : hP.toHom = f := OqM.hom_ext fun a b => WithConv.ext (LinearMap.ext fun u =>
    (hP.apply_gen u a b).trans (congrFun (congrArg DFunLike.coe (congrArg WithConv.ofConv
      (OqM.lift_x (coord q) (isQMatrix_coord q) a b))) u).symm)
  set ω := qdet q (coord q : Fin (m + 1) → Fin (m + 1) → _)
  have hω : ∀ u, ω u = P u (OqM.det k q (m + 1)) := fun u => by
    rw [← hf, ← hPf]
    exact hP.toHom_apply _ u
  have hΔ : Coalgebra.comul (R := k) (OqM.det k q (m + 1)) =
      OqM.det k q (m + 1) ⊗ₜ[k] OqM.det k q (m + 1) := by
    rw [← Bialgebra.comulAlgHom_apply, OqM.comulAlgHom_eq, OqM.comul, OqM.lift_det,
      OqM.isQMatrix_x.qdet_tmul]
    rfl
  have hmul : ∀ x u, ω (x * u) = ω x * ω u := fun x u => by
    rw [hω, hP.map_comul hT hgen, hΔ]
    simp [hω]
  have hline : ∀ u, translateRight k _ u ω = ω u • ω := fun u =>
    WithConv.ext (LinearMap.ext fun x => by simp [hmul, mul_comm])
  have hwt : ω ∈ RestrictedUq.weightSpace (translateRight k _) 0 := by
    refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
    have h := prod_coord_mem_weightSpace q (List.ofFn fun i => (σ i, i))
    rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn] at h
    have h0 : ∑ i : Fin (m + 1), CartanDatum.typeAWeight m (Pi.single i 1) = 0 := by
      rw [← map_sum, Finset.univ_sum_single fun _ : Fin (m + 1) => (1 : ℤ)]
      ext i
      simp
    exact h0 ▸ h
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  have h1 : ω 1 = 1 := by
    rw [hω, hP.map_one hT hgen, ← Bialgebra.counitAlgHom_apply, OqM.counitAlgHom_eq, OqM.counit,
      OqM.lift_det]
    exact (rel_iff.1 (rel_one q)).2
  have h := rep_eq_counit_smul hwt (fun u => ⟨_, hline u⟩) u
  have h2 := congrFun (congrArg DFunLike.coe (congrArg WithConv.ofConv h)) 1
  simpa [h1] using h2

/-- The homomorphism from `O_q(SL_(m+1))` to the functionals on the restricted quantum group that
sends the generators to the coefficients of the vector representation. -/
def toFunctional : (OqSL k q (m + 1)).1 →ₐ[k]
    WithConv (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q →ₗ[k] k) :=
  OqSL.lift (coord q) (rel_iff.2 ⟨isQMatrix_coord q, qdet_coord q⟩)

/-- The generators go to the coefficients. -/
@[simp]
theorem toFunctional_x (a b : Fin (m + 1)) : toFunctional q (OqSL.x a b) = coord q a b :=
  OqSL.lift_x _ _ a b

/-- The pairing of the restricted quantum group with `O_q(SL_(m+1))`. -/
def pairing : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q →ₗ[k]
    (OqSL k q (m + 1)).1 →ₗ[k] k :=
  ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (toFunctional q).toLinearMap).flip

/-- The pairing is the value of the functional. -/
theorem pairing_apply (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q)
    (a : (OqSL k q (m + 1)).1) : pairing q u a = toFunctional q a u := rfl

/-- The pairing turns products into convolution products and extends the coefficients of the vector
representation. -/
theorem isDualPairing_pairing :
    FRT.IsDualPairing (restrictedRep m k q) (Matrix.of OqSL.x) (pairing (m := m) q) where
  apply_gen u a b := by
    change toFunctional q (OqSL.x a b) u = _
    rw [toFunctional_x]
    rfl
  apply_one u := by
    rw [pairing_apply, map_one]
    simp
  apply_mul u a b := by
    rw [pairing_apply, map_mul, LinearMap.convMul_apply]
    rfl

/-- A product in the quantum group is evaluated through the comultiplication of `O_q(SL_(m+1))`. -/
theorem toFunctional_apply_mul (a : (OqSL k q (m + 1)).1)
    (u v : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q) :
    toFunctional q a (u * v) = LinearMap.mul' k k (TensorProduct.map
      (LinearMap.applyₗ u ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
        (toFunctional q).toLinearMap)
      (LinearMap.applyₗ v ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
        (toFunctional q).toLinearMap) (Coalgebra.comul a)) :=
  (isDualPairing_pairing q).map_comul ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩
    OqSL.adjoin_range_x u v a

/-- The unit of the quantum group is evaluated by the counit. -/
theorem toFunctional_apply_one (a : (OqSL k q (m + 1)).1) :
    toFunctional q a 1 = Coalgebra.counit a :=
  (isDualPairing_pairing q).map_one ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩
    OqSL.adjoin_range_x a

end QuantumGroup.TypeAVector

end
