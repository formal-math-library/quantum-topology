/-
The hexagon identities for the braiding of weight modules of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.RepFd.ROperator

/-!
# The hexagon identities for the R-matrix of weight modules

For three weight modules `X`, `Y`, `Z` of finite dimension of the quantum group of a connected
reductive group over a field, at a parameter that is not a root of unity, the braidings
`Uq.braidOp` satisfy the two hexagon identities

* `c_{X ⊗ Y, Z} = (c_{X, Z} ⊗ 1) (1 ⊗ c_{Y, Z})` (`Uq.braidOp_tensor_left`) and
* `c_{X, Y ⊗ Z} = (1 ⊗ c_{X, Z}) (c_{X, Y} ⊗ 1)` (`Uq.braidOp_tensor_right`),

up to the associativity isomorphisms of the tensor product.  They are the module form of
`(Δ ⊗ 1) R = R₁₃ R₂₃` and `(1 ⊗ Δ) R = R₁₃ R₁₂`: the coproduct formulas for the quasi-R-matrix
(`Uq.finsum_quasiLevel_comul_fst`, `Uq.finsum_quasiLevel_comul_snd`) give
`Θ_{12,3} = Θ₂₃ (Π₂₃⁻¹ Θ₁₃ Π₂₃)` and `Θ_{1,23} = Θ₁₂ (Π₁₂⁻¹ Θ₁₃ Π₁₂)`, and the diagonal factors
satisfy `Π_{12,3} = Π₁₃ Π₂₃` and `Π_{1,23} = Π₁₃ Π₁₂`.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- Let `Θ = Θ_b S` with `P_b S = Θ_a P_b` for units `P_b`, `Θ_a`, `Θ_b` of a ring.  Then
`(P_a P_b) Θ⁻¹ = (P_a Θ_a⁻¹) (P_b Θ_b⁻¹)`: the factorisation of the R-matrix of a tensor product
from the factorisations of its two factors. -/
theorem mul_ringInverse_eq_of_factor {T : Type*} [Ring T] {Pa Pb Θ Θa Θb S : T}
    (hPb : IsUnit Pb) (hΘa : IsUnit Θa) (hΘb : IsUnit Θb) (hΘ : Θ = Θb * S)
    (hS : Pb * S = Θa * Pb) :
    Pa * Pb * Ring.inverse Θ = Pa * Ring.inverse Θa * (Pb * Ring.inverse Θb) := by
  obtain ⟨p, rfl⟩ := hPb
  obtain ⟨a, rfl⟩ := hΘa
  obtain ⟨b, rfl⟩ := hΘb
  have hS' : S = ↑p⁻¹ * ↑a * ↑p := by
    rw [mul_assoc, ← hS, Units.inv_mul_cancel_left]
  have hΘ' : Θ = ((b * (p⁻¹ * a * p) : Tˣ) : T) := by
    rw [hΘ, hS']
    simp only [Units.val_mul]
  rw [hΘ', Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  rw [Units.mul_inv_cancel_left]

namespace Uq

section threeLegs

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {M : Type*} [AddCommGroup M]
  [Module k M]

/-- **The coproduct formula in the first leg, with a twist.**  Let `ψ₁`, `ψ₂`, `ψ₃` be three
commuting actions of a quantum group on a module, in which the long words in the `E_i` act by
zero through `ψ₁` and `ψ₂`, let `ψ₁₂` be an action with
`ψ₁₂ (E_i) = ψ₁ (E_i) ψ₂ (K_i) + ψ₂ (E_i)`, and let `P` be an operator that commutes with the
`ψ₁ (E_i)` and satisfies `P ψ₂ (K_i) ψ₃ (F_i) = ψ₃ (F_i) P`.  Then the quasi-R-matrix of
`ψ₁₂`, `ψ₃` is `Θ₂₃ S` for an operator `S` with `P S = Θ₁₃ P`. -/
theorem exists_legQuasiSum_eq_mul_fst (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ ψ₁₂ : Uq k q R →ₐ[k] Module.End k M) (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
    (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) {N : ℕ}
    (hN₁ : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0)
    (hN₂ : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₂ (E k q R i)).prod = 0)
    (hψ : ∀ i, ψ₁₂ (E k q R i) =
      ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)) + ψ₂ (E k q R i))
    {P : Module.End k M} (hP₁ : ∀ i, P * ψ₁ (E k q R i) = ψ₁ (E k q R i) * P)
    (hP₂ : ∀ i, P * (ψ₂ (K k q R (R.root i)) * ψ₃ (F k q R i)) = ψ₃ (F k q R i) * P) :
    ∃ S : Module.End k M, legQuasiSum ψ₁₂ ψ₃ = legQuasiSum ψ₂ ψ₃ * S ∧
      P * S = legQuasiSum ψ₁ ψ₃ * P := by
  refine ⟨∑ᶠ m, Words.quasiLevel q C (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)))
    (fun i => ψ₃ (F k q R i)) m, ?_, ?_⟩
  · rw [← finsum_quasiLevel_comul_fst hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ hN₁ hN₂, legQuasiSum]
    refine finsum_congr fun m => ?_
    rw [legQuasi]
    congr 1
    funext i
    rw [hψ, add_comm]
  · have hvan : ∀ m, N ≤ m → Words.quasiLevel q C
        (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) (fun i => ψ₃ (F k q R i)) m = 0 :=
      fun m hm => Words.quasiLevel_eq_zero_of_prod_eq_zero
        (fun i j => (h₁₃ _ _).mul_left (h₂₃ _ _))
        (fun w hw => by rw [prod_map_mul_of_commute h₁₂, hN₁ w hw, zero_mul]) hm
    rw [finsum_eq_sum_range hvan, legQuasiSum,
      finsum_eq_sum_range fun m hm => legQuasi_eq_zero h₁₃ hN₁ hm, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmove := Words.quasiLevel_mul_left_eq_mul_right (q := q) (C := C)
      (g := fun μ : Λ => ψ₂ (K k q R μ)) (a := fun i => ψ₁ (E k q R i))
      (a' := fun i => ψ₃ (F k q R i)) (by rw [K_zero, map_one])
      (fun μ ν => by rw [← map_mul, K_mul_K]) (fun μ j => (h₁₂ _ _).symm)
      (fun μ j => h₂₃ _ _) R.root m
    have hcomm : (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) =
        fun i => ψ₂ (K k q R (R.root i)) * ψ₁ (E k q R i) :=
      funext fun i => (h₁₂ _ _).eq
    rw [hcomm, hmove]
    exact Words.quasiLevel_comp_of_intertwine P hP₁ hP₂ m

/-- **The coproduct formula in the second leg, with a twist.**  Let `ψ₁`, `ψ₂`, `ψ₃` be three
commuting actions of a quantum group on a module, in which the long words in the `E_i` act by
zero through `ψ₁`, let `ψ₂₃` be an action with
`ψ₂₃ (F_i) = ψ₂ (F_i) + ψ₂ (K_i⁻¹) ψ₃ (F_i)`, and let `P` be an operator that commutes with the
`ψ₃ (F_i)` and satisfies `P ψ₂ (K_i⁻¹) ψ₁ (E_i) = ψ₁ (E_i) P`.  Then the quasi-R-matrix of
`ψ₁`, `ψ₂₃` is `Θ₁₂ S` for an operator `S` with `P S = Θ₁₃ P`. -/
theorem exists_legQuasiSum_eq_mul_snd (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ ψ₂₃ : Uq k q R →ₐ[k] Module.End k M) (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
    (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) {N : ℕ}
    (hN₁ : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0)
    (hψ : ∀ i, ψ₂₃ (F k q R i) =
      ψ₂ (F k q R i) + ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i))
    {P : Module.End k M}
    (hP₁ : ∀ i, P * (ψ₂ (K k q R (-R.root i)) * ψ₁ (E k q R i)) = ψ₁ (E k q R i) * P)
    (hP₂ : ∀ i, P * ψ₃ (F k q R i) = ψ₃ (F k q R i) * P) :
    ∃ S : Module.End k M, legQuasiSum ψ₁ ψ₂₃ = legQuasiSum ψ₁ ψ₂ * S ∧
      P * S = legQuasiSum ψ₁ ψ₃ * P := by
  refine ⟨∑ᶠ m, Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
    (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m, ?_, ?_⟩
  · rw [← finsum_quasiLevel_comul_snd hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ hN₁, legQuasiSum]
    refine finsum_congr fun m => ?_
    rw [legQuasi]
    congr 1
    funext i
    rw [hψ]
  · have hvan : ∀ m, N ≤ m → Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
        (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m = 0 :=
      fun m hm => Words.quasiLevel_eq_zero_of_prod_eq_zero
        (fun i j => (h₁₂ _ _).mul_right (h₁₃ _ _)) hN₁ hm
    rw [finsum_eq_sum_range hvan, legQuasiSum,
      finsum_eq_sum_range fun m hm => legQuasi_eq_zero h₁₃ hN₁ hm, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmove := Words.quasiLevel_mul_left_eq_mul_right (q := q) (C := C)
      (g := fun μ : Λ => ψ₂ (K k q R μ)) (a := fun i => ψ₁ (E k q R i))
      (a' := fun i => ψ₃ (F k q R i)) (by rw [K_zero, map_one])
      (fun μ ν => by rw [← map_mul, K_mul_K]) (fun μ j => (h₁₂ _ _).symm)
      (fun μ j => h₂₃ _ _) (fun i => -R.root i) m
    rw [← hmove]
    exact Words.quasiLevel_comp_of_intertwine P hP₁ hP₂ m

/-- An algebra map commutes with the quasi-R-matrix of two legs, if the long words in the
`ψ₁ (E_i)` vanish. -/
theorem map_legQuasiSum {T T' : Type*} [Ring T] [Algebra k T] [Ring T'] [Algebra k T']
    (Φ : T →ₐ[k] T') {ψ₁ ψ₂ : Uq k q R →ₐ[k] T} (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) :
    Φ (legQuasiSum ψ₁ ψ₂) = legQuasiSum (Φ.comp ψ₁) (Φ.comp ψ₂) := by
  rw [legQuasiSum, map_finsum_of_eventually_zero Φ fun m hm => legQuasi_eq_zero hcomm hN hm,
    legQuasiSum]
  exact finsum_congr fun m => Words.map_quasiLevel Φ _ _ m

end threeLegs

section rOp

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] {q : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V}
  {σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W} {wV : Λ → Submodule k V}
  {wW : Λ → Submodule k W} {χ : Λ → Λ → kˣ}

/-- The image of the R-matrix of two modules under an algebra map out of the endomorphisms of
`V ⊗ W`: the image of the diagonal factor times the inverse of the quasi-R-matrix of the images
of the two legs. -/
theorem map_rOp [FiniteDimensional k V] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {T : Type*} [Ring T]
    [Algebra k T] (Φ : Module.End k (V ⊗[k] W) →ₐ[k] T) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) :
    Φ (rOp χ ρ σ hV hW) = Φ (diagOp χ hV hW) *
      Ring.inverse (legQuasiSum (Φ.comp (legL ρ W)) (Φ.comp (legR V σ))) := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero G.isFiniteType hq ρ W
  rw [rOp, map_mul, map_ringInverse Φ (isUnit_quasiOp G.isFiniteType hq), quasiOp,
    map_legQuasiSum Φ (commute_legL_legR ρ σ) hN]

end rOp

section tensor

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] {q : kˣ}
  {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z]
  [Module k Z] {ρX : Uq k q G.latticeDatum →ₐ[k] Module.End k X}
  {ρY : Uq k q G.latticeDatum →ₐ[k] Module.End k Y}
  {ρZ : Uq k q G.latticeDatum →ₐ[k] Module.End k Z} {wX : Λ → Submodule k X}
  {wY : Λ → Submodule k Y} {wZ : Λ → Submodule k Z} {χ : Λ → Λ → kˣ}

omit [DecidableEq I] in
/-- The diagonal factor of the R-matrix carries `K_i ⊗ F_i` to `1 ⊗ F_i`:
`Π (K_i ⊗ F_i) = (1 ⊗ F_i) Π`. -/
theorem diagOp_mul_legL_K_mul_legR_F (hχ : IsBraidingForm G q χ) (hX : IsWeightRep ρX wX)
    (hY : IsWeightRep ρY wY) (i : I) :
    diagOp χ hX.isInternal hY.isInternal *
        (legL ρX Y (K k q G.latticeDatum (G.latticeDatum.root i)) *
          legR X ρY (F k q G.latticeDatum i)) =
      legR X ρY (F k q G.latticeDatum i) * diagOp χ hX.isInternal hY.isInternal := by
  have hK : legL ρX Y (K k q G.latticeDatum (G.latticeDatum.root i)) *
      legL ρX Y (K k q G.latticeDatum (-G.latticeDatum.root i)) = 1 := by
    rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one]
  rw [← mul_assoc, diagOp_mul_legL_K hX hY, mul_assoc, diagOp_mul_legR_F hχ hX hY, ← mul_assoc,
    ← mul_assoc, hK, one_mul]

omit [DecidableEq I] in
/-- The diagonal factor of the R-matrix carries `E_i ⊗ K_i⁻¹` to `E_i ⊗ 1`:
`Π (E_i ⊗ K_i⁻¹) = (E_i ⊗ 1) Π`. -/
theorem diagOp_mul_legR_K_mul_legL_E (hχ : IsBraidingForm G q χ) (hX : IsWeightRep ρX wX)
    (hY : IsWeightRep ρY wY) (i : I) :
    diagOp χ hX.isInternal hY.isInternal *
        (legR X ρY (K k q G.latticeDatum (-G.latticeDatum.root i)) *
          legL ρX Y (E k q G.latticeDatum i)) =
      legL ρX Y (E k q G.latticeDatum i) * diagOp χ hX.isInternal hY.isInternal := by
  have hK : legR X ρY (K k q G.latticeDatum (-G.latticeDatum.root i)) *
      legR X ρY (K k q G.latticeDatum (G.latticeDatum.root i)) = 1 := by
    rw [← map_mul, K_mul_K, neg_add_cancel, K_zero, map_one]
  rw [← mul_assoc, diagOp_mul_legR_K hX hY, mul_assoc, diagOp_mul_legL_E hχ hX hY,
    ← mul_assoc, ← mul_assoc, (commute_legL_legR ρX ρY _ _).symm.eq, mul_assoc (legL ρX Y _),
    mul_assoc (legL ρX Y _), hK, one_mul]

/-- **The hexagon identity for a tensor product in the first argument**:
`c_{X ⊗ Y, Z} = (c_{X, Z} ⊗ 1) (1 ⊗ c_{Y, Z})` up to associativity isomorphisms, for any grading
of `X ⊗ Y` in which the degrees of homogeneous tensors add. -/
theorem braidOp_tensor_left [FiniteDimensional k X] [FiniteDimensional k Y]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsBraidingForm G q χ) (hX : IsWeightRep ρX wX)
    (hY : IsWeightRep ρY wY) (hZ : IsWeightRep ρZ wZ) {wXY : Λ → Submodule k (X ⊗[k] Y)}
    (hXY : DirectSum.IsInternal wXY)
    (hmem : ∀ a b, ∀ x ∈ wX a, ∀ y ∈ wY b, x ⊗ₜ[k] y ∈ wXY (a + b)) :
    (TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ
        braidOp χ (tensorRep ρX ρY) ρZ hXY hZ.isInternal =
      (braidOp χ ρX ρZ hX.isInternal hZ.isInternal).rTensor Y ∘ₗ
        (TensorProduct.assoc k X Z Y).symm.toLinearMap ∘ₗ
        (braidOp χ ρY ρZ hY.isInternal hZ.isInternal).lTensor X ∘ₗ
        (TensorProduct.assoc k X Y Z).toLinearMap := by
  -- the three legs on `(X ⊗ Y) ⊗ Z`
  let ψ₁ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) := legL (legL ρX Y) Z
  let ψ₂ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) := legL (legR X ρY) Z
  let ψ₃ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) := legR (X ⊗[k] Y) ρZ
  let ψ₁₂ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    legL (tensorRep ρX ρY) Z
  have h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y) := fun x y =>
    (commute_legL_legR ρX ρY x y).map (Module.End.rTensorAlgHom k (X ⊗[k] Y) Z)
  have h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y) := fun x y => commute_legL_legR _ _ x y
  have h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y) := fun x y => commute_legL_legR _ _ x y
  obtain ⟨N₁, hN₁⟩ := exists_forall_prod_map_legL_eq_zero G.isFiniteType hq ρX Y
  obtain ⟨N₂, hN₂⟩ := Words.exists_length_bound G.isFiniteType hq
    (Words.isPreRep_map ρY isPreRep_generators)
  have hN₁' : ∀ w : List I, N₁ + N₂ ≤ w.length →
      (w.map fun i => ψ₁ (E k q G.latticeDatum i)).prod = 0 := fun w hw => by
    have h := congrArg (Module.End.rTensorAlgHom k (X ⊗[k] Y) Z) (hN₁ w (by omega))
    rw [map_list_prod, List.map_map, map_zero] at h
    exact h
  have hN₂' : ∀ w : List I, N₁ + N₂ ≤ w.length →
      (w.map fun i => ψ₂ (E k q G.latticeDatum i)).prod = 0 := fun w hw => by
    have h := congrArg ((Module.End.rTensorAlgHom k (X ⊗[k] Y) Z).comp
      (Module.End.lTensorAlgHom k Y X)) (hN₂ w (by omega)).1
    rw [map_list_prod, List.map_map, map_zero] at h
    exact h
  -- the isomorphisms that carry the R-matrices of two factors to `(X ⊗ Y) ⊗ Z`
  let α := TensorProduct.assoc k X Y Z
  let τ : ((X ⊗[k] Y) ⊗[k] Z) ≃ₗ[k] (X ⊗[k] Z) ⊗[k] Y :=
    α ≪≫ₗ (LinearEquiv.lTensor X (TensorProduct.comm k Y Z)) ≪≫ₗ
      (TensorProduct.assoc k X Z Y).symm
  let Φ₂₃ : Module.End k (Y ⊗[k] Z) →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    (α.symm.conjAlgEquiv k).toAlgHom.comp (Module.End.lTensorAlgHom k (Y ⊗[k] Z) X)
  let Φ₁₃ : Module.End k (X ⊗[k] Z) →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    (τ.symm.conjAlgEquiv k).toAlgHom.comp (Module.End.rTensorAlgHom k (X ⊗[k] Z) Y)
  have e₂ : Φ₂₃.comp (legL ρY Z) = ψ₂ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₃ : Φ₂₃.comp (legR Y ρZ) = ψ₃ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₁ : Φ₁₃.comp (legL ρX Z) = ψ₁ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₃' : Φ₁₃.comp (legR X ρZ) = ψ₃ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have hψ : ∀ i, ψ₁₂ (E k q G.latticeDatum i) =
      ψ₁ (E k q G.latticeDatum i) * ψ₂ (K k q G.latticeDatum (G.latticeDatum.root i)) +
        ψ₂ (E k q G.latticeDatum i) := fun i => by
    change Module.End.rTensorAlgHom k (X ⊗[k] Y) Z (tensorRep ρX ρY (E k q G.latticeDatum i)) = _
    rw [tensorRep_E, map_add, map_mul]
    rfl
  -- the diagonal factors
  have hP₂₃ : ∀ (x : X) (b c : Λ) (y : Y) (z : Z), y ∈ wY b → z ∈ wZ c →
      Φ₂₃ (diagOp χ hY.isInternal hZ.isInternal) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        ((χ b c : kˣ) : k) • ((x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
    intro x b c y z hy hz
    change α.symm ((diagOp χ hY.isInternal hZ.isInternal).lTensor X (α ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) = _
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, diagOp_tmul χ _ _ hy hz,
      TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul]
  have hP₁₃ : ∀ (a c : Λ) (x : X) (y : Y) (z : Z), x ∈ wX a → z ∈ wZ c →
      Φ₁₃ (diagOp χ hX.isInternal hZ.isInternal) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        ((χ a c : kˣ) : k) • ((x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
    intro a c x y z hx hz
    have hτ : τ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (x ⊗ₜ[k] z) ⊗ₜ[k] y := rfl
    change τ.symm ((diagOp χ hX.isInternal hZ.isInternal).rTensor Y
      (τ ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) = _
    rw [hτ, LinearMap.rTensor_tmul, diagOp_tmul χ _ _ hx hz, ← TensorProduct.smul_tmul',
      map_smul, ← hτ, LinearEquiv.symm_apply_apply]
  have hDiag : diagOp χ hXY hZ.isInternal =
      Φ₁₃ (diagOp χ hX.isInternal hZ.isInternal) * Φ₂₃ (diagOp χ hY.isInternal hZ.isInternal) :=
    hX.isInternal.tensor_ext₃ hY.isInternal hZ.isInternal fun a b c x hx y hy z hz => by
      rw [diagOp_tmul χ hXY hZ.isInternal (hmem a b x hx y hy) hz, Module.End.mul_apply,
        hP₂₃ x b c y z hy hz, map_smul, hP₁₃ a c x y z hx hz, smul_smul, hχ.add_left,
        Units.val_mul, mul_comm]
  have hP₁ : ∀ i, Φ₂₃ (diagOp χ hY.isInternal hZ.isInternal) * ψ₁ (E k q G.latticeDatum i) =
      ψ₁ (E k q G.latticeDatum i) * Φ₂₃ (diagOp χ hY.isInternal hZ.isInternal) := fun i =>
    hX.isInternal.tensor_ext₃ hY.isInternal hZ.isInternal fun a b c x hx y hy z hz => by
      rw [Module.End.mul_apply, Module.End.mul_apply, hP₂₃ x b c y z hy hz, map_smul]
      exact hP₂₃ _ b c y z hy hz
  have hP₂ : ∀ i, Φ₂₃ (diagOp χ hY.isInternal hZ.isInternal) *
      (ψ₂ (K k q G.latticeDatum (G.latticeDatum.root i)) * ψ₃ (F k q G.latticeDatum i)) =
      ψ₃ (F k q G.latticeDatum i) * Φ₂₃ (diagOp χ hY.isInternal hZ.isInternal) := fun i => by
    have h := congrArg Φ₂₃ (diagOp_mul_legL_K_mul_legR_F hχ hY hZ i)
    rw [map_mul, map_mul, map_mul] at h
    rw [← e₂, ← e₃]
    exact h
  obtain ⟨S, hS₁, hS₂⟩ := exists_legQuasiSum_eq_mul_fst G.isFiniteType hq ψ₁ ψ₂ ψ₃ ψ₁₂ h₁₂ h₁₃
    h₂₃ hN₁' hN₂' hψ hP₁ hP₂
  have key : rOp χ (tensorRep ρX ρY) ρZ hXY hZ.isInternal =
      Φ₁₃ (rOp χ ρX ρZ hX.isInternal hZ.isInternal) *
        Φ₂₃ (rOp χ ρY ρZ hY.isInternal hZ.isInternal) := by
    have h₁ := map_rOp (χ := χ) (ρ := ρX) (σ := ρZ) (T := Module.End k ((X ⊗[k] Y) ⊗[k] Z)) hq
      Φ₁₃ hX.isInternal hZ.isInternal
    have h₂ := map_rOp (χ := χ) (ρ := ρY) (σ := ρZ) (T := Module.End k ((X ⊗[k] Y) ⊗[k] Z)) hq
      Φ₂₃ hY.isInternal hZ.isInternal
    rw [e₁, e₃'] at h₁
    rw [e₂, e₃] at h₂
    have hfac := mul_ringInverse_eq_of_factor
      (Pa := Φ₁₃ (diagOp χ hX.isInternal hZ.isInternal))
      ((isUnit_diagOp χ hY.isInternal hZ.isInternal).map Φ₂₃)
      (isUnit_legQuasiSum h₁₃ hN₁') (isUnit_legQuasiSum h₂₃ hN₂') hS₁ hS₂
    rw [h₁, h₂, rOp, hDiag, quasiOp]
    exact hfac
  -- the exchanges of the factors
  have hflip : (TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k (X ⊗[k] Y) Z).toLinearMap =
      (TensorProduct.comm k X Z).toLinearMap.rTensor Y ∘ₗ τ.toLinearMap :=
    TensorProduct.ext_threefold fun x y z => rfl
  have hr : ∀ t, (braidOp χ ρY ρZ hY.isInternal hZ.isInternal).lTensor X (α t) =
      (TensorProduct.comm k Y Z).toLinearMap.lTensor X
        (α (Φ₂₃ (rOp χ ρY ρZ hY.isInternal hZ.isInternal) t)) := fun t => by
    rw [braidOp, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact congrArg _ (α.apply_symm_apply _).symm
  have hr' : ∀ s, (braidOp χ ρX ρZ hX.isInternal hZ.isInternal).rTensor Y (τ s) =
      (TensorProduct.comm k X Z).toLinearMap.rTensor Y
        (τ (Φ₁₃ (rOp χ ρX ρZ hX.isInternal hZ.isInternal) s)) := fun s => by
    rw [braidOp, LinearMap.rTensor_comp, LinearMap.comp_apply]
    exact congrArg _ (τ.apply_symm_apply _).symm
  have hτ : ∀ s, (TensorProduct.assoc k X Z Y).symm
      ((TensorProduct.comm k Y Z).toLinearMap.lTensor X (α s)) = τ s := fun s => rfl
  refine LinearMap.ext fun t => ?_
  change (TensorProduct.assoc k Z X Y).symm (braidOp χ (tensorRep ρX ρY) ρZ hXY hZ.isInternal t) =
    (braidOp χ ρX ρZ hX.isInternal hZ.isInternal).rTensor Y ((TensorProduct.assoc k X Z Y).symm
      ((braidOp χ ρY ρZ hY.isInternal hZ.isInternal).lTensor X (α t)))
  rw [hr, hτ, hr', braidOp, LinearMap.comp_apply, key, Module.End.mul_apply]
  exact LinearMap.congr_fun hflip _

/-- **The hexagon identity for a tensor product in the second argument**:
`c_{X, Y ⊗ Z} = (1 ⊗ c_{X, Z}) (c_{X, Y} ⊗ 1)` up to associativity isomorphisms, for any grading
of `Y ⊗ Z` in which the degrees of homogeneous tensors add. -/
theorem braidOp_tensor_right [FiniteDimensional k X] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hχ : IsBraidingForm G q χ) (hX : IsWeightRep ρX wX) (hY : IsWeightRep ρY wY)
    (hZ : IsWeightRep ρZ wZ) {wYZ : Λ → Submodule k (Y ⊗[k] Z)}
    (hYZ : DirectSum.IsInternal wYZ)
    (hmem : ∀ b c, ∀ y ∈ wY b, ∀ z ∈ wZ c, y ⊗ₜ[k] z ∈ wYZ (b + c)) :
    (TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ
        braidOp χ ρX (tensorRep ρY ρZ) hX.isInternal hYZ ∘ₗ
        (TensorProduct.assoc k X Y Z).toLinearMap =
      (braidOp χ ρX ρZ hX.isInternal hZ.isInternal).lTensor Y ∘ₗ
        (TensorProduct.assoc k Y X Z).toLinearMap ∘ₗ
        (braidOp χ ρX ρY hX.isInternal hY.isInternal).rTensor Z := by
  -- the three legs on `(X ⊗ Y) ⊗ Z`
  let ψ₁ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) := legL (legL ρX Y) Z
  let ψ₂ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) := legL (legR X ρY) Z
  let ψ₃ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) := legR (X ⊗[k] Y) ρZ
  have h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y) := fun x y =>
    (commute_legL_legR ρX ρY x y).map (Module.End.rTensorAlgHom k (X ⊗[k] Y) Z)
  have h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y) := fun x y => commute_legL_legR _ _ x y
  have h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y) := fun x y => commute_legL_legR _ _ x y
  obtain ⟨N₁, hN₁⟩ := exists_forall_prod_map_legL_eq_zero G.isFiniteType hq ρX Y
  have hN₁' : ∀ w : List I, N₁ ≤ w.length →
      (w.map fun i => ψ₁ (E k q G.latticeDatum i)).prod = 0 := fun w hw => by
    have h := congrArg (Module.End.rTensorAlgHom k (X ⊗[k] Y) Z) (hN₁ w hw)
    rw [map_list_prod, List.map_map, map_zero] at h
    exact h
  -- the isomorphisms that carry the R-matrices of two factors to `(X ⊗ Y) ⊗ Z`
  let α := TensorProduct.assoc k X Y Z
  let κ : ((X ⊗[k] Y) ⊗[k] Z) ≃ₗ[k] Y ⊗[k] (X ⊗[k] Z) :=
    (LinearEquiv.rTensor Z (TensorProduct.comm k X Y)) ≪≫ₗ TensorProduct.assoc k Y X Z
  let Φα : Module.End k (X ⊗[k] (Y ⊗[k] Z)) →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    (α.symm.conjAlgEquiv k).toAlgHom
  let Φ₂₃ : Module.End k (Y ⊗[k] Z) →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    Φα.comp (Module.End.lTensorAlgHom k (Y ⊗[k] Z) X)
  let Φ₁₂ : Module.End k (X ⊗[k] Y) →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    Module.End.rTensorAlgHom k (X ⊗[k] Y) Z
  let Φ₁₃ : Module.End k (X ⊗[k] Z) →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    (κ.symm.conjAlgEquiv k).toAlgHom.comp (Module.End.lTensorAlgHom k (X ⊗[k] Z) Y)
  let ψ₂₃ : Uq k q G.latticeDatum →ₐ[k] Module.End k ((X ⊗[k] Y) ⊗[k] Z) :=
    Φα.comp (legR X (tensorRep ρY ρZ))
  have e₂ : Φ₂₃.comp (legL ρY Z) = ψ₂ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₃ : Φ₂₃.comp (legR Y ρZ) = ψ₃ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₁ : Φ₁₃.comp (legL ρX Z) = ψ₁ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₃' : Φ₁₃.comp (legR X ρZ) = ψ₃ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have e₁α : Φα.comp (legL ρX (Y ⊗[k] Z)) = ψ₁ :=
    AlgHom.ext fun u => TensorProduct.ext_threefold fun x y z => rfl
  have hψ : ∀ i, ψ₂₃ (F k q G.latticeDatum i) =
      ψ₂ (F k q G.latticeDatum i) +
        ψ₂ (K k q G.latticeDatum (-G.latticeDatum.root i)) * ψ₃ (F k q G.latticeDatum i) :=
    fun i => by
    change Φ₂₃ (tensorRep ρY ρZ (F k q G.latticeDatum i)) = _
    rw [tensorRep_F, map_add, map_mul, ← e₂, ← e₃]
    rfl
  -- the diagonal factors
  have hP₁₂ : ∀ (a b : Λ) (x : X) (y : Y) (z : Z), x ∈ wX a → y ∈ wY b →
      Φ₁₂ (diagOp χ hX.isInternal hY.isInternal) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        ((χ a b : kˣ) : k) • ((x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
    intro a b x y z hx hy
    change (diagOp χ hX.isInternal hY.isInternal).rTensor Z ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = _
    rw [LinearMap.rTensor_tmul, diagOp_tmul χ _ _ hx hy, ← TensorProduct.smul_tmul']
  have hP₁₃ : ∀ (a c : Λ) (x : X) (y : Y) (z : Z), x ∈ wX a → z ∈ wZ c →
      Φ₁₃ (diagOp χ hX.isInternal hZ.isInternal) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        ((χ a c : kˣ) : k) • ((x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
    intro a c x y z hx hz
    have hκ : κ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = y ⊗ₜ[k] (x ⊗ₜ[k] z) := rfl
    change κ.symm ((diagOp χ hX.isInternal hZ.isInternal).lTensor Y
      (κ ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) = _
    rw [hκ, LinearMap.lTensor_tmul, diagOp_tmul χ _ _ hx hz, TensorProduct.tmul_smul,
      map_smul, ← hκ, LinearEquiv.symm_apply_apply]
  have hDiag : Φα (diagOp χ hX.isInternal hYZ) =
      Φ₁₃ (diagOp χ hX.isInternal hZ.isInternal) * Φ₁₂ (diagOp χ hX.isInternal hY.isInternal) :=
    hX.isInternal.tensor_ext₃ hY.isInternal hZ.isInternal fun a b c x hx y hy z hz => by
      have hα : Φα (diagOp χ hX.isInternal hYZ) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
          α.symm (diagOp χ hX.isInternal hYZ (x ⊗ₜ[k] (y ⊗ₜ[k] z))) := rfl
      rw [hα, diagOp_tmul χ hX.isInternal hYZ hx (hmem b c y hy z hz), map_smul,
        TensorProduct.assoc_symm_tmul, Module.End.mul_apply, hP₁₂ a b x y z hx hy, map_smul,
        hP₁₃ a c x y z hx hz, smul_smul, hχ.add_right, Units.val_mul]
  have hP₁ : ∀ i, Φ₁₂ (diagOp χ hX.isInternal hY.isInternal) *
      (ψ₂ (K k q G.latticeDatum (-G.latticeDatum.root i)) * ψ₁ (E k q G.latticeDatum i)) =
      ψ₁ (E k q G.latticeDatum i) * Φ₁₂ (diagOp χ hX.isInternal hY.isInternal) := fun i => by
    have h := congrArg Φ₁₂ (diagOp_mul_legR_K_mul_legL_E hχ hX hY i)
    rw [map_mul, map_mul, map_mul] at h
    exact h
  have hP₂ : ∀ i, Φ₁₂ (diagOp χ hX.isInternal hY.isInternal) * ψ₃ (F k q G.latticeDatum i) =
      ψ₃ (F k q G.latticeDatum i) * Φ₁₂ (diagOp χ hX.isInternal hY.isInternal) := fun i =>
    TensorProduct.ext' fun t z => rfl
  obtain ⟨S, hS₁, hS₂⟩ := exists_legQuasiSum_eq_mul_snd G.isFiniteType hq ψ₁ ψ₂ ψ₃ ψ₂₃ h₁₂ h₁₃
    h₂₃ hN₁' hψ hP₁ hP₂
  have key : Φα (rOp χ ρX (tensorRep ρY ρZ) hX.isInternal hYZ) =
      Φ₁₃ (rOp χ ρX ρZ hX.isInternal hZ.isInternal) *
        Φ₁₂ (rOp χ ρX ρY hX.isInternal hY.isInternal) := by
    have h₀ := map_rOp (χ := χ) (ρ := ρX) (σ := tensorRep ρY ρZ)
      (T := Module.End k ((X ⊗[k] Y) ⊗[k] Z)) hq Φα hX.isInternal hYZ
    have h₁ := map_rOp (χ := χ) (ρ := ρX) (σ := ρZ) (T := Module.End k ((X ⊗[k] Y) ⊗[k] Z)) hq
      Φ₁₃ hX.isInternal hZ.isInternal
    have h₂ := map_rOp (χ := χ) (ρ := ρX) (σ := ρY) (T := Module.End k ((X ⊗[k] Y) ⊗[k] Z)) hq
      Φ₁₂ hX.isInternal hY.isInternal
    rw [e₁α] at h₀
    rw [e₁, e₃'] at h₁
    have hfac := mul_ringInverse_eq_of_factor
      (Pa := Φ₁₃ (diagOp χ hX.isInternal hZ.isInternal))
      ((isUnit_diagOp χ hX.isInternal hY.isInternal).map Φ₁₂)
      (isUnit_legQuasiSum h₁₃ hN₁') (isUnit_legQuasiSum h₁₂ hN₁') hS₁ hS₂
    rw [h₀, h₁, h₂, hDiag]
    exact hfac
  -- the exchanges of the factors
  have hflip : (TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ
      (TensorProduct.comm k X (Y ⊗[k] Z)).toLinearMap ∘ₗ α.toLinearMap =
      (TensorProduct.comm k X Z).toLinearMap.lTensor Y ∘ₗ κ.toLinearMap :=
    TensorProduct.ext_threefold fun x y z => rfl
  have hr : ∀ t, braidOp χ ρX (tensorRep ρY ρZ) hX.isInternal hYZ (α t) =
      TensorProduct.comm k X (Y ⊗[k] Z)
        (α (Φα (rOp χ ρX (tensorRep ρY ρZ) hX.isInternal hYZ) t)) := fun t => by
    rw [braidOp, LinearMap.comp_apply]
    exact congrArg _ (α.apply_symm_apply _).symm
  have hr' : ∀ s, (braidOp χ ρX ρZ hX.isInternal hZ.isInternal).lTensor Y (κ s) =
      (TensorProduct.comm k X Z).toLinearMap.lTensor Y
        (κ (Φ₁₃ (rOp χ ρX ρZ hX.isInternal hZ.isInternal) s)) := fun s => by
    rw [braidOp, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact congrArg _ (κ.apply_symm_apply _).symm
  have hr'' : ∀ t, (TensorProduct.assoc k Y X Z)
      ((braidOp χ ρX ρY hX.isInternal hY.isInternal).rTensor Z t) =
      κ (Φ₁₂ (rOp χ ρX ρY hX.isInternal hY.isInternal) t) := fun t => by
    rw [braidOp, LinearMap.rTensor_comp, LinearMap.comp_apply]
    rfl
  refine LinearMap.ext fun t => ?_
  change (TensorProduct.assoc k Y Z X) (braidOp χ ρX (tensorRep ρY ρZ) hX.isInternal hYZ (α t)) =
    (braidOp χ ρX ρZ hX.isInternal hZ.isInternal).lTensor Y ((TensorProduct.assoc k Y X Z)
      ((braidOp χ ρX ρY hX.isInternal hY.isInternal).rTensor Z t))
  rw [hr, hr'', hr', key, Module.End.mul_apply]
  exact LinearMap.congr_fun hflip _

end tensor

end Uq

end QuantumGroup
