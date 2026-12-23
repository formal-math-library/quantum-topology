/-
Representations of the De Concini–Kac form at a value of the parameter.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.QuantumGroup.SimplyConnectedQuantumGroup

/-!
# Representations of the De Concini–Kac form

A representation of the quantum group over `k(q)` by matrices with Laurent polynomials as entries
gives a representation of the De Concini–Kac form at every value `ζ` of `q`.  For the weight lattice
of type `A₁` we write out the three-dimensional one.

## Main results

* `QuantumGroup.Uq.exists_deConciniKacForm_rep`: the representation of the form.
* `QuantumGroup.Uq.exists_typeA_one_weightDatum_rep`: the three-dimensional one for the weight
  lattice of type `A₁`.
-/

noncomputable section

namespace QuantumGroup.Uq

open deConciniKacSpecialization (evalAt)

variable (k : Type*) [Field k] (ζ : kˣ)

/-- A representation of the quantum group over `k(q)` by matrices that have Laurent entries on the
generators gives a representation of the form at every `ζ`, entry by entry. -/
theorem exists_deConciniKacForm_rep {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (R : LatticeDatum C Λ) {n : ℕ}
    (ρ : Uq (RatFunc k) (genericParameter k) R →ₐ[RatFunc k] Matrix (Fin n) (Fin n) (RatFunc k))
    (hE : ∀ a i j, ρ (Uq.E _ _ R a) i j ∈ laurentSubalgebra k k)
    (hF : ∀ a i j, ρ (Uq.F _ _ R a) i j ∈ laurentSubalgebra k k)
    (hK : ∀ μ i j, ρ (Uq.K _ _ R μ) i j ∈ laurentSubalgebra k k) :
    ∃ φ : deConciniKacFormBase k R →ₐ[k] Matrix (Fin n) (Fin n) k,
      φ (deConciniKacParameter k R) = algebraMap k _ (ζ : k) ∧
      ∀ (x : deConciniKacFormBase k R) i j (c : laurentSubalgebra k k),
        ρ (x : Uq (RatFunc k) (genericParameter k) R) i j = (c : RatFunc k) →
          φ x i j = evalAt k ζ c := by
  let S : Subalgebra k (RatFunc k) := laurentSubalgebra k k
  let ι : Matrix (Fin n) (Fin n) S →ₐ[k] Matrix (Fin n) (Fin n) (RatFunc k) := S.val.mapMatrix
  have hι : Function.Injective ι := fun a b h =>
    Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  let τ : deConciniKacFormBase k R →ₐ[k] Matrix (Fin n) (Fin n) (RatFunc k) :=
    (ρ.restrictScalars k).comp (deConciniKacFormBase k R).val
  have hmem : ∀ x, τ x ∈ ι.range := fun x =>
    ⟨fun i j => ⟨τ x i j, mem_laurentSubalgebra_of_mem_bot k k
      (apply_mem_of_mem_adjoin ρ ⊥ (fun y hy i j => mem_bot_of_mem_laurentSubalgebra k k (by
        rcases hy with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨μ, rfl⟩
        exacts [hE a i j, hF a i j, hK μ i j]))
        ((Subalgebra.mem_restrictScalars k).mp x.2) i j)⟩, rfl⟩
  let ψ : deConciniKacFormBase k R →ₐ[k] Matrix (Fin n) (Fin n) S :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (τ.codRestrict ι.range hmem)
  have hψ : ∀ x, ι (ψ x) = τ x := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective ι hι).apply_symm_apply ⟨τ x, hmem x⟩)
  have key : ∀ (x : deConciniKacFormBase k R) i j (c : laurentSubalgebra k k),
      ρ (x : Uq (RatFunc k) (genericParameter k) R) i j = (c : RatFunc k) →
        (evalAt k ζ).mapMatrix (ψ x) i j = evalAt k ζ c := fun x i j c hc =>
    congrArg (evalAt k ζ) (Subtype.ext ((congrFun (congrFun (hψ x) i) j).trans hc))
  refine ⟨(evalAt k ζ).mapMatrix.comp ψ, Matrix.ext fun i j => ?_, key⟩
  have hX := ρ.commutes RatFunc.X
  rw [Matrix.algebraMap_matrix_apply]
  split_ifs with h
  · refine (key _ i j ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      ((congrFun (congrFun hX i) j).trans ?_)).trans
        (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ)
    simp [Matrix.algebraMap_matrix_apply, h]
  · refine (key _ i j 0 ((congrFun (congrFun hX i) j).trans ?_)).trans (map_zero _)
    simp [Matrix.algebraMap_matrix_apply, h]

/-- The three-dimensional representation of the simply connected quantum group of type `A₁`, in the
basis `u`, `F u`, `F² u` for a highest weight vector `u`. -/
theorem exists_typeA_one_simplyConnected_rep (q : kˣ) (hq : (q : k) - (q⁻¹ : kˣ) ≠ 0) :
    ∃ ρ : Uq k q (CartanDatum.typeA 1).weightDatum →ₐ[k] Matrix (Fin 3) (Fin 3) k,
      (∀ i, ρ (Uq.E _ _ _ i) = ((q : k) + (q⁻¹ : kˣ)) • !![0, 1, 0; 0, 0, 1; 0, 0, 0]) ∧
      (∀ i, ρ (Uq.F _ _ _ i) = !![0, 0, 0; 1, 0, 0; 0, 1, 0]) ∧
      ∀ x : Fin 1 → ℤ, ρ (Uq.K _ _ _ x) =
        Matrix.diagonal ![((q ^ x 0 : kˣ) : k), 1, ((q ^ (-x 0) : kˣ) : k)] := by
  let C := CartanDatum.typeA 1
  let t : (Fin 1 → ℤ) → Matrix (Fin 3) (Fin 3) k := fun x =>
    Matrix.diagonal ![((q ^ x 0 : kˣ) : k), 1, ((q ^ (-x 0) : kˣ) : k)]
  have hp : ∀ x, C.weightDatum.pairing 0 x = x 0 := fun x => one_mul (x 0)
  have hd : C.d 0 = 1 := rfl
  refine ⟨Uq.lift (fun _ => ((q : k) + (q⁻¹ : kˣ)) • !![0, 1, 0; 0, 0, 1; 0, 0, 0])
    (fun _ => !![0, 0, 0; 1, 0, 0; 0, 1, 0]) t ?_ (fun x y => ?_) (fun x i => ?_) (fun x i => ?_)
    (fun i => ?_) (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun i j h => (h (Subsingleton.elim i j)).elim), Uq.lift_E _ _ _ _ _ _ _ _ _ _ _,
    Uq.lift_F _ _ _ _ _ _ _ _ _ _ _, Uq.lift_K _ _ _ _ _ _ _ _ _ _ _⟩
  · simp only [t]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  · simp only [t, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [zpow_add₀, mul_comm]
  · rw [Subsingleton.elim i 0, hp]
    ext i j
    simp only [t, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  · rw [Subsingleton.elim i 0, hp]
    ext i j
    simp only [t, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  · rw [Subsingleton.elim i 0, hd, pow_one, eq_inv_smul_iff₀ hq]
    have hr : C.weightDatum.root 0 = fun _ => 2 := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    rw [hr]
    ext i j
    simp only [t, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring1

/-- The three-dimensional representation of the form of the weight lattice in type `A₁`, at every
`ζ`, in the basis `u`, `F u`, `F² u` for a highest weight vector `u`. -/
theorem exists_typeA_one_weightDatum_rep :
    ∃ φ : deConciniKacFormBase k (CartanDatum.typeA 1).weightDatum →ₐ[k] Matrix (Fin 3) (Fin 3) k,
      φ (deConciniKacParameter k (CartanDatum.typeA 1).weightDatum) = algebraMap k _ (ζ : k) ∧
      φ ⟨_, E_mem_deConciniKacFormBase k _ 0⟩ =
        ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) • !![0, 1, 0; 0, 0, 1; 0, 0, 0] ∧
      φ ⟨_, F_mem_deConciniKacFormBase k _ 0⟩ = !![0, 0, 0; 1, 0, 0; 0, 1, 0] ∧
      ∀ x : Fin 1 → ℤ, φ ⟨_, K_mem_deConciniKacFormBase k _ x⟩ =
        Matrix.diagonal ![((ζ ^ x 0 : kˣ) : k), 1, ((ζ ^ (-x 0) : kˣ) : k)] := by
  obtain ⟨ρ, hE, hF, hK⟩ := exists_typeA_one_simplyConnected_rep (RatFunc k) (genericParameter k)
    (val_sub_val_inv_ne_zero _ (genericParameter_zpow_eq_one k))
  let u : ℤ → laurentSubalgebra k k := fun n => ⟨_, deConciniKacSpecialization.zpow_mem k n⟩
  have hu : ∀ n, evalAt k ζ (u n) = ((ζ ^ n : kˣ) : k) :=
    deConciniKacSpecialization.evalAt_zpow k ζ
  have hE' : ∀ a i j, ρ (Uq.E _ _ _ a) i j =
      (((u 1 + u (-1)) • !![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) _) i j :
        laurentSubalgebra k k) := fun a i j => by
    rw [hE]
    fin_cases i <;> fin_cases j <;> simp [u]
  have hF' : ∀ a i j, ρ (Uq.F _ _ _ a) i j =
      (!![0, 0, 0; 1, 0, 0; 0, 1, 0] i j : laurentSubalgebra k k) := fun a i j => by
    rw [hF]
    fin_cases i <;> fin_cases j <;> simp
  have hK' : ∀ x i j, ρ (Uq.K _ _ _ x) i j =
      (Matrix.diagonal ![u (x 0), 1, u (-x 0)] i j : laurentSubalgebra k k) := fun x i j => by
    rw [hK]
    fin_cases i <;> fin_cases j <;> simp [u]
  obtain ⟨φ, hφ, h⟩ := exists_deConciniKacForm_rep k ζ _ ρ
    (fun a i j => (hE' a i j).symm ▸ Subtype.coe_prop _)
    (fun a i j => (hF' a i j).symm ▸ Subtype.coe_prop _)
    (fun x i j => (hK' x i j).symm ▸ Subtype.coe_prop _)
  refine ⟨φ, hφ, ?_, ?_, fun x => ?_⟩ <;> ext i j
  · rw [h _ i j _ (hE' 0 i j)]
    fin_cases i <;> fin_cases j <;> simp [hu]
  · rw [h _ i j _ (hF' 0 i j)]
    fin_cases i <;> fin_cases j <;> simp
  · rw [h _ i j _ (hK' x i j)]
    fin_cases i <;> fin_cases j <;> simp [hu]

end QuantumGroup.Uq

end
