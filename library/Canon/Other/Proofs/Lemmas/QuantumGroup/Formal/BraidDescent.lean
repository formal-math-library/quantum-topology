import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# The symmetries `T_i` act on the quantum group over power series

`braidSymmetry` is given on the symbols. In finite type, at non-zero multiples of `d_i`, its
extension to
series maps the closed ideal of relations into itself, so it gives an endomorphism of `U_ℏ`: the
representations which separate `U_ℏ` agree with representations over Laurent series, where the
symmetries are automorphisms, and a representation of diagonal weights twisted by `T_i` has the
reflected weights.

## Main statements

* `Canon.FormalQuantumGroup.extend_braidSymmetry_mem`: `T_i` preserves the ideal of relations.
* `Canon.FormalQuantumGroup.exists_braidSymmetry_hom`: `T_i` is an endomorphism of `U_ℏ`.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {D : CartanDatum I} {c : k} {d : I → kˣ} {n : ℕ}

omit [Fintype I] in
/-- A representation by matrices with diagonal `H i` which evaluates over Laurent series still
kills the relations after composition with the symmetry `T_i`. -/
theorem extend_braidSymmetry_rel (hc : c ≠ 0) (hd : ∀ j, (d j : k) = c * D.d j)
    {φ : Free I k →ₐ[k] PowerSeries (Matrix (Fin n) (Fin n) k)}
    {π : QuantumGroup D.rootLattice (laurentParam c) →ₐ[LaurentSeries k]
      Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (μ : Fin n → I → ℤ)
    (hev : Evaluates D d (laurentParam c) (algebraMap (PowerSeries k) (LaurentSeries k))
      (laurentMatrix k (Fin n)) φ π fun j => Matrix.diagonal fun a => (μ a j : k))
    (hK : ∀ γ, π (QuantumGroup.K γ) = Matrix.diagonal fun a =>
      ((laurentParam c ^ D.weightPairing (μ a) γ : (LaurentSeries k)ˣ) : LaurentSeries k))
    (i : I) {r : PowerSeries (Free I k)} (hr : Rel d D.a r) :
    HAdic.extend φ (HAdic.extend (braidSymmetry D.a d i) r) = 0 := by
  have hq := laurentParam_pow_ne_one hc
  have h1 := hev.braid hq i
  set ψ := (HAdic.extend φ).comp (braidSymmetry D.a d i) with hψ
  set μ' : Fin n → I → ℤ := fun a => D.weightLattice.reflection i (μ a) with hμ'
  have hμ : ∀ a j, μ' a j = μ a j - D.a j i * μ a i := fun a j => by
    simp [hμ', RootDatum.reflection_apply, CartanDatum.weightLattice, mul_comm]
  let Λ := LatticeRep.ofRep (D := D) hc hd μ'
    (π.comp (QuantumGroup.braidEquiv D hq i).toAlgHom)
    (fun j => ψ (freeE j)) (fun j => ψ (freeF j)) (fun j => (h1.map_E j).symm)
    (fun j => (h1.map_F j).symm) fun γ => by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuantumGroup.braidEquiv_K, hK]
      refine congrArg Matrix.diagonal (funext fun a => ?_)
      rw [← CartanDatum.weightPairing_reflection_simpleReflection (μ a)
        (D.rootLattice.reflection i γ) i]
      rw [show D.simpleReflection i (D.rootLattice.reflection i γ) = γ from
        (D.rootLattice.reflection i).left_inv γ]
  have hΛ : Λ.action = ψ := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rcases x with j | j | j
    · show Λ.action (freeH j) = ψ (freeH j)
      rw [Λ.action_H, h1.action_H]
      refine congrArg PowerSeries.C ?_
      rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
      exact congrArg Matrix.diagonal (funext fun a => by simp [Λ, LatticeRep.ofRep, hμ])
    all_goals simp [Λ, LatticeRep.ofRep, freeE, freeF]
  rw [← HAdic.extend_extend, ← hψ, ← hΛ]
  exact Λ.rel r hr

/-- In finite type the symmetry `T_i`, extended to series, maps the closed ideal of relations into
itself. -/
theorem extend_braidSymmetry_mem_of_scaling (hD : D.IsFiniteType) (hc : c ≠ 0)
    (hd : ∀ j, (d j : k) = c * D.d j) (i : I) {u : PowerSeries (Free I k)}
    (hu : u ∈ definingIdeal D.a d) :
    HAdic.extend (braidSymmetry D.a d i) u ∈ definingIdeal D.a d := by
  have := algebraRat.charZero k
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  choose size Λ top hΛ using exists_extremalLattice hD hc hd hw
  have hΔ : ∀ r, Rel d D.a r → HAdic.extend (drinfeldJimboComul d) r ∈ relationIdeal d D.a 2 :=
    fun r hr ↦ by
    rw [drinfeldJimboComul_eq_comul_neg, ← relationIdeal_neg]
    refine extend_comul_rel (fun i j ↦ ?_) D.a_self (fun _ _ h ↦ D.a_nonpos h) (rel_neg hr)
    have h := congrArg (fun n : ℤ ↦ (n : k)) (D.symmetrizable i j)
    push_cast at h
    simp only [Pi.neg_apply, Units.val_neg, hd, neg_mul, mul_assoc, h]
  let Λ' : ∀ l : Bool × (I → ℕ), LatticeRep D c d (size l.2) := fun l ↦
    bif l.1 then Λ l.2 else (Λ l.2).exchange
  let pair : (I → ℕ) × (I → ℕ) → Fin 2 → Bool × (I → ℕ) := fun s ↦ ![(false, s.1), (true, s.2)]
  let φ := fun s ↦ MatrixRep.tensor (fun l ↦ (Λ' l).toMatrixRep)
    (drinfeldJimboComul d) hΔ (pair s)
  choose s₁ hs₁ hs using exists_mk_coeff_pbwLift_eq_smul D d w
  have hind := linearIndependent_entries_lattice hD hw Λ top hΛ (drinfeldJimboComul d)
    hΔ coeff_zero_drinfeldJimboComul_symbol
    (s₀ := fun p ↦ Units.mk0 (s₁ p) (hs₁ p)) hs
  have key : ∀ s, HAdic.extend (φ s).action (HAdic.extend (braidSymmetry D.a d i) u) = 0 := by
    intro s
    refine HAdic.map_eq_zero_of_mem_closedSpan
      ((HAdic.extend (φ s).action).comp (HAdic.extend (braidSymmetry D.a d i))).toRingHom
      (fun r hr => ?_) (fun N m hm => ?_) hu
    · refine extend_braidSymmetry_rel (π := tensorPi (fun l ↦ (Λ' l).rep) (pair s)) hc hd
        (fun a j => (Λ' (pair s 0)).weight
            ((Fintype.equivFin (∀ e, Fin (size (pair s e).2))).symm a 0) j +
          (Λ' (pair s 1)).weight ((Fintype.equivFin (∀ e, Fin (size (pair s e).2))).symm a 1) j)
        ?_ ?_ i hr
      · convert evaluates_tensor (fun l ↦ (Λ' l).evaluates hd)
          hΔ (pair s) using 1
        · rfl
        funext j
        rw [tensorCartanValue, legMatrix_diagonal, legMatrix_diagonal, Matrix.diagonal_add,
          Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
        exact congrArg Matrix.diagonal (funext fun a => by simp)
      · exact fun γ => tensorPi_K (μ := fun l => (Λ' l).weight) (fun l γ => (Λ' l).rep_K γ)
          (pair s) γ
    · show coeff m (HAdic.extend (φ s).action
        (HAdic.extend (braidSymmetry D.a d i) (X ^ N))) = 0
      rw [map_pow, map_pow, HAdic.extend_X, HAdic.extend_X, coeff_X_pow, if_neg (by omega)]
  have h1 := mem_relationIdeal_of_separates (n := 1)
    (size := fun s => Fintype.card (∀ e, Fin (size (pair s e).2)))
    (span_coeff_pbwLift_sup_eq_top D d w hD hw.2) φ hind
    (x := legSeries 0 (HAdic.extend (braidSymmetry D.a d i) u)) fun l => by
      rw [HAdic.extend_kroneckerRep_legSeries, key, map_zero]
  simpa only [oneLeg_legSeries] using oneLeg_mem h1

/-- In finite type the symmetry `T_i` at the scalings `2 d_i` maps the closed ideal of relations
into itself. -/
theorem extend_braidSymmetry_mem (hD : D.IsFiniteType) (i : I) {u : PowerSeries (Free I k)}
    (hu : u ∈ definingIdeal D.a (D.doubledScaling k)) :
    HAdic.extend (braidSymmetry D.a (D.doubledScaling k) i) u ∈
      definingIdeal D.a (D.doubledScaling k) :=
  have := algebraRat.charZero k
  extend_braidSymmetry_mem_of_scaling hD two_ne_zero doubledScaling_eq_two_mul i hu

/-- In finite type each symmetry `T_i` is a `k[[ℏ]]`-linear endomorphism of `U_ℏ` at every
non-zero multiple of the symmetrisers. -/
theorem exists_braidSymmetry_hom_of_scaling (hD : D.IsFiniteType) (hc : c ≠ 0)
    (hd : ∀ j, (d j : k) = c * D.d j) (i : I) :
    ∃ T : FormalQuantumGroup D.a d →ₐ[PowerSeries k] FormalQuantumGroup D.a d, ∀ u,
      T (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := by
  let f := (mk D.a d).comp (HAdic.extend (braidSymmetry D.a d i))
  refine ⟨{ toFun := Quotient.lift f fun x y h => mk_eq_mk_iff.2 ?_
            map_one' := map_one f
            map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul f x y
            map_zero' := map_zero f
            map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add f x y
            commutes' := fun r => congrArg (mk D.a d) (HAdic.extend_scalarSeries _ r) },
          fun u => rfl⟩
  rw [← map_sub]
  exact extend_braidSymmetry_mem_of_scaling hD hc hd i ((TwoSidedIdeal.rel_iff _ _ _).1 h)

/-- In finite type each symmetry `T_i` is an endomorphism of `U_ℏ` at the scalings `2 d_i`. -/
theorem exists_braidSymmetry_hom (hD : D.IsFiniteType) (i : I) :
    ∃ T : FormalQuantumGroup D.a (D.doubledScaling k) →ₐ[k]
        FormalQuantumGroup D.a (D.doubledScaling k), ∀ u,
      T (mk D.a (D.doubledScaling k) u) =
        mk D.a (D.doubledScaling k)
          (HAdic.extend (braidSymmetry D.a (D.doubledScaling k) i) u) :=
  have := algebraRat.charZero k
  let ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling hD two_ne_zero doubledScaling_eq_two_mul i
  ⟨T.restrictScalars k, hT⟩

end Canon.FormalQuantumGroup

end
