import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Lemmas.Tilting.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalSpecialisation

/-!
# The natural representation of quantum `sl₂` by matrices

The proofs use the natural representation of quantum `sl₂` by matrices over `ℚ[q, q⁻¹]`, on
Lusztig's form, and by matrices over a field, at a unit `ζ`.  These are the matrices of the official
simple module and of the official Weyl module of highest weight `1` in the basis `v`, `F v`, where
`v` is the highest weight vector.

## Main results

* `Published3.Links.NaturalMatrix.exists_basis_simpleModule`: the matrices over `ℚ[q, q⁻¹]`.
* `Published3.Links.NaturalMatrix.exists_basis_weylModule`: the matrices at `ζ`.
-/

noncomputable section

namespace Published3.Links.NaturalMatrix

open _root_.QuantumGroup

/-- For quantum `sl₂` the simple root pairs to `2` with itself. -/
theorem pairing_typeA_one (μ : Fin 1 →₀ ℤ) :
    (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing default μ = 2 * μ 0 := by
  have h : μ = Finsupp.single 0 (μ 0) := Finsupp.unique_ext (by simp)
  conv_lhs => rw [h]
  exact (Finsupp.liftAddHom_apply_single _ _ _).trans (mul_comm _ 2)

/-- The weight of the natural representation of quantum `sl₂`. -/
theorem weight_one (μ : Fin 1 →₀ ℤ) : (CartanDatum.typeA 1).weight (fun _ => 1) μ = μ 0 := by
  have h : μ = Finsupp.single 0 (μ 0) := Finsupp.unique_ext (by simp)
  conv_lhs => rw [h]
  rw [CartanDatum.weight, Finsupp.liftAddHom_apply_single]
  exact mul_one _

/-- The value of this weight on the simple root. -/
theorem weight_one_root : (CartanDatum.typeA 1).weight (fun _ => 1)
    ((RootDatum.rootLattice (CartanDatum.typeA 1)).root default) =
      ((CartanDatum.typeA 1).d default : ℤ) * (1 : ℕ) :=
  Tilting.WeylModule.weight_root _ _ _

/-- The natural representation over `ℚ(q)` by the matrices of the Weyl module of highest weight
`1`. -/
theorem naturalRepresentation_genericEquiv
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1)))
    (hv hwt) :
    Canon.naturalRepresentation (Uq.genericEquiv (CartanDatum.typeA 1) u) =
      Sl2Weyl.rep (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
        ((CartanDatum.typeA 1).weight fun _ => 1) 1 hv hwt u := by
  let ρ := Sl2Weyl.rep (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
        ((CartanDatum.typeA 1).weight fun _ => 1) 1 hv hwt
  let e := Uq.genericEquiv (CartanDatum.typeA 1)
  have h : Canon.naturalRepresentation = ρ.comp e.symm.toAlgHom := by
    refine Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · refine (Canon.naturalRepresentation_E i).trans (Eq.trans ?_
        (congrArg ρ (e.symm_apply_eq.2 (Uq.genericEquiv_E _ i).symm).symm))
      rw [Sl2Weyl.rep_E]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.E_apply]
    · refine (Canon.naturalRepresentation_F i).trans (Eq.trans ?_
        (congrArg ρ (e.symm_apply_eq.2 (Uq.genericEquiv_F _ i).symm).symm))
      rw [Sl2Weyl.rep_F]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.F_apply]
    · refine (Canon.naturalRepresentation_K μ).trans (Eq.trans ?_
        (congrArg ρ (e.symm_apply_eq.2 (Uq.genericEquiv_K _ μ).symm).symm))
      rw [Sl2Weyl.rep_K, Sl2Weyl.torus, pairing_typeA_one, weight_one]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Canon.naturalK, show μ 0 - 2 * μ 0 = -μ 0 by ring]
  exact (DFunLike.congr_fun h _).trans (congrArg ρ (e.symm_apply_apply u))

/-- The matrix of an endomorphism in the basis given by coordinates. -/
theorem toMatrix_ofEquivFun {B V : Type*} [CommRing B] [AddCommGroup V] [Module B V] {n : ℕ}
    (f : V ≃ₗ[B] (Fin n → B)) {g : Module.End B V} {A : Matrix (Fin n) (Fin n) B}
    (h : ∀ w, f (g w) = A.mulVec (f w)) :
    LinearMap.toMatrix (Module.Basis.ofEquivFun f) (Module.Basis.ofEquivFun f) g = A := by
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, h, Module.Basis.coe_ofEquivFun,
    f.apply_symm_apply, Matrix.mulVec_single_one]
  rfl

/-- **The matrices over `ℚ[q, q⁻¹]`.**  An element of Lusztig's form acts on the simple module of
highest weight `1`, in the basis `v`, `F v`, by the matrix of the proofs. -/
theorem exists_basis_simpleModule :
    ∃ b : Module.Basis (Fin 2) (RatFunc ℚ) (SimpleModule (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) ((CartanDatum.typeA 1).weight fun _ => 1)),
      b 0 = simpleVac _ _ _ ∧
      b 1 = Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
        b 0 ∧
      ∀ x : Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice (CartanDatum.typeA 1)),
        LinearMap.toMatrix b b (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _ x.1) =
          Canon.laurentMatrixHom
            (Canon.naturalFormMatrix (Uq.lusztigFormOtherEquiv (CartanDatum.typeA 1) x)) := by
  set C := CartanDatum.typeA 1
  set R := RootDatum.rootLattice C
  have hv := genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne'
  let e := SimpleModule.rankOneEquiv (genericParameter ℚ) R (C.weight fun _ => 1) 1
    (fun m hm => genericParameter_pow_ne_one ℚ hm) hv weight_one_root
  let f := (e.restrictScalars (RatFunc ℚ)).trans (RepModule.of _).symm
  have hf : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) R) (w), f (u • w) =
      (Sl2Weyl.rep (genericParameter ℚ) R (C.weight fun _ => 1) 1 hv weight_one_root u).mulVec
        (f w) := fun u w => e.map_smul u w
  refine ⟨.ofEquivFun f, ?_, ?_, fun x => ?_⟩
  · rw [Module.Basis.coe_ofEquivFun]
    exact f.symm_apply_eq.2 (SimpleModule.rankOneEquiv_simpleVac (genericParameter ℚ) R _ 1
      (fun m hm => genericParameter_pow_ne_one ℚ hm) hv weight_one_root).symm
  · rw [Module.Basis.coe_ofEquivFun]
    refine f.symm_apply_eq.2 ?_
    rw [hf, f.apply_symm_apply, Sl2Weyl.rep_F]
    ext i
    fin_cases i <;> simp [Sl2Weyl.F_apply]
  · have h := naturalRepresentation_genericEquiv x.1 hv weight_one_root
    have h1 := toMatrix_ofEquivFun f (g := Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _ x.1)
      fun w => hf x.1 w
    exact (h1.trans h.symm).trans
      (Canon.laurentMatrixHom_naturalFormMatrix
        (Uq.lusztigFormOtherEquiv (CartanDatum.typeA 1) x)).symm

section Specialisation

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The divided powers of `E` on the natural representation of the proofs. -/
theorem naturalSpecialisation_dividedE (r : ℕ) :
    Canon.naturalSpecialisation ζ (Canon.LusztigSpecialisation.ofForm _ ζ
      (Canon.lusztigForm.dividedE (Canon.CartanDatum.typeA 1) 0 r)) = Sl2Weyl.EDiv ζ 1 r := by
  rw [Canon.naturalSpecialisation_ofForm,
    Canon.naturalFormMatrix_eq (Canon.naturalRepresentation_dividedE r)]
  rcases r with _ | _ | r
  · simp [Sl2Weyl.EDiv_zero]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.EDiv_apply]
  · simp [Sl2Weyl.EDiv_eq_zero_of_lt]

/-- The divided powers of `F` on the natural representation of the proofs. -/
theorem naturalSpecialisation_dividedF (r : ℕ) :
    Canon.naturalSpecialisation ζ (Canon.LusztigSpecialisation.ofForm _ ζ
      (Canon.lusztigForm.dividedF (Canon.CartanDatum.typeA 1) 0 r)) = Sl2Weyl.FDiv ζ 1 r := by
  rw [Canon.naturalSpecialisation_ofForm,
    Canon.naturalFormMatrix_eq (Canon.naturalRepresentation_dividedF r)]
  rcases r with _ | _ | r
  · simp [Sl2Weyl.FDiv_zero]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.FDiv_apply]
  · simp [Sl2Weyl.FDiv_eq_zero_of_lt]

/-- The elements `K_μ` on the natural representation of the proofs. -/
theorem naturalSpecialisation_K (μ : Fin 1 →₀ ℤ) :
    Canon.naturalSpecialisation ζ (Canon.LusztigSpecialisation.ofForm _ ζ
      (Canon.lusztigForm.K (Canon.CartanDatum.typeA 1) μ)) =
      Matrix.diagonal fun j : Fin (1 + 1) =>
        ((ζ ^ (((1 : ℕ) - 2 * (j : ℕ) : ℤ) * μ 0) : kˣ) : k) := by
  rw [Canon.naturalSpecialisation_ofForm,
    Canon.naturalFormMatrix_eq (Canon.naturalRepresentation_K_eq μ)]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- **The matrices at a unit `ζ`.**  An element of the quantum group at `ζ` acts on the Weyl module
of highest weight `1`, in the basis `v`, `F v`, by the matrix of the proofs. -/
theorem exists_basis_weylModule :
    ∃ b : Module.Basis (Fin 2) k (Tilting.WeylModule (CartanDatum.typeA 1) k ζ fun _ => 1),
      b 0 = Tilting.WeylModule.highestWeightVector _ _ _ _ ∧
      b 1 = RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 1 • b 0 ∧
      ∀ u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ,
        LinearMap.toMatrix b b (Tilting.WeylModule.action _ k ζ _ u) =
          Canon.naturalSpecialisation ζ
            (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) := by
  let C := CartanDatum.typeA 1
  let f := Tilting.WeylModule.rankOneCoord C k ζ (fun _ => 1) 1 rfl
  refine ⟨.ofEquivFun f, ?_, ?_, fun u => ?_⟩
  · rw [Module.Basis.coe_ofEquivFun]
    exact f.symm_apply_eq.2
      (Tilting.WeylModule.rankOneCoord_highestWeightVector C k ζ _ 1 rfl).symm
  · rw [Module.Basis.coe_ofEquivFun]
    refine f.symm_apply_eq.2 ?_
    refine Eq.trans ?_ (Tilting.WeylModule.rankOneCoord_F_smul _ k ζ (fun _ => 1) 1 rfl 0 1 _).symm
    rw [show Tilting.WeylModule.rankOneCoord C k ζ (fun _ => 1) 1 rfl (f.symm (Pi.single 0 1)) =
      Pi.single 0 1 from f.apply_symm_apply _]
    ext i
    fin_cases i <;> simp [Sl2Weyl.FDiv_apply]
  · refine DFunLike.congr_fun (f := (LinearMap.toMatrixAlgEquiv (.ofEquivFun f)).toAlgHom.comp
      (Tilting.WeylModule.action C k ζ fun _ => 1)) (g := (Canon.naturalSpecialisation ζ).comp
        (RestrictedUq.otherEquiv C k ζ).toAlgHom)
      (RestrictedUq.algHom_ext _ k ζ (fun i r => ?_) (fun i r => ?_) fun μ => ?_) u
    · obtain rfl := Subsingleton.elim i 0
      refine (toMatrix_ofEquivFun f
        (Tilting.WeylModule.rankOneCoord_E_smul C k ζ (fun _ => 1) 1 rfl 0 r)).trans
          (((congrArg (Canon.naturalSpecialisation ζ) (RestrictedUq.otherEquiv_E C k ζ 0 r)).trans
            (naturalSpecialisation_dividedE ζ r)).trans ?_).symm
      rw [show C.d default = 1 from rfl, pow_one]
    · obtain rfl := Subsingleton.elim i 0
      refine (toMatrix_ofEquivFun f
        (Tilting.WeylModule.rankOneCoord_F_smul C k ζ (fun _ => 1) 1 rfl 0 r)).trans
          (((congrArg (Canon.naturalSpecialisation ζ) (RestrictedUq.otherEquiv_F C k ζ 0 r)).trans
            (naturalSpecialisation_dividedF ζ r)).trans ?_).symm
      rw [show C.d default = 1 from rfl, pow_one]
    · refine (toMatrix_ofEquivFun f fun w => funext fun j => ?_).trans
        ((congrArg (Canon.naturalSpecialisation ζ) (RestrictedUq.otherEquiv_K C k ζ μ)).trans
          (naturalSpecialisation_K ζ μ)).symm
      refine (Tilting.WeylModule.rankOneCoord_K_smul _ k ζ (fun _ => 1) 1 rfl μ w j).trans ?_
      rw [Matrix.mulVec_diagonal, pairing_typeA_one, weight_one]
      congr 3
      push_cast
      ring

end Specialisation

end Published3.Links.NaturalMatrix
