import Canon.Export.Invariant.ColouredBraidInvariant
import Canon.Lemmas.Export.Invariant.CrossingBaseChange
import Canon.Lemmas.Links.Proofs.QuantumGroup.WeightDenominator
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixAction

/-!
# The R-matrix at every root of the parameter

Let `C` be a Cartan datum of finite type whose least symmetrizer divides the others, as in every
indecomposable one, and let `L` be the denominator of the invariant form on weights.  The R-matrix
of a quantum group at `ζ` needs a root `s` of order `L` of `ζ`.
`Canon.LusztigSpecialisation.IsRMatrixAction` says that an endomorphism of the square of a module is
its action; the official quantum traces of coloured braids use the product formula
`Export.ColouredBraid.crossing`.  The two agree on every finite-dimensional module of type one, for
all `ζ` and `s`.

The R-matrix `QuantumGroup.RestrictedUq.rMatrix`, which is compared in
`Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixAction`, asks for a root of `ζ` of the order of the
determinant of the Cartan matrix.  An algebraically closed field has one, and both sides commute
with the extension of the scalars.

## Main definitions and results

* `squareRMatrix`: the official product formula on the square of a module.
* `isRMatrixAction_iff`: it is the only endomorphism with the property of the proofs.
-/

noncomputable section

open TensorProduct

universe u

namespace Published3.Links.RMatrixRoot

open Published2.Links.QuantumGroup (weightDenominator_mul_index_div index_div_mul_weightExponent
  exists_zpow_index_div_eq)

section Numbers

open QuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The denominators of the invariant forms agree. -/
theorem weightDenominator_toOther (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i) :
    C.toOther.weightDenominator = C.formDenominator :=
  Published.Links.WeightDenominator.weightDenominator_cartanDatumEquiv hd

/-- The exponents of the diagonal factors of the R-matrices agree. -/
theorem pairingExponent_eq (hC : C.IsFiniteType) (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i) (x y : I → ℤ) :
    Export.pairingExponent C x y = C.toOther.symmetriserGcd * C.toOther.weightExponent x y := by
  rw [Export.pairingExponent, ← index_div_mul_weightExponent hC, ← weightDenominator_toOther hd,
    ← mul_assoc, weightDenominator_mul_index_div hC]
  exact Int.mul_ediv_cancel_left _ (C.index_pos hC).ne'

end Numbers

section Descent

open Canon Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : Canon.CartanDatum I} {k K : Type*} [Field k] [CharZero k]
  [Field K] [CharZero K] {φ : k →+* K} {ζ s : kˣ} {ζ' s' : Kˣ} {word : List I}
  {W X : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [AddCommGroup X] [Module K X]
  [Module (LusztigSpecialisation D ζ') X] [IsScalarTower K (LusztigSpecialisation D ζ') X]
  {J : W →ₛₗ[φ] X} (hζ : Units.map (φ : k →* K) ζ = ζ')
  (hu : ∀ u v, J (ofForm D ζ u • v) = ofForm D ζ' u • J v)

include hζ hu

omit [Fintype I] in
/-- A semilinear map that commutes with Lusztig's form keeps the weights. -/
theorem map_mem_weightSpace {μ : I → ℤ} {v : W} (hv : v ∈ weightSpace D ζ W μ) :
    J v ∈ weightSpace D ζ' X μ := by
  subst hζ
  rw [mem_weightSpace] at hv ⊢
  refine ⟨fun i => ?_, fun i t => ?_⟩
  · rw [← hu, hv.1 i, J.map_smulₛₗ, ← map_pow, ← map_zpow, Units.coe_map]
    rfl
  · rw [← hu, hv.2 i t, J.map_smulₛₗ, ← map_pow, qChoose, qChoose]
    congr 1
    split_ifs <;> simp [map_qBinom]

omit [IsScalarTower k (LusztigSpecialisation D ζ) W] in
/-- A semilinear map that commutes with Lusztig's form carries the terms of the R-matrix to its
terms. -/
theorem map_rMatrixTerm (hs : Units.map (φ : k →* K) s = s') (m : Fin word.length → ℕ)
    (μ ν : I → ℤ) (v w : W) :
    TensorProduct.map J J (rMatrixTerm D ζ s word W W m μ ν v w) =
      rMatrixTerm D ζ' s' word X X m μ ν (J v) (J w) := by
  subst hζ hs
  rw [rMatrixTerm, rMatrixTerm, LinearMap.map_smulₛₗ, TensorProduct.map_tmul, hu, hu]
  congr 1
  rw [map_mul, ← map_zpow, Units.coe_map]
  congr 1
  have hval : ∀ u : kˣ, φ (u : k) = (Units.map (φ : k →* K) u : K) := fun _ => rfl
  simp only [rMatrixCoefficient, map_prod, map_mul, map_pow φ, map_sub, map_one, map_qFactorial,
    hval]
  simp only [map_pow, map_inv]

/-- **Descent of the R-matrix along an extension of the scalars.** -/
theorem isRMatrixAction_of_map (hs : Units.map (φ : k →* K) s = s')
    (hJ : Function.Injective (TensorProduct.map J J)) (hW : IsTypeOne D ζ W)
    {R : W ⊗[k] W →ₗ[k] W ⊗[k] W} {R' : X ⊗[K] X →ₗ[K] X ⊗[K] X}
    (hR : ∀ t, TensorProduct.map J J (R t) = R' (TensorProduct.map J J t))
    (h : IsRMatrixAction D ζ' s' word X X R') : IsRMatrixAction D ζ s word W W R := by
  have hφ : Function.Injective (Units.map (φ : k →* K)) := Units.map_injective φ.injective
  refine ⟨hφ ?_, h.2.1, hW, hW, fun μ ν v hv w hw => ?_⟩
  · rw [map_pow, hs, hζ, h.1]
  · obtain ⟨hfin, e⟩ := h.2.2.2.2 μ ν _ (map_mem_weightSpace hζ hu hv) _
      (map_mem_weightSpace hζ hu hw)
    have hfin' : (Function.support fun m => rMatrixTerm D ζ s word W W m μ ν v w).Finite :=
      hfin.subset fun m hm h0 => hm (hJ (by
        rw [map_zero, map_rMatrixTerm hζ hu hs]
        exact h0))
    refine ⟨hfin', hJ ?_⟩
    rw [hR, TensorProduct.map_tmul, e]
    refine Eq.trans ?_ ((TensorProduct.map J J).toAddMonoidHom.map_finsum hfin').symm
    exact finsum_congr fun m => (map_rMatrixTerm hζ hu hs m μ ν v w).symm

end Descent

section Coordinates

open QuantumGroup RestrictedUq

variable {k K W ι : Type*} [Field k] [Field K] (φ : k →+* K) [AddCommGroup W] [Module k W]
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W)

/-- The coordinates of a vector in a basis, read in a larger field. -/
def coordinates : W →ₛₗ[φ] (ι → K) where
  toFun := coordMap φ b (Pi.basisFun K ι)
  map_add' := map_add _
  map_smul' := coordMap_smul φ b _

omit [DecidableEq ι] in
/-- The coordinates of a tensor of two vectors. -/
theorem map_coordinates (t : W ⊗[k] W) :
    TensorProduct.map (coordinates φ b) (coordinates φ b) t =
      coordMap φ (b.tensorProduct b) ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    refine ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)).equivFun.injective ?_
    rw [equivFun_coordMap]
    funext ⟨i, j⟩
    have h := fun v => congrFun (equivFun_coordMap φ b (Pi.basisFun K ι) v)
    simp only [Module.Basis.equivFun_apply] at h
    simp [coordinates, h]

omit [DecidableEq ι] in
/-- Coordinates over a larger field separate the tensors of two vectors. -/
theorem map_coordinates_injective :
    Function.Injective (TensorProduct.map (coordinates φ b) (coordinates φ b)) := fun t u h => by
  rw [map_coordinates, map_coordinates] at h
  have key := equivFun_coordMap φ (b.tensorProduct b)
    ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
  refine (b.tensorProduct b).equivFun.injective (funext fun p => φ.injective ?_)
  rw [← congrFun (key t) p, h, key]

end Coordinates

section BaseChange

open QuantumGroup RestrictedUq
open Canon (LusztigSpecialisation evalLaurent lusztigForm FinDimModule)
open Canon.LusztigSpecialisation (ofForm ofForm_smul)

variable {k K : Type u} [Field k] [CharZero k] [Field K] [CharZero K] (φ : k →+* K) {ζ : kˣ}
  {ζ' : Kˣ} (hζ : Units.map (φ : k →* K) ζ = ζ')

include hζ in
/-- The value of a Laurent polynomial over an extension of the scalars. -/
theorem map_evalLaurent (c : LaurentPolynomial ℚ) : φ (evalLaurent ζ c) = evalLaurent ζ' c := by
  subst hζ
  induction c using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n a =>
    simp only [evalLaurent, LaurentPolynomial.eval₂_C_mul_T, eq_ratCast]
    rw [map_mul, map_ratCast, ← map_zpow]
    rfl

variable {I : Type} {C : CartanDatum I} [Algebra ℚ k] [Algebra ℚ K] {W ι : Type*} [AddCommGroup W]
  [Module k W] [Module (LusztigSpecialisation C.toOther ζ) W]
  [IsScalarTower k (LusztigSpecialisation C.toOther ζ) W] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι k W)

/-- The elements of Lusztig's form act on the coordinates through the base change. -/
theorem coordinates_ofForm (u : lusztigForm C.toOther) (v : W) :
    coordinates φ b (ofForm C.toOther ζ u • v) =
      baseChangeRep (RootDatum.rootLattice C) φ hζ (otherRep C ζ W) b
        ((otherEquiv C K ζ').symm (ofForm C.toOther ζ' u)) (coordinates φ b v) := by
  obtain ⟨u, hu⟩ := u
  have key := fun y v => (apply_coordMap
    (toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ hζ (otherRep C ζ W) b y) v).symm
  induction hu using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    rcases hx with ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
    · have h := key ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩ v
      change coordinates φ b (otherRep C ζ W (E _ k ζ i n) v) =
        baseChangeRep _ φ hζ (otherRep C ζ W) b (E _ K ζ' i n) (coordinates φ b v) at h
      rw [otherRep_apply, otherEquiv_E, ← (otherEquiv C K ζ').symm_apply_apply (E _ K ζ' i n),
        otherEquiv_E] at h
      exact h
    · have h := key ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩ v
      change coordinates φ b (otherRep C ζ W (F _ k ζ i n) v) =
        baseChangeRep _ φ hζ (otherRep C ζ W) b (F _ K ζ' i n) (coordinates φ b v) at h
      rw [otherRep_apply, otherEquiv_F, ← (otherEquiv C K ζ').symm_apply_apply (F _ K ζ' i n),
        otherEquiv_F] at h
      exact h
    · have h := key ⟨_, Uq.K_mem_lusztigForm μ⟩ v
      change coordinates φ b (otherRep C ζ W (RestrictedUq.K _ k ζ μ) v) =
        baseChangeRep _ φ hζ (otherRep C ζ W) b (RestrictedUq.K _ K ζ' μ) (coordinates φ b v) at h
      rw [otherRep_apply, otherEquiv_K,
        ← (otherEquiv C K ζ').symm_apply_apply (RestrictedUq.K _ K ζ' μ), otherEquiv_K] at h
      exact h
  | algebraMap r =>
    have h : ∀ {L : Type u} [Field L] [CharZero L] (ξ : Lˣ), ofForm C.toOther ξ
        ⟨algebraMap (LaurentPolynomial ℚ) _ r, Subalgebra.algebraMap_mem _ r⟩ =
        evalLaurent ξ r • 1 := fun ξ => by
      rw [← map_one (ofForm C.toOther ξ), ← ofForm_smul]
      exact congrArg _ (Subtype.ext (Algebra.algebraMap_eq_smul_one r))
    rw [h, h, smul_assoc, one_smul, LinearMap.map_smulₛₗ, map_evalLaurent φ hζ, map_smul, map_smul,
      map_one, map_one]
    rfl
  | add x y hx hy ihx ihy =>
    have h : ∀ {L : Type u} [Field L] [CharZero L] (ξ : Lˣ),
        ofForm C.toOther ξ ⟨x + y, add_mem hx hy⟩ = ofForm C.toOther ξ ⟨x, hx⟩ +
          ofForm C.toOther ξ ⟨y, hy⟩ := fun ξ => (map_add (ofForm C.toOther ξ) ⟨x, hx⟩ ⟨y, hy⟩)
    rw [h, h, add_smul, map_add, ihx, ihy, map_add, map_add, LinearMap.add_apply]
  | mul x y hx hy ihx ihy =>
    have h : ∀ {L : Type u} [Field L] [CharZero L] (ξ : Lˣ),
        ofForm C.toOther ξ ⟨x * y, mul_mem hx hy⟩ = ofForm C.toOther ξ ⟨x, hx⟩ *
          ofForm C.toOther ξ ⟨y, hy⟩ := fun ξ => (map_mul (ofForm C.toOther ξ) ⟨x, hx⟩ ⟨y, hy⟩)
    rw [h, h, mul_smul, ihx, ihy, map_mul, map_mul, Module.End.mul_apply]

end BaseChange

section RMatrix

open QuantumGroup RestrictedUq
open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation (IsRMatrixAction)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] [Algebra ℚ k] {ζ s : kˣ} {w : List I} {W : Type*} [AddCommGroup W] [Module k W]
  [Module (LusztigSpecialisation C.toOther ζ) W]
  [IsScalarTower k (LusztigSpecialisation C.toOther ζ) W] [FiniteDimensional k W]

/-- The product formula for the R-matrix on the square of a module. -/
def squareRMatrix (C : CartanDatum I) (s : kˣ)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W) (w : List I) :
    W ⊗[k] W →ₗ[k] W ⊗[k] W :=
  (TensorProduct.comm k W W).toLinearMap ∘ₗ Export.crossingMap
    (fun x y => ((s ^ Export.pairingExponent C x y : kˣ) : k)) (fun i => ζ ^ C.d i) ρ ρ w

/-- The extension of the scalars of a module, in coordinates. -/
def extendScalars {K : Type u} [Field K] [CharZero K] [Algebra ℚ K] (φ : k →+* K) {ζ' : Kˣ}
    (hζ : Units.map (φ : k →* K) ζ = ζ') {n : ℕ} (b : Module.Basis (Fin n) k W) :
    FinDimModule K (LusztigSpecialisation C.toOther ζ') :=
  ⟨FGModuleCat.of K (Fin n → K), (baseChangeRep (RootDatum.rootLattice C) φ hζ
    (otherRep C ζ W) b).comp (otherEquiv C K ζ').symm.toAlgHom⟩

omit [Fintype I] [DecidableEq I] [FiniteDimensional k W] in
/-- The representation of the extension of the scalars. -/
theorem otherRep_extendScalars {K : Type u} [Field K] [CharZero K] [Algebra ℚ K] (φ : k →+* K)
    {ζ' : Kˣ} (hζ : Units.map (φ : k →* K) ζ = ζ') {n : ℕ} (b : Module.Basis (Fin n) k W) :
    otherRep C ζ' (extendScalars (C := C) φ hζ b) =
      baseChangeRep (RootDatum.rootLattice C) φ hζ (otherRep C ζ W) b :=
  AlgHom.ext fun u => congrArg (baseChangeRep (RootDatum.rootLattice C) φ hζ (otherRep C ζ W) b)
    ((otherEquiv C K ζ').symm_apply_apply u)

/-- The R-matrix at a root of the parameter that has a further root in a larger field. -/
theorem isRMatrixAction_squareRMatrix_of_ringHom {K : Type u} [Field K] [CharZero K] [Algebra ℚ K]
    (φ : k →+* K) {σ : Kˣ}
    (hσ : σ ^ (C.index / (C.toOther.weightDenominator : ℤ)) = Units.map (φ : k →* K) s)
    (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i) (hw : C.IsLongestWord w) (hs : s ^ C.formDenominator = ζ)
    (hW : Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ W) :
    IsRMatrixAction C.toOther ζ s w W W (squareRMatrix C s (otherRep C ζ W) w) := by
  have hC := hw.isFiniteType
  have hρ : RestrictedUq.IsTypeOne (otherRep C ζ W) := (isTypeOne_otherRep C ζ W).2 hW
  have hζ : Units.map (φ : k →* K) ζ = σ ^ C.index := by
    rw [← hs, map_pow, ← hσ, ← weightDenominator_toOther hd, ← zpow_natCast, ← zpow_mul,
      mul_comm, weightDenominator_mul_index_div hC]
  -- the module over the larger field, where the two R-matrices agree
  let b := Module.finBasis k W
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ hζ (otherRep C ζ W) b
  have hX' : Canon.LusztigSpecialisation.IsTypeOne C.toOther (σ ^ C.index)
      (extendScalars (C := C) φ hζ b) := by
    rw [← isTypeOne_otherRep, otherRep_extendScalars]
    exact isTypeOne_of_baseChange hζ hb hρ
  have hR := (RMatrixAction.isRMatrixAction_iff _ _ hw hX' hX' _).2 rfl
  rw [otherRep_extendScalars] at hR
  let J : W →ₛₗ[φ] extendScalars (C := C) φ hζ b := coordinates φ b
  refine isRMatrixAction_of_map (J := J) hζ (coordinates_ofForm φ hζ b) hσ.symm
    (map_coordinates_injective φ b) hW (fun t => ?_) hR
  -- the crossing commutes with the extension of the scalars
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  have hχ : ∀ x y, φ ((s ^ Export.pairingExponent C x y : kˣ) : k) =
      ((σ ^ C.scaledWeightForm x y : Kˣ) : K) := fun x y => by
    rw [← index_div_mul_weightExponent hC, zpow_mul, hσ, pairingExponent_eq hC hd, ← map_zpow]
    rfl
  have h := Export.isBaseChangeAlong_crossingMap hζ hb hb hρ hρ hN hN finite_support_weightProj
    finite_support_weightProj hχ (v₀ := fun i => ζ ^ C.d i) (v := fun i => (σ ^ C.index) ^ C.d i)
    (fun i => by rw [map_pow, hζ]) w
  rw [Export.crossingMap_eq_braiding σ _ _ hw] at h
  have h' := apply_coordMap h t
  rw [← map_coordinates, ← map_coordinates] at h'
  have hcomm : ∀ u : W ⊗[k] W, TensorProduct.map J J (TensorProduct.comm k W W u) =
      TensorProduct.comm K _ _ (TensorProduct.map J J u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  refine (hcomm _).trans ((congrArg (TensorProduct.comm K _ _) h'.symm).trans ?_)
  exact (TensorProduct.comm K (Fin _ → K) (Fin _ → K)).symm_apply_apply _

/-- **The R-matrix at every root of the parameter.**  On a finite-dimensional module of type one,
the product formula is the only endomorphism of the square that acts as the R-matrix in the sense of
the proofs. -/
theorem isRMatrixAction_iff (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i) (hw : C.IsLongestWord w)
    (hs : s ^ C.formDenominator = ζ) (hW : Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ W)
    (R : W ⊗[k] W →ₗ[k] W ⊗[k] W) :
    IsRMatrixAction C.toOther ζ s w W W R ↔ R = squareRMatrix C s (otherRep C ζ W) w := by
  obtain ⟨σ, hσ⟩ := exists_zpow_index_div_eq hw.isFiniteType
    (Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) s)
  have h := isRMatrixAction_squareRMatrix_of_ringHom _ hσ hd hw hs hW
  exact ⟨fun hR => hR.unique h, fun hR => hR ▸ h⟩

end RMatrix

end Published3.Links.RMatrixRoot
