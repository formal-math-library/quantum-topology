/-
The operators of a braid on a tensor power, as the matrices of a braid word.
-/
import Canon.Lemmas.QuantumInvariant.KillingLinkValue
import Canon.Lemmas.QuantumInvariant.LongKnotAction
import Canon.Lemmas.QuantumInvariant.WordRepresentation
import Canon.Lemmas.StrandChord.LieWeight.ClosedBraid
import Canon.Lemmas.StrandChord.LieWeight.ColourTrace
import Canon.Lemmas.Lie.TensorCabling

/-!
# The operators of a braid in matrices

A basis of `V` turns the operators on the `n`-th tensor power of `V` into matrices indexed by the
functions from the `n` slots to the indices of the basis, and series of operators into matrices of
Laurent series.  Let `O` be an action of the braid group by series of operators in which a
generator goes to the move of two factors following an R-matrix `R` in these factors.  In these
matrices the trace of the copies of `x` times the operator of a braid is the value of the braid
word for the matrices of `R` and `x`.

## Main results

* `QuantumInvariant.IsKillingWordValue.ofPowerSeries_trace_mul_eq_trace_powOp_mul_wordOp`: the
  trace of the operator of a braid is the trace of the matrices of the word.
-/

open scoped TensorProduct Kronecker

open PowerSeries UniversalEnvelopingAlgebra StrandChord Braid.BraidGroup

noncomputable section

namespace SiteMatrix

variable {k I κ : Type*} [CommRing k] [DecidableEq I] [Fintype κ] [DecidableEq κ]

/-- The operator on two sites is linear in the matrix. -/
theorem pair_smul (i j : κ) (c : k) (M : Matrix (I × I) (I × I) k) :
    pair i j (c • M) = c • pair i j M := by
  ext b a
  rw [Matrix.smul_apply, pair_apply, pair_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The operator at one site is the tensor product of the matrix there and of identities. -/
theorem single_eq_permTensor (i : κ) (X : Matrix I I k) :
    single i X = permTensor (1 : Equiv.Perm κ) (Function.update (fun _ => 1) i X) := by
  ext f g
  rw [single_apply, permTensor_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, Equiv.Perm.one_apply]
  rw [Finset.prod_congr rfl fun m hm => show
      Function.update (fun _ => (1 : Matrix I I k)) i X m ((f ((1 : Equiv.Perm κ) m))) (g m) =
        if f m = g m then 1 else 0 by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm), Equiv.Perm.one_apply,
        Matrix.one_apply],
    Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, mul_ite, mul_one, mul_zero]

end SiteMatrix

namespace QuantumInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsKillingWordValue

open QuantumGroup SiteMatrix

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {n : ℕ} (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable (V) in
/-- The basis of the tensor power by the pure tensors of vectors of the basis of `V`. -/
def powBasis (n : ℕ) :
    Module.Basis (Fin n → Fin (Module.finrank ℂ V)) ℂ (⨂[ℂ] _ : Fin n, V) :=
  Basis.piTensorProduct fun _ => Module.finBasis ℂ V

variable (V) in
/-- The matrices of the operators on the tensor power. -/
def powMatrix (n : ℕ) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) ≃ₐ[ℂ]
    Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V)) ℂ :=
  LinearMap.toMatrixAlgEquiv (powBasis V n)

variable (V) in
/-- Series of operators on the tensor power, as matrices of Laurent series. -/
def operatorMatrix (n : ℕ) : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)) →+*
    Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
      (LaurentSeries ℂ) :=
  (HahnSeries.ofPowerSeries ℤ ℂ).mapMatrix.comp (seriesMatrix.comp
    (Hadic.FormalSeries.toPowerSeries.symm.toRingHom.comp
      (PowerSeries.map (powMatrix V n).toAlgHom.toRingHom)))

/-- Entries of `operatorMatrix`. -/
theorem operatorMatrix_apply (S : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)))
    (f h : Fin n → Fin (Module.finrank ℂ V)) :
    operatorMatrix V n S f h = HahnSeries.ofPowerSeries ℤ ℂ
      (PowerSeries.mk fun d => powMatrix V n (coeff d S) f h) := by
  refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
  refine (coeff_seriesMatrix _ d f h).trans ?_
  simp

/-- Entries of the matrix of an operator. -/
theorem powMatrix_apply (T : Module.End ℂ (⨂[ℂ] _ : Fin n, V))
    (f h : Fin n → Fin (Module.finrank ℂ V)) :
    powMatrix V n T f h = (powBasis V n).repr
      (T (PiTensorProduct.tprod ℂ fun i => Module.finBasis ℂ V (h i))) f := by
  rw [powMatrix, LinearMap.toMatrixAlgEquiv_apply]
  simp [powBasis]

/-- An element in one factor acts by its matrix at that site. -/
theorem powMatrix_tensorEnd_single (s : Fin n) (a : UniversalEnvelopingAlgebra ℂ g) :
    powMatrix V n (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)
      (PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra ℂ g) s a)) =
      single s (envelopingMatrix ρ a) := by
  ext f h
  rw [powMatrix_apply, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    tensorEnd_tprod, powBasis, Basis.piTensorProduct_repr_tprod_apply,
    single_eq_permTensor, permTensor_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.Perm.one_apply]
  rcases eq_or_ne i s with rfl | hi
  · rw [Pi.mulSingle_eq_same, Function.update_self, envelopingMatrix, AlgHom.comp_apply]
    exact (LinearMap.toMatrixAlgEquiv_apply _ _ _ _).symm
  · rw [Pi.mulSingle_eq_of_ne hi, Function.update_of_ne hi, map_one, Module.End.one_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

/-- The move of the factors acts by the matrix of the permutation. -/
theorem powMatrix_permEnd (σ : Equiv.Perm (Fin n)) :
    powMatrix V n (permEnd σ) =
      permTensor σ fun _ =>
        (1 : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) := by
  ext f h
  rw [powMatrix_apply, permTensor_apply]
  change (powBasis V n).repr (PiTensorProduct.reindex ℂ (fun _ => V) σ
    (PiTensorProduct.tprod ℂ fun i => Module.finBasis ℂ V (h i))) f = _
  rw [PiTensorProduct.reindex_tprod, powBasis, Basis.piTensorProduct_repr_tprod_apply,
    ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- An element in two neighbouring factors acts by its matrix on the two sites. -/
theorem powMatrix_tensorEnd_pull_pair (i : Fin (n - 1))
    (y : ⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g) :
    powMatrix V n (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)
      (pull ℂ g (BraidRep.pair n i.val) y)) =
      pair (fstSlot i) (sndSlot i) (squareMatrix ρ y) := by
  have hfib : ∀ j : Fin 2, Finset.univ.filter (fun c => BraidRep.pair n i.val c = some j) =
      {if j = 0 then fstSlot i else sndSlot i} := fun j => by
    ext c
    rw [Finset.mem_filter_univ, BraidRep.pair]
    fin_cases j <;> simp [fstSlot, sndSlot, Fin.ext_iff]
    split_ifs <;> simp_all
  let P : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ →ₐ[ℂ]
      Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V)) ℂ :=
    AlgHom.ofLinearMap
      { toFun := pair (fstSlot i) (sndSlot i)
        map_add' := pair_add _ _
        map_smul' := SiteMatrix.pair_smul _ _ }
      pair_one (pair_mul (fstSlot_ne_sndSlot i))
  refine AlgHom.congr_fun (PiTensorProduct.algHom_ext
    (f := (powMatrix V n).toAlgHom.comp ((tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp
      (pull ℂ g (BraidRep.pair n i.val))))
    (g := P.comp (squareMatrix ρ)) fun j => AlgHom.ext fun a => ?_) y
  simp only [AlgHom.comp_apply]
  rw [pull_single, hfib j, lift_legSumOn_singleton, squareMatrix]
  refine (powMatrix_tensorEnd_single ρ _ a).trans ?_
  change _ = pair (fstSlot i) (sndSlot i) (PiTensorProduct.liftCommute _ _ _)
  rw [PiTensorProduct.liftCommute_single]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rw [(legMatrix_apply ρ a a).1, ← single_mul_single_eq_pair (fstSlot_ne_sndSlot i),
      SiteMatrix.single_one, mul_one]
    rfl
  · rw [(legMatrix_apply ρ a a).2, ← single_mul_single_eq_pair (fstSlot_ne_sndSlot i),
      SiteMatrix.single_one, one_mul]
    rfl

/-- A constant series of operators gives the constant matrix. -/
theorem operatorMatrix_C (T : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :
    operatorMatrix V n (PowerSeries.C T) =
      (powMatrix V n T).map ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C) := by
  refine Matrix.ext fun f h => ?_
  rw [operatorMatrix_apply, Matrix.map_apply, RingHom.comp_apply]
  refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
  rw [coeff_mk, coeff_C, coeff_C]
  split_ifs <;> simp

/-- The colours of the factors act by the tensor product of their matrices. -/
theorem operatorMatrix_C_colourEnd (P : Fin n → Module.End ℂ V) :
    operatorMatrix V n (PowerSeries.C (colourEnd P)) = permTensor (1 : Equiv.Perm (Fin n))
      fun s => (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) (P s)).map
        (algebraMap ℂ (LaurentSeries ℂ)) := by
  rw [operatorMatrix_C]
  ext1 f h
  rw [Matrix.map_apply, permTensor_apply, powMatrix_apply, colourEnd, tensorEnd_tprod, powBasis,
    Basis.piTensorProduct_repr_tprod_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply, Equiv.Perm.one_apply, RingHom.comp_apply]
  simp [HahnSeries.algebraMap_apply']

/-- The move of two neighbouring factors is the exchange on their two sites. -/
theorem operatorMatrix_seriesPermU (i : Fin (n - 1)) :
    operatorMatrix V n (seriesPermU (adjSwap n i)).val =
      pair (fstSlot i) (sndSlot i)
        (flipMatrix (Fin (Module.finrank ℂ V)) (LaurentSeries ℂ)) := by
  rw [pair_flipMatrix_eq_permTensor]
  refine (operatorMatrix_C (permEnd (adjSwap n i))).trans ?_
  rw [powMatrix_permEnd]
  refine Matrix.ext fun f h => ?_
  rw [Matrix.map_apply, permTensor_apply, permTensor_apply, map_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- A series in two neighbouring factors acts by its matrix on the two sites. -/
theorem operatorMatrix_seriesPullU_pair (i : Fin (n - 1))
    (R : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ) :
    operatorMatrix V n (seriesEndU (UniversalEnvelopingAlgebra.lift ℂ ρ)
        (seriesPullU ℂ g (BraidRep.pair n i.val) R)).val =
      pair (fstSlot i) (sndSlot i) (laurentMatrix (Hadic.FormalSeries.map (squareMatrix ρ)
        (Hadic.FormalSeries.toPowerSeries.symm R.val))) := by
  refine Matrix.ext fun f h => ?_
  rw [operatorMatrix_apply, pair_apply, laurentMatrix_eq, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  have key : ∀ d, powMatrix V n (coeff d (seriesEndU (UniversalEnvelopingAlgebra.lift ℂ ρ)
      (seriesPullU ℂ g (BraidRep.pair n i.val) R)).val) f h =
        pair (fstSlot i) (sndSlot i) (squareMatrix ρ (coeff d R.val)) f h := fun d => by
    rw [← powMatrix_tensorEnd_pull_pair]
    simp [seriesEndU]
  split_ifs with hc
  · refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
    rw [coeff_mk, key, pair_apply, if_pos hc, coeff_seriesMatrix,
      Hadic.FormalSeries.toPowerSeries_map, coeff_map, RingEquiv.apply_symm_apply]
    rfl
  · rw [← map_zero (HahnSeries.ofPowerSeries ℤ ℂ)]
    refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
    rw [coeff_mk, key, pair_apply, if_neg hc, map_zero]

/-- A series in one factor acts by its matrix at that site. -/
theorem operatorMatrix_seriesPullU_only (m : Fin n)
    (x : (PowerSeries (⨂[ℂ] (_ : Fin 1), UniversalEnvelopingAlgebra ℂ g))ˣ) :
    operatorMatrix V n (PowerSeries.map
        (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
        (seriesPullU ℂ g (only n m.val) x).val) =
      single m (laurentMatrix (Hadic.FormalSeries.map (envelopingMatrix ρ)
        (Hadic.FormalSeries.toPowerSeries.symm
          (PowerSeries.map (oneLeg ℂ g).toRingHom x.val)))) := by
  have hpull : ∀ z : ⨂[ℂ] (_ : Fin 1), UniversalEnvelopingAlgebra ℂ g,
      pull ℂ g (only n m.val) z = PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra ℂ g) m (oneLeg ℂ g z) := fun z => by
    refine AlgHom.congr_fun (PiTensorProduct.algHom_ext
      (f := pull ℂ g (only n m.val))
      (g := (PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra ℂ g) m).comp (oneLeg ℂ g))
      fun j => AlgHom.ext fun a => ?_) z
    rw [Fin.fin_one_eq_zero j]
    simp only [AlgHom.comp_apply]
    rw [oneLeg_single, pull_single, show Finset.univ.filter
        (fun c => only n m.val c = some (0 : Fin 1)) = {m} from by
          ext c; simp [only, Fin.ext_iff], lift_legSumOn_singleton]
  refine Matrix.ext fun f h => ?_
  rw [operatorMatrix_apply, single_apply, laurentMatrix_eq, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  have key : ∀ d, powMatrix V n (coeff d (PowerSeries.map
      (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
      (seriesPullU ℂ g (only n m.val) x).val)) f h =
        single m (envelopingMatrix ρ (oneLeg ℂ g (coeff d x.val))) f h := fun d => by
    rw [← powMatrix_tensorEnd_single, ← hpull]
    simp
  split_ifs with hc
  · refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
    rw [coeff_mk, key, single_apply, if_pos hc, coeff_seriesMatrix,
      Hadic.FormalSeries.toPowerSeries_map, coeff_map, RingEquiv.apply_symm_apply, coeff_map]
    rfl
  · rw [← map_zero (HahnSeries.ofPowerSeries ℤ ℂ)]
    refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
    rw [coeff_mk, key, single_apply, if_neg hc, map_zero]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {t : ℂ⟦X⟧}
  (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))

omit [Fintype I] [DecidableEq I] in
/-- The copies of an element in all factors act by the tensor power of its matrix. -/
theorem operatorMatrix_copiesProd (u : UhB ℂ C t)
    (x : (PowerSeries (⨂[ℂ] (_ : Fin 1), UniversalEnvelopingAlgebra ℂ g))ˣ)
    (hu : PowerSeries.map (oneLeg ℂ g).toRingHom x.val =
      Hadic.FormalSeries.toPowerSeries (ψ u)) :
    operatorMatrix V n (PowerSeries.map
        (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
        (copiesProd ℂ g x n n).val) =
      IsLinkValue.powOp (actionMatrix ρ ψ u) := by
  have h : ∀ m ≤ n, operatorMatrix V n (PowerSeries.map
      (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom (copiesProd ℂ g x n m).val) =
      permTensor (1 : Equiv.Perm (Fin n))
        (fun j => if j.val < m then actionMatrix ρ ψ u else 1) := by
    intro m hm
    induction m with
    | zero =>
      rw [copiesProd, Units.val_one, map_one, map_one, ← permTensor_one]
      simp
    | succ m ih =>
      rw [copiesProd, Units.val_mul, map_mul, map_mul, ih (by omega),
        operatorMatrix_seriesPullU_only ρ ⟨m, hm⟩, hu, RingEquiv.symm_apply_apply,
        single_eq_permTensor, permTensor_mul, one_mul]
      congr 1
      funext j
      rcases eq_or_ne j ⟨m, hm⟩ with rfl | hj
      · simp [actionMatrix]
      · have hj' : j.val ≠ m := fun h => hj (Fin.ext h)
        rw [Equiv.Perm.one_apply, Function.update_of_ne hj, mul_one]
        exact if_congr (by omega) rfl rfl
  rw [h n le_rfl]
  ext f g'
  simp [permTensor_apply, IsLinkValue.powOp]

omit [Fintype I] [DecidableEq I] in
/-- The operators along a braid act by the operator of its word for the braiding matrix; the
first letter of the word acts first. -/
theorem operatorMatrix_mk (R0 : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t))
    (R : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ)
    (hR : R.val = Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare ℂ (UniversalEnvelopingAlgebra ℂ g)
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom R0)))
    (O : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)))ˣ)
    (hO : ∀ i, O (σ i) = seriesPermU (adjSwap n i) *
      seriesEndU (UniversalEnvelopingAlgebra.lift ℂ ρ)
        (seriesPullU ℂ g (BraidRep.pair n i.val) R))
    (w : List (Fin (n - 1) × Bool)) :
    operatorMatrix V n (O (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).val =
      IsLinkValue.wordOp (braidingMatrix ρ ψ R0) w := by
  set c := braidingMatrix ρ ψ R0 with hc
  set L := laurentMatrix (Hadic.FormalSeries.map (squareMatrix ρ)
    (Hadic.FormalSeries.toPowerSeries.symm R.val)) with hL
  have hcL : c = flipMatrix (Fin (Module.finrank ℂ V)) (LaurentSeries ℂ) * L := by
    rw [hc, braidingMatrix, pairMatrix_eq_map_tensorSquare, hL, hR, RingEquiv.symm_apply_apply]
    ext p q
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single p.swap]
    · simp [flipMatrix_apply]
    · intro r _ hr
      rw [flipMatrix_apply, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      exact hr (Prod.ext h2.symm h1.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  have hu : IsUnit c := by
    rw [hcL]
    refine IsUnit.mul (IsUnit.of_mul_eq_one _ flipMatrix_mul_self) ?_
    rw [hL, laurentMatrix_eq]
    exact (((R.isUnit.map Hadic.FormalSeries.toPowerSeries.symm).map
      (Hadic.FormalSeries.map (squareMatrix ρ))).map seriesMatrix).map
        (HahnSeries.ofPowerSeries ℤ ℂ).mapMatrix
  let Ψ : Braid.BraidGroup n →*
      (Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
        (LaurentSeries ℂ))ˣ :=
    (Units.map (operatorMatrix V n).toMonoidHom).comp O
  refine val_mk_reverse_eq_wordOp Ψ hu (fun i => ?_) w
  show operatorMatrix V n (O (σ i)).val = _
  rw [hO, Units.val_mul, map_mul, operatorMatrix_seriesPermU,
    operatorMatrix_seriesPullU_pair, ← pair_mul (fstSlot_ne_sndSlot i), ← hL, ← hcL,
    siteOp_eq_pair]

omit [Fintype I] [DecidableEq I] in
/-- **The trace of the operator of a braid is the trace of the matrices of its word**,
also against a fixed operator `Q`. -/
theorem ofPowerSeries_trace_mul_eq_trace_powOp_mul_wordOp (u : UhB ℂ C t)
    (x : (PowerSeries (⨂[ℂ] (_ : Fin 1), UniversalEnvelopingAlgebra ℂ g))ˣ)
    (hu : PowerSeries.map (oneLeg ℂ g).toRingHom x.val =
      Hadic.FormalSeries.toPowerSeries (ψ u))
    (R0 : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t))
    (R : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ)
    (hR : R.val = Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare ℂ (UniversalEnvelopingAlgebra ℂ g)
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom R0)))
    (O : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)))ˣ)
    (hO : ∀ i, O (σ i) = seriesPermU (adjSwap n i) *
      seriesEndU (UniversalEnvelopingAlgebra.lift ℂ ρ)
        (seriesPullU ℂ g (BraidRep.pair n i.val) R))
    (w : List (Fin (n - 1) × Bool)) (Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mapCoeffs
        (LinearMap.trace ℂ (⨂[ℂ] _ : Fin n, V))
        (PowerSeries.C Q *
          (PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
            (copiesProd ℂ g x n n).val *
          (O (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).val))) =
      (operatorMatrix V n (PowerSeries.C Q) * (IsLinkValue.powOp (actionMatrix ρ ψ u) *
        IsLinkValue.wordOp (braidingMatrix ρ ψ R0) w :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ))).trace := by
  rw [← operatorMatrix_copiesProd ρ ψ u x hu, ← operatorMatrix_mk ρ ψ R0 R hR O hO w,
    ← map_mul, ← map_mul]
  generalize PowerSeries.C Q * _ = S
  simp only [Matrix.trace, Matrix.diag_apply, operatorMatrix_apply, ← map_sum]
  refine congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun d => ?_)
  rw [map_sum]
  simp only [coeff_mk, PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact LinearMap.trace_eq_matrix_trace ℂ (powBasis V n) _

end IsKillingWordValue

end QuantumInvariant

end
