import Canon.Lemmas.Soergel.Singular.Hochschild.Generators
import Canon.Lemmas.Soergel.Singular.Hochschild.KoszulExact
import Canon.Lemmas.Soergel.Singular.Hochschild.Resolution
import Canon.Soergel.Singular.Hochschild
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Two resolutions of `R` over `R ⊗ R^P`

Let `A` be the polynomial ring in the variables of `R` and those of `R^μ`, the latter standing
for the generators of the polynomials symmetric in blocks. The Koszul complex on `A` of the
differences of these generators and the Koszul complex on `R ⊗ R` of the differences of the
variables of `R` are both free and exact over `R`, so they are homotopy equivalent by maps of
degree zero.

## Main results

* `Soergel.exists_blockKoszul_homotopyEquiv`: the homotopy equivalence.
-/

noncomputable section

namespace Soergel

open Singular MvPolynomial

variable {k : Type} [CommRing k] {N n : ℕ}

variable (k) in
/-- The ring `R ⊗ k[u]`, `u` the variables of `R^μ`. -/
abbrev MixedRing (N : ℕ) {n : ℕ} (μ : Fin n → ℕ) : Type :=
  MvPolynomial (Fin N ⊕ ColourVar μ) k

variable (k) in
/-- The grading of the ring `R ⊗ k[u]`. -/
def mixedPiece (N : ℕ) (μ : Fin n → ℕ) (a : ℤ) : Submodule k (MixedRing k N μ) :=
  weightedHomogeneousSubmodule k (Sum.elim (fun _ => (2 : ℤ)) (colourWeight μ)) a

theorem isInternal_mixedPiece (μ : Fin n → ℕ) : DirectSum.IsInternal (mixedPiece k N μ) :=
  (weightedDecomposition k _).isInternal


/-- The ring `R ⊗ R` as an algebra over `R ⊗ k[u]` through the generators on the right. -/
@[nolint unusedArguments]
def DoubleRing (k : Type) [CommRing k] {N n : ℕ} (_ : Fin N → Fin n) (_ : Fin n → ℕ) : Type :=
  MvPolynomial (Fin N ⊕ Fin N) k
deriving CommRing, Algebra k


/-- The ring `R` as an algebra over `R ⊗ k[u]` through the diagonal. -/
@[nolint unusedArguments]
def DiagonalRing (k : Type) [CommRing k] {N n : ℕ} (_ : Fin N → Fin n) (_ : Fin n → ℕ) : Type :=
  MvPolynomial (Fin N) k
deriving CommRing, Algebra k

variable (c : Fin N → Fin n) (μ : Fin n → ℕ)

variable (k) in
/-- The map `R ⊗ k[u] → R ⊗ R`. -/
def mixedToDouble : MixedRing k N μ →ₐ[k] MvPolynomial (Fin N ⊕ Fin N) k :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) fun x => rename Sum.inr (blockVar k c μ x))

variable (k) in
/-- The map `R ⊗ k[u] → R`. -/
def mixedToDiagonal : MixedRing k N μ →ₐ[k] MvPolynomial (Fin N) k :=
  aeval (Sum.elim X (blockVar k c μ))

instance : Algebra (MixedRing k N μ) (DoubleRing k c μ) := (mixedToDouble k c μ).toRingHom.toAlgebra

instance : Algebra (MixedRing k N μ) (DiagonalRing k c μ) :=
  (mixedToDiagonal k c μ).toRingHom.toAlgebra

instance : IsScalarTower k (MixedRing k N μ) (DoubleRing k c μ) :=
  IsScalarTower.of_algebraMap_eq fun r => ((mixedToDouble k c μ).commutes r).symm

instance : IsScalarTower k (MixedRing k N μ) (DiagonalRing k c μ) :=
  IsScalarTower.of_algebraMap_eq fun r => ((mixedToDiagonal k c μ).commutes r).symm

variable {μ} (hc : HasIntervalFibres c)
variable (hμ : ∀ s, (Finset.univ.filter fun p => c p = s).card = μ s)

/-- Renaming is substitution of variables. -/
theorem rename_eq_aeval {σ τ : Type} (f : σ → τ) :
    (rename f : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) = aeval (X ∘ f) :=
  algHom_ext fun i => by simp

/-- Renaming into the second summand gives constants of the iterated ring. -/
theorem sumAlgEquiv_rename_inr {σ τ : Type} (g : MvPolynomial τ k) :
    sumAlgEquiv k σ τ (rename Sum.inr g) = C g :=
  AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr k σ τ) g

include hμ in
theorem mixedToDouble_mem {a : ℤ} {f : MixedRing k N μ} (hf : f ∈ mixedPiece k N μ a) :
    mixedToDouble k c μ f ∈
      weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) a := by
  have : SetLike.GradedMonoid
      (weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ))) :=
    WeightedHomogeneousSubmodule.gradedMonoid
  refine Singular.aeval_mem (fun s => ?_) hf
  rcases s with i | x
  · exact isWeightedHomogeneous_X k _ _
  · rw [Sum.elim_inr, Sum.elim_inr, rename_eq_aeval]
    exact Singular.aeval_mem (fun i => isWeightedHomogeneous_X k _ _)
      (blockVar_mem_polyPiece c hμ x)

section Basis

variable [IsDomain k]

omit [IsDomain k] in
theorem sumAlgEquiv_mixedToDouble (a : MixedRing k N μ) :
    sumAlgEquiv k (Fin N) (Fin N) (mixedToDouble k c μ a) =
      MvPolynomial.map (aeval (R := k) (blockVar k c μ)).toRingHom
        (sumAlgEquiv k (Fin N) (ColourVar μ) a) := by
  have h : (sumAlgEquiv k (Fin N) (Fin N)).toAlgHom.toRingHom.comp
      (mixedToDouble k c μ).toRingHom = (MvPolynomial.map (aeval (R := k)
        (blockVar k c μ)).toRingHom).comp
          (sumAlgEquiv k (Fin N) (ColourVar μ)).toAlgHom.toRingHom := by
    refine ringHom_ext (fun r => ?_) fun s => ?_
    · simp [mixedToDouble]
    · rcases s with i | x
      · simp [mixedToDouble]
      · simp [mixedToDouble, sumAlgEquiv_rename_inr]
  exact RingHom.congr_fun h a

include hμ in
theorem linearIndependent_double :
    LinearIndependent (MixedRing k N μ) fun e : blockExponents c =>
      (show DoubleRing k c μ from rename Sum.inr (monomialOf e.1)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg e => ?_
  have h := congrArg (sumAlgEquiv k (Fin N) (Fin N)) hg
  change sumAlgEquiv k (Fin N) (Fin N)
    (∑ e : blockExponents c, mixedToDouble k c μ (g e) * rename Sum.inr (monomialOf e.1)) =
      sumAlgEquiv k (Fin N) (Fin N) 0 at h
  simp only [map_sum, map_mul, map_zero, sumAlgEquiv_rename_inr, sumAlgEquiv_mixedToDouble] at h
  refine (sumAlgEquiv k (Fin N) (ColourVar μ)).injective ?_
  rw [map_zero]
  ext α : 1
  rw [coeff_zero]
  apply aeval_blockVar_injective c hμ
  rw [map_zero]
  have hα := congrArg (coeff α) h
  have hmulC : ∀ (q : MvPolynomial (Fin N) (MvPolynomial (Fin N) k)) (m : MvPolynomial (Fin N) k),
      coeff α (q * C m) = coeff α q * m := fun q m => by rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [coeff_sum, hmulC, coeff_map, coeff_zero] at hα
  classical
  have := eq_zero_of_sum_mul_monomialOf_eq_zero (k := k) c
    (fun e => if he : e ∈ blockExponents c then
      aeval (blockVar k c μ) (coeff α (sumAlgEquiv k (Fin N) (ColourVar μ) (g ⟨e, he⟩))) else 0)
    (fun e he => by
      rw [dif_pos he]
      refine Algebra.adjoin_le (S := blockInvariants k c)
        (Set.range_subset_iff.2 (blockVar_mem_blockInvariants c (μ := μ))) ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact AlgHom.mem_range_self _ _)
    (by
      rw [← Finset.sum_coe_sort]
      simpa using hα) e.1 e.2
  rwa [dif_pos e.2] at this

include hc hμ in
theorem span_double :
    ⊤ ≤ Submodule.span (MixedRing k N μ) (Set.range fun e : blockExponents c =>
      (show DoubleRing k c μ from rename Sum.inr (monomialOf e.1))) := by
  intro p _
  obtain ⟨q, rfl⟩ := (sumAlgEquiv k (Fin N) (Fin N)).symm.surjective p
  induction q using MvPolynomial.induction_on with
  | C g =>
    obtain ⟨a, ha, hg⟩ := exists_eq_sum_blockExponents hc g
    choose! b hb using fun e he => exists_aeval_blockVar_eq c hμ (ha e he)
    have hval : (sumAlgEquiv k (Fin N) (Fin N)).symm (C g) =
        ∑ e : blockExponents c, mixedToDouble k c μ (rename Sum.inr (b e.1)) *
          rename Sum.inr (monomialOf e.1) := by
      rw [Finset.sum_coe_sort (blockExponents c) fun e =>
        mixedToDouble k c μ (rename Sum.inr (b e)) * rename Sum.inr (monomialOf e)]
      have hC : ∀ f : MvPolynomial (Fin N) k,
          (sumAlgEquiv k (Fin N) (Fin N)).symm (C f) = rename Sum.inr f := fun f => by
        rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_rename_inr]
      rw [hC, hg, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul]
      congr 1
      have hcomp : (mixedToDouble k c μ).comp (rename Sum.inr) =
          (rename Sum.inr).comp (aeval (blockVar k c μ)) :=
        algHom_ext fun x => by simp [mixedToDouble]
      rw [← hb e he]
      exact (AlgHom.congr_fun hcomp _).symm
    rw [hval]
    exact Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ (rename Sum.inr (b e.1)) (Submodule.subset_span ⟨e, rfl⟩)
  | add q q' hq hq' => rw [map_add]; exact add_mem (hq Submodule.mem_top) (hq' Submodule.mem_top)
  | mul_X q i hq =>
    rw [map_mul]
    have : ((sumAlgEquiv k (Fin N) (Fin N)).symm (X i) : MvPolynomial (Fin N ⊕ Fin N) k) =
        mixedToDouble k c μ (X (Sum.inl i)) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [mixedToDouble]
    rw [this, mul_comm]
    exact Submodule.smul_mem _ (X (Sum.inl i)) (hq Submodule.mem_top)

variable (k) in
/-- The staircase basis of `R ⊗ R` over `R ⊗ k[u]`. -/
def doubleBasis : Module.Basis (blockExponents c) (MixedRing k N μ) (DoubleRing k c μ) :=
  Module.Basis.mk (linearIndependent_double c hμ) (span_double c hc hμ)

theorem doubleBasis_apply (e : blockExponents c) :
    doubleBasis k c hc hμ e = (show DoubleRing k c μ from rename Sum.inr (monomialOf e.1)) :=
  Module.Basis.mk_apply _ _ e

end Basis

variable (k μ) in
/-- The grading of `R ⊗ R`. -/
def doublePiece (a : ℤ) : Submodule k (DoubleRing k c μ) :=
  weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) a

variable (k μ) in
/-- The difference of the two copies of a variable. -/
def doubleTheta (i : Fin N) : DoubleRing k c μ :=
  (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) k)

variable (k) in
/-- The difference of a generator of the symmetric polynomials and its variable. -/
def mixedTheta (t : Fin (∑ s, μ s)) : MixedRing k N μ :=
  rename Sum.inl (blockVar k c μ (colourVarAt μ t)) - X (Sum.inr (colourVarAt μ t))

variable (k μ) in
/-- The augmentation of `R ⊗ R`. -/
def doubleAug : DoubleRing k c μ →ₗ[MixedRing k N μ] DiagonalRing k c μ where
  toFun p := aeval (Sum.elim X X) (show MvPolynomial (Fin N ⊕ Fin N) k from p)
  map_add' := map_add _
  map_smul' a p := by
    have hcomp : (aeval (Sum.elim X X) : MvPolynomial (Fin N ⊕ Fin N) k →ₐ[k] _).comp
        (mixedToDouble k c μ) = mixedToDiagonal k c μ := by
      refine algHom_ext fun s => ?_
      rcases s with i | x
      · simp [mixedToDouble, mixedToDiagonal]
      · simp only [mixedToDouble, mixedToDiagonal, AlgHom.comp_apply, aeval_X, Sum.elim_inr,
          aeval_rename, Sum.elim_comp_inr]
        exact aeval_X_left_apply _
    change aeval (Sum.elim X X) (mixedToDouble k c μ a *
      (show MvPolynomial (Fin N ⊕ Fin N) k from p)) = mixedToDiagonal k c μ a * _
    rw [map_mul, ← hcomp]
    rfl

include hμ in
theorem smul_mem_doublePiece (p q : ℤ) (a : MixedRing k N μ) (v : DoubleRing k c μ)
    (ha : a ∈ mixedPiece k N μ p) (hv : v ∈ doublePiece k c μ q) :
    a • v ∈ doublePiece k c μ (p + q) := by
  let v' : MvPolynomial (Fin N ⊕ Fin N) k := v
  change mixedToDouble k c μ a * v' ∈
    weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) (p + q)
  exact IsWeightedHomogeneous.mul (mixedToDouble_mem c hμ ha) hv

theorem doubleTheta_mul_mem (i : Fin N) (q : ℤ) (v : DoubleRing k c μ)
    (hv : v ∈ doublePiece k c μ q) : doubleTheta k c μ i * v ∈ doublePiece k c μ (q + 2) := by
  let v' : MvPolynomial (Fin N ⊕ Fin N) k := v
  change (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) k) * v' ∈
    weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) (q + 2)
  rw [add_comm]
  exact IsWeightedHomogeneous.mul ((weightedHomogeneousSubmodule k _ 2).sub_mem
    (isWeightedHomogeneous_X k _ _) (isWeightedHomogeneous_X k _ _)) hv

theorem rename_inr_mem_doublePiece {q : ℤ} {f : MvPolynomial (Fin N) k}
    (hf : f ∈ polyPiece k N q) :
    (show DoubleRing k c μ from rename Sum.inr f) ∈ doublePiece k c μ q := by
  change rename Sum.inr f ∈ weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) q
  have : SetLike.GradedMonoid
      (weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ))) :=
    WeightedHomogeneousSubmodule.gradedMonoid
  rw [rename_eq_aeval]
  exact Singular.aeval_mem (fun i => isWeightedHomogeneous_X k _ _) hf

theorem doubleAug_theta (i : Fin N) (v : DoubleRing k c μ) :
    doubleAug k c μ (doubleTheta k c μ i * v) = 0 := by
  let v' : MvPolynomial (Fin N ⊕ Fin N) k := v
  change aeval (Sum.elim X X)
      ((X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) k) * v') =
    (0 : MvPolynomial (Fin N) k)
  simp

variable [IsDomain k]

variable (k) in
/-- The Koszul complex of the differences of the variables on `R ⊗ R`. -/
def doubleModel : KoszulModel (mixedPiece k N μ) (DiagonalRing k c μ) where
  n := N
  V := DoubleRing k c μ
  P := doublePiece k c μ
  isInternal := (weightedDecomposition k _).isInternal
  smul_mem := smul_mem_doublePiece c hμ
  θ i := LinearMap.mulLeft _ (doubleTheta k c μ i)
  w _ := 2
  θ_mem := doubleTheta_mul_mem c
  θ_comm i j := LinearMap.ext fun v => mul_left_comm _ _ v
  B := blockExponents c
  basis := doubleBasis k c hc hμ
  deg e := 2 * ∑ b, (e.1 b : ℤ)
  basis_mem e := by
    rw [doubleBasis_apply]
    exact rename_inr_mem_doublePiece c (monomialOf_mem_polyPiece e.1)
  aug := doubleAug k c μ
  aug_θ := doubleAug_theta c

variable (k) in
/-- The Koszul complex of the differences of the generators on `R ⊗ k[u]`. -/
def mixedModel : KoszulModel (mixedPiece k N μ) (DiagonalRing k c μ) where
  n := ∑ s, μ s
  V := MixedRing k N μ
  P := mixedPiece k N μ
  isInternal := isInternal_mixedPiece μ
  smul_mem _ _ a v ha hv := IsWeightedHomogeneous.mul ha hv
  θ t := LinearMap.mulLeft _ (mixedTheta k c t)
  w t := colourWeight μ (colourVarAt μ t)
  θ_mem t q v hv := by
    rw [add_comm]
    refine IsWeightedHomogeneous.mul ?_ hv
    have : SetLike.GradedMonoid (mixedPiece k N μ) := WeightedHomogeneousSubmodule.gradedMonoid
    refine (mixedPiece k N μ _).sub_mem ?_ (isWeightedHomogeneous_X k _ _)
    rw [rename_eq_aeval]
    exact Singular.aeval_mem (fun i => isWeightedHomogeneous_X k _ _)
      (blockVar_mem_polyPiece c hμ _)
  θ_comm i j := LinearMap.ext fun v => mul_left_comm _ _ v
  B := Unit
  basis := Module.Basis.singleton Unit (MixedRing k N μ)
  deg _ := 0
  basis_mem _ := by
    rw [Module.Basis.singleton_apply]
    exact isWeightedHomogeneous_one k _
  aug := Algebra.linearMap _ _
  aug_θ t v := by
    change mixedToDiagonal k c μ (mixedTheta k c t * v) = 0
    rw [map_mul, mixedTheta, map_sub, mixedToDiagonal, aeval_X, aeval_rename, Sum.elim_comp_inl,
      Sum.elim_inr, aeval_X_left_apply, sub_self, zero_mul]

/-- The Koszul complex on `R ⊗ R` is exact over `R`. -/
theorem exact_doubleModel : (doubleModel k c hc hμ).Exact := by
  intro f hf ha
  let f' : Finset (Fin N) → MvPolynomial (Fin N ⊕ Fin N) k := f
  let φ : MvPolynomial (Fin N ⊕ Fin N) k ≃ₐ[k] MvPolynomial (Fin N ⊕ Fin N) k :=
    AlgEquiv.ofAlgHom
      (aeval (Sum.elim (fun i => X (Sum.inl i) - X (Sum.inr i)) fun i => X (Sum.inr i)))
      (aeval (Sum.elim (fun i => X (Sum.inl i) + X (Sum.inr i)) fun i => X (Sum.inr i)))
      (algHom_ext fun s => by rcases s with i | i <;> simp)
      (algHom_ext fun s => by rcases s with i | i <;> simp)
  have h0 : f' ∅ ∈ Ideal.span (Set.range fun i : Fin N =>
      (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) k)) := by
    have h := sub_mem_of_X_sub_mem ((rename Sum.inl).comp (aeval (Sum.elim X X)))
      (Ideal.span (Set.range fun i : Fin N =>
        (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) k)))
      (fun s => by
        rcases s with i | i
        · simp
        · rw [show (X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) k) -
              ((rename Sum.inl).comp (aeval (Sum.elim X X))) (X (Sum.inr i)) =
              -(X (Sum.inl i) - X (Sum.inr i)) by simp]
          exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)) (f' ∅)
    have hz : aeval (Sum.elim X X) (f' ∅) = (0 : MvPolynomial (Fin N) k) := ha
    rwa [AlgHom.comp_apply, hz, map_zero, sub_zero] at h
  obtain ⟨g, hg⟩ := exists_koszulDiff_mulLeft_eq Sum.inl_injective φ
    (h := fun i => X (Sum.inl i) - X (Sum.inr i)) (fun i => by simp [φ]) (f := f') hf h0
  exact ⟨g, hg⟩

omit [IsDomain k] in
/-- The Koszul complex on `R ⊗ k[u]` is exact over `R`. -/
theorem exact_mixedModel : (mixedModel k c hμ).Exact := by
  intro f hf ha
  let ψ : MixedRing k N μ →ₐ[k] MixedRing k N μ :=
    aeval (Sum.elim (fun i => X (Sum.inl i)) fun x =>
      rename Sum.inl (blockVar k c μ x) - X (Sum.inr x))
  have hψ : ψ.comp ψ = AlgHom.id k _ := algHom_ext fun s => by
    rcases s with i | x
    · simp [ψ]
    · have hfix : ∀ g : MvPolynomial (Fin N) k, ψ (rename Sum.inl g) = rename Sum.inl g :=
        fun g => by
          rw [aeval_rename]
          exact (AlgHom.congr_fun (rename_eq_aeval (k := k) Sum.inl) g).symm
      simp [ψ] at hfix ⊢
      simp [hfix]
  let φ : MixedRing k N μ ≃ₐ[k] MixedRing k N μ := AlgEquiv.ofAlgHom ψ ψ hψ hψ
  let f' : Finset (Fin (∑ s, μ s)) → MixedRing k N μ := f
  have h0 : f' ∅ ∈ Ideal.span (Set.range (mixedTheta k c)) := by
    have h := sub_mem_of_X_sub_mem ((rename Sum.inl).comp (mixedToDiagonal k c μ))
      (Ideal.span (Set.range (mixedTheta k c))) (fun s => by
        rcases s with i | x
        · simp [mixedToDiagonal]
        · obtain ⟨t, rfl⟩ : ∃ t, colourVarAt μ t = x := finSigmaFinEquiv.symm.surjective x
          rw [show (X (Sum.inr (colourVarAt μ t)) : MixedRing k N μ) -
              ((rename Sum.inl).comp (mixedToDiagonal k c μ)) (X (Sum.inr (colourVarAt μ t))) =
              -mixedTheta k c t by simp [mixedToDiagonal, mixedTheta]]
          exact neg_mem (Ideal.subset_span ⟨t, rfl⟩)) (f' ∅)
    have hz : mixedToDiagonal k c μ (f' ∅) = (0 : MvPolynomial (Fin N) k) := ha
    rwa [AlgHom.comp_apply, hz, map_zero, sub_zero] at h
  obtain ⟨g, hg⟩ := exists_koszulDiff_mulLeft_eq
    (Sum.inr_injective.comp finSigmaFinEquiv.symm.injective) φ
    (h := mixedTheta k c) (fun t => by simp [φ, ψ, mixedTheta, colourVarAt]) (f := f') hf h0
  exact ⟨g, hg⟩

/-- **The two resolutions are homotopy equivalent by maps of degree zero.** -/
theorem exists_blockKoszul_homotopyEquiv :
    ∃ (F : (mixedModel k c hμ).Chains →ₗ[MixedRing k N μ] (doubleModel k c hc hμ).Chains)
      (F' : (doubleModel k c hc hμ).Chains →ₗ[MixedRing k N μ] (mixedModel k c hμ).Chains)
      (H : (mixedModel k c hμ).Chains →ₗ[MixedRing k N μ] (mixedModel k c hμ).Chains)
      (H' : (doubleModel k c hc hμ).Chains →ₗ[MixedRing k N μ] (doubleModel k c hc hμ).Chains),
      (∀ f, F ((mixedModel k c hμ).d f) = (doubleModel k c hc hμ).d (F f)) ∧
      (∀ f, F' ((doubleModel k c hc hμ).d f) = (mixedModel k c hμ).d (F' f)) ∧
      (∀ l j f, f ∈ (mixedModel k c hμ).piece l j → F f ∈ (doubleModel k c hc hμ).piece l j) ∧
      (∀ l j f, f ∈ (doubleModel k c hc hμ).piece l j → F' f ∈ (mixedModel k c hμ).piece l j) ∧
      (∀ l j f, f ∈ (mixedModel k c hμ).piece l j →
        H f ∈ (mixedModel k c hμ).piece (l + 1) j) ∧
      (∀ l j f, f ∈ (doubleModel k c hc hμ).piece l j →
        H' f ∈ (doubleModel k c hc hμ).piece (l + 1) j) ∧
      F' ∘ₗ F - LinearMap.id =
        (mixedModel k c hμ).d ∘ₗ H + H ∘ₗ (mixedModel k c hμ).d ∧
      F ∘ₗ F' - LinearMap.id =
        (doubleModel k c hc hμ).d ∘ₗ H' + H' ∘ₗ (doubleModel k c hc hμ).d := by
  refine KoszulModel.exists_homotopyEquiv (isInternal_mixedPiece μ) (exact_mixedModel c hμ)
    (exact_doubleModel c hc hμ) (fun _ => ⟨(1 : DoubleRing k c μ), ?_, ?_⟩)
    fun (e : blockExponents c) => ⟨(rename Sum.inl (monomialOf e.1) : MixedRing k N μ), ?_, ?_⟩
  · exact isWeightedHomogeneous_one k _
  · change aeval (Sum.elim X X) (1 : MvPolynomial (Fin N ⊕ Fin N) k) =
      mixedToDiagonal k c μ (Module.Basis.singleton Unit (MixedRing k N μ) ())
    rw [Module.Basis.singleton_apply, map_one, map_one]
  · have : SetLike.GradedMonoid (mixedPiece k N μ) := WeightedHomogeneousSubmodule.gradedMonoid
    change rename Sum.inl (monomialOf e.1) ∈ mixedPiece k N μ (2 * ∑ b, (e.1 b : ℤ))
    rw [rename_eq_aeval]
    exact Singular.aeval_mem (fun i => isWeightedHomogeneous_X k _ _)
      (monomialOf_mem_polyPiece e.1)
  · change mixedToDiagonal k c μ (rename Sum.inl (monomialOf e.1)) =
      doubleAug k c μ (doubleBasis k c hc hμ e)
    rw [doubleBasis_apply, mixedToDiagonal, aeval_rename, Sum.elim_comp_inl]
    exact ((aeval_rename ..).trans (by rw [Sum.elim_comp_inr])).symm

end Soergel
