import Canon.Lemmas.OblomkovRozansky.FreeHilbertProjection
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The functions on the first rows

Over an open of a suffix-closed word tuple the polynomial ring in the entries of the first row is
the polynomial ring in `m` translation coordinates and the homogeneous coordinates of the fibre
(`fibreAlgEquiv`).  The homogeneous coordinates go to those of the universal first row
(`fibreAlgEquiv_X_inr`), hence up to a unit to the minors of the extended words, and the derivation
of translation by the `j`-th basis vector becomes the partial derivative by the `j`-th translation
coordinate (`fibreAlgEquiv_pderiv`).
-/

open Matrix MvPolynomial

namespace OblomkovRozansky

section Subst

variable {R : Type*} [CommRing R] {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]

/-- Substitution of the linear forms of a linear map between coordinate spaces. -/
noncomputable def linearSubst (L : (σ → R) →ₗ[R] τ → R) :
    MvPolynomial τ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun t => ∑ s, C (L (Pi.single s 1) t) * X s

/-- A coordinate goes to its linear form. -/
theorem linearSubst_X (L : (σ → R) →ₗ[R] τ → R) (t : τ) :
    linearSubst L (X t) = ∑ s, C (L (Pi.single s 1) t) * X s :=
  MvPolynomial.aeval_X _ t

/-- Substitution reverses composition. -/
theorem linearSubst_comp [Fintype τ] [DecidableEq τ] (L : (σ → R) →ₗ[R] τ → R)
    (L' : (τ → R) →ₗ[R] υ → R) :
    (linearSubst L).comp (linearSubst L') = linearSubst (L'.comp L) := by
  refine MvPolynomial.algHom_ext fun u => ?_
  have hexp : ∀ x : τ → R, L' x u = ∑ t, x t * L' (Pi.single t 1) u := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum, Finset.sum_apply]
  simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul,
    MvPolynomial.algHom_C, Finset.mul_sum, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hexp (L (Pi.single s 1)), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, MvPolynomial.algebraMap_eq, ← mul_assoc, mul_comm (C (L' _ u))]

/-- Substitution of the identity. -/
theorem linearSubst_id : linearSubst (LinearMap.id : (σ → R) →ₗ[R] σ → R) = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun t => ?_
  simp [linearSubst_X, Pi.single_apply]

/-- Substitution of linear forms keeps the degree, the weight of the torus scaling the first
row. -/
theorem isHomogeneous_linearSubst (L : (σ → R) →ₗ[R] τ → R) {p : MvPolynomial τ R} {d : ℕ}
    (hp : p.IsHomogeneous d) : (linearSubst L p).IsHomogeneous d := by
  have h := hp.aeval (S := R) (fun t => ∑ s, C (L (Pi.single s 1) t) * X s) (n := 1)
    fun t => IsHomogeneous.sum _ _ _ fun s _ => by
      simpa using (isHomogeneous_C σ (L (Pi.single s 1) t)).mul (isHomogeneous_X R s)
  simpa [linearSubst] using h

/-- The constant derivation along a vector becomes that along its image. -/
theorem mkDerivation_linearSubst (L : (σ → R) →ₗ[R] τ → R) (c : σ → R) (p : MvPolynomial τ R) :
    mkDerivation R (fun s => C (c s)) (linearSubst L p) =
      linearSubst L (mkDerivation R (fun t => C (L c t)) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [linearSubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p t hp =>
    have hexp : L c t = ∑ s, c s * L (Pi.single s 1) t := by
      conv_lhs => rw [pi_eq_sum_univ' c]
      simp [map_sum, Finset.sum_apply]
    have hX : mkDerivation R (fun s : σ => C (σ := σ) (c s)) (linearSubst L (X t)) =
        C (σ := σ) (L c t) := by
      simp [linearSubst_X, map_sum, mkDerivation_X, hexp, mul_comm, smul_eq_mul]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, hX, mkDerivation_X, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    congr 2
    exact (MvPolynomial.algHom_C _ _).symm

end Subst

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
  {Z : ι → Matrix (Fin m) (Fin m) R} {v : Fin m → R} {z : ι → R} {w : Fin m → List ι}

/-- First rows as functions on their coordinates. -/
@[simps]
def rowEquiv : (Option (ι × Fin m) → R) ≃ₗ[R] FirstRow R ι m where
  toFun c := (c none, fun a j => c (some (a, j)))
  invFun f o := o.elim f.1 fun p => f.2 p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by funext o; cases o <;> rfl
  right_inv _ := rfl

/-- First rows in translation and homogeneous coordinates. -/
noncomputable def fibreEquiv (z : ι → R) (hw : IsUnit (wordMatrix Z v w).det)
    (hsuf : IsSuffixClosed w) :
    (Option (ι × Fin m) → R) ≃ₗ[R] (Fin m ⊕ FreeWord w → R) :=
  rowEquiv.trans <| (coordEquiv z hw hsuf).trans <|
    (LinearEquiv.prodCongr
      (LinearEquiv.ofLinearMap (wordMatrix Z v w)⁻¹.vecMulLinear (wordMatrix Z v w).vecMulLinear
        (LinearMap.ext fun x => by simp [vecMul_vecMul, mul_nonsing_inv _ hw])
        (LinearMap.ext fun x => by simp [vecMul_vecMul, nonsing_inv_mul _ hw]))
      (LinearEquiv.refl R _)).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm

/-- The translation coordinates and the homogeneous coordinates. -/
theorem fibreEquiv_apply (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (c : Option (ι × Fin m) → R) :
    fibreEquiv z hw hsuf c = Sum.elim ((coordMap Z v z w (rowEquiv c)).1 ᵥ* (wordMatrix Z v w)⁻¹)
      (coordMap Z v z w (rowEquiv c)).2 := by
  funext t
  rcases t with i | p
  · simp [fibreEquiv, coordEquiv]
  · simp [fibreEquiv, coordEquiv]

variable (R ι m) in
/-- The universal first row. -/
noncomputable def universalRow : FirstRow (MvPolynomial (Option (ι × Fin m)) R) ι m :=
  rowEquiv fun o => X o

/-- The first entries of word vectors commute with ring maps. -/
theorem headVal_map {S : Type*} [CommRing S] (f : R →+* S) (l : List ι) (x : FirstRow R ι m) :
    headVal (fun a => (Z a).map f) (f ∘ v) (f ∘ z) l (f x.1, fun a => f ∘ x.2 a) =
      f (headVal Z v z l x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [headVal_cons, ih, wordVec_map, headVal_cons, map_add, map_mul, RingHom.map_dotProduct]
    rfl

/-- The coordinates commute with ring maps. -/
theorem coordMap_map {S : Type*} [CommRing S] (f : R →+* S)
    (hw : IsUnit (wordMatrix Z v w).det) (x : FirstRow R ι m) :
    coordMap (fun a => (Z a).map f) (f ∘ v) (f ∘ z) w (f x.1, fun a => f ∘ x.2 a) =
      (f ∘ (coordMap Z v z w x).1, f ∘ (coordMap Z v z w x).2) := by
  refine Prod.ext (funext fun i => headVal_map f (w i) x) (funext fun p => ?_)
  have hinv : ((wordMatrix Z v w).map f)⁻¹ = ((wordMatrix Z v w)⁻¹).map f := by
    refine inv_eq_left_inv ?_
    rw [← Matrix.map_mul, nonsing_inv_mul _ hw]
    exact Matrix.map_one f f.map_zero f.map_one
  simp only [coordMap, LinearMap.prod_apply, Function.prod_apply, LinearMap.pi_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, headVal_map,
    Function.comp_apply, map_sub, map_sum, map_mul, wordMatrix_map, wordVec_map, hinv,
    RingHom.map_mulVec]

variable [Fintype ι] [DecidableEq ι]

/-- The polynomials on first rows are the polynomials in translation and homogeneous
coordinates. -/
noncomputable def fibreAlgEquiv [DecidablePred (· ∈ Set.range w)] (z : ι → R)
    (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w) :
    MvPolynomial (Fin m ⊕ FreeWord w) R ≃ₐ[R] MvPolynomial (Option (ι × Fin m)) R :=
  AlgEquiv.ofAlgHom (linearSubst (fibreEquiv z hw hsuf).toLinearMap)
    (linearSubst (fibreEquiv z hw hsuf).symm.toLinearMap)
    (by rw [linearSubst_comp, LinearEquiv.symm_comp, linearSubst_id])
    (by rw [linearSubst_comp, LinearEquiv.comp_symm, linearSubst_id])

/-- The isomorphism is the substitution of the coordinate forms. -/
theorem fibreAlgEquiv_apply [DecidablePred (· ∈ Set.range w)]
    (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (q : MvPolynomial (Fin m ⊕ FreeWord w) R) :
    fibreAlgEquiv z hw hsuf q = linearSubst (fibreEquiv z hw hsuf).toLinearMap q :=
  rfl

/-- The universal first row as a combination of the unit first rows. -/
theorem universalRow_eq_sum :
    universalRow R ι m = ∑ o, (X o : MvPolynomial (Option (ι × Fin m)) R) •
      ((C (rowEquiv (Pi.single o (1 : R))).1,
        fun a => C ∘ (rowEquiv (Pi.single o (1 : R))).2 a) :
        FirstRow (MvPolynomial (Option (ι × Fin m)) R) ι m) := by
  refine Prod.ext ?_ (funext fun a => funext fun j => ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst]
    simp [universalRow, Pi.single_apply, apply_ite, Finset.sum_ite_eq]
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
    simp [universalRow, Pi.single_apply, apply_ite, Finset.sum_ite_eq]

/-- A homogeneous coordinate goes to that of the universal first row. -/
theorem fibreAlgEquiv_X_inr [DecidablePred (· ∈ Set.range w)]
    (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w) (p : FreeWord w) :
    fibreAlgEquiv z hw hsuf (X (Sum.inr p)) =
      (coordMap (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ v) (C ∘ z) w
        (universalRow R ι m)).2 p := by
  rw [universalRow_eq_sum]
  simp only [map_sum, map_smul, coordMap_map _ hw, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  rw [fibreAlgEquiv_apply, linearSubst_X]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [LinearEquiv.coe_coe, fibreEquiv_apply, Sum.elim_inr, mul_comm]

/-- The derivation of translation by a basis vector is the partial derivative by its
coordinate. -/
theorem fibreAlgEquiv_pderiv [DecidablePred (· ∈ Set.range w)]
    (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w) (j : Fin m)
    (q : MvPolynomial (Fin m ⊕ FreeWord w) R) :
    mkDerivation R (fun o => C (rowEquiv.symm (translate Z v z (Pi.single j 1) 0) o))
        (fibreAlgEquiv z hw hsuf q) =
      fibreAlgEquiv z hw hsuf (pderiv (Sum.inl j) q) := by
  rw [fibreAlgEquiv_apply, fibreAlgEquiv_apply]
  rw [mkDerivation_linearSubst]
  refine congrArg _ (DFunLike.congr_fun (MvPolynomial.derivation_ext fun t => ?_) q)
  rw [mkDerivation_X, LinearEquiv.coe_coe, fibreEquiv_apply, LinearEquiv.apply_symm_apply,
    coordMap_translate hw, map_zero, pderiv_X]
  rcases t with i | p
  · simp only [Sum.elim_inl, Prod.fst_zero, zero_add, vecMul_vecMul, mul_nonsing_inv _ hw,
      vecMul_one]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  · simp

end OblomkovRozansky
