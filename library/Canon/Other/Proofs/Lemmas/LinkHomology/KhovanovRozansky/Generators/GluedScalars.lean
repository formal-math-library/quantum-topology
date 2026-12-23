import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalInto
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Scalars

/-!
# Multiplication on glued complexes

A homogeneous polynomial in the glued variables multiplies the total complex of gluing a complex
with a bounded one. A variable of the first factor that differs from an external one by the image
of a polynomial acting as zero on the bounded complex acts on the glued complex as that external
variable does.

## Main definitions

* `Gluing.totalMul`: multiplication on the glued complex.

## Main results

* `Gluing.map_scalarMap_eq_zero`: gluing carries multiplication by a polynomial to that by the
  renamed polynomial, up to homotopy.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

/-- Two substitutions for the variables of a homogeneous polynomial differ within a family of
subgroups that contains the multiples of their differences on the variables. -/
lemma aeval_sub_aeval_mem {τ ι σ : Type} (f g : τ → MvPolynomial ι (MvPolynomial σ ℚ))
    (hg : ∀ i, HasTotalDegree (g i) 2) (hf : ∀ i, HasTotalDegree (f i) 2) {d : ℕ}
    {P : MvPolynomial τ ℚ} (hP : P.IsHomogeneous d)
    (S : ℕ → AddSubgroup (MvPolynomial ι (MvPolynomial σ ℚ)))
    (h : ∀ (i : τ) (e : ℕ) R, HasTotalDegree R (2 * (e : ℤ)) → (f i - g i) * R ∈ S (e + 1)) :
    aeval f P - aeval g P ∈ S d := by
  classical
  induction d generalizing P S with
  | zero =>
    have : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)
    rw [this, aeval_C, aeval_C, sub_self]
    exact zero_mem _
  | succ d ih =>
    rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun a ha => ?_
    have hdeg : a.degree = d + 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.1 ha)
    obtain ⟨i, hi⟩ : ∃ i, i ∈ a.support := Finset.nonempty_iff_ne_empty.2 fun h0 => by
      rw [Finsupp.support_eq_empty.1 h0, map_zero] at hdeg
      omega
    obtain ⟨a', rfl⟩ : ∃ a', a = Finsupp.single i 1 + a' :=
      ⟨a - Finsupp.single i 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))).symm⟩
    rw [map_add, Finsupp.degree_single] at hdeg
    have hQ : (monomial a' (P.coeff (Finsupp.single i 1 + a'))).IsHomogeneous d :=
      isHomogeneous_monomial _ (by omega)
    generalize P.coeff (Finsupp.single i 1 + a') = c at hQ ⊢
    rw [show monomial (Finsupp.single i 1 + a') c = X i * monomial a' c by
      rw [X, monomial_mul, one_mul], map_mul, map_mul, aeval_X, aeval_X,
      show f i * aeval f (monomial a' c) - g i * aeval g (monomial a' c) =
        (f i - g i) * aeval f (monomial a' c) +
          g i * (aeval f (monomial a' c) - aeval g (monomial a' c)) by ring]
    refine add_mem (h i d _ (hasTotalDegree_aeval (hasDegree_of_isHomogeneous hQ) hf)) ?_
    refine AddSubgroup.mem_comap.1
      (ih hQ (fun e => (S (e + 1)).comap (AddMonoidHom.mulLeft (g i))) fun j e R hR => ?_)
    rw [AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft]
    rw [mul_left_comm]
    exact h j (e + 1) _ (((hg i).mul hR).congr (by push_cast; ring))

namespace Gluing

variable {n : ℕ} {σ₁ σ₂ ι σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w)

section Scale

variable {R : MvPolynomial ι (MvPolynomial σ ℚ)} {e q₁ q : ℤ} (hR : HasTotalDegree R e)
  (he : e + q = q₁)

/-- A polynomial as a linear map of glued factorizations. -/
def scaleLinear (R : MvPolynomial ι (MvPolynomial σ ℚ)) (M : MatrixFactorization n w₁)
    (M' : MatrixFactorization n w₂) :
    (glue Φ M M').Carrier →ₗ[MvPolynomial σ ℚ] (glue Φ M M').Carrier :=
  LinearMap.restrictScalars (M := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (M₂ := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (MvPolynomial σ ℚ)
    (R • (LinearMap.id : (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
        (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))))

include hR in
lemma isHomogeneousMap_scaleLinear (M : MatrixFactorization n w₁)
    (M' : MatrixFactorization n w₂) :
    IsHomogeneousMap (M := (glue Φ M M').toGradedFreeModule)
      (N := (glue Φ M M').toGradedFreeModule) (scaleLinear Φ R M M') e 0 := by
  classical
  let f : (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
        (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) := R • LinearMap.id
  have hf : ∀ x y, f (Finsupp.single x 1) y = if x = y then R else 0 := fun x y => by
    simp only [f, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  refine isHomogeneousMap_extendedModule f (fun x y h => ?_) fun x y => ?_
  · rw [hf] at h
    split at h
    · next hxy => rw [hxy, add_zero]
    · exact absurd rfl h
  · rw [hf]
    split
    · next hxy =>
      subst hxy
      exact hR.congr (by ring)
    · exact hasTotalDegree_zero _

lemma scaleLinear_differential (R : MvPolynomial ι (MvPolynomial σ ℚ))
    (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    (glue Φ M M').differential ∘ₗ scaleLinear Φ R M M' =
      scaleLinear Φ R M M' ∘ₗ (glue Φ M M').differential :=
  LinearMap.ext fun v => (glueDifferential Φ M M').map_smul R v

lemma scaleLinear_comp_smul (R : MvPolynomial ι (MvPolynomial σ ℚ)) (Q : MvPolynomial σ₂ ℚ)
    (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    scaleLinear Φ R M M' ∘ₗ glueLinear Φ (N := M) (N' := M')
        (LinearMap.id : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M.Carrier)
        (Q • (LinearMap.id : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] M'.Carrier)) =
      scaleLinear Φ (R * subst Φ.right Q) M M' := by
  let T := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)
  have h : (R • (LinearMap.id : T →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)] T)) ∘ₗ
      tensorMap Φ.left Φ.right
        (LinearMap.id : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M.Carrier)
        (Q • (LinearMap.id : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] M'.Carrier)) =
      (R * subst Φ.right Q) • LinearMap.id := by
    rw [tensorMap_smul_right, tensorMap_id, LinearMap.smul_comp, LinearMap.id_comp, smul_smul]
  exact LinearMap.ext fun v => LinearMap.congr_fun h v

lemma scaleLinear_add (R R' : MvPolynomial ι (MvPolynomial σ ℚ))
    (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    scaleLinear Φ (R + R') M M' = scaleLinear Φ R M M' + scaleLinear Φ R' M M' :=
  LinearMap.ext fun v => LinearMap.congr_fun (add_smul R R' (LinearMap.id :
    (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
        (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)))) v

lemma scaleLinear_C (P : MvPolynomial σ ℚ) (M : MatrixFactorization n w₁)
    (M' : MatrixFactorization n w₂) :
    scaleLinear Φ (C P) M M' = P • LinearMap.id :=
  LinearMap.ext fun (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) =>
    (algebraMap_smul (MvPolynomial ι (MvPolynomial σ ℚ)) P v)

lemma twistMap_comp_smul (P : MvPolynomial σ₁ ℚ) (M : MatrixFactorization n w₁)
    (M' : MatrixFactorization n w₂) :
    LinearMap.restrictScalars (M := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
      (M₂ := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (MvPolynomial σ ℚ)
      (twistMap Φ M M' 0 ∘ₗ tensorMap Φ.left Φ.right
        (P • (LinearMap.id : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M.Carrier))
        (LinearMap.id : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] M'.Carrier)) =
      scaleLinear Φ (subst Φ.left P) M M' := by
  rw [twistMap, parityTwistPow, if_pos rfl, tensorMap_id, LinearMap.id_comp, tensorMap_smul_left,
    tensorMap_id]
  rfl

/-- Multiplication between two shifts of glued factorizations. -/
def scaleHom (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    glue Φ M (M'.shift 0 q₁) ⟶ (glue Φ M M').shift 0 q :=
  (glueShiftRight Φ M M' 0 q₁).hom ≫
    ⟨scaleLinear Φ R M M', fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_scaleLinear Φ hR M M' i j m h
      exact ⟨show (glue Φ M M').parity j + 0 = (glue Φ M M').parity i + 0 + 0 by rw [h₁],
        show 2 * (m.degree : ℤ) + ((glue Φ M M').degree j + q) =
          (glue Φ M M').degree i + q₁ + 0 by omega⟩,
    by
      rw [shift_differential, shift_differential, if_pos rfl]
      exact scaleLinear_differential Φ R M M'⟩

lemma scaleHom_naturality {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂}
    (f : M ⟶ N) (g : M' ⟶ N') :
    glueHom Φ f (shiftHom g rfl rfl) ≫ scaleHom Φ hR he N N' =
      scaleHom Φ hR he M M' ≫ shiftHom (glueHom Φ f g) rfl rfl :=
  MatrixFactorization.hom_ext (LinearMap.ext fun v =>
    ((tensorMap Φ.left Φ.right f.1 g.1).map_smul R v).symm)

/-- Multiplication on gluing with one factorization, between two shifts. -/
def scaleNat (Y : CategoryTheory.Quotient (homotopic n w₂)) :
    (glueFunctor Φ).flip.obj ((quotientShift n w₂ 0 q₁).obj Y) ⟶
      (glueFunctor Φ).flip.obj Y ⋙ quotientShift n w 0 q where
  app X := (CategoryTheory.Quotient.functor _).map (scaleHom Φ hR he X.as Y.as)
  naturality X X' f := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      ((congrArg _ ?_).trans ((CategoryTheory.Quotient.functor _).map_comp _ _))
    exact (congrArg (· ≫ _) (congrArg (glueHom Φ f) (MatrixFactorization.hom_ext rfl :
      𝟙 (Y.as.shift 0 q₁) = shiftHom (𝟙 Y.as) rfl rfl))).trans
        (scaleHom_naturality Φ hR he f (𝟙 Y.as))

lemma scaleNat_naturality {Y Y' : CategoryTheory.Quotient (homotopic n w₂)} (a : Y ⟶ Y') :
    (glueFunctor Φ).flip.map ((quotientShift n w₂ 0 q₁).map a) ≫ scaleNat Φ hR he Y' =
      scaleNat Φ hR he Y ≫
        Functor.whiskerRight ((glueFunctor Φ).flip.map a) (quotientShift n w 0 q) := by
  obtain ⟨a, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective a
  ext X
  exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    ((congrArg _ (scaleHom_naturality Φ hR he (𝟙 X.as) a)).trans
      ((CategoryTheory.Quotient.functor _).map_comp _ _))

variable {A : CochainComplex (CategoryTheory.Quotient (homotopic n w₂)) ℤ} {J : Finset ℤ}
  (hA : ∀ j ∉ J, IsZero (A.X j))
  (K : CochainComplex (CategoryTheory.Quotient (homotopic n w₁)) ℤ)

/-- Multiplication from the glued complex of a shifted bounded complex. -/
def totalScale :
    BoundedTotal.total (glueFunctor Φ).flip
        (((quotientShift n w₂ 0 q₁).mapHomologicalComplex _).obj A) J K ⟶
      ((quotientShift n w 0 q).mapHomologicalComplex _).obj
        (BoundedTotal.total (glueFunctor Φ).flip A J K) :=
  BoundedTotal.into _ J (quotientShift n w 0 q) (fun j => scaleNat Φ hR he (A.X j))
    (fun j => scaleNat_naturality Φ hR he (A.d j (j + 1))) K

variable {Q : MvPolynomial σ₂ ℚ} {l : ℕ} (hQ : Q.IsHomogeneous l)
  (hl : e + q = -(2 * (l : ℤ)))

include hA in
lemma isZero_shifted (q : ℤ) :
    ∀ j ∉ J, IsZero ((((quotientShift n w₂ 0 q).mapHomologicalComplex _).obj A).X j) :=
  fun j hj => (quotientShift n w₂ 0 q).map_isZero (hA j hj)

/-- Multiplication by the product of a polynomial and the image of one in the variables of the
bounded complex. -/
def totalMulScalar :
    BoundedTotal.total (glueFunctor Φ).flip A J K ⟶
      ((quotientShift n w 0 q).mapHomologicalComplex _).obj
        (BoundedTotal.total (glueFunctor Φ).flip A J K) :=
  BoundedTotal.mapFirst _ hA (isZero_shifted hA _) (scalarMap hQ A) K ≫
    totalScale Φ hR hl K

/-- On each summand it is multiplication by the product. -/
lemma incl_totalMulScalar {j m k : ℤ} (h : j + m = k)
    (f : glue Φ (K.X m).as (A.X j).as ⟶ (glue Φ (K.X m).as (A.X j).as).shift 0 q)
    (hf : ∀ v, f.1 v = scaleLinear Φ (R * subst Φ.right Q) (K.X m).as (A.X j).as v) :
    BoundedTotal.incl (glueFunctor Φ).flip A J K j m k ≫ (totalMulScalar Φ hR hA K hQ hl).f k =
      (CategoryTheory.Quotient.functor _).map f ≫
        (quotientShift n w 0 q).map (BoundedTotal.incl (glueFunctor Φ).flip A J K j m k) := by
  have e := BoundedTotal.incl_mapFirst_into
    (A := ((quotientShift n w₂ 0 (-(2 * (l : ℤ)))).mapHomologicalComplex _).obj A) (A' := A)
    (glueFunctor Φ).flip J (quotientShift n w 0 q)
    (fun j => scaleNat Φ hR hl (A.X j)) (fun j => scaleNat_naturality Φ hR hl (A.d j (j + 1)))
    hA (isZero_shifted hA _) (scalarMap hQ A) K h
  refine e.trans (congrArg (· ≫ _) ?_)
  refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans (congrArg _ ?_)
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => ?_)
  refine Eq.trans ?_ (hf v).symm
  exact LinearMap.congr_fun (scaleLinear_comp_smul Φ R Q (K.X m).as (A.X j).as) v

end Scale

variable {A : CochainComplex (CategoryTheory.Quotient (homotopic n w₂)) ℤ} {J : Finset ℤ}
  (hA : ∀ j ∉ J, IsZero (A.X j))
  (K : CochainComplex (CategoryTheory.Quotient (homotopic n w₁)) ℤ) {d : ℕ}

/-- Multiplication on glued factorizations, of quantum degree `2 d`. -/
def mulHom {R : MvPolynomial ι (MvPolynomial σ ℚ)} (hR : HasTotalDegree R (2 * (d : ℤ)))
    (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    glue Φ M M' ⟶ (glue Φ M M').shift 0 (-(2 * (d : ℤ))) :=
  glueHom Φ (𝟙 M) (scalarHom (isHomogeneous_one σ₂ ℚ) M') ≫
    scaleHom Φ hR (show 2 * (d : ℤ) + -(2 * (d : ℤ)) = -(2 * ((0 : ℕ) : ℤ)) by simp) M M'

lemma mulHom_apply {R : MvPolynomial ι (MvPolynomial σ ℚ)} (hR : HasTotalDegree R (2 * (d : ℤ)))
    (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂)
    (v : (glue Φ M M').Carrier) :
    (mulHom Φ hR M M').1 v = scaleLinear Φ R M M' v := by
  refine (LinearMap.congr_fun (scaleLinear_comp_smul Φ R 1 M M') v).trans ?_
  rw [map_one, mul_one]

/-- Multiplication on the glued complex. -/
def totalMul {R : MvPolynomial ι (MvPolynomial σ ℚ)} (hR : HasTotalDegree R (2 * (d : ℤ))) :
    BoundedTotal.total (glueFunctor Φ).flip A J K ⟶
      ((quotientShift n w 0 (-(2 * (d : ℤ)))).mapHomologicalComplex _).obj
        (BoundedTotal.total (glueFunctor Φ).flip A J K) :=
  totalMulScalar Φ hR hA K (isHomogeneous_one σ₂ ℚ) (by simp)

lemma incl_totalMul {R : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hR : HasTotalDegree R (2 * (d : ℤ))) {j m k : ℤ} (h : j + m = k) :
    BoundedTotal.incl (glueFunctor Φ).flip A J K j m k ≫ (totalMul Φ hA K hR).f k =
      (CategoryTheory.Quotient.functor _).map (mulHom Φ hR (K.X m).as (A.X j).as) ≫
        (quotientShift n w 0 (-(2 * (d : ℤ)))).map
          (BoundedTotal.incl (glueFunctor Φ).flip A J K j m k) :=
  incl_totalMulScalar Φ hR hA K _ _ h _ fun v => by
    rw [mulHom_apply, map_one, mul_one]

/-- A map that is multiplication on each summand is the multiplication of the glued complex. -/
lemma eq_totalMul {R : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hR : HasTotalDegree R (2 * (d : ℤ)))
    {g : BoundedTotal.total (glueFunctor Φ).flip A J K ⟶
      ((quotientShift n w 0 (-(2 * (d : ℤ)))).mapHomologicalComplex _).obj
        (BoundedTotal.total (glueFunctor Φ).flip A J K)}
    (hg : ∀ j m k : ℤ, j + m = k →
      ∃ f : glue Φ (K.X m).as (A.X j).as ⟶
          (glue Φ (K.X m).as (A.X j).as).shift 0 (-(2 * (d : ℤ))),
        (∀ v, f.1 v = scaleLinear Φ R (K.X m).as (A.X j).as v) ∧
        BoundedTotal.incl (glueFunctor Φ).flip A J K j m k ≫ g.f k =
          (CategoryTheory.Quotient.functor _).map f ≫
            (quotientShift n w 0 (-(2 * (d : ℤ)))).map
              (BoundedTotal.incl (glueFunctor Φ).flip A J K j m k)) :
    g = totalMul Φ hA K hR :=
  BoundedTotal.into_ext _ fun j m k _ h => by
    obtain ⟨f, hf, he⟩ := hg j m k h
    rw [incl_totalMul Φ hA K hR h, he,
      show f = mulHom Φ hR (K.X m).as (A.X j).as from MatrixFactorization.hom_ext
        (LinearMap.ext fun v => (hf v).trans (mulHom_apply Φ hR _ _ v).symm)]

lemma totalMul_add {R R' : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hR : HasTotalDegree R (2 * (d : ℤ))) (hR' : HasTotalDegree R' (2 * (d : ℤ))) :
    totalMul Φ hA K hR + totalMul Φ hA K hR' = totalMul Φ hA K (hR.add hR') :=
  eq_totalMul Φ hA K (hR.add hR') fun j m k h =>
    ⟨mulHom Φ hR (K.X m).as (A.X j).as + mulHom Φ hR' (K.X m).as (A.X j).as, fun v => by
      show (mulHom Φ hR _ _).1 v + (mulHom Φ hR' _ _).1 v = _
      rw [mulHom_apply, mulHom_apply, scaleLinear_add]
      rfl,
    by
      refine (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·)
        (incl_totalMul Φ hA K hR h) (incl_totalMul Φ hA K hR' h)).trans
          ((Preadditive.add_comp _ _ _ _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
      exact ((CategoryTheory.Quotient.functor _).map_add).symm⟩

lemma totalMul_congr {R R' : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hR : HasTotalDegree R (2 * (d : ℤ))) (hR' : HasTotalDegree R' (2 * (d : ℤ))) (e : R = R') :
    totalMul Φ hA K hR = totalMul Φ hA K hR' := by
  subst e
  rfl

lemma totalMul_zero :
    totalMul Φ hA K (d := d) (R := 0) (hasTotalDegree_zero _) = 0 := by
  have h := totalMul_add Φ hA K (d := d) (hasTotalDegree_zero _) (hasTotalDegree_zero _)
  rw [totalMul_congr Φ hA K ((hasTotalDegree_zero _).add (hasTotalDegree_zero _))
    (hasTotalDegree_zero _) (add_zero 0)] at h
  exact add_eq_left.1 h

/-- The polynomials of degree `d` that act as zero up to homotopy on the glued complex. -/
def nullMul (d : ℕ) : AddSubgroup (MvPolynomial ι (MvPolynomial σ ℚ)) where
  carrier := {R | ∃ hR : HasTotalDegree R (2 * (d : ℤ)),
    (HomotopyCategory.quotient _ _).map (totalMul Φ hA K hR) = 0}
  zero_mem' := ⟨hasTotalDegree_zero _, by rw [totalMul_zero, Functor.map_zero]⟩
  add_mem' := fun ⟨hR, h⟩ ⟨hR', h'⟩ => ⟨hR.add hR', by
    rw [← totalMul_add Φ hA K hR hR', Functor.map_add, h, h', add_zero]⟩
  neg_mem' := fun {R} ⟨hR, h⟩ => ⟨hR.neg, by
    have h₀ : (HomotopyCategory.quotient _ _).map
        (totalMul Φ hA K (hR.add hR.neg)) = 0 := by
      rw [totalMul_congr Φ hA K _ (hasTotalDegree_zero _) (add_neg_cancel R), totalMul_zero,
        Functor.map_zero]
    rwa [← totalMul_add Φ hA K hR hR.neg, Functor.map_add, h, zero_add] at h₀⟩

include hA in
lemma mul_subst_mem_nullMul {Q : MvPolynomial σ₂ ℚ} (hQ : Q.IsHomogeneous 1)
    (h : (HomotopyCategory.quotient _ _).map (scalarMap hQ A) = 0) {l : ℕ}
    {R : MvPolynomial ι (MvPolynomial σ ℚ)} (hR : HasTotalDegree R (2 * (l : ℤ))) :
    R * subst Φ.right Q ∈ nullMul Φ hA K (l + 1) := by
  have hS : HasTotalDegree (R * subst Φ.right Q) (2 * ((l + 1 : ℕ) : ℤ)) :=
    (hR.mul (hasTotalDegree_aeval (hasDegree_of_isHomogeneous hQ) Φ.right_degree)).congr
      (by push_cast; ring)
  refine ⟨hS, ?_⟩
  have hq : 2 * (l : ℤ) + -(2 * ((l + 1 : ℕ) : ℤ)) = -(2 * ((1 : ℕ) : ℤ)) := by push_cast; ring
  have e : totalMulScalar Φ hR hA K hQ hq = totalMul Φ hA K hS :=
    eq_totalMul Φ hA K hS fun j m k h => ⟨mulHom Φ hS _ _, mulHom_apply Φ hS _ _,
      incl_totalMulScalar Φ hR hA K hQ hq h _ (mulHom_apply Φ hS _ _)⟩
  rw [← e, totalMulScalar]
  refine ((HomotopyCategory.quotient _ _).map_comp _ _).trans ?_
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).1 h
  rw [HomotopyCategory.eq_of_homotopy _ _
      (BoundedTotal.mapFirstHomotopy (glueFunctor Φ).flip hA (isZero_shifted hA _) H K),
    BoundedTotal.mapFirst_zero, Functor.map_zero]
  exact zero_comp

/-- Multiplication by an external polynomial. -/
lemma scalarMap_total {P : MvPolynomial σ ℚ} (hP : P.IsHomogeneous d)
    (hC : HasTotalDegree (C P : MvPolynomial ι (MvPolynomial σ ℚ)) (2 * (d : ℤ))) :
    scalarMap hP (BoundedTotal.total (glueFunctor Φ).flip A J K) = totalMul Φ hA K hC :=
  eq_totalMul Φ hA K hC fun j m k _ =>
    ⟨scalarHom hP (glue Φ (K.X m).as (A.X j).as),
      fun v => (LinearMap.congr_fun (scaleLinear_C Φ P (K.X m).as (A.X j).as) v).symm,
    scalarAt_naturality hP (BoundedTotal.incl (glueFunctor Φ).flip A J K j m k)⟩

/-- Multiplication by a polynomial in the variables of the first factor. -/
lemma map_scalarMap {P : MvPolynomial σ₁ ℚ} (hP : P.IsHomogeneous d)
    (hL : HasTotalDegree (subst Φ.left P) (2 * (d : ℤ))) :
    BoundedTotal.map (glueFunctor Φ).flip (A := A) (J := J) (scalarMap hP K) ≫
        (BoundedTotal.commuteIso (glueFunctor Φ).flip
          (quotientShift n w₁ 0 (-(2 * (d : ℤ)))) (quotientShift n w 0 (-(2 * (d : ℤ))))
          (shiftLeftAt Φ 0 _) (shiftLeftAt_naturality Φ 0 _) K).inv =
      totalMul Φ hA K hL :=
  eq_totalMul Φ hA K hL fun j m _ h =>
    ⟨glueHom Φ (scalarHom hP (K.X m).as) (𝟙 (A.X j).as) ≫
        (glueShiftLeft Φ (K.X m).as (A.X j).as 0 (-(2 * (d : ℤ)))).hom,
      fun v => LinearMap.congr_fun
        (twistMap_comp_smul Φ P (K.X m).as (A.X j).as) v,
    (BoundedTotal.incl_map_commuteIso_inv (A := A) (glueFunctor Φ).flip J
      (quotientShift n w 0 (-(2 * (d : ℤ)))) (quotientShift n w₁ 0 (-(2 * (d : ℤ))))
      (shiftLeftAt Φ 0 _) (shiftLeftAt_naturality Φ 0 _) (scalarMap hP K) h).trans
        (congrArg (· ≫ _) ((CategoryTheory.Quotient.functor _).map_comp _ _).symm)⟩

include hA in
/-- If each variable of the first factor differs from an external one by something that acts as
zero on the bounded complex, gluing carries multiplication to that by the renamed polynomial. -/
theorem map_scalarMap_eq_zero (π : σ₁ → σ)
    (hπ : ∀ i, Φ.left i = C (X (π i)) ∨ ∃ (Q : MvPolynomial σ₂ ℚ) (hQ : Q.IsHomogeneous 1),
      (HomotopyCategory.quotient _ _).map (scalarMap hQ A) = 0 ∧
        Φ.left i - C (X (π i)) = subst Φ.right Q)
    {P : MvPolynomial σ₁ ℚ} (hP : P.IsHomogeneous d)
    (hP' : (rename π P).IsHomogeneous d)
    (h : (HomotopyCategory.quotient _ _).map
      (scalarMap hP' (BoundedTotal.total (glueFunctor Φ).flip A J K)) = 0) :
    (BoundedTotal.functor (glueFunctor Φ).flip A J).map
      ((HomotopyCategory.quotient _ _).map (scalarMap hP K)) = 0 := by
  have hC : (C (rename π P) : MvPolynomial ι (MvPolynomial σ ℚ)) =
      aeval (fun i => C (X (π i))) P := by
    rw [rename_eq_aeval]
    exact (map_aeval (R := ℚ) _ C P).trans (eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)
  have hg : ∀ i, HasTotalDegree (C (X (π i)) : MvPolynomial ι (MvPolynomial σ ℚ)) 2 :=
    fun i => hasTotalDegree_C_X _
  have hdiff : aeval Φ.left P - aeval (fun i => C (X (π i))) P ∈ nullMul Φ hA K d := by
    refine aeval_sub_aeval_mem _ _ hg Φ.left_degree hP (nullMul Φ hA K) fun i e R hR => ?_
    rcases hπ i with hi | ⟨Q, hQ, hQ₀, hi⟩
    · rw [hi, sub_self, zero_mul]
      exact zero_mem _
    · rw [hi, mul_comm]
      exact mul_subst_mem_nullMul Φ hA K hQ hQ₀ hR
  have hCdeg : HasTotalDegree (C (rename π P) : MvPolynomial ι (MvPolynomial σ ℚ))
      (2 * (d : ℤ)) := by
    rw [hC]
    exact hasTotalDegree_aeval (hasDegree_of_isHomogeneous hP) hg
  have hmem : aeval Φ.left P ∈ nullMul Φ hA K d := by
    have : C (rename π P) ∈ nullMul Φ hA K d :=
      ⟨hCdeg, by rw [← scalarMap_total Φ hA K hP' hCdeg]; exact h⟩
    rw [← sub_add_cancel (aeval Φ.left P) (C (rename π P))]
    exact add_mem (by rw [hC]; exact hdiff) this
  obtain ⟨hL, hnull⟩ := hmem
  replace hnull := (congrArg (HomotopyCategory.quotient _ _).map
    (map_scalarMap Φ hA K hP hL)).trans hnull
  let c := (HomotopyCategory.quotient _ _).mapIso
    (BoundedTotal.commuteIso (A := A) (J := J) (glueFunctor Φ).flip
      (quotientShift n w₁ 0 (-(2 * (d : ℤ)))) (quotientShift n w 0 (-(2 * (d : ℤ))))
      (shiftLeftAt Φ 0 _) (shiftLeftAt_naturality Φ 0 _) K).symm
  exact (cancel_mono c.hom).1 ((((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans
    hnull).trans zero_comp.symm)

end Gluing

end Canon.LinkHomology.KhovanovRozansky

end
