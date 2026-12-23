import Canon.Lemmas.MatrixFactorization.WideRep
import Canon.Lemmas.MatrixFactorization.BasisIso
import Mathlib.Data.Matrix.Composition

/-!
# Composition of graded matrix representations

A graded matrix representation `ρ` of `ℚ[x_i]` over `ℚ[x_j]` and a graded matrix representation
`σ` of `ℚ[x_j]` over `ℚ[x_k]` compose: applying `σ` to every entry of the matrices of `ρ` gives
block matrices over `ℚ[x_k]`.  In terms of modules with two actions this is the tensor product
over the ring in the middle.  The base change of a graded factorization along the composite is
the base change along `ρ` followed by the base change along `σ`.

## Main definitions

* `MatrixFactorization.MatRep.comp`: the composite of two representations.
* `MatrixFactorization.MatRep.whiskerRight`, `MatrixFactorization.MatRep.whiskerLeft`: the
  homomorphisms of composites induced by a homomorphism of the first and of the second factor;
  `MatrixFactorization.MatRep.compRight`, `MatrixFactorization.MatRep.compLeft` are the
  corresponding additive functors.
* `MatrixFactorization.matBaseChangeCompIso`: the isomorphism between the iterated base change
  and the base change along the composite, natural in both representations.
-/

open CategoryTheory Matrix

namespace MatrixFactorization

variable {ι κ μ : Type}

namespace MatRep

variable {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ} {w'' : MvPolynomial μ ℚ}

/-- The composite of two graded matrix representations: the index set is the product of the
index sets, the degrees add, and the matrix of a polynomial is the block matrix obtained by
applying the second representation to every entry of its matrix in the first. -/
noncomputable def comp (ρ : MatRep ι κ w w') (σ : MatRep κ μ w' w'') : MatRep ι μ w w'' where
  C := ρ.C × σ.C
  deg c := ρ.deg c.1 + σ.deg c.2
  toAlgHom := (Matrix.compAlgEquiv ρ.C σ.C (MvPolynomial μ ℚ) ℚ).toAlgHom.comp
    (σ.toAlgHom.mapMatrix.comp ρ.toAlgHom)
  graded i := fun c' c => (σ.isGradedMatrix (ρ.graded i c'.1 c.1) c'.2 c.2).congr (by ring)
  map_potential := by
    refine Matrix.ext fun c' c => ?_
    show σ.toAlgHom (ρ.toAlgHom w c'.1 c.1) c'.2 c.2
      = (w'' • (1 : Matrix (ρ.C × σ.C) (ρ.C × σ.C) (MvPolynomial μ ℚ))) c' c
    rw [ρ.map_potential, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    by_cases h1 : c'.1 = c.1
    · rw [if_pos h1, smul_eq_mul, mul_one, σ.map_potential, Matrix.smul_apply, Matrix.one_apply]
      by_cases h2 : c'.2 = c.2
      · rw [if_pos h2, if_pos (Prod.ext h1 h2)]
      · rw [if_neg h2, if_neg fun h => h2 (congrArg Prod.snd h)]
    · rw [if_neg h1, smul_zero, map_zero, if_neg fun h => h1 (congrArg Prod.fst h), smul_zero]
      rfl

/-- The homomorphism of composites induced by a homomorphism of the first factors: the second
representation is applied to every entry of the matrix. -/
noncomputable def whiskerRight {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ') (σ : MatRep κ μ w' w'') :
    ρ.comp σ ⟶ ρ'.comp σ :=
  ⟨Matrix.of fun (c' : ρ'.C × σ.C) (c : ρ.C × σ.C) => σ.toAlgHom (Φ.1 c'.1 c.1) c'.2 c.2,
    fun (c' : ρ'.C × σ.C) (c : ρ.C × σ.C) =>
      (σ.isGradedMatrix (Φ.2.1 c'.1 c.1) c'.2 c.2).congr (by
        show 0 + ρ.deg c.1 - ρ'.deg c'.1 + σ.deg c.2 - σ.deg c'.2
          = 0 + (ρ.deg c.1 + σ.deg c.2) - (ρ'.deg c'.1 + σ.deg c'.2)
        ring),
    fun i => by
      refine Matrix.ext fun (c' : ρ'.C × σ.C) (c : ρ.C × σ.C) => ?_
      have h := congrArg (fun A : Matrix ρ'.C ρ.C (MvPolynomial κ ℚ) =>
        σ.toAlgHom (A c'.1 c.1) c'.2 c.2) (Φ.2.2 i)
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply] at h
      show (∑ j : ρ.C × σ.C, σ.toAlgHom (Φ.1 c'.1 j.1) c'.2 j.2
          * σ.toAlgHom (ρ.toAlgHom (MvPolynomial.X i) j.1 c.1) j.2 c.2)
        = ∑ j : ρ'.C × σ.C, σ.toAlgHom (ρ'.toAlgHom (MvPolynomial.X i) c'.1 j.1) c'.2 j.2
          * σ.toAlgHom (Φ.1 j.1 c.1) j.2 c.2
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact h⟩

/-- The matrix of the homomorphism induced on the first factors. -/
theorem whiskerRight_val {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ') (σ : MatRep κ μ w' w'')
    (c' : ρ'.C × σ.C) (c : ρ.C × σ.C) :
    (whiskerRight Φ σ).1 c' c = σ.toAlgHom (Φ.1 c'.1 c.1) c'.2 c.2 :=
  rfl

/-- The homomorphism of composites induced by a homomorphism of the second factors: the block
diagonal matrix with its matrix in every diagonal block. -/
noncomputable def whiskerLeft (ρ : MatRep ι κ w w') {σ σ' : MatRep κ μ w' w''} (Ψ : σ ⟶ σ') :
    ρ.comp σ ⟶ ρ.comp σ' :=
  ⟨Matrix.of fun (c' : ρ.C × σ'.C) (c : ρ.C × σ.C) => if c'.1 = c.1 then Ψ.1 c'.2 c.2 else 0,
    fun (c' : ρ.C × σ'.C) (c : ρ.C × σ.C) => by
      show HasDegree (if c'.1 = c.1 then Ψ.1 c'.2 c.2 else 0)
        (0 + (ρ.deg c.1 + σ.deg c.2) - (ρ.deg c'.1 + σ'.deg c'.2))
      split_ifs with h
      · exact (Ψ.2.1 c'.2 c.2).congr (by
          rw [h]
          ring)
      · exact HasDegree.zero _,
    fun i => by
      refine Matrix.ext fun (c' : ρ.C × σ'.C) (c : ρ.C × σ.C) => ?_
      have h := congrArg (fun A : Matrix σ'.C σ.C (MvPolynomial μ ℚ) => A c'.2 c.2)
        (Hom.comm Ψ (ρ.toAlgHom (MvPolynomial.X i) c'.1 c.1))
      simp only [Matrix.mul_apply] at h
      show (∑ j : ρ.C × σ.C, (if c'.1 = j.1 then Ψ.1 c'.2 j.2 else 0)
          * σ.toAlgHom (ρ.toAlgHom (MvPolynomial.X i) j.1 c.1) j.2 c.2)
        = ∑ j : ρ.C × σ'.C, σ'.toAlgHom (ρ.toAlgHom (MvPolynomial.X i) c'.1 j.1) c'.2 j.2
          * (if j.1 = c.1 then Ψ.1 j.2 c.2 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_eq_single c'.1
          (fun b _ hb => Finset.sum_eq_zero fun x _ => if_neg (Ne.symm hb))
          (fun hb => absurd (Finset.mem_univ _) hb),
        Finset.sum_eq_single c.1 (fun b _ hb => Finset.sum_eq_zero fun x _ => if_neg hb)
          (fun hb => absurd (Finset.mem_univ _) hb)]
      simpa using h⟩

/-- The matrix of the homomorphism induced on the second factors. -/
theorem whiskerLeft_val (ρ : MatRep ι κ w w') {σ σ' : MatRep κ μ w' w''} (Ψ : σ ⟶ σ')
    (c' : ρ.C × σ'.C) (c : ρ.C × σ.C) :
    (whiskerLeft ρ Ψ).1 c' c = if c'.1 = c.1 then Ψ.1 c'.2 c.2 else 0 :=
  rfl

/-- Composition with a fixed second representation, as a functor of the first. -/
noncomputable def compRight (w : MvPolynomial ι ℚ) (σ : MatRep κ μ w' w'') :
    MatRep ι κ w w' ⥤ MatRep ι μ w w'' where
  obj ρ := ρ.comp σ
  map Φ := whiskerRight Φ σ
  map_id ρ := by
    refine hom_ext (Matrix.ext fun (c' : ρ.C × σ.C) (c : ρ.C × σ.C) => ?_)
    show σ.toAlgHom ((1 : Matrix ρ.C ρ.C (MvPolynomial κ ℚ)) c'.1 c.1) c'.2 c.2
      = (1 : Matrix (ρ.C × σ.C) (ρ.C × σ.C) (MvPolynomial μ ℚ)) c' c
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : c'.1 = c.1
    · rw [if_pos h1, map_one, Matrix.one_apply]
      by_cases h2 : c'.2 = c.2
      · rw [if_pos h2, if_pos (Prod.ext h1 h2)]
      · rw [if_neg h2, if_neg fun h => h2 (congrArg Prod.snd h)]
    · rw [if_neg h1, map_zero, if_neg fun h => h1 (congrArg Prod.fst h)]
      rfl
  map_comp {ρ ρ' ρ''} Φ Φ' := by
    refine hom_ext (Matrix.ext fun (c' : ρ''.C × σ.C) (c : ρ.C × σ.C) => ?_)
    show σ.toAlgHom ((Φ'.1 * Φ.1) c'.1 c.1) c'.2 c.2
      = ∑ j : ρ'.C × σ.C, σ.toAlgHom (Φ'.1 c'.1 j.1) c'.2 j.2 * σ.toAlgHom (Φ.1 j.1 c.1) j.2 c.2
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]

instance (w : MvPolynomial ι ℚ) (σ : MatRep κ μ w' w'') : (compRight w σ).Additive where
  map_add {ρ ρ' Φ Φ'} := by
    refine hom_ext (Matrix.ext fun (c' : ρ'.C × σ.C) (c : ρ.C × σ.C) => ?_)
    show σ.toAlgHom ((Φ.1 + Φ'.1) c'.1 c.1) c'.2 c.2
      = σ.toAlgHom (Φ.1 c'.1 c.1) c'.2 c.2 + σ.toAlgHom (Φ'.1 c'.1 c.1) c'.2 c.2
    rw [Matrix.add_apply, map_add, Matrix.add_apply]

/-- Composition with a fixed first representation, as a functor of the second. -/
noncomputable def compLeft (ρ : MatRep ι κ w w') (w'' : MvPolynomial μ ℚ) :
    MatRep κ μ w' w'' ⥤ MatRep ι μ w w'' where
  obj σ := ρ.comp σ
  map Ψ := whiskerLeft ρ Ψ
  map_id σ := by
    refine hom_ext (Matrix.ext fun (c' : ρ.C × σ.C) (c : ρ.C × σ.C) => ?_)
    show (if c'.1 = c.1 then (1 : Matrix σ.C σ.C (MvPolynomial μ ℚ)) c'.2 c.2 else 0)
      = (1 : Matrix (ρ.C × σ.C) (ρ.C × σ.C) (MvPolynomial μ ℚ)) c' c
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : c'.1 = c.1
    · rw [if_pos h1]
      by_cases h2 : c'.2 = c.2
      · rw [if_pos h2, if_pos (Prod.ext h1 h2)]
      · rw [if_neg h2, if_neg fun h => h2 (congrArg Prod.snd h)]
    · rw [if_neg h1, if_neg fun h => h1 (congrArg Prod.fst h)]
  map_comp {σ σ' σ''} Ψ Ψ' := by
    refine hom_ext (Matrix.ext fun (c' : ρ.C × σ''.C) (c : ρ.C × σ.C) => ?_)
    show (if c'.1 = c.1 then (Ψ'.1 * Ψ.1) c'.2 c.2 else 0)
      = ∑ j : ρ.C × σ'.C, (if c'.1 = j.1 then Ψ'.1 c'.2 j.2 else 0)
        * (if j.1 = c.1 then Ψ.1 j.2 c.2 else 0)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c'.1
      (fun b _ hb => Finset.sum_eq_zero fun x _ => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun hb => absurd (Finset.mem_univ _) hb)]
    simp only [if_true, Matrix.mul_apply, mul_ite, mul_zero]
    split_ifs
    · rfl
    · exact Finset.sum_const_zero.symm

instance (ρ : MatRep ι κ w w') (w'' : MvPolynomial μ ℚ) : (compLeft ρ w'').Additive where
  map_add {σ σ' Ψ Ψ'} := by
    refine hom_ext (Matrix.ext fun (c' : ρ.C × σ'.C) (c : ρ.C × σ.C) => ?_)
    show (if c'.1 = c.1 then (Ψ.1 + Ψ'.1) c'.2 c.2 else 0)
      = (if c'.1 = c.1 then Ψ.1 c'.2 c.2 else 0) + (if c'.1 = c.1 then Ψ'.1 c'.2 c.2 else 0)
    split_ifs
    · rfl
    · rw [add_zero]

/-- The homomorphisms induced on the two factors of a composite commute. -/
theorem whisker_exchange {ρ ρ' : MatRep ι κ w w'} {σ σ' : MatRep κ μ w' w''} (Φ : ρ ⟶ ρ')
    (Ψ : σ ⟶ σ') :
    whiskerRight Φ σ ≫ whiskerLeft ρ' Ψ = whiskerLeft ρ Ψ ≫ whiskerRight Φ σ' := by
  refine hom_ext (Matrix.ext fun (c' : ρ'.C × σ'.C) (c : ρ.C × σ.C) => ?_)
  have h := congrArg (fun A : Matrix σ'.C σ.C (MvPolynomial μ ℚ) => A c'.2 c.2)
    (Hom.comm Ψ (Φ.1 c'.1 c.1))
  simp only [Matrix.mul_apply] at h
  show (∑ j : ρ'.C × σ.C, (if c'.1 = j.1 then Ψ.1 c'.2 j.2 else 0)
      * σ.toAlgHom (Φ.1 j.1 c.1) j.2 c.2)
    = ∑ j : ρ.C × σ'.C, σ'.toAlgHom (Φ.1 c'.1 j.1) c'.2 j.2
      * (if j.1 = c.1 then Ψ.1 j.2 c.2 else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single c'.1
      (fun b _ hb => Finset.sum_eq_zero fun x _ => if_neg (Ne.symm hb))
      (fun hb => absurd (Finset.mem_univ _) hb),
    Finset.sum_eq_single c.1 (fun b _ hb => Finset.sum_eq_zero fun x _ => if_neg hb)
      (fun hb => absurd (Finset.mem_univ _) hb)]
  simpa using h

end MatRep

/-! ### Base change along a composite -/

universe u₁ u₂ u₃ in
/-- Two linear maps between free modules whose matrices correspond under bijections of the index
sets of the bases commute with the linear equivalences given by the bijections. -/
theorem basisEquiv_comm {R : Type u₁} {M M' N N' : Type u₂}
    {G G' H H' : Type u₃} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (b : Module.Basis G R M) (b' : Module.Basis G' R M') (c : Module.Basis H R N)
    (c' : Module.Basis H' R N') (e : G ≃ H) (e' : G' ≃ H') (u : M →ₗ[R] M') (v : N →ₗ[R] N')
    (h : ∀ g g', c'.repr (v (c (e g))) (e' g') = b'.repr (u (b g)) g') (x : M) :
    b'.equiv c' e' (u x) = v (b.equiv c e x) := by
  suffices hs : (b'.equiv c' e').toLinearMap ∘ₗ u = v ∘ₗ (b.equiv c e).toLinearMap from
    LinearMap.congr_fun hs x
  refine b.ext fun g => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
  refine c'.repr.injective (Finsupp.ext fun k => ?_)
  obtain ⟨g', rfl⟩ := e'.surjective k
  rw [h]
  have h1 : ∀ z, c'.repr z (e' g') = (c'.reindex e'.symm).repr z g' := fun z => by
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  rw [h1]
  show (c'.reindex e'.symm).repr ((c'.reindex e'.symm).repr.symm (b'.repr (u (b g)))) g' = _
  rw [LinearEquiv.apply_symm_apply]

variable {n : ℕ} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ} {w'' : MvPolynomial μ ℚ}

/-- The matrix of the homomorphism of base changes induced by a homomorphism of graded
factorizations: the representation applied to every entry of its matrix. -/
theorem matBaseChangeMap_repr (ρ : MatRep ι κ w w') {M N : GradedFactorization ι n w}
    (φ : M ⟶ N) (g : M.Gen) (g' : N.Gen) (a a' : ρ.C) :
    (N.matBaseChange ρ).basis.repr
        ((GradedFactorization.matBaseChangeMap ρ φ).1 ((M.matBaseChange ρ).basis (g, a))) (g', a')
      = ρ.toAlgHom (N.basis.repr (φ.1 (M.basis g)) g') a' a :=
  MatRep.basis_repr_mapLinear φ.1 g a g' a'

open Classical in
/-- The matrix of the homomorphism of base changes given by a homomorphism of representations:
its matrix in every diagonal block. -/
theorem matBaseChangeHom_repr {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ')
    (M : GradedFactorization ι n w) (g g' : M.Gen) (a : ρ.C) (a' : ρ'.C) :
    (M.matBaseChange ρ').basis.repr
        ((matBaseChangeHom Φ M).1 ((M.matBaseChange ρ).basis (g, a))) (g', a')
      = if g = g' then Φ.1 a' a else 0 := by
  show (ρ'.basis M.Gen).repr (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1)
    (ρ.basis M.Gen (g, a))) (g', a') = _
  rw [MatRep.basis_repr, MatRep.basis_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, Finsupp.single_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  split_ifs <;> rfl

/-- The base change along a composite of representations is the iterated base change: the
isomorphism takes the basis element at `((g, a), s)` to the basis element at `(g, (a, s))`. -/
noncomputable def matBaseChangeCompIso (ρ : MatRep ι κ w w') (σ : MatRep κ μ w' w'')
    (M : GradedFactorization ι n w) :
    (M.matBaseChange ρ).matBaseChange σ ≅ M.matBaseChange (ρ.comp σ) :=
  GradedFactorization.isoOfBasisEquiv
    (((M.matBaseChange ρ).matBaseChange σ).basis.equiv (M.matBaseChange (ρ.comp σ)).basis
      (Equiv.prodAssoc M.Gen ρ.C σ.C)).toLinearMap
    (Equiv.prodAssoc M.Gen ρ.C σ.C)
    (fun g => Module.Basis.equiv_apply _ _ _ _)
    (fun _ => rfl)
    (fun _ => (add_assoc _ _ _).symm)
    (fun x => basisEquiv_comm _ _ _ _ _ _ _ _ (by
      rintro ⟨⟨g, a⟩, s⟩ ⟨⟨g', a'⟩, s'⟩
      refine (GradedFactorization.matBaseChange_repr_d (ρ.comp σ) M g g' (a, s) (a', s')).trans ?_
      refine Eq.trans ?_ (GradedFactorization.matBaseChange_repr_d σ (M.matBaseChange ρ) (g, a)
        (g', a') s s').symm
      rw [GradedFactorization.matBaseChange_repr_d ρ M g g' a a']
      rfl) x)

/-- The isomorphism between the iterated base change and the base change along the composite is
natural in the first representation. -/
theorem matBaseChangeCompIso_hom_naturality_left {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ')
    (σ : MatRep κ μ w' w'') (M : GradedFactorization ι n w) :
    GradedFactorization.matBaseChangeMap σ (matBaseChangeHom Φ M)
        ≫ (matBaseChangeCompIso ρ' σ M).hom
      = (matBaseChangeCompIso ρ σ M).hom ≫ matBaseChangeHom (MatRep.whiskerRight Φ σ) M := by
  classical
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  refine basisEquiv_comm ((M.matBaseChange ρ).matBaseChange σ).basis
    ((M.matBaseChange ρ').matBaseChange σ).basis (M.matBaseChange (ρ.comp σ)).basis
    (M.matBaseChange (ρ'.comp σ)).basis (Equiv.prodAssoc M.Gen ρ.C σ.C)
    (Equiv.prodAssoc M.Gen ρ'.C σ.C)
    (GradedFactorization.matBaseChangeMap σ (matBaseChangeHom Φ M)).1
    (matBaseChangeHom (MatRep.whiskerRight Φ σ) M).1 ?_ x
  rintro ⟨⟨g, a⟩, s⟩ ⟨⟨g', a'⟩, s'⟩
  refine (matBaseChangeHom_repr (MatRep.whiskerRight Φ σ) M g g' (a, s) (a', s')).trans ?_
  refine Eq.trans ?_ (matBaseChangeMap_repr σ (matBaseChangeHom Φ M) (g, a) (g', a') s s').symm
  rw [matBaseChangeHom_repr Φ M g g' a a']
  split_ifs
  · rfl
  · rw [map_zero]
    rfl

/-- The isomorphism between the iterated base change and the base change along the composite is
natural in the second representation. -/
theorem matBaseChangeCompIso_hom_naturality_right (ρ : MatRep ι κ w w')
    {σ σ' : MatRep κ μ w' w''} (Ψ : σ ⟶ σ') (M : GradedFactorization ι n w) :
    matBaseChangeHom Ψ (M.matBaseChange ρ) ≫ (matBaseChangeCompIso ρ σ' M).hom
      = (matBaseChangeCompIso ρ σ M).hom ≫ matBaseChangeHom (MatRep.whiskerLeft ρ Ψ) M := by
  classical
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  refine basisEquiv_comm ((M.matBaseChange ρ).matBaseChange σ).basis
    ((M.matBaseChange ρ).matBaseChange σ').basis (M.matBaseChange (ρ.comp σ)).basis
    (M.matBaseChange (ρ.comp σ')).basis (Equiv.prodAssoc M.Gen ρ.C σ.C)
    (Equiv.prodAssoc M.Gen ρ.C σ'.C) (matBaseChangeHom Ψ (M.matBaseChange ρ)).1
    (matBaseChangeHom (MatRep.whiskerLeft ρ Ψ) M).1 ?_ x
  rintro ⟨⟨g, a⟩, s⟩ ⟨⟨g', a'⟩, s'⟩
  refine (matBaseChangeHom_repr (MatRep.whiskerLeft ρ Ψ) M g g' (a, s) (a', s')).trans ?_
  refine Eq.trans ?_ (matBaseChangeHom_repr Ψ (M.matBaseChange ρ) (g, a) (g', a') s s').symm
  rw [MatRep.whiskerLeft_val]
  by_cases h1 : g = g'
  · by_cases h2 : a' = a
    · rw [if_pos h1, if_pos h2]
      exact (if_pos (Prod.ext h1 h2.symm)).symm
    · rw [if_pos h1, if_neg h2]
      exact (if_neg fun h => h2 (congrArg Prod.snd h).symm).symm
  · rw [if_neg h1]
    exact (if_neg fun h => h1 (congrArg Prod.fst h)).symm

end MatrixFactorization
