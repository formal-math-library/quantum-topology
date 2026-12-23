import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumLoci
import Canon.StatementNotions.WebsterWilliamson.OpenCell

/-!
# The points of a quotient stack over its base field

A point of an atlas with coordinates in the finite base field gives a geometric point that is
isomorphic to its image under the Frobenius map. Every stratum of the stack of a closed braid has
such a point.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {x : S.Points A} (hx : IsSmooth x)

/-- A smooth point, as a scheme over the field `F`. -/
def QuotientStack.IsSmooth.scheme : LisseEtale S F :=
  ⟨⟨.of k (F ⊗[k] A), Algebra.TensorProduct.includeLeft,
    QuotientStack.mapPoint Algebra.TensorProduct.includeRight x⟩,
    RingHom.finiteType_algebraMap.2 inferInstance, hx.mapPoint _ (formallyEtale_includeRight F)⟩

variable (e : A →ₐ[k] F)

/-- The point of an atlas with given coordinates. -/
def atlasPoint : GeometricPoint S F :=
  ⟨hx.scheme F, Algebra.TensorProduct.lift (AlgHom.id k F) e fun _ _ ↦ .all _ _,
    Algebra.TensorProduct.lift_comp_includeLeft ..⟩

theorem value_atlasPoint (c : F) (a : A) : (atlasPoint F hx e).value (c ⊗ₜ a) = c * e a :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) c a

theorem semiValue_atlasPoint (c : SemiInvariant S) :
    (atlasPoint F hx e).semiValue c = e (c.value x) := by
  have h := c.map_value (Algebra.TensorProduct.includeRight : A →ₐ[k] F ⊗[k] A) x
  refine (congrArg (atlasPoint F hx e).value h.symm).trans ?_
  exact (value_atlasPoint F hx e 1 (c.value x)).trans (one_mul _)

variable (k A) in
/-- An automorphism of `F` on the first factor. -/
def leftMap (σ : F ≃ₐ[k] F) : F ⊗[k] A →ₐ[k] F ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)

omit [Fintype k] [Algebra.IsAlgebraic k F] [Algebra.FiniteType k A] in
theorem leftMap_comp (σ τ : F ≃ₐ[k] F) (h : ∀ c, σ (τ c) = c) :
    (leftMap k F A σ).comp (leftMap k F A τ) = AlgHom.id k _ :=
  Algebra.TensorProduct.ext' fun c a ↦ congrArg (· ⊗ₜ a) (h c)

omit [Fintype k] [Algebra.IsAlgebraic k F] [Algebra.FiniteType k A] in
theorem mapPoint_leftMap (x : S.Points A) (σ : F ≃ₐ[k] F) : (1 : S.Group (F ⊗[k] A)) •
      QuotientStack.mapPoint (Algebra.TensorProduct.includeRight : A →ₐ[k] F ⊗[k] A) x =
    QuotientStack.mapPoint (leftMap k F A σ)
      (QuotientStack.mapPoint Algebra.TensorProduct.includeRight x) := by
  refine (one_smul _ _).trans (Eq.trans ?_ (mapPoint_comp ..))
  exact congrArg (QuotientStack.mapPoint · x)
    (AlgHom.ext fun a ↦ congrArg (· ⊗ₜ a) (map_one σ).symm)

/-- The conjugate of a point has the conjugate coordinates. -/
theorem nonempty_conj_atlasPoint_iso (σ : F ≃ₐ[k] F) : Nonempty
    ((GeometricPoint.conj σ).obj (atlasPoint F hx e) ≅ atlasPoint F hx (σ.toAlgHom.comp e)) := by
  let p := (LisseEtale.conj σ.symm).obj (hx.scheme F)
  have h (τ : F ≃ₐ[k] F) : mapGroup (leftMap k F A τ) (1 : S.Group (F ⊗[k] A)) * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have h₁ : (leftMap k F A σ.symm).comp (hx.scheme F).structureMap = p.structureMap :=
    AlgHom.ext fun c ↦ rfl
  have h₂ : (leftMap k F A σ).comp p.structureMap = (hx.scheme F).structureMap :=
    AlgHom.ext fun c ↦ congrArg (· ⊗ₜ 1) (σ.apply_symm_apply c)
  let i : p ≅ hx.scheme F :=
    { hom := .mk (p := p) (leftMap k F A σ.symm) h₁ 1 (mapPoint_leftMap F x σ.symm)
      inv := .mk (q := p) (leftMap k F A σ) h₂ 1 (mapPoint_leftMap F x σ)
      hom_inv_id := LisseEtale.Hom.ext (leftMap_comp F σ.symm σ σ.symm_apply_apply) (h σ.symm)
      inv_hom_id := LisseEtale.Hom.ext (leftMap_comp F σ σ.symm σ.apply_symm_apply) (h σ) }
  refine ⟨GeometricPoint.isoMk i (Algebra.TensorProduct.ext' fun c a ↦ ?_)⟩
  refine (congrArg σ (value_atlasPoint F hx e (σ.symm c) a)).trans ?_
  refine Eq.trans ?_ (value_atlasPoint F hx (σ.toAlgHom.comp e) c a).symm
  rw [map_mul, σ.apply_symm_apply]
  rfl

variable [IsAlgClosure k F] {r : ℕ}

variable {F} in
/-- The closed points of the charts of a smooth point are geometric points. -/
theorem exists_prime_atlasPoint_eq (P : PrimeSpectrum (F ⊗[k] A)) (hP : P.asIdeal.IsMaximal) :
    ∃ e : A →ₐ[k] F, (atlasPoint F hx e).prime = P := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let := Ideal.Quotient.field P.asIdeal
  have : Module.Finite F (F ⊗[k] A ⧸ P.asIdeal) := finite_of_finite_type_of_isJacobsonRing _ _
  let i : F ≃ₐ[F] F ⊗[k] A ⧸ P.asIdeal :=
    .ofBijective (Algebra.ofId _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let g : F ⊗[k] A →ₐ[F] F := i.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F P.asIdeal)
  let e : A →ₐ[k] F := (g.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have h : (atlasPoint F hx e).value = g.restrictScalars k :=
    Algebra.TensorProduct.ext' fun c b ↦ (value_atlasPoint F hx e c b).trans
      ((map_smul g c (1 ⊗ₜ b)).symm.trans (by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl))
  refine ⟨e, PrimeSpectrum.ext (Ideal.ext fun t ↦ ?_)⟩
  refine (Eq.congr_left (congr($h t))).trans ?_
  exact (map_eq_zero_iff i.symm i.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- The image of a point of an atlas under a power of the Frobenius map. -/
theorem nonempty_iterate_frobeniusPoint_iso (m : ℕ) :
    Nonempty (frobeniusPoint^[m] (atlasPoint F hx e).toPoint ≅ (atlasPoint F hx
      ((FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ m).toAlgHom.comp e)).toPoint) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k F
  induction m with
  | zero => exact ⟨.refl _⟩
  | succ m h =>
    obtain ⟨i⟩ := h
    obtain ⟨i₁⟩ := GrothendieckTopology.Point.nonempty_map_iso i (LisseEtale.conj σ.symm)
      (lisseEtaleTopology S F)
    obtain ⟨i₂⟩ := GeometricPoint.nonempty_frobeniusPoint_iso
      (atlasPoint F hx ((σ ^ m).toAlgHom.comp e))
    obtain ⟨i₃⟩ := nonempty_conj_atlasPoint_iso F hx ((σ ^ m).toAlgHom.comp e) σ
    obtain ⟨i₄⟩ := GeometricPoint.nonempty_toPoint_iso i₃
    rw [Function.iterate_succ_apply', pow_succ']
    exact ⟨i₁ ≪≫ i₂ ≪≫ i₄⟩

omit [IsAlgClosure k F] in
theorem frobenius_pow_apply (m : ℕ) (a : F) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ m) a = a ^ Fintype.card k ^ m :=
  congr($((AlgEquiv.coe_pow _ m).trans
    (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k F m)) a)

/-- The point of an atlas with coordinates in the field with `q ^ r` elements is its own image under
the `r`-th power of the Frobenius map. -/
theorem nonempty_iterate_atlasPoint_iso (h : ∀ a, e a ^ Fintype.card k ^ r = e a) :
    Nonempty (frobeniusPoint^[r] (atlasPoint F hx e).toPoint ≅ (atlasPoint F hx e).toPoint) := by
  have h' := nonempty_iterate_frobeniusPoint_iso F hx e r
  rwa [show (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ r).toAlgHom.comp e = e from
    AlgHom.ext fun a ↦ (frobenius_pow_apply F r (e a)).trans (h a)] at h'

end

open braidStack in
/-- Every stratum of the stack of a closed braid has a geometric point that is its own image under
the Frobenius map. -/
theorem exists_rationalPoint [IsAlgClosure k F] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (J : Finset (Fin w.length)) : ∃ P : GeometricPoint (braidStack w k) F,
      (∀ a, P.semiValue (letter w k a) = 0 ↔ a ∈ J) ∧
        Nonempty (frobeniusPoint P.toPoint ≅ P.toPoint) := by
  obtain ⟨v, hv, hdet⟩ := exists_eval (k := k) J
  let e : CoordinateRing w k →ₐ[k] k :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (determinant w k)) (f := MvPolynomial.aeval v)
      (by
        rintro ⟨_, n, rfl⟩
        simp [hdet])
  have he (a) : e (entry a (universalPoint w k)) = v (entryPlace a) := by
    rw [entry_universalPoint]
    exact (IsLocalization.lift_eq _ _).trans (MvPolynomial.aeval_X ..)
  let e' : CoordinateRing w k →ₐ[k] F := (Algebra.ofId k F).comp e
  refine ⟨atlasPoint F (isAtlas_universalPoint w k).1 e', fun a ↦ ?_,
    nonempty_iterate_atlasPoint_iso F _ e' (r := 1) fun a ↦ ?_⟩
  · rw [semiValue_atlasPoint, ← hv]
    exact (map_eq_zero (algebraMap k F)).trans (Eq.congr_left (he a))
  · rw [pow_one]
    exact (map_pow (algebraMap k F) _ _).symm.trans (congrArg _ (FiniteField.pow_card _))

end WebsterWilliamson
