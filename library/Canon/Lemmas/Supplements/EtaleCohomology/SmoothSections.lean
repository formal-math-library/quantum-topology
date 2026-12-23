import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.Smooth
import Canon.Lemmas.Supplements.EtaleCohomology.Contraction

/-!
# Smooth schemes over two bases with a section

Let `E` be smooth over two algebras `P` and `R`, with a section `σ` over `R`. By smooth base change,
the complement of a hypersurface in a strict localisation of `R` has the same cohomology as the
complement of the hypersurface with the same inverse image in a strict localisation of `P`. If `P`
is an affine space, the point is the origin, and the hypersurface is homogeneous, then this is the
cohomology of the complement of the hypersurface in the affine space.

## Main results

* `EtaleCohomology.exists_isTorsionEquiv_of_section`: the comparison of `P` and `R`.
* `EtaleCohomology.isTorsionEquiv_of_isHomogeneous`: the cohomology for an affine space.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
  ComparisonTheorems.GeometricCanonicalBasis
open scoped TensorProduct

namespace Supplements.EtaleCohomology

section

variable {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k} {N : ℕ} {A B A' B' : Type u}
  [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra A B] [Algebra k A']
  [Algebra k B'] [Algebra A A'] [Algebra B B']

/-- The homomorphism between the localisations of two rings at the same element is an equivalence,
if and only if the base change of the first localisation is one. -/
theorem isTorsionEquiv_iff_includeLeft [Algebra k A] [IsScalarTower k A A'] (a : A)
    [IsLocalization.Away a A'] [IsLocalization.Away (algebraMap A B a) B'] {φ : A' →ₐ[k] B'}
    (hφ : ∀ x, φ (algebraMap A A' x) = algebraMap B B' (algebraMap A B x)) :
    J.IsTorsionEquiv N φ ↔
      J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[A] B) := by
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := A') (B := B)
  let e : A' ⊗[A] B ≃ₐ[B] B' := IsLocalization.algEquiv (.powers (algebraMap A B a)) _ _
  have he₀ : e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = φ.toRingHom :=
    IsLocalization.ringHom_ext (.powers a) (RingHom.ext fun x ↦
      ((congr_arg e (Algebra.TensorProduct.tmul_one_eq_one_tmul x)).trans (e.commutes _)).trans
        (hφ x).symm)
  have he (x : A') : e (x ⊗ₜ 1) = φ x := congr($he₀ x)
  let e' : A' ⊗[A] B ≃ₐ[k] B' :=
    .ofRingEquiv (f := e.toRingEquiv) fun c ↦ (he _).trans (φ.commutes c)
  have h : (e' : A' ⊗[A] B →ₐ[k] B').comp Algebra.TensorProduct.includeLeft = φ := AlgHom.ext he
  have he' := FlasqueComplex.isTorsionEquiv_algEquiv (J := J) (N := N) e'
  exact ⟨fun h' ↦ .of_comp_left he' (h ▸ h'), fun h' ↦ h ▸ he'.comp h'⟩

end

/-- A homomorphism that takes `a` to a unit extends to the localisation at `a`. -/
theorem exists_algHom_of_away {k A A' B : Type*} [CommRing k] [CommRing A] [CommRing A']
    [CommRing B] [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra A A'] [IsScalarTower k A A']
    (a : A) [IsLocalization.Away a A'] {f : A →ₐ[k] B} (hf : IsUnit (f a)) :
    ∃ φ : A' →ₐ[k] B, ∀ x, φ (algebraMap A A' x) = f x :=
  ⟨IsLocalization.liftAlgHom (M := .powers a) (f := f)
    (by rintro ⟨_, n, rfl⟩; simpa using hf.pow n), fun x ↦ IsLocalization.lift_eq _ x⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- **Smooth base change** for the localisations of strictly local rings over `P` and over a smooth
algebra `E` at the same element. -/
theorem isTorsionEquiv_of_weaklyEtale (P E : Type u) {O C O' C' : Type u} [CommRing P] [CommRing E]
    [CommRing O] [CommRing C] [Algebra P E] [Algebra.Smooth P E] [Algebra P O]
    [Algebra.WeaklyEtale P O] [IsLocalRing O] [HasEtaleSections O] [IsLocalRing C]
    [HasEtaleSections C] [Algebra E C] [Algebra.WeaklyEtale E C] [Algebra O C]
    [IsLocalHom (algebraMap O C)] [Algebra P C] [IsScalarTower P O C] [IsScalarTower P E C]
    [CommRing O'] [CommRing C'] [Algebra k O] [Algebra k O'] [Algebra k C'] [Algebra O O']
    [IsScalarTower k O O'] [Algebra C C'] (a : O) [IsLocalization.Away a O']
    [IsLocalization.Away (algebraMap O C a) C'] {φ : O' →ₐ[k] C'}
    (hφ : ∀ x, φ (algebraMap O O' x) = algebraMap C C' (algebraMap O C x)) :
    J.IsTorsionEquiv N φ := by
  let f : O ⊗[P] E →ₐ[O] C := Algebra.TensorProduct.lift (Algebra.ofId O C)
    (IsScalarTower.toAlgHom P E C) fun _ _ ↦ .all _ _
  let := f.toRingHom.toAlgebra
  have : IsScalarTower O (O ⊗[P] E) C := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let := Algebra.TensorProduct.rightAlgebra (R := P) (A := O) (B := E)
  have : IsScalarTower E (O ⊗[P] E) C := .of_algebraMap_eq fun x ↦ by
    change _ = f (1 ⊗ₜ x)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have : Algebra.WeaklyEtale E (O ⊗[P] E) :=
    weaklyEtale_of_algEquiv (Algebra.TensorProduct.commRight P E O)
  have := weaklyEtale_of_isScalarTower E (O ⊗[P] E) C
  exact (isTorsionEquiv_iff_includeLeft a hφ).2
    (isTorsionEquiv_includeLeft_of_isLocalHom J hN O' (O ⊗[P] E) C)

/-- Let `E` be smooth over `P` and over `R`, with a section `σ` over `R`. If `g : P` and `r : R` are
associated over `E`, then the localisations of strictly local rings over `P` and `R` at these
elements have the same cohomology. -/
theorem exists_isTorsionEquiv_of_section {P R E T : Type u} [CommRing P] [CommRing R] [CommRing E]
    [CommRing T] [Algebra k P] [Algebra k R] [Algebra k E] [Algebra P E] [IsScalarTower k P E]
    [Algebra.Smooth P E] [Algebra R E] [IsScalarTower k R E] [Algebra.Smooth R E] (σ : E →ₐ[R] R)
    [Algebra R T] [IsLocalRing T] [HasEtaleSections T] [Algebra.WeaklyEtale R T] {g : P} {r : R}
    (h : Associated (algebraMap P E g) (algebraMap R E r)) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O) (_ : Algebra P O) (_ : IsScalarTower k P O)
      (f : O →+* T), IsStrictLocalization P O ∧ IsLocalHom f ∧
      (∀ p, f (algebraMap P O p) = algebraMap R T (σ (algebraMap P E p))) ∧
      ∀ (O' T' : Type u) [CommRing O'] [CommRing T'] [Algebra k O'] [Algebra k T'] [Algebra O O']
        [IsScalarTower k O O'] [Algebra T T'] [IsLocalization.Away (algebraMap P O g) O']
        [IsLocalization.Away (algebraMap R T r) T'] (φ : O' →ₐ[k] T'),
        (∀ x, φ (algebraMap O O' x) = algebraMap T T' (f x)) → J.IsTorsionEquiv N φ := by
  let : Algebra E T := ((algebraMap R T).comp σ.toRingHom).toAlgebra
  have : IsScalarTower R E T := .of_algebraMap_eq fun x ↦
    (congr_arg (algebraMap R T) (σ.commutes x)).symm
  obtain ⟨C, _, _, _, _, hC, _⟩ := exists_isStrictLocalization_isLocalHom E T
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  let : Algebra P C := ((algebraMap E C).comp (algebraMap P E)).toAlgebra
  have : IsScalarTower P E C := .of_algebraMap_eq' rfl
  let : Algebra R C := ((algebraMap E C).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E C := .of_algebraMap_eq' rfl
  have : IsScalarTower R C T := .to₁₃₄ R E C T
  let : Algebra k C := ((algebraMap E C).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E C := .of_algebraMap_eq' rfl
  obtain ⟨O, _, _, _, _, hO, _⟩ := exists_isStrictLocalization_isLocalHom P C
  obtain ⟨B, _, _, _, _, hB, _⟩ := exists_isStrictLocalization_isLocalHom R C
  have := hO.isLocalRing
  have := hO.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hO.ind_etaleAlgebras
  have := hB.isLocalRing
  have := hB.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hB.ind_etaleAlgebras
  let : Algebra k O := ((algebraMap P O).comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P O := .of_algebraMap_eq' rfl
  let : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq' rfl
  refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance,
    (algebraMap C T).comp (algebraMap O C), hO, inferInstance, fun p ↦ ?_,
    fun O' T' _ _ _ _ _ _ _ _ _ φ hφ ↦ ?_⟩
  · rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply P O C,
      IsScalarTower.algebraMap_apply P E C, ← IsScalarTower.algebraMap_apply E C T]
    rfl
  · let C' := Localization.Away (algebraMap O C (algebraMap P O g))
    let B' := Localization.Away (algebraMap R B r)
    have : IsScalarTower k P C := .to₁₂₄ k P E C
    have : IsScalarTower k O C := .to₁₃₄ k P O C
    have : IsScalarTower k R C := .to₁₂₄ k R E C
    have : IsScalarTower k B C := .to₁₃₄ k R B C
    let : Algebra B T := ((algebraMap C T).comp (algebraMap B C)).toAlgebra
    have : IsScalarTower B C T := .of_algebraMap_eq' rfl
    have : IsScalarTower R B T := .to₁₂₄ R B C T
    have : IsLocalHom (algebraMap B T) := RingHom.isLocalHom_comp _ _
    -- the localisations of the rings `C` and `T` at associated elements
    have h₁ : Associated (algebraMap O C (algebraMap P O g))
        (algebraMap B C (algebraMap R B r)) := by
      rw [← IsScalarTower.algebraMap_apply P O C, ← IsScalarTower.algebraMap_apply R B C,
        IsScalarTower.algebraMap_apply P E C, IsScalarTower.algebraMap_apply R E C]
      exact h.map (algebraMap E C)
    have h₂ : algebraMap C T (algebraMap B C (algebraMap R B r)) = algebraMap R T r := by
      rw [← IsScalarTower.algebraMap_apply R B C, ← IsScalarTower.algebraMap_apply R C T]
    have : IsLocalization.Away (algebraMap B C (algebraMap R B r)) C' := .of_associated h₁
    have : IsLocalization.Away (algebraMap B T (algebraMap R B r)) T' := h₂.symm ▸ ‹_›
    have : IsLocalization.Away (algebraMap C T (algebraMap O C (algebraMap P O g))) T' :=
      .of_associated (r := algebraMap R T r) (h₂ ▸ (h₁.map (algebraMap C T)).symm)
    obtain ⟨φ₁, hφ₁⟩ := exists_algHom_of_away (A' := O') (algebraMap P O g)
      (f := (IsScalarTower.toAlgHom k C C').comp (IsScalarTower.toAlgHom k O C))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap O C (algebraMap P O g)))
    obtain ⟨φ₂, hφ₂⟩ := exists_algHom_of_away (A' := C') (algebraMap O C (algebraMap P O g))
      (f := ({ (algebraMap T T').comp (algebraMap C T) with
        commutes' c := by
          refine Eq.trans ?_ (φ.commutes c)
          rw [IsScalarTower.algebraMap_apply k O O', hφ, IsScalarTower.algebraMap_apply k O C]
          rfl } : C →ₐ[k] T')) (IsLocalization.Away.algebraMap_isUnit _)
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_away (A' := B') (algebraMap R B r)
      (f := (IsScalarTower.toAlgHom k C C').comp (IsScalarTower.toAlgHom k B C))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap B C (algebraMap R B r)))
    replace hφ₁ (x : O) : φ₁ (algebraMap O O' x) = algebraMap C C' (algebraMap O C x) := hφ₁ x
    replace hφ₂ (x : C) : φ₂ (algebraMap C C' x) = algebraMap T T' (algebraMap C T x) := hφ₂ x
    replace hψ (x : B) : ψ (algebraMap B B' x) = algebraMap C C' (algebraMap B C x) := hψ x
    have h : φ₂.comp φ₁ = φ := AlgHom.coe_ringHom_injective
      (IsLocalization.ringHom_ext (.powers (algebraMap P O g)) (RingHom.ext fun x ↦
        ((congr_arg φ₂ (hφ₁ x)).trans (hφ₂ _)).trans (hφ x).symm))
    rw [← h]
    refine .comp ?_ (isTorsionEquiv_of_weaklyEtale J hN P E (algebraMap P O g) hφ₁)
    exact .of_comp_right (isTorsionEquiv_of_weaklyEtale J hN R E (algebraMap R B r) hψ)
      (isTorsionEquiv_of_weaklyEtale J hN R R (C := T) (algebraMap R B r) fun x ↦
        (congr_arg φ₂ (hψ x)).trans (hφ₂ _))

/-- Let `E` be smooth over an affine space and over `R`, with a section `σ` over `R`. At a point of
`R` over the origin, the complement of the zeros of a homogeneous polynomial has the same cohomology
as its inverse image in the strict localisation. -/
theorem isTorsionEquiv_of_isHomogeneous {ι : Type} {g : MvPolynomial ι k} {d : ℕ}
    (hg : g.IsHomogeneous d) {R E T T' : Type u} [CommRing R] [CommRing E] [CommRing T]
    [CommRing T'] [Algebra k R] [Algebra k E] [Algebra (MvPolynomial ι k) E]
    [IsScalarTower k (MvPolynomial ι k) E] [Algebra.Smooth (MvPolynomial ι k) E] [Algebra R E]
    [IsScalarTower k R E] [Algebra.Smooth R E]
    (σ : E →ₐ[R] R) [Algebra R T] [IsLocalRing T] [HasEtaleSections T] [Algebra.WeaklyEtale R T]
    {r : R} (h : Associated (algebraMap (MvPolynomial ι k) E g) (algebraMap R E r)) {ε : T →+* k}
    [IsLocalHom ε] (hε : ∀ p : MvPolynomial ι k, ε (algebraMap R T (σ (algebraMap _ E p))) =
      MvPolynomial.constantCoeff p) [Algebra k T'] [Algebra T T']
    [IsLocalization.Away (algebraMap R T r) T'] {φ : Localization.Away g →ₐ[k] T'}
    (hφ : ∀ p : MvPolynomial ι k, φ (algebraMap _ _ p) =
      algebraMap T T' (algebraMap R T (σ (algebraMap _ E p)))) : J.IsTorsionEquiv N φ := by
  let P := MvPolynomial ι k
  let P' := Localization.Away g
  obtain ⟨O, _, _, _, _, f, hO, _, hf, H⟩ := exists_isTorsionEquiv_of_section J hN σ (T := T) h
  have := hO.isLocalRing
  have := hO.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hO.ind_etaleAlgebras
  have : IsLocalHom (ε.comp f) := RingHom.isLocalHom_comp _ _
  let O' := Localization.Away (algebraMap P O g)
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_away (A' := P') g
    (f := (IsScalarTower.toAlgHom k O O').comp (IsScalarTower.toAlgHom k P O))
    (IsLocalization.Away.algebraMap_isUnit (algebraMap P O g))
  have hψ' : J.IsTorsionEquiv N ψ := (isTorsionEquiv_iff_includeLeft (B := O) g hψ).2
    (isTorsionEquiv_away_of_isHomogeneous J hN (ε := ε.comp f)
      (RingHom.ext fun p ↦ (congr_arg ε (hf p)).trans (hε p)) hg)
  have hf' (p : P) : algebraMap T T' (f (algebraMap P O p)) = φ (algebraMap P P' p) :=
    (congr_arg (algebraMap T T') (hf p)).trans (hφ p).symm
  obtain ⟨χ, hχ⟩ := exists_algHom_of_away (A' := O') (algebraMap P O g)
    (f := ({ (algebraMap T T').comp f with
      commutes' c := by
        refine Eq.trans ?_ (φ.commutes c)
        rw [IsScalarTower.algebraMap_apply k P O, IsScalarTower.algebraMap_apply k P P']
        exact hf' _ } : O →ₐ[k] T'))
    ((hf' g).symm ▸ (IsLocalization.Away.algebraMap_isUnit g).map φ)
  have h : χ.comp ψ = φ := AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (.powers g) (RingHom.ext fun p ↦
      ((congr_arg χ (hψ p)).trans (hχ _)).trans (hf' p)))
  exact h ▸ (H O' T' χ hχ).comp hψ'

end Supplements.EtaleCohomology
