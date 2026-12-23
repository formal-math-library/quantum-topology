import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Finitely generated normal subalgebras

A normal domain `V` over a perfect field `k` whose fraction field is perfect is the directed union
of its finitely generated normal subalgebras. So statements about `V` can be reduced to Noetherian
normal domains.

## Main results

* `exists_algebraicIndependent_isIntegral`: Noether normalisation for finitely many elements of a
  field.
* `exists_subalgebra_fg_isIntegrallyClosed`: finitely many elements of `V` lie in a finitely
  generated normal subalgebra.
-/

open Polynomial

namespace StatementNotions.EtaleCohomology

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element whose `p ^ N`-th power is separable over `k(x₁, …)` is separable over the field of
the `p ^ N`-th roots of the `xᵢ`. -/
theorem isSeparable_adjoin_of_pow [PerfectField k] [PerfectField K] {ι : Type*} (p : ℕ)
    [ExpChar K p] {N : ℕ} {x y : ι → K} (hy : ∀ i, y i ^ p ^ N = x i) {a : K}
    (ha : IsSeparable (IntermediateField.adjoin k (Set.range x)) (a ^ p ^ N)) :
    IsSeparable (IntermediateField.adjoin k (Set.range y)) a := by
  have : ExpChar k p := (algebraMap k K).expChar (algebraMap k K).injective p
  set F := IntermediateField.adjoin k (Set.range x)
  set F' := IntermediateField.adjoin k (Set.range y)
  let σ : K ≃+* K := (iterateFrobeniusEquiv K p N).symm
  have hσ (z : K) : σ (z ^ p ^ N) = z :=
    (iterateFrobeniusEquiv K p N).symm_apply_eq.mpr (by simp [iterateFrobenius_def])
  let G : IntermediateField k K := (F'.toSubfield.comap σ.toRingHom).toIntermediateField fun r ↦ by
    obtain ⟨r, rfl⟩ := (iterateFrobeniusEquiv k p N).surjective r
    simp [iterateFrobenius_def, hσ]
  have hG : F ≤ G := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change σ (x i) ∈ F'
    rw [← hy, hσ]
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let τ : F →+* F' := ((σ : K →+* K).comp F.subtype).codRestrict F' fun c ↦ hG c.2
  have h : ((minpoly F (a ^ p ^ N)).map τ).Separable := Polynomial.Separable.map ha
  refine h.of_dvd (minpoly.dvd _ _ ?_)
  have h2 : (algebraMap F' K).comp τ = (σ : K →+* K).comp (algebraMap F K) := rfl
  have h3 := Polynomial.hom_eval₂ (minpoly F (a ^ p ^ N)) (algebraMap F K) (σ : K →+* K) (a ^ p ^ N)
  rw [← aeval_def, minpoly.aeval, map_zero] at h3
  rw [aeval_def, eval₂_map, h2, h3]
  exact congr_arg₂ _ (hσ a).symm rfl

/-- A power of an integral element with exponent a power of the characteristic is separable. -/
theorem exists_isSeparable_pow {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ)
    [ExpChar F p] {a : K} (ha : IsIntegral F a) : ∃ n, ∀ m ≥ n, IsSeparable F (a ^ p ^ m) := by
  obtain ⟨g, hg, n, h⟩ := (minpoly.irreducible ha).hasSeparableContraction p
  refine ⟨n, fun m hm ↦ ?_⟩
  have h1 : IsSeparable F (a ^ p ^ n) := hg.of_dvd (minpoly.dvd _ _ (by
    rw [← expand_aeval, h, minpoly.aeval]))
  rw [← mem_separableClosure_iff] at h1 ⊢
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul]
  exact pow_mem h1 _

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Elements that are integral over a polynomial ring and separable over its fraction field lie in
a finitely generated normal algebra that is integral over the polynomial ring. -/
theorem exists_fg_isIntegrallyClosed_of_isSeparable {ι : Type*} [Finite ι] {y : ι → K}
    (hy : AlgebraicIndependent k y) {S : Set K} (hS : S.Finite)
    (hint : ∀ a ∈ S, IsIntegral (Algebra.adjoin k (Set.range y)) a)
    (hsep : ∀ a ∈ S, IsSeparable (IntermediateField.adjoin k (Set.range y)) a) :
    ∃ W : Subalgebra k K, W.FG ∧ S ⊆ W ∧ IsIntegrallyClosed W ∧
      ∀ w ∈ W, IsIntegral (Algebra.adjoin k (Set.range y)) w := by
  let A := Algebra.adjoin k (Set.range y)
  let F := IntermediateField.adjoin k (Set.range y)
  have : IsIntegrallyClosed A := .of_equiv hy.aevalEquiv.toRingEquiv
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp
    ⟨(Set.finite_range y).toFinset, by simp [A]⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let E := IntermediateField.adjoin F S
  have : Algebra.IsSeparable F E := by
    rwa [IntermediateField.isSeparable_adjoin_iff_isSeparable]
  have : Finite S := hS
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun a ha ↦ (hsep a ha).isIntegral
  have : IsScalarTower k A E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A E K := .of_algebraMap_eq fun _ ↦ rfl
  let C := integralClosure A E
  have : Module.Finite A C := IsIntegralClosure.finite A F E C
  have : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  have : Algebra.FiniteType k C := .trans ‹_› inferInstance
  let ψ : C →ₐ[k] K := (E.val.restrictScalars k).comp (C.val.restrictScalars k)
  have hψ : Function.Injective ψ := E.val.injective.comp Subtype.val_injective
  refine ⟨ψ.range, ?_, fun a ha ↦ ?_, ?_, ?_⟩
  · exact (Subalgebra.fg_iff_finiteType _).mpr
      (.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective)
  · exact ⟨⟨⟨a, IntermediateField.subset_adjoin _ _ ha⟩,
      (isIntegral_algebraMap_iff (B := K) E.val.injective).mp (hint a ha)⟩, rfl⟩
  · exact .of_equiv (AlgEquiv.ofInjective ψ hψ).toRingEquiv
  · rintro _ ⟨c, rfl⟩
    exact c.2.map (E.val.restrictScalars A)

/-- Noether normalisation for finitely many elements of a field. -/
theorem exists_algebraicIndependent_isIntegral (k : Type*) {K : Type*} [Field k] [Field K]
    [Algebra k K] {S : Set K} (hS : S.Finite) :
    ∃ (s : ℕ) (x : Fin s → K), AlgebraicIndependent k x ∧ (∀ i, x i ∈ Algebra.adjoin k S) ∧
      ∀ a ∈ S, IsIntegral (Algebra.adjoin k (Set.range x)) a := by
  have : Algebra.FiniteType k (Algebra.adjoin k S) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨hS.toFinset, by simp⟩
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k (Algebra.adjoin k S)
  let φ := (Algebra.adjoin k S).val
  let x (i : Fin s) : K := φ (g (.X i))
  have hφ : φ.comp g = MvPolynomial.aeval x := MvPolynomial.algHom_ext fun i ↦ by simp [x]
  refine ⟨s, x, ?_, fun i ↦ (g (.X i)).2, fun a ha ↦ ?_⟩
  · rw [AlgebraicIndependent, ← hφ]
    exact Subtype.val_injective.comp hg
  · obtain ⟨P, hP, h⟩ := hfin.to_isIntegral ⟨a, Algebra.subset_adjoin ha⟩
    let b (i : Fin s) : Algebra.adjoin k (Set.range x) := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    refine ⟨P.map (MvPolynomial.aeval b).toRingHom, hP.map _, ?_⟩
    have h1 : (algebraMap (Algebra.adjoin k (Set.range x)) K).comp
        (MvPolynomial.aeval b).toRingHom = φ.toRingHom.comp g.toRingHom := by
      have : (Algebra.adjoin k (Set.range x)).val.comp (MvPolynomial.aeval b) = φ.comp g := by
        rw [hφ]
        exact MvPolynomial.algHom_ext fun i ↦ by simp [b]
      exact congr_arg AlgHom.toRingHom this
    rw [eval₂_map, h1]
    exact (Polynomial.hom_eval₂ P g.toRingHom φ.toRingHom _).symm.trans (by rw [h, map_zero])

/-- Over a perfect field, finitely many elements of a perfect field are integral and separable over
a polynomial ring in roots of polynomials in these elements. -/
theorem exists_algebraicIndependent_isSeparable (k : Type*) {K : Type*} [Field k] [Field K]
    [PerfectField k] [PerfectField K] [Algebra k K] {S : Set K} (hS : S.Finite) :
    ∃ (s : ℕ) (y : Fin s → K), AlgebraicIndependent k y ∧
      (∀ i, ∃ n ≠ 0, y i ^ n ∈ Algebra.adjoin k S) ∧
      (∀ a ∈ S, IsIntegral (Algebra.adjoin k (Set.range y)) a) ∧
      ∀ a ∈ S, IsSeparable (IntermediateField.adjoin k (Set.range y)) a := by
  obtain ⟨s, x, hx, hxS, hint⟩ := exists_algebraicIndependent_isIntegral k hS
  obtain ⟨p, _⟩ := ExpChar.exists K
  obtain ⟨N, hN⟩ : ∃ N, ∀ a ∈ S,
      IsSeparable (IntermediateField.adjoin k (Set.range x)) (a ^ p ^ N) := by
    have : ExpChar (IntermediateField.adjoin k (Set.range x)) p :=
      (algebraMap _ K).expChar (FaithfulSMul.algebraMap_injective _ K) p
    refine ((Filter.eventually_all_finite hS (l := Filter.atTop)).mpr fun a ha ↦
      Filter.eventually_atTop.mpr (exists_isSeparable_pow p ?_)).exists
    obtain ⟨P, hP, h⟩ := hint a ha
    refine ⟨P.map (Subalgebra.inclusion
      (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toRingHom, hP.map _, ?_⟩
    rw [eval₂_map]
    exact h
  obtain ⟨y, hy⟩ : ∃ y : Fin s → K, ∀ i, y i ^ p ^ N = x i :=
    ⟨fun i ↦ (iterateFrobeniusEquiv K p N).symm (x i), fun i ↦ by
      rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]⟩
  have hle' : Algebra.adjoin k (Set.range x) ≤ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← hy]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  have hy' : AlgebraicIndependent k y := by
    have : ExpChar k p := (algebraMap k K).expChar (algebraMap k K).injective p
    rw [algebraicIndependent_iff] at hx ⊢
    intro P hP
    refine MvPolynomial.map_injective (iterateFrobenius k p N) (iterateFrobenius k p N).injective
      ((hx _ ?_).trans (map_zero _).symm)
    have h := MvPolynomial.eval₂_comp_left (iterateFrobenius K p N) (algebraMap k K) y P
    rw [← MvPolynomial.aeval_def, hP, map_zero] at h
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, h]
    congr 1
    · ext r
      simp [iterateFrobenius_def]
    · ext i
      simp [iterateFrobenius_def, hy]
  refine ⟨s, y, hy', fun i ↦
    ⟨p ^ N, pow_ne_zero _ (expChar_pos K p).ne', hy i ▸ hxS i⟩, fun a ha ↦ ?_, fun a ha ↦
    isSeparable_adjoin_of_pow p hy (hN a ha)⟩
  obtain ⟨P, hP, h⟩ := hint a ha
  refine ⟨P.map (Subalgebra.inclusion hle').toRingHom, hP.map _, ?_⟩
  rw [eval₂_map]
  exact h

/-- An element of the fraction field of a normal domain that is integral over a subalgebra of the
domain lies in the domain. -/
theorem mem_range_of_isIntegral_of_le {V : Type*} [CommRing V] [Algebra k V] [Algebra V K]
    [IsScalarTower k V K] [IsFractionRing V K] [IsIntegrallyClosed V] {A : Subalgebra k K}
    (hA : A ≤ (IsScalarTower.toAlgHom k V K).range) {w : K} (hw : IsIntegral A w) :
    w ∈ (IsScalarTower.toAlgHom k V K).range := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k V K) (IsFractionRing.injective V K)
  let θ : A →+* V := (e.symm.toAlgHom.comp (Subalgebra.inclusion hA)).toRingHom
  have hθ : (algebraMap V K).comp θ = algebraMap A K :=
    RingHom.ext fun a ↦ congr_arg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion hA a))
  obtain ⟨P, hP, h⟩ := hw
  exact IsIntegrallyClosed.isIntegral_iff.mp ⟨P.map θ, hP.map θ, by rw [eval₂_map, hθ, h]⟩

/-- A normal domain with perfect fraction field over a perfect field `k` is the directed union of
its finitely generated normal `k`-subalgebras. -/
theorem exists_subalgebra_fg_isIntegrallyClosed (k : Type*) {V : Type*} (K : Type*) [Field k]
    [PerfectField k] [CommRing V] [Algebra k V] [Field K] [PerfectField K] [Algebra V K]
    [IsFractionRing V K] [IsIntegrallyClosed V] {S : Set V} (hS : S.Finite) :
    ∃ V₀ : Subalgebra k V, V₀.FG ∧ S ⊆ V₀ ∧ IsIntegrallyClosed V₀ := by
  let _ : Algebra k K := ((algebraMap V K).comp (algebraMap k V)).toAlgebra
  have : IsScalarTower k V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨s, y, hy, hyS, hint, hsep⟩ :=
    exists_algebraicIndependent_isSeparable k (hS.image (algebraMap V K))
  obtain ⟨W, hW, hSW, hc, hWA⟩ := exists_fg_isIntegrallyClosed_of_isSeparable hy
    (hS.image (algebraMap V K)) hint hsep
  let f := IsScalarTower.toAlgHom k V K
  have hf : Function.Injective f := IsFractionRing.injective V K
  have hWV : W ≤ f.range := fun w hw ↦ mem_range_of_isIntegral_of_le (by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := hyS i
    have h2 : Algebra.adjoin k (algebraMap V K '' S) ≤ f.range := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, -, rfl⟩
      exact ⟨a, rfl⟩
    obtain ⟨v, hv⟩ := h2 h
    exact IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (Nat.pos_of_ne_zero hn)
      (hv ▸ isIntegral_algebraMap)) (hWA w hw)
  have hmap : (W.comap f).map f = W := by
    rw [Subalgebra.map_comap_eq, inf_eq_left.mpr hWV]
  exact ⟨W.comap f, Subalgebra.fg_of_fg_map _ f hf (by rwa [hmap]), fun a ha ↦ hSW ⟨a, ha, rfl⟩,
    .of_equiv (((W.comap f).equivMapOfInjective f hf).trans
      (Subalgebra.equivOfEq _ _ hmap)).symm.toRingEquiv⟩

end StatementNotions.EtaleCohomology
