import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.StrictLocalization
import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Strict localisations of normal domains

A strict localisation of a normal domain is a normal domain.

## Main results

* `EtaleCohomology.IsStrictLocalization.isDomain`
* `EtaleCohomology.IsStrictLocalization.isIntegrallyClosed`
-/

universe u

open CategoryTheory Limits TensorProduct Polynomial Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology

/-- Étale algebras over a domain are algebraic. -/
lemma isAlgebraic_of_etale (A E : Type*) [CommRing A] [IsDomain A] [CommRing E] [Algebra A E]
    [Algebra.Etale A E] : Algebra.IsAlgebraic A E := by
  let F := FractionRing A
  have := Algebra.FormallyUnramified.finite_of_free F (F ⊗[A] E)
  have : Algebra.IsAlgebraic A (F ⊗[A] E) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := F)).2 inferInstance
  exact .of_injective (includeRight : E →ₐ[A] F ⊗[A] E)
    (includeRight_injective (IsFractionRing.injective A F))

section Etale

variable {A E : Type u} [CommRing A] [IsDomain A] [CommRing E] [Algebra A E] [Algebra.Etale A E]
  [IsIntegrallyClosed A]

/-- In an étale algebra over a normal domain, every element is, up to a factor in the domain,
invertible on an open and closed subset and zero on the complement. -/
lemma exists_isIdempotentElem_mul_eq (a : E) : ∃ (e b : E) (s : A), s ≠ 0 ∧ IsIdempotentElem e ∧
    e * a = a ∧ a * b = s • e := by
  let F := FractionRing A
  obtain ⟨ι, _, L, _, _, φ, -⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (F ⊗[A] E)).1 inferInstance
  let i : E →ₐ[A] F ⊗[A] E := includeRight
  have hi : Function.Injective i := includeRight_injective (IsFractionRing.injective A F)
  let y := φ.symm fun j => (φ (i a) j)⁻¹
  have hy : i a * y * i a = i a := φ.injective (by
    ext j
    simp only [y, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
    exact mul_inv_mul_cancel _)
  have hy' : i a * y * (i a * y) = i a * y := by rw [← mul_assoc, hy]
  obtain ⟨e, he⟩ := exists_one_tmul_eq_of_isIntegralElem (R := A) (S := E) (F := F) (v := i a * y)
    ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_X, pow_two, hy', sub_self]⟩
  have he : i e = i a * y := he
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors A) (TensorProduct.mk A F E 1) y
  refine ⟨e, b, s, nonZeroDivisors.ne_zero s.2, hi ?_, hi ?_, hi ?_⟩
  · rw [map_mul, he, hy']
  · rw [map_mul, he, hy]
  · rw [map_mul, map_smul]
    refine (congr_arg (i a * ·) hs.symm).trans ?_
    rw [mul_smul_comm]
    exact congr_arg ((s : A) • ·) he.symm

/-- An étale algebra over a normal domain is closed under integral fractions. -/
lemma exists_smul_eq_of_scaleRoots {s : A} (hs : s ≠ 0) {c : E} {p : E[X]} (hp : p.Monic)
    (h : eval c (p.scaleRoots (algebraMap A E s)) = 0) : ∃ z : E, s • z = c := by
  let F := FractionRing A
  let i : E →ₐ[A] F ⊗[A] E := includeRight
  have hi : Function.Injective i := includeRight_injective (IsFractionRing.injective A F)
  have hs' : algebraMap A F s ≠ 0 := by simpa using hs
  let v : F ⊗[A] E := (algebraMap A F s)⁻¹ ⊗ₜ c
  have hv : i (algebraMap A E s) * v = i c := by
    rw [i.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul', Algebra.smul_def,
      mul_inv_cancel₀ hs']
    rfl
  have hu : IsUnit (i (algebraMap A E s)) := by
    rw [i.commutes, IsScalarTower.algebraMap_apply A F]
    exact hs'.isUnit.map _
  obtain ⟨z, hz⟩ := exists_one_tmul_eq_of_isIntegralElem (R := A) (S := E) (F := F) (v := v)
    ⟨p, hp, (hu.pow p.natDegree).mul_right_eq_zero.1 (by
      have h' := scaleRoots_eval₂_mul (i : E →+* F ⊗[A] E) v (algebraMap A E s) (p := p)
      refine h'.symm.trans ?_
      rw [RingHom.coe_coe, hv]
      exact (eval₂_at_apply (i : E →+* F ⊗[A] E) c).trans (by rw [h, map_zero]))⟩
  refine ⟨z, hi ?_⟩
  rw [Algebra.smul_def, map_mul, ← hv]
  exact congr_arg _ hz

end Etale

lemma map_eval_scaleRoots {A E E' : Type*} [CommRing A] [CommRing E] [CommRing E'] [Nontrivial E']
    [Algebra A E] [Algebra A E'] (φ : E →ₐ[A] E') {q : E[X]} (hq : q.Monic) (s : A) (y : E) :
    φ (eval y (q.scaleRoots (algebraMap A E s))) =
      eval (φ y) ((q.map (φ : E →+* E')).scaleRoots (algebraMap A E' s)) := by
  rw [← φ.commutes, ← RingHom.coe_coe, ← map_scaleRoots _ _ _ (by simp [hq.leadingCoeff]),
    eval_map, eval₂_at_apply]

section Colimit

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] {I : Type u} [SmallCategory I]
  (D : ColimitPresentation I (CommAlgCat.of A C))

/-- The homomorphism from an algebra of a diagram to the colimit. -/
private def toColimit (i : I) : D.diag.obj i →ₐ[A] C := (D.ι.app i).hom

variable {D}

private lemma toColimit_map {i j : I} (f : i ⟶ j) (y : D.diag.obj i) :
    toColimit D j ((D.diag.map f).hom y) = toColimit D i y :=
  DFunLike.congr_fun (congr_arg CommAlgCat.Hom.hom (D.w f)) y

variable [IsFiltered I]

variable (D) in
private lemma exists_toColimit_eq (a : C) : ∃ (i : I) (y : D.diag.obj i), toColimit D i y = a := by
  obtain ⟨i, y, h⟩ := Concrete.isColimit_exists_rep D.diag D.isColimit a
  exact ⟨i, y, h⟩

private lemma exists_map_eq_zero {i : I} {y : D.diag.obj i} (hy : toColimit D i y = 0) :
    ∃ (j : I) (f : i ⟶ j), (D.diag.map f).hom y = 0 := by
  obtain ⟨j, f, hf⟩ := (IsColimit.eq_iff' D.isColimit y 0).1
    (hy.trans (map_zero (toColimit D i)).symm)
  exact ⟨j, f, hf.trans (map_zero (D.diag.map f).hom)⟩

variable (D) in
/-- A polynomial over a filtered colimit comes from one of the algebras. -/
private lemma exists_mem_lifts (p : C[X]) :
    ∃ i, p ∈ lifts (toColimit D i : D.diag.obj i →+* C) := by
  have hle {i j : I} (f : i ⟶ j) {p : C[X]} (hp : p ∈ lifts (toColimit D i : D.diag.obj i →+* C)) :
      p ∈ lifts (toColimit D j : D.diag.obj j →+* C) := by
    rw [lifts_iff_coeff_lifts] at hp ⊢
    intro n
    obtain ⟨y, hy⟩ := hp n
    exact ⟨(D.diag.map f).hom y, (toColimit_map f y).trans hy⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    exact ⟨IsFiltered.max i j, add_mem (hle (IsFiltered.leftToMax i j) hi)
      (hle (IsFiltered.rightToMax i j) hj)⟩
  | monomial n a =>
    obtain ⟨i, y, rfl⟩ := exists_toColimit_eq D a
    exact ⟨i, monomial_mem_lifts n ⟨y, rfl⟩⟩

end Colimit

namespace IsStrictLocalization

variable {A C : Type u} [CommRing A] [IsDomain A] [CommRing C] [Algebra A C]
  (hC : IsStrictLocalization A C)

include hC

/-- Strict localisations of a domain are torsion-free. -/
lemma eq_zero_of_smul_eq_zero {s : A} (hs : s ≠ 0) {a : C} (h : s • a = 0) : a = 0 := by
  obtain ⟨I, _, _, D, hD⟩ := hC.ind_etaleAlgebras
  obtain ⟨i, y, rfl⟩ := exists_toColimit_eq D a
  rw [← map_smul] at h
  obtain ⟨j, f, hf⟩ := exists_map_eq_zero h
  have : Algebra.Etale A (D.diag.obj j) := hD j
  rw [map_smul, smul_eq_zero_iff_right hs] at hf
  rw [← toColimit_map f, hf, map_zero]

/-- Strict localisations of a domain are algebraic. -/
theorem isAlgebraic : Algebra.IsAlgebraic A C where
  isAlgebraic a := by
    obtain ⟨I, _, _, D, hD⟩ := hC.ind_etaleAlgebras
    obtain ⟨i, y, rfl⟩ := exists_toColimit_eq D a
    have : Algebra.Etale A (D.diag.obj i) := hD i
    exact ((isAlgebraic_of_etale A (D.diag.obj i)).isAlgebraic y).algHom _

/-- A domain is contained in its strict localisations. -/
lemma algebraMap_injective : Function.Injective (algebraMap A C) := by
  have := hC.isLocalRing
  refine (injective_iff_map_eq_zero _).2 fun s h => by_contra fun hs => one_ne_zero (α := C) ?_
  exact hC.eq_zero_of_smul_eq_zero hs (by rw [Algebra.smul_def, h, zero_mul])

variable [IsIntegrallyClosed A]

/-- Every non-zero element of a strict localisation of a normal domain divides an element of the
domain. -/
lemma exists_mul_eq_algebraMap {a : C} (ha : a ≠ 0) :
    ∃ (b : C) (s : A), s ≠ 0 ∧ a * b = algebraMap A C s := by
  obtain ⟨I, _, _, D, hD⟩ := hC.ind_etaleAlgebras
  obtain ⟨i, y, rfl⟩ := exists_toColimit_eq D a
  have : Algebra.Etale A (D.diag.obj i) := hD i
  obtain ⟨e, b, s, hs, he, hey, hb⟩ := exists_isIdempotentElem_mul_eq (A := A) y
  have := hC.isLocalRing
  have he' : toColimit D i e * toColimit D i e = toColimit D i e := by rw [← map_mul, he.eq]
  refine ⟨toColimit D i b, s, hs, ?_⟩
  rw [← map_mul, hb, map_smul, Algebra.smul_def]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (toColimit D i e) with h | h
  · rw [h.mul_eq_left.1 he', mul_one]
  · refine absurd ?_ ha
    rw [← hey, map_mul, show toColimit D i e = 0 from h.mul_right_eq_zero.1 (by
      rw [sub_mul, one_mul, he', sub_self]), zero_mul]

/-- A strict localisation of a normal domain is a domain. -/
theorem isDomain : IsDomain C := by
  have := hC.isLocalRing
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {a b} hab => or_iff_not_imp_left.2 fun ha => ?_⟩
  obtain ⟨c, s, hs, hac⟩ := hC.exists_mul_eq_algebraMap ha
  refine hC.eq_zero_of_smul_eq_zero hs ?_
  rw [Algebra.smul_def, ← hac, mul_right_comm, hab, zero_mul]

/-- A strict localisation of a normal domain is integrally closed. -/
theorem isIntegrallyClosed : IsIntegrallyClosed C := by
  have := hC.isDomain
  let L := FractionRing C
  refine (isIntegrallyClosed_iff L).2 fun {x} hx => ?_
  have hinj := IsFractionRing.injective C L
  obtain ⟨c, s, hs, hx'⟩ : ∃ (c : C) (s : A), s ≠ 0 ∧
      algebraMap C L (algebraMap A C s) * x = algebraMap C L c := by
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    obtain ⟨b, s, hs, hds⟩ := hC.exists_mul_eq_algebraMap (nonZeroDivisors.ne_zero hd)
    have hd' : algebraMap C L d ≠ 0 := by simpa using nonZeroDivisors.ne_zero hd
    exact ⟨b * c, s, hs, by
      rw [← hds, map_mul, map_mul, mul_right_comm, mul_div_cancel₀ _ hd', mul_comm]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  have hpc : eval c (p.scaleRoots (algebraMap A C s)) = 0 := hinj (by
    rw [← eval₂_at_apply, ← hx', map_zero]
    exact scaleRoots_eval₂_eq_zero _ hpx)
  obtain ⟨I, _, _, D, hD⟩ := hC.ind_etaleAlgebras
  obtain ⟨i, hi⟩ := exists_mem_lifts D p
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hi hp
  obtain ⟨j, y, rfl⟩ := exists_toColimit_eq D c
  let m := IsFiltered.max i j
  let φ : D.diag.obj i →ₐ[A] D.diag.obj m := (D.diag.map (IsFiltered.leftToMax i j)).hom
  let ψ : D.diag.obj j →ₐ[A] D.diag.obj m := (D.diag.map (IsFiltered.rightToMax i j)).hom
  have hφ : ((q.map (φ : _ →+* D.diag.obj m)).map (toColimit D m : _ →+* C)) =
      q.map (toColimit D i : _ →+* C) := by
    rw [Polynomial.map_map]
    exact congr_arg (q.map ·) (RingHom.ext (toColimit_map (IsFiltered.leftToMax i j)))
  have hm := map_eval_scaleRoots (toColimit D m) (hq.map (φ : _ →+* D.diag.obj m)) s (ψ y)
  rw [hφ, toColimit_map, hpc] at hm
  obtain ⟨l, f, hf⟩ := exists_map_eq_zero hm
  have : Algebra.Etale A (D.diag.obj l) := hD l
  have := (toColimit D l).toRingHom.domain_nontrivial
  let χ : D.diag.obj m →ₐ[A] D.diag.obj l := (D.diag.map f).hom
  obtain ⟨z, hz⟩ := exists_smul_eq_of_scaleRoots hs
    ((hq.map (φ : _ →+* D.diag.obj m)).map (χ : _ →+* D.diag.obj l))
    ((map_eval_scaleRoots χ (hq.map (φ : _ →+* D.diag.obj m)) s (ψ y)).symm.trans hf)
  refine ⟨toColimit D l z, ?_⟩
  have hs' : algebraMap C L (algebraMap A C s) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 ((map_ne_zero_iff _ hC.algebraMap_injective).2 hs)
  refine mul_left_cancel₀ hs' ?_
  rw [hx', ← map_mul, ← Algebra.smul_def, ← map_smul, hz, toColimit_map, toColimit_map]

end IsStrictLocalization

end StatementNotions.EtaleCohomology
