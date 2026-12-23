import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Characteristic polynomials along exact sequences

The characteristic polynomial is multiplicative on invariant subspaces, hence on exact sequences
of equivariant maps. The transpose has the same polynomial, and the inverse has, as a Laurent
polynomial up to units, the polynomial with the variable inverted.
-/

noncomputable section

open Module Polynomial
open scoped LaurentPolynomial

namespace Canon

variable {k V V' A B C D E : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V'] [Module k V']
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]

/-- The characteristic polynomial is the product of those on an invariant subspace and on the
quotient. -/
theorem charpoly_eq_restrict_mul_mapQ (W : Submodule k V) (e : V →ₗ[k] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  let bW := Free.chooseBasis k W
  let bQ := Free.chooseBasis k (V ⧸ W)
  let b := Basis.sumQuot bW bQ
  suffices h : LinearMap.toMatrix b b e =
      Matrix.fromBlocks (LinearMap.toMatrix bW bW (e.restrict he))
      (Matrix.of fun i l ↦ (b.repr (e (b (Sum.inr l)))) (Sum.inl i)) 0
      (LinearMap.toMatrix bQ bQ (W.mapQ W e he)) by
    rw [← LinearMap.charpoly_toMatrix e b, h, Matrix.charpoly_fromBlocks_zero₂₁,
      LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl m =>
      simp only [b, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      apply Basis.sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂]
  | inr j =>
    cases v with
    | inl m =>
      suffices W.mkQ (e (bW m)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW m))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr, Matrix.fromBlocks_apply₂₂, b]
      rw [← Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
  [FiniteDimensional k D] [FiniteDimensional k E] [FiniteDimensional k V']

omit [FiniteDimensional k V] [FiniteDimensional k V'] in
/-- The kernel of an equivariant map is invariant. -/
lemma ker_le_comap_of_comm {g : V →ₗ[k] V'} {φ : V →ₗ[k] V} {ψ : V' →ₗ[k] V'}
    (h : ∀ x, g (φ x) = ψ (g x)) : LinearMap.ker g ≤ (LinearMap.ker g).comap φ :=
  fun x hx ↦ by simp_all

omit [FiniteDimensional k V] [FiniteDimensional k V'] in
/-- The range of an equivariant map is invariant. -/
lemma range_le_comap_of_comm {g : V →ₗ[k] V'} {φ : V →ₗ[k] V} {ψ : V' →ₗ[k] V'}
    (h : ∀ x, g (φ x) = ψ (g x)) : LinearMap.range g ≤ (LinearMap.range g).comap ψ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨φ x, h x⟩

omit [FiniteDimensional k V'] in
/-- The characteristic polynomial is the product of those on the kernel and on the range of an
equivariant map. -/
theorem charpoly_eq_ker_mul_range {g : V →ₗ[k] V'} {φ : V →ₗ[k] V} {ψ : V' →ₗ[k] V'}
    (h : ∀ x, g (φ x) = ψ (g x)) :
    φ.charpoly = (φ.restrict (ker_le_comap_of_comm h)).charpoly *
      (ψ.restrict (range_le_comap_of_comm h)).charpoly := by
  rw [charpoly_eq_restrict_mul_mapQ _ φ (ker_le_comap_of_comm h),
    ← LinearEquiv.charpoly_conj g.quotKerEquivRange]
  congr 2
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨q, rfl⟩ := g.quotKerEquivRange.surjective y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp [LinearEquiv.conj_apply, LinearMap.restrict_apply, Subtype.ext_iff, h]

/-- The restrictions to equal subspaces have the same polynomial. -/
lemma charpoly_restrict_congr {φ : V →ₗ[k] V} {p q : Submodule k V} (hp : p ≤ p.comap φ)
    (hq : q ≤ q.comap φ) (h : p = q) :
    (φ.restrict hp).charpoly = (φ.restrict hq).charpoly := by
  subst h; rfl

/-- Along an exact sequence `0 → A → B → C → D → E → 0` of equivariant maps the alternating
product of characteristic polynomials is `1`. -/
theorem charpoly_mul_of_exact {φA : A →ₗ[k] A} {φB : B →ₗ[k] B} {φC : C →ₗ[k] C}
    {φD : D →ₗ[k] D} {φE : E →ₗ[k] E} {f : A →ₗ[k] B} {g : B →ₗ[k] C} {u : C →ₗ[k] D}
    {v : D →ₗ[k] E} (hf : ∀ x, f (φA x) = φB (f x)) (hg : ∀ x, g (φB x) = φC (g x))
    (hu : ∀ x, u (φC x) = φD (u x)) (hv : ∀ x, v (φD x) = φE (v x))
    (hinj : Function.Injective f) (hfg : Function.Exact f g) (hgu : Function.Exact g u)
    (huv : Function.Exact u v) (hsurj : Function.Surjective v) :
    φA.charpoly * φC.charpoly * φE.charpoly = φB.charpoly * φD.charpoly := by
  have hA : φA.charpoly = (φB.restrict (range_le_comap_of_comm hf)).charpoly := by
    rw [← LinearEquiv.charpoly_conj (LinearEquiv.ofInjective f hinj)]
    congr 1
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (LinearEquiv.ofInjective f hinj).surjective y
    simp [LinearEquiv.conj_apply, LinearMap.restrict_apply, Subtype.ext_iff, hf]
  have hE : φE.charpoly = (φE.restrict (range_le_comap_of_comm hv)).charpoly := by
    rw [← LinearEquiv.charpoly_conj (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hsurj))]
    congr 1
  rw [charpoly_eq_ker_mul_range hg, charpoly_eq_ker_mul_range hu, charpoly_eq_ker_mul_range hv,
    hA, hE,
    charpoly_restrict_congr (ker_le_comap_of_comm hg) (range_le_comap_of_comm hf)
      hfg.linearMap_ker_eq,
    charpoly_restrict_congr (ker_le_comap_of_comm hu) (range_le_comap_of_comm hg)
      hgu.linearMap_ker_eq,
    charpoly_restrict_congr (ker_le_comap_of_comm hv) (range_le_comap_of_comm hu)
      huv.linearMap_ker_eq]
  ring

/-- The transpose has the same characteristic polynomial. -/
theorem charpoly_dualMap (φ : V →ₗ[k] V) : φ.dualMap.charpoly = φ.charpoly := by
  let b := Free.chooseBasis k V
  rw [← LinearMap.charpoly_toMatrix φ b, ← LinearMap.charpoly_toMatrix φ.dualMap b.dualBasis,
    ← Matrix.charpoly_transpose (LinearMap.toMatrix b b φ)]
  congr 1
  simp [LinearMap.dualMap_def, LinearMap.toMatrix_transpose]

/-- As Laurent polynomials up to units, the inverse has the polynomial with the variable
inverted. -/
theorem associated_charpoly_symm (φ : V ≃ₗ[k] V) :
    Associated (toLaurent φ.symm.toLinearMap.charpoly)
      (LaurentPolynomial.invert (toLaurent φ.toLinearMap.charpoly)) := by
  let b := Free.chooseBasis k V
  set M := LinearMap.toMatrix b b φ.toLinearMap
  have hM : LinearMap.toMatrix b b φ.symm.toLinearMap * M = 1 := by
    rw [← LinearMap.toMatrix_comp, show φ.symm.toLinearMap ∘ₗ φ.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ φ.symm_apply_apply x, LinearMap.toMatrix_id]
  have hu : IsUnit M := IsUnit.of_mul_eq_one_right _ hM
  have hd : IsUnit (Ring.inverse M.det) := isUnit_ringInverse.2 (M.isUnit_iff_isUnit_det.1 hu)
  rw [← LinearMap.charpoly_toMatrix φ.symm.toLinearMap b,
    ← LinearMap.charpoly_toMatrix φ.toLinearMap b, ← Matrix.inv_eq_left_inv hM,
    Matrix.charpoly_inv M hu, map_mul, map_mul, map_pow, map_neg, map_one, toLaurent_C,
    ← Matrix.reverse_charpoly, LaurentPolynomial.toLaurent_reverse]
  refine (associated_unit_mul_left _ _ ?_).trans (associated_mul_unit_left _ _
    (LaurentPolynomial.isUnit_T _))
  exact ((isUnit_one.neg).pow _).mul (hd.map LaurentPolynomial.C)

end Canon
