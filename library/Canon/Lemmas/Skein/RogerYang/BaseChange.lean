/-
Base change of the skein algebra of arcs and links.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Projection
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Base change of the skein algebra of arcs and links

The relations of Roger and Yang have their coefficients in the subring that `q ^ (1/2)`, its inverse
and the puncture variables generate.  So a change of the coefficient ring is a tensor product: the
skein module over an `R`-algebra `R'` is `R' ⊗[R] M` for the skein module `M` over `R`, and at
`q ^ (1/2) = 1` this is an isomorphism of algebras with the classical limit.

## Main results

* `Skein.RogerYang.SkeinModule.exists_tensorProduct_equiv`: base change of the skein module.
* `Skein.RogerYang.SkeinModule.exists_complex_tensorProduct_equiv`: the skein module with complex
  coefficients is `ℂ ⊗[ℤ] M` for the integral skein module `M`.
* `Skein.RogerYang.ClassicalLimit.exists_algEquiv_complex_tensorProduct`: the classical limit is the
  tensor product over `ℤ[q ^ (± 1/2)]` of the skein algebra with `ℂ`, where `q ^ (1/2)` acts as `1`.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Skein.RogerYang

open FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar)

/-- Each relation over the target of a ring homomorphism is the image of a relation over its
source. -/
theorem exists_mapRange_eq_of_mem_relators {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {s : Rˣ} {s' : R'ˣ} {u : V → Rˣ} {u' : V → R'ˣ} (hs : f s = s') (hu : ∀ v, f (u v) = u' v)
    {x : LinkClass V →₀ R'} (hx : x ∈ relators o R' s' u') :
    ∃ y ∈ relators o R s u, Finsupp.mapRange.linearMap f.toSemilinearMap y = x := by
  have hi : f ((s⁻¹ : Rˣ) : R) = ((s'⁻¹ : R'ˣ) : R') := by
    rw [show s' = Units.map f.toMonoidHom s from Units.ext hs.symm, ← map_inv]
    rfl
  have hm : ∀ (c : LinkClass V) r, Finsupp.mapRange.linearMap f.toSemilinearMap (.single c r) =
      Finsupp.single c (f r) := fun _ _ => Finsupp.mapRange_single (hf := map_zero f)
  rcases hx with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
    ⟨v, L, L', h, rfl⟩
  · exact ⟨_, .inl (.inl (.inl ⟨Lp, LA, LB, h, rfl⟩)), by
      simp only [map_sub, map_smulₛₗ, hm, map_one, Units.val_pow_eq_pow_val, map_pow, hs, hi]⟩
  · exact ⟨_, .inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, rfl⟩)), by
      simp only [map_sub, map_smulₛₗ, hm, map_one, hs, hi, hu]⟩
  · exact ⟨_, .inl (.inr ⟨L, L', h, rfl⟩), by
      simp only [map_add, map_smulₛₗ, hm, map_one, Units.val_pow_eq_pow_val, map_pow, hs, hi]⟩
  · exact ⟨_, .inr ⟨v, L, L', h, rfl⟩, by
      simp only [map_sub, map_add, map_smulₛₗ, hm, map_one, Units.val_pow_eq_pow_val, map_pow, hs,
        hi]⟩

/-- **Base change of the skein module.**  For an `R`-algebra `R'` the skein module over `R'` is the
tensor product of `R'` with the skein module over `R`, a link going to itself. -/
theorem SkeinModule.exists_tensorProduct_equiv {R : Type*} (R' : Type*) [CommRing R] [CommRing R']
    [Algebra R R'] {s : Rˣ} {s' : R'ˣ} {u : V → Rˣ} {u' : V → R'ˣ}
    (hs : algebraMap R R' s = s') (hu : ∀ v, algebraMap R R' (u v) = u' v) :
    ∃ e : R' ⊗[R] SkeinModule o R s u ≃ₗ[R'] SkeinModule o R' s' u',
      ∀ L, e (1 ⊗ₜ SkeinModule.mk o R s u L) = SkeinModule.mk o R' s' u' L := by
  let N := Submodule.span R (relators o R s u)
  let N' := Submodule.span R' (relators o R' s' u')
  let m := Finsupp.mapRange.linearMap (α := LinkClass V) (algebraMap R R').toSemilinearMap
  let g₀ : (LinkClass V →₀ R) →ₗ[R] (LinkClass V →₀ R') ⧸ N' :=
    Finsupp.linearCombination R fun q => Submodule.Quotient.mk (Finsupp.single q 1)
  have hg₀ : ∀ x, g₀ x = Submodule.Quotient.mk (m x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, Submodule.Quotient.mk_zero]
    | add x y hx hy => simp only [map_add, hx, hy, Submodule.Quotient.mk_add]
    | single q r =>
      rw [Finsupp.linearCombination_single, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
        ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (Finsupp.mapRange_single (hf := map_zero (algebraMap R R'))).symm
  let g : (LinkClass V →₀ R) ⧸ N →ₗ[R] (LinkClass V →₀ R') ⧸ N' :=
    N.liftQ g₀ (Submodule.span_le.2 fun x hx => (hg₀ x).trans <|
      (Submodule.Quotient.mk_eq_zero N').2 <|
        Submodule.subset_span (mapRange_mem_relators o _ hs hu hx))
  let k₀ : (LinkClass V →₀ R') →ₗ[R'] R' ⊗[R] ((LinkClass V →₀ R) ⧸ N) :=
    Finsupp.linearCombination R' fun q => 1 ⊗ₜ Submodule.Quotient.mk (Finsupp.single q 1)
  have hk₀ : ∀ x, k₀ (m x) = 1 ⊗ₜ Submodule.Quotient.mk x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]
    | add x y hx hy =>
      simp only [map_add, hx, hy, Submodule.Quotient.mk_add, TensorProduct.tmul_add]
    | single q r =>
      rw [show m (Finsupp.single q r) = Finsupp.single q (algebraMap R R' r) from
        Finsupp.mapRange_single (hf := map_zero (algebraMap R R')),
        Finsupp.linearCombination_single, algebraMap_smul, ← TensorProduct.tmul_smul,
        ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let k : (LinkClass V →₀ R') ⧸ N' →ₗ[R'] R' ⊗[R] ((LinkClass V →₀ R) ⧸ N) :=
    N'.liftQ k₀ (Submodule.span_le.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := exists_mapRange_eq_of_mem_relators o (algebraMap R R') hs hu hx
      exact (hk₀ y).trans (by rw [(Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span hy),
        TensorProduct.tmul_zero]))
  have hg : ∀ (r : R') x, g.liftBaseChange R' (r ⊗ₜ Submodule.Quotient.mk x) =
      r • Submodule.Quotient.mk (m x) := fun r x =>
    (LinearMap.liftBaseChange_tmul ..).trans (congrArg (r • ·) (hg₀ x))
  have hk : ∀ x, k (Submodule.Quotient.mk (m x)) = 1 ⊗ₜ Submodule.Quotient.mk x := hk₀
  have hm : ∀ q, m (Finsupp.single q 1) = Finsupp.single q 1 := fun q =>
    (Finsupp.mapRange_single (hf := map_zero (algebraMap R R'))).trans (by rw [map_one])
  have hgk : ∀ x, g.liftBaseChange R' (k x) = x := fun x => by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, Submodule.Quotient.mk_zero]
    | add x y hx hy => simp only [map_add, hx, hy, Submodule.Quotient.mk_add]
    | single q r =>
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, ← hm, Submodule.Quotient.mk_smul,
        map_smul, map_smul, hk, hg, one_smul]
  have hkg : ∀ x, k (g.liftBaseChange R' x) = x := fun x => by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x =>
      induction x using Submodule.Quotient.induction_on with | _ x =>
      rw [hg, map_smul, hk, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact ⟨.ofLinearMap (g.liftBaseChange R') k (LinearMap.ext hgk) (LinearMap.ext hkg), fun L =>
    (hg 1 _).trans (by rw [one_smul, hm]; rfl)⟩

/-- Base change along a pushout of coefficient rings. -/
theorem SkeinModule.exists_tensorProduct_equiv_of_isPushout (k k' : Type*) {R R' : Type*}
    [CommRing k] [CommRing k'] [CommRing R] [CommRing R'] [Algebra k k'] [Algebra k R]
    [Algebra k R'] [Algebra k' R'] [Algebra R R'] [IsScalarTower k R R'] [IsScalarTower k k' R']
    [Algebra.IsPushout k k' R R'] {s : Rˣ} {s' : R'ˣ} {u : V → Rˣ} {u' : V → R'ˣ}
    [Module k (SkeinModule o R s u)] [IsScalarTower k R (SkeinModule o R s u)]
    [Module k' (SkeinModule o R' s' u')] [IsScalarTower k' R' (SkeinModule o R' s' u')]
    (hs : algebraMap R R' s = s') (hu : ∀ v, algebraMap R R' (u v) = u' v) :
    ∃ e : k' ⊗[k] SkeinModule o R s u ≃ₗ[k'] SkeinModule o R' s' u',
      (∀ L, e (1 ⊗ₜ SkeinModule.mk o R s u L) = SkeinModule.mk o R' s' u' L) ∧
      ∀ r x, e (1 ⊗ₜ (r • x)) = algebraMap R R' r • e (1 ⊗ₜ x) := by
  obtain ⟨e, he⟩ := exists_tensorProduct_equiv o R' hs hu
  let φ : k' ⊗[k] SkeinModule o R s u ≃ₗ[k'] SkeinModule o R' s' u' :=
    (Algebra.IsPushout.cancelBaseChange k k' R R' _).symm ≪≫ₗ e.restrictScalars k'
  have hφ : ∀ x, φ (1 ⊗ₜ x) = e (1 ⊗ₜ x) := fun x =>
    congrArg e ((Algebra.IsPushout.cancelBaseChange_symm_tmul k k' R R' _ 1 x).trans
      (by rw [map_one]))
  exact ⟨φ, fun L => (hφ _).trans (he L), fun r x => by
    rw [hφ, hφ, TensorProduct.tmul_smul, ← algebraMap_smul R' r, map_smul]⟩

open scoped AddMonoidAlgebra LaurentPolynomial in
/-- **The integral skein module and the complex one.**  The skein module over the Laurent
polynomials in `q ^ (1/2)` and the punctures with complex coefficients is the tensor product of `ℂ`
with the one with integral coefficients. -/
theorem SkeinModule.exists_complex_tensorProduct_equiv {s : ℤ[T;T⁻¹][V →₀ ℤ]ˣ}
    {u : V → ℤ[T;T⁻¹][V →₀ ℤ]ˣ} {s' : ℂ[T;T⁻¹][V →₀ ℤ]ˣ} {u' : V → ℂ[T;T⁻¹][V →₀ ℤ]ˣ}
    (hs : s.val = .single 0 (LaurentPolynomial.T 1))
    (hu : ∀ v, (u v).val = .single (.single v 1) 1)
    (hs' : s'.val = .single 0 (LaurentPolynomial.T 1))
    (hu' : ∀ v, (u' v).val = .single (.single v 1) 1)
    [Module ℂ (SkeinModule o ℂ[T;T⁻¹][V →₀ ℤ] s' u')]
    [IsScalarTower ℂ ℂ[T;T⁻¹][V →₀ ℤ] (SkeinModule o ℂ[T;T⁻¹][V →₀ ℤ] s' u')] :
    ∃ e : ℂ ⊗[ℤ] SkeinModule o ℤ[T;T⁻¹][V →₀ ℤ] s u ≃ₗ[ℂ] SkeinModule o ℂ[T;T⁻¹][V →₀ ℤ] s' u',
      (∀ L, e (1 ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹][V →₀ ℤ] s u L) =
        SkeinModule.mk o ℂ[T;T⁻¹][V →₀ ℤ] s' u' L) ∧
      (∀ x, e (1 ⊗ₜ (s.val • x)) = s'.val • e (1 ⊗ₜ x)) ∧
      ∀ v x, e (1 ⊗ₜ ((u v).val • x)) = (u' v).val • e (1 ⊗ₜ x) := by
  open scoped AlgebraMonoidAlgebra in
  have hT : algebraMap ℤ[T;T⁻¹] ℂ[T;T⁻¹] (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 :=
    (AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one]; rfl)
  have h₁ : algebraMap ℤ[T;T⁻¹][V →₀ ℤ] ℂ[T;T⁻¹][V →₀ ℤ] s.val = s'.val := by
    rw [hs, hs', ← hT]
    exact AddMonoidAlgebra.mapRingHom_single ..
  have h₂ : ∀ v, algebraMap ℤ[T;T⁻¹][V →₀ ℤ] ℂ[T;T⁻¹][V →₀ ℤ] (u v).val = (u' v).val := fun v => by
    rw [hu, hu']
    exact (AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one])
  obtain ⟨e, he, hsmul⟩ := exists_tensorProduct_equiv_of_isPushout o ℤ ℂ h₁ h₂
  exact ⟨e, he, fun x => (hsmul _ x).trans (by rw [h₁]), fun v x => (hsmul _ x).trans (by rw [h₂])⟩

/-- **Base change of the skein algebra to the classical limit.**  For an `R`-algebra `R'` in which
`q ^ (1/2)` is `1`, the classical limit over `R'` is the tensor product of `R'` with the skein
algebra over `R`, an element of the latter going to its projection. -/
theorem ClassicalLimit.exists_algEquiv_tensorProduct {R : Type*} (R' : Type*) [CommRing R]
    [CommRing R'] [Algebra R R'] {s : Rˣ} {u : V → Rˣ} {u' : V → R'ˣ}
    (hs : algebraMap R R' s = 1) (hu : ∀ v, algebraMap R R' (u v) = u' v)
    {A : Type*} [Ring A] [Algebra R A] (e : SkeinModule o R s u ≃ₗ[R] A)
    (hmul : ∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
      e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β))
    (hone : e (SkeinModule.mk o R s u (Link.empty V)) = 1) :
    ∃ φ : R' ⊗[R] A ≃ₐ[R'] ClassicalLimit o R' u', ∀ x,
      φ (1 ⊗ₜ e x) = ClassicalLimit.projection o (algebraMap R R') hs hu x := by
  obtain ⟨E, hE⟩ := SkeinModule.exists_tensorProduct_equiv o R' (s' := 1) hs hu
  obtain ⟨c, hc⟩ := exists_linearEquiv_skeinModule o R' u'
  let ψ : ClassicalLimit o R' u' ≃ₗ[R'] R' ⊗[R] A :=
    c ≪≫ₗ E.symm ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (.refl R' R') e
  have hψ : ∀ L, ψ (mk o R' u' L) = 1 ⊗ₜ e (SkeinModule.mk o R s u L) := fun L => by
    show TensorProduct.AlgebraTensorModule.congr (.refl R' R') e (E.symm (c (mk o R' u' L))) = _
    rw [hc, ← hE, LinearEquiv.symm_apply_apply]
    rfl
  let Ψ : ClassicalLimit o R' u' ≃ₐ[R'] R' ⊗[R] A :=
    .ofLinearEquiv ψ (by rw [← mk_empty o R' u', hψ, hone]; rfl)
      (map_mul_of_mk o R' u' ψ.toLinearMap (LinearMap.mul R' _) fun α β => by
        show ψ _ = ψ _ * ψ _
        rw [hψ, hψ, hψ, hmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul])
  refine ⟨Ψ.symm, eq_projection o _ hs hu _ (fun a b => ?_) (fun r a => ?_) fun L => ?_⟩
  · rw [map_add, TensorProduct.tmul_add, map_add]
  · rw [map_smul, TensorProduct.tmul_smul, ← algebraMap_smul R' r, map_smul]
  · exact Ψ.symm_apply_eq.2 (hψ L).symm

open scoped AddMonoidAlgebra in
/-- Base change to the classical limit along a homomorphism `k → k'` of the constants, the punctures
being variables on both sides. -/
theorem ClassicalLimit.exists_algEquiv_tensorProduct_constants {k k' : Type*} [CommRing k]
    [CommRing k'] [Algebra k k'] {s : k[V →₀ ℤ]ˣ} {u : V → k[V →₀ ℤ]ˣ} {u' : V → k'[V →₀ ℤ]ˣ}
    (hs : AddMonoidAlgebra.mapRingHom _ (algebraMap k k') s.val = 1)
    (hu : ∀ v, AddMonoidAlgebra.mapRingHom _ (algebraMap k k') (u v).val = (u' v).val)
    {A : Type*} [Ring A] [Algebra k[V →₀ ℤ] A] [Algebra k A] [IsScalarTower k k[V →₀ ℤ] A]
    [Algebra k' (ClassicalLimit o k'[V →₀ ℤ] u')]
    [IsScalarTower k' k'[V →₀ ℤ] (ClassicalLimit o k'[V →₀ ℤ] u')]
    (e : SkeinModule o k[V →₀ ℤ] s u ≃ₗ[k[V →₀ ℤ]] A)
    (hmul : ∀ α β : Link V, e (SkeinModule.mk o _ s u (α.stack β)) =
      e (SkeinModule.mk o _ s u α) * e (SkeinModule.mk o _ s u β))
    (hone : e (SkeinModule.mk o _ s u (Link.empty V)) = 1) :
    ∃ φ : k' ⊗[k] A ≃ₐ[k'] ClassicalLimit o k'[V →₀ ℤ] u',
      ∀ x, φ (1 ⊗ₜ e x) = ClassicalLimit.projection o _ hs hu x := by
  open scoped AlgebraMonoidAlgebra in
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_tensorProduct o k'[V →₀ ℤ] hs hu e hmul hone
  let φ : k' ⊗[k] A ≃ₗ[k'] ClassicalLimit o k'[V →₀ ℤ] u' :=
    (Algebra.IsPushout.cancelBaseChange k k' k[V →₀ ℤ] k'[V →₀ ℤ] A).symm ≪≫ₗ
      ψ.toLinearEquiv.restrictScalars k'
  have hφ : ∀ r a, φ (r ⊗ₜ a) = ψ (algebraMap k' k'[V →₀ ℤ] r ⊗ₜ a) := fun r a =>
    congrArg ψ (Algebra.IsPushout.cancelBaseChange_symm_tmul ..)
  exact ⟨.ofLinearEquiv φ ((hφ 1 1).trans (by rw [map_one]; exact map_one ψ))
    (LinearMap.map_mul_of_map_mul_tmul fun r r' a b => by
      show φ _ = φ _ * φ _
      rw [hφ, hφ, hφ, map_mul, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]),
    fun x => (hφ _ _).trans (by rw [map_one]; exact hψ x)⟩

open scoped AddMonoidAlgebra LaurentPolynomial in
/-- **Roger and Yang's classical limit.**  The classical limit over the Laurent polynomials in the
punctures is the tensor product over `ℤ[q ^ (± 1/2)]` of the complex numbers, on which `q ^ (1/2)`
acts as `1`, with the skein algebra. -/
theorem ClassicalLimit.exists_algEquiv_complex_tensorProduct {s : ℤ[T;T⁻¹][V →₀ ℤ]ˣ}
    {u : V → ℤ[T;T⁻¹][V →₀ ℤ]ˣ} {u' : V → ℂ[V →₀ ℤ]ˣ}
    (hs : s.val = .single 0 (LaurentPolynomial.T 1))
    (hu : ∀ v, (u v).val = .single (.single v 1) 1)
    (hu' : ∀ v, (u' v).val = .single (.single v 1) 1) {A : Type*} [Ring A]
    [Algebra ℤ[T;T⁻¹][V →₀ ℤ] A] [Algebra ℤ[T;T⁻¹] A] [IsScalarTower ℤ[T;T⁻¹] ℤ[T;T⁻¹][V →₀ ℤ] A]
    [Algebra ℂ (ClassicalLimit o ℂ[V →₀ ℤ] u')]
    [IsScalarTower ℂ ℂ[V →₀ ℤ] (ClassicalLimit o ℂ[V →₀ ℤ] u')] [Algebra ℤ[T;T⁻¹] ℂ]
    (hq : algebraMap ℤ[T;T⁻¹] ℂ (LaurentPolynomial.T 1) = 1)
    (e : SkeinModule o ℤ[T;T⁻¹][V →₀ ℤ] s u ≃ₗ[ℤ[T;T⁻¹][V →₀ ℤ]] A)
    (hmul : ∀ α β : Link V, e (SkeinModule.mk o ℤ[T;T⁻¹][V →₀ ℤ] s u (α.stack β)) =
      e (SkeinModule.mk o ℤ[T;T⁻¹][V →₀ ℤ] s u α) * e (SkeinModule.mk o ℤ[T;T⁻¹][V →₀ ℤ] s u β))
    (hone : e (SkeinModule.mk o ℤ[T;T⁻¹][V →₀ ℤ] s u (Link.empty V)) = 1) :
    ∃ φ : ℂ ⊗[ℤ[T;T⁻¹]] A ≃ₐ[ℂ] ClassicalLimit o ℂ[V →₀ ℤ] u',
      (∀ L, φ (1 ⊗ₜ e (SkeinModule.mk o ℤ[T;T⁻¹][V →₀ ℤ] s u L)) =
        ClassicalLimit.mk o ℂ[V →₀ ℤ] u' L) ∧
      ∀ v a, φ (1 ⊗ₜ ((u v).val • a)) = (u' v).val • φ (1 ⊗ₜ a) := by
  have h₁ : AddMonoidAlgebra.mapRingHom _ (algebraMap ℤ[T;T⁻¹] ℂ) s.val = 1 := by
    rw [hs, AddMonoidAlgebra.mapRingHom_single, hq, AddMonoidAlgebra.one_def]
  have h₂ : ∀ v, AddMonoidAlgebra.mapRingHom _ (algebraMap ℤ[T;T⁻¹] ℂ) (u v).val = (u' v).val :=
    fun v => by rw [hu, hu', AddMonoidAlgebra.mapRingHom_single, map_one]
  obtain ⟨φ, hφ⟩ := exists_algEquiv_tensorProduct_constants o h₁ h₂ e hmul hone
  refine ⟨φ, fun L => (hφ _).trans (projection_mk ..), fun v a => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective a
  rw [← map_smul, hφ, hφ, map_smulₛₗ, h₂]

end Skein.RogerYang
