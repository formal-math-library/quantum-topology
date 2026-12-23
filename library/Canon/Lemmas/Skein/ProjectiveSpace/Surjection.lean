/-
The surjection of the algebraic model of the skein module of the lens space `L(2, 1)` onto the
skein module of projective space, from the relations of the two solid tori.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.Shadow.Span
import Canon.Skein.LensSpace
import Canon.Lemmas.Skein.SolidTorus
import Mathlib.Algebra.Algebra.Opposite

/-!
# From the tensor presentation of a lens space to a skein module

The presentation `Skein.LensSkein R A a b p q` of Frohman and Gelca is the tensor product of two
copies of the skein module of the solid torus over the skein algebra of the torus, the second
copy being glued by the matrix `(a p; b q)` of determinant `-1`.  This file gives the way out of
it, in two steps.

* Algebra.  The matrix acts on the symmetric part of the quantum torus by a linear map `θ` which
  reverses products and sends `(m, n)_T` to `(a m + p n, b m + q n)_T`
  (`Skein.QuantumTorus.exists_antiHom_symmetricSubalgebra`).  A linear map `F` out of the
  symmetric part which kills the left multiples of the two generators of the ideal of the solid
  torus, and the right multiples of their images under `θ`, induces a linear map on the tensor
  presentation, `x ⊗ y ↦ F (θ x * y)` (`Skein.LensSkein.exists_linearMap_of_antiHom`).
* Projective space.  For the matrix `(1 2; 1 1)` and the torus chart of projective space the four
  families of relations are the relations of the two solid tori, and the induced map is onto the
  skein module because every link can be pushed into the thickened torus
  (`Skein.RP3.exists_lensSkein_surjection`).
-/

open Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Skein

open QuantumTorus TorusProductToSum

section Algebra

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- A linear map over `R` out of a module over an `R`-algebra `S` which kills an `S`-submodule
factors through the quotient by it. -/
theorem exists_linearMap_quotient_restrictScalars {S M N : Type*} [Ring S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup N] [Module R N]
    (J : Submodule S M) (f : M →ₗ[R] N) (h : ∀ x ∈ J, f x = 0) :
    ∃ g : (M ⧸ J) →ₗ[R] N, ∀ x, g (Submodule.Quotient.mk x) = f x :=
  ⟨(Submodule.liftQ (J.restrictScalars R) f fun x hx => h x hx).comp
      (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap, fun _ => rfl⟩

/-- **The action of a matrix of determinant `-1` on the symmetric part of the quantum torus.**
For integers with `a q - b p = -1` there is a linear map `θ` of the symmetric part of the quantum
torus of the determinant form which fixes the unit, reverses products, and sends `(m, n)_T` to
`(a m + p n, b m + q n)_T`. -/
theorem QuantumTorus.exists_antiHom_symmetricSubalgebra (a b p q : ℤ) (hdet : a * q - b * p = -1) :
    ∃ θ : symmetricSubalgebra (R := R) A detForm →ₗ[R] symmetricSubalgebra (R := R) A detForm,
      θ 1 = 1 ∧ (∀ x y, θ (x * y) = θ y * θ x) ∧
        ∀ m n : ℤ, θ (threaded A detForm (m, n)) =
          threaded A detForm (a * m + p * n, b * m + q * n) := by
  obtain ⟨bs, hbs⟩ := exists_basis_symmetricSubalgebra (R := R) A detForm
  have ht : IsThreadedFamily A (fun v : ℤ × ℤ => MulOpposite.op
      (threaded (R := R) A detForm (a * v.1 + p * v.2, b * v.1 + q * v.2))) := by
    refine ⟨?_, fun v => ?_, fun v w => ?_⟩
    · have h0 : ((a * (0 : ℤ × ℤ).1 + p * (0 : ℤ × ℤ).2, b * (0 : ℤ × ℤ).1 + q * (0 : ℤ × ℤ).2) :
          ℤ × ℤ) = 0 := by
        ext <;> simp
      change MulOpposite.op (threaded (R := R) A detForm
        (a * (0 : ℤ × ℤ).1 + p * (0 : ℤ × ℤ).2, b * (0 : ℤ × ℤ).1 + q * (0 : ℤ × ℤ).2)) = 2
      rw [h0, threaded_zero]
      rfl
    · have hv : ((a * (-v).1 + p * (-v).2, b * (-v).1 + q * (-v).2) : ℤ × ℤ) =
          -(a * v.1 + p * v.2, b * v.1 + q * v.2) := by
        ext <;> simp <;> ring
      change MulOpposite.op (threaded (R := R) A detForm
        (a * (-v).1 + p * (-v).2, b * (-v).1 + q * (-v).2)) = MulOpposite.op _
      rw [hv, threaded_neg]
    · have hadd : ((a * (v + w).1 + p * (v + w).2, b * (v + w).1 + q * (v + w).2) : ℤ × ℤ) =
          (a * w.1 + p * w.2, b * w.1 + q * w.2) + (a * v.1 + p * v.2, b * v.1 + q * v.2) := by
        ext <;> simp <;> ring
      have hsub : ((a * (v - w).1 + p * (v - w).2, b * (v - w).1 + q * (v - w).2) : ℤ × ℤ) =
          -((a * w.1 + p * w.2, b * w.1 + q * w.2) - (a * v.1 + p * v.2, b * v.1 + q * v.2)) := by
        ext <;> simp <;> ring
      have hd : detForm (a * w.1 + p * w.2, b * w.1 + q * w.2)
          (a * v.1 + p * v.2, b * v.1 + q * v.2) = det v w := by
        rw [detForm_apply, det]
        linear_combination (w.1 * v.2 - w.2 * v.1) * hdet
      change MulOpposite.op (threaded (R := R) A detForm _) * MulOpposite.op (threaded A detForm _) =
        zp A (det v w) • MulOpposite.op (threaded (R := R) A detForm
          (a * (v + w).1 + p * (v + w).2, b * (v + w).1 + q * (v + w).2)) +
        zp A (-det v w) • MulOpposite.op (threaded (R := R) A detForm
          (a * (v - w).1 + p * (v - w).2, b * (v - w).1 + q * (v - w).2))
      rw [← MulOpposite.op_mul, threaded_mul_threaded, hd, hadd, hsub, threaded_neg,
        MulOpposite.op_add, MulOpposite.op_smul, MulOpposite.op_smul]
      rfl
  obtain ⟨φ, hφ⟩ := exists_algHom_of_basis (isThreadedFamily_threaded A) bs hbs ht
  refine ⟨(MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ φ.toLinearMap, ?_, fun x y => ?_,
    fun m n => ?_⟩
  · simp
  · simp
  · have h := hφ (m, n)
    simp [h]

variable (R) in
/-- **The way out of the tensor presentation of a lens space.**  Let `θ` be a linear map of the
symmetric part of the quantum torus which reverses products and sends `(m, n)_T` to
`(a m + p n, b m + q n)_T`, and let `F` be a linear map out of the symmetric part which vanishes
on the left multiples of the generators `g₁ = (0, 1)_T + A² + A⁻²` and
`g₂ = (1, 1)_T + A⁻³ (1, 0)_T` of the ideal of the solid torus, and on the right multiples of
`θ g₁` and `θ g₂`.  Then `x ⊗ y ↦ F (θ x * y)` is a linear map out of the tensor presentation
`Skein.LensSkein R A a b p q`. -/
theorem LensSkein.exists_linearMap_of_antiHom {N : Type*} [AddCommGroup N] [Module R N]
    (a b p q : ℤ)
    (θ : symmetricSubalgebra (R := R) A detForm →ₗ[R] symmetricSubalgebra (R := R) A detForm)
    (hθmul : ∀ x y, θ (x * y) = θ y * θ x)
    (hθ : ∀ m n : ℤ, θ (threaded A detForm (m, n)) =
      threaded A detForm (a * m + p * n, b * m + q * n))
    (F : symmetricSubalgebra (R := R) A detForm →ₗ[R] N)
    (h₁ : ∀ z, F (z * (threaded A detForm (0, 1) +
      algebraMap R (symmetricSubalgebra A detForm) (A ^ 2 + A⁻¹ ^ 2))) = 0)
    (h₂ : ∀ z, F (z * (threaded A detForm (1, 1) +
      (A⁻¹ ^ 3 : R) • threaded A detForm (1, 0))) = 0)
    (h₃ : ∀ z, F (θ (threaded A detForm (0, 1) +
      algebraMap R (symmetricSubalgebra A detForm) (A ^ 2 + A⁻¹ ^ 2)) * z) = 0)
    (h₄ : ∀ z, F (θ (threaded A detForm (1, 1) +
      (A⁻¹ ^ 3 : R) • threaded A detForm (1, 0)) * z) = 0) :
    ∃ Φ : LensSkein R A a b p q →ₗ[R] N, ∀ x y : symmetricSubalgebra (R := R) A detForm,
      Φ (LensSkein.mk R A a b p q (SolidTorusSkein.mk R A x ⊗ₜ[R] SolidTorusSkein.mk R A y)) =
        F (θ x * y) := by
  -- the two vanishing statements on the ideal of the solid torus
  have hJ₂ : ∀ y ∈ solidTorusIdeal R A, ∀ z, F (z * y) = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => ∀ z, F (z * y) = 0) ?_ ?_ ?_ ?_ hy
    · rintro g (rfl | rfl) z
      · exact h₁ z
      · exact h₂ z
    · intro z
      rw [mul_zero, map_zero]
    · intro u v _ _ hu hv z
      rw [mul_add, map_add, hu z, hv z, add_zero]
    · intro s u _ hu z
      rw [smul_eq_mul, ← mul_assoc]
      exact hu (z * s)
  have hJ₁ : ∀ x ∈ solidTorusIdeal R A, ∀ z, F (θ x * z) = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ z, F (θ x * z) = 0) ?_ ?_ ?_ ?_ hx
    · rintro g (rfl | rfl) z
      · exact h₃ z
      · exact h₄ z
    · intro z
      rw [map_zero, zero_mul, map_zero]
    · intro u v _ _ hu hv z
      rw [map_add, add_mul, map_add, hu z, hv z, add_zero]
    · intro s u _ hu z
      rw [smul_eq_mul, hθmul, mul_assoc]
      exact hu (θ s * z)
  -- the bilinear map `(x, y) ↦ F (θ x * y)` and its descent to the two quotients
  let β : symmetricSubalgebra (R := R) A detForm →ₗ[R]
      symmetricSubalgebra (R := R) A detForm →ₗ[R] N :=
    ((LinearMap.mul R (symmetricSubalgebra (R := R) A detForm)).compr₂ F).comp θ
  have hβ : ∀ x y, β x y = F (θ x * y) := fun _ _ => rfl
  have hmk : ∀ x : SolidTorusSkein R A, ∃ y, SolidTorusSkein.mk R A y = x :=
    Submodule.mkQ_surjective (solidTorusKernel R A)
  obtain ⟨γ, hγ⟩ : ∃ γ : SolidTorusSkein R A →ₗ[R]
      symmetricSubalgebra (R := R) A detForm →ₗ[R] N,
      ∀ y, γ (SolidTorusSkein.mk R A y) = β.flip y :=
    exists_linearMap_quotient_restrictScalars (R := R) (solidTorusKernel R A)
      β.flip (fun y hy => LinearMap.ext fun x => by
        rw [LinearMap.flip_apply, hβ, LinearMap.zero_apply]
        exact hJ₂ y ((solidTorusKernel_eq R A).le hy) (θ x))
  have hγ' : ∀ x y, γ (SolidTorusSkein.mk R A y) x = F (θ x * y) := fun x y => by
    rw [hγ, LinearMap.flip_apply, hβ]
  obtain ⟨δ, hδ⟩ : ∃ δ : SolidTorusSkein R A →ₗ[R] SolidTorusSkein R A →ₗ[R] N,
      ∀ x, δ (SolidTorusSkein.mk R A x) = γ.flip x :=
    exists_linearMap_quotient_restrictScalars (R := R) (solidTorusKernel R A)
      γ.flip (fun x hx => LinearMap.ext fun y => by
        obtain ⟨y, rfl⟩ := hmk y
        rw [LinearMap.flip_apply, LinearMap.zero_apply]
        exact (hγ' x y).trans (hJ₁ x ((solidTorusKernel_eq R A).le hx) y))
  have hδ' : ∀ x y, δ (SolidTorusSkein.mk R A x) (SolidTorusSkein.mk R A y) = F (θ x * y) :=
    fun x y => by
      rw [hδ, LinearMap.flip_apply, hγ']
  -- the relations of the lens space
  have hrel : lensRelations R A a b p q ≤ LinearMap.ker (TensorProduct.lift δ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, n, x, y, rfl⟩
    obtain ⟨x, rfl⟩ := hmk x
    obtain ⟨y, rfl⟩ := hmk y
    have hx : threaded A detForm (m, n) • SolidTorusSkein.mk R A x =
        SolidTorusSkein.mk R A (threaded A detForm (m, n) * x) :=
      ((SolidTorusSkein.mk R A).map_smul _ x).symm
    have hy : threaded A detForm (a * m + p * n, b * m + q * n) • SolidTorusSkein.mk R A y =
        SolidTorusSkein.mk R A (threaded A detForm (a * m + p * n, b * m + q * n) * y) :=
      ((SolidTorusSkein.mk R A).map_smul _ y).symm
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hx, hy, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, hδ', hδ', hθmul, hθ, mul_assoc, sub_self]
  refine ⟨Submodule.liftQ (lensRelations R A a b p q) (TensorProduct.lift δ) hrel, fun x y => ?_⟩
  change TensorProduct.lift δ (SolidTorusSkein.mk R A x ⊗ₜ[R] SolidTorusSkein.mk R A y) = _
  rw [TensorProduct.lift.tmul]
  exact hδ' x y

end Algebra

namespace RP3

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The surjection of the algebraic model of the skein module of `L(2, 1)` onto the skein
module of projective space**, from the facts about the torus chart: it induces a surjection of
skein modules (`hsurj`, general position), the meridian and the diagonal relation hold in the
solid torus around the circle `w = 0`, below any link of the thickened torus (`hmer`, `hdiag`),
and in the solid torus around the circle `z = 0`, above any link (`hmer'`, `hdiag'`), and the
powers of the longitude are the cables of the framed core (`hpow`).  The surjection carries
`1 ⊗ αᵏ` to the class of `k` parallel copies of the framed core. -/
theorem exists_lensSkein_surjection
    (hsurj : Surjective (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      modelOrientation R A torusChart))
    (hmer : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart (x * (torusThreaded R A (0, 1) +
          algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) = 0)
    (hdiag : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart (x * (torusThreaded R A (1, 1) +
          (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 0))) = 0)
    (hmer' : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart ((torusThreaded R A (2, 1) +
          algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * x) = 0)
    (hdiag' : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart ((torusThreaded R A (3, 2) +
          (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 1)) * x) = 0)
    (hpow : ∀ k : ℕ,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart (torusThreaded R A (1, 0) ^ k) =
          SkeinModule.mk modelOrientation R A (coreCable k)) :
    ∃ Φ : LensSkein R A 1 1 2 1 →ₗ[R] SkeinModule modelOrientation R A,
      Surjective Φ ∧ ∀ k : ℕ, Φ (LensSkein.corePow R A 1 1 2 1 k) =
        SkeinModule.mk modelOrientation R A (coreCable k) := by
  -- the isomorphism of Frohman and Gelca, from the quantum torus to the skein algebra
  have hspan : Submodule.span R (Set.range (repFamily (torusThreaded R A))) = ⊤ :=
    span_repFamily_torusThreaded_eq_top R A (span_curveClass_torus_eq_top R A)
  obtain ⟨bs, hbs⟩ := exists_basis_symmetricSubalgebra (R := R) A detForm
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_basis (isThreadedFamily_threaded A) bs hbs
    (torusThreaded_isThreadedFamily R A)
  have hψsurj : Surjective ψ := by
    have h : LinearMap.range ψ.toLinearMap = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      rcases o with _ | v
      · exact ⟨1, map_one ψ⟩
      · exact ⟨threaded A detForm (v : ℤ × ℤ), hψ v⟩
    exact LinearMap.range_eq_top.1 h
  -- the anti-automorphism of the matrix `(1 2; 1 1)`
  obtain ⟨θ, hθ1, hθmul, hθ⟩ :=
    QuantumTorus.exists_antiHom_symmetricSubalgebra (R := R) A 1 1 2 1 (by norm_num)
  set F : QuantumTorus.symmetricSubalgebra (R := R) A detForm →ₗ[R]
      SkeinModule modelOrientation R A :=
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
      torusChart).comp ψ.toLinearMap with hF
  have hFapp : ∀ s, F s = SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      modelOrientation R A torusChart (ψ s) := fun _ => rfl
  have hψalg : ∀ r : R, ψ (algebraMap R _ r) = algebraMap R _ r := fun r => ψ.commutes r
  obtain ⟨Φ, hΦ⟩ := LensSkein.exists_linearMap_of_antiHom R A 1 1 2 1 θ hθmul hθ F
    (fun z => by
      rw [hFapp, map_mul, map_add, hψ, hψalg]
      exact hmer (ψ z))
    (fun z => by
      rw [hFapp, map_mul, map_add, map_smul, hψ, hψ]
      exact hdiag (ψ z))
    (fun z => by
      have h1 : θ (threaded A detForm (0, 1) +
          algebraMap R (QuantumTorus.symmetricSubalgebra A detForm) (A ^ 2 + A⁻¹ ^ 2)) =
          threaded A detForm (2, 1) +
            algebraMap R (QuantumTorus.symmetricSubalgebra A detForm) (A ^ 2 + A⁻¹ ^ 2) := by
        rw [map_add, hθ, Algebra.algebraMap_eq_smul_one, map_smul, hθ1]
        norm_num
      rw [h1, hFapp, map_mul, map_add, hψ, hψalg]
      exact hmer' (ψ z))
    (fun z => by
      have h1 : θ (threaded A detForm (1, 1) + (A⁻¹ ^ 3 : R) • threaded A detForm (1, 0)) =
          threaded A detForm (3, 2) + (A⁻¹ ^ 3 : R) • threaded A detForm (1, 1) := by
        rw [map_add, map_smul, hθ, hθ]
        norm_num
      rw [h1, hFapp, map_mul, map_add, map_smul, hψ, hψ]
      exact hdiag' (ψ z))
  refine ⟨Φ, fun y => ?_, fun k => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨s, rfl⟩ := hψsurj x
    refine ⟨LensSkein.mk R A 1 1 2 1 (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A s), ?_⟩
    rw [hΦ, hθ1, one_mul, hFapp]
  · rw [LensSkein.corePow, hΦ, hθ1, one_mul, hFapp, map_pow, hψ]
    exact hpow k

end RP3

end Skein
