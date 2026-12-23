/-
The classes of a symplectic basis of cycles on a compact Riemann surface.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.TopologicalRecursion.Marking.DualForm
import Canon.Lemmas.TopologicalRecursion.PairedCycles
import Canon.Surface.SymplecticBasis

/-!
# The classes of a symplectic basis of cycles

The classes of the cycles of a `TopologicalRecursion.IsMarking` are a symplectic basis of homology.

## Main results

* `TopologicalRecursion.IsMarking.exists_isSymplecticBasis`.
-/

open CategoryTheory AlgebraicTopology StandardForms.Blanchfield Complex
open RiemannSurface StableMappingClass.Moduli FurtherTheory FurtherTheory.RiemannRelations
open scoped Real Manifold ComplexConjugate

noncomputable section

namespace TopologicalRecursion

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- **The pairing of first homology by periods.** -/
theorem exists_periodPairing :
    ∃ P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X) →ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℝ,
      ∀ {g : ℕ} (c : Fin g ⊕ Fin g → C(Circle, X)),
        IsMarking (fun i t => c (.inl i) (Circle.exp (2 * π * t)))
          (fun i t => c (.inr i) (Circle.exp (2 * π * t))) →
        ∀ x y, P (curveClass (c x)) (curveClass (c y)) = (-Matrix.J (Fin g) ℤ x y : ℤ) := by
  obtain ⟨η, hη⟩ := exists_dualForm (X := X)
  have hsmul := map_intCast_smul η ℤ ℂ
  simp only [Int.cast_id] at hsmul
  refine ⟨LinearMap.mk₂ ℤ (fun a b => -(hermitianProduct X (η a) (η b)).im / π ^ 2)
    (fun a b d => ?_) (fun n a d => ?_) (fun a b d => ?_) (fun n a d => ?_), fun {g} c h => ?_⟩
  · rw [map_add, map_add, LinearMap.add_apply, add_im, neg_add, add_div]
  · rw [hsmul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_intCast, smul_eq_mul,
      zsmul_eq_mul, ← ofReal_intCast, im_ofReal_mul, ← mul_neg, mul_div_assoc]
  · rw [map_add, map_add, add_im, neg_add, add_div]
  · rw [hsmul, map_smul, smul_eq_mul, zsmul_eq_mul, ← ofReal_intCast, im_ofReal_mul, ← mul_neg,
      mul_div_assoc]
  · obtain ⟨W, hW⟩ : ∃ W : Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℝ, ∀ x y,
      (hermitianProduct X (η (curveClass (c x))) (η (curveClass (c y)))).im = W x y :=
      ⟨_, fun _ _ => rfl⟩
    have hswap : ∀ x y, W x y = -W y x := fun x y => by
      rw [← hW, ← conj_hermitianProduct, conj_im, hW]
    have hval := im_hermitianProduct_dualForms (Marking.isCanonicalLoopSystem h)
      (fun i => hη (c (.inl i))) fun i => hη (c (.inr i))
    simp only [hW] at hval
    obtain ⟨haa, hbb, hab⟩ := hval
    refine fun x y => (congrArg (fun w => -w / π ^ 2) (hW x y)).trans ?_
    clear hW
    have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    obtain i | i := x <;> obtain j | j := y
    · simp [haa, Matrix.J]
    · obtain rfl | hij := eq_or_ne i j
      · simp [hab, Matrix.J, hπ]
      · simp [hab, Matrix.J, hij]
    · rw [hswap]
      obtain rfl | hij := eq_or_ne i j
      · simp [hab, Matrix.J, hπ]
      · simp [hab, Matrix.J, hij, hij.symm]
    · simp [hbb, Matrix.J]

/-- **The classes of a symplectic basis of cycles** are a symplectic basis of homology. -/
theorem IsMarking.exists_isSymplecticBasis {o : Manifold.Orientation 𝓘(ℝ, ℂ) X} {g : ℕ}
    {c c₀ : Fin g ⊕ Fin g → C(Circle, X)}
    (h : IsMarking (fun i t => c (.inl i) (Circle.exp (2 * π * t)))
      (fun i t => c (.inr i) (Circle.exp (2 * π * t))))
    (h₀ : IsMarking (fun i t => c₀ (.inl i) (Circle.exp (2 * π * t)))
      (fun i t => c₀ (.inr i) (Circle.exp (2 * π * t))))
    {b₀ : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} (hb₀ : Surface.IsSymplecticBasis o b₀)
    (hc₀ : ∀ x, b₀ x = curveClass (c₀ x)) :
    ∃ b, Surface.IsSymplecticBasis o b ∧ ∀ x, b x = curveClass (c x) := by
  obtain ⟨P, hP⟩ := exists_periodPairing (X := X)
  obtain ⟨Q, hQ, hQb⟩ := hb₀
  have h1 : P = Q.compr₂ (Int.castAddHom ℝ).toIntLinearMap :=
    LinearMap.ext_basis b₀ b₀ fun i j => by
      rw [hc₀, hc₀, hP c₀ h₀, ← hc₀, ← hc₀, LinearMap.compr₂_apply, hQb]
      rfl
  have h2 : ∀ x y, Q (curveClass (c x)) (curveClass (c y)) = -Matrix.J (Fin g) ℤ x y :=
    fun x y => by
      have h3 := hP c h x y
      rw [h1, LinearMap.compr₂_apply] at h3
      exact Int.cast_injective h3
  obtain ⟨b, hb⟩ :=
    MarkingClasses.exists_basis_of_symplectic b₀ Q (v := fun x => curveClass (c x)) h2
  exact ⟨b, ⟨Q, hQ, fun i j => by rw [hb, h2]⟩, congrFun hb⟩

end TopologicalRecursion
