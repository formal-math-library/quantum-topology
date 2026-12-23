/-
The sheaf of reduced algebras for an arbitrary central homomorphism.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralLocalization
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralSections
import Canon.QuantumGroup.QuantumQuiver.Reduction.Sheaf

/-!
# The sheaf of reduced algebras for an arbitrary central homomorphism

* `QuantumGroup.IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr A ι`: the sections of `A` on the basic
  open sets `D(f)` of `Proj S` are the degree zero parts of `R[(Fr f)⁻¹]`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace QuantumGroup

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} {Z : Type*} [CommRing Z] [Algebra ℂ Z]

/-- The condition of `IsReductionSheaf` for a central homomorphism from any algebra with an action
of `GL_d`, and any ideal of it. -/
def IsCentralReductionSheaf (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) (σ : GlModuleAlgebra d Z) (I : Ideal Z) (θ : Q.I₀ → ℤ)
    {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    (hFr : ∀ z b, Fr z * b = b * Fr z)
    (A : TopCat.Sheaf RingCat (Proj (σ.semiInvariantGrading I θ)))
    (ι : (Proj (σ.semiInvariantGrading I θ)).ringCatSheaf ⟶ A) : Prop :=
  ShortProofs.AlgebraSheaf.IsCentral A ι ∧
  ∃ e : ∀ (m : ℕ) (f : σ.semiInvariants I θ m), 0 < m →
      (A.presheaf.obj (op (basicLocus f)) ≃+* CentralSections hℓ hℓ1 hq ξ hFr f),
    (∀ (m : ℕ) (hm : 0 < m) (f) (k : ℕ) (r),
      (e m f hm (ι.hom.app (op (basicLocus f)) (fractionFunction f k r))).IsFraction
        (Fr r.1) k) ∧
    ∀ (m n : ℕ) (hm : 0 < m) (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
      (h : σ.semiInvariants I θ (m + n)), (h : Z) = f * g →
      ∀ (hle : basicLocus h ≤ basicLocus f) (s : A.presheaf.obj (op (basicLocus f))) (k : ℕ)
        (r : DetLocalizedQuantumQuiverAlgebra q Q d),
        r ∈ QuantumGlModuleAlgebra.semiInvariants
            (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q)
            hℓ hℓ1 hq ξ θ (m * k) →
        (e m f hm s).IsFraction r k →
        (e (m + n) h (hm.trans_le (Nat.le_add_right m n))
          (A.presheaf.map (homOfLE hle).op s)).IsFraction (r * Fr g.1 ^ k) k

end QuantumGroup

namespace Supplements

open QuantumGroup ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
  {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
  {A : TopCat.Sheaf RingCat (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ)}
  {ι : (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A}

/-- The section that is the fraction of a constant with denominator one is this constant. -/
theorem eq_algebraMap_of_isFraction {m : ℕ} {f : (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m}
    {s : QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f} {c : ℂ}
    (h : s.IsFraction (locusFrobenius Q d hℓ hℓ1 hq (algebraMap ℂ _ c)) 0) :
    s = algebraMap ℂ _ c := by
  refine Subtype.ext (MulOpposite.unop_injective (end_ext (h.trans ?_)))
  rw [fractionClass_eq, AlgHom.commutes, frac_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The sheaf of algebras of the source is the one of quantum Frobenius: a constant is a fraction
with denominator one, so it goes to itself. -/
theorem isReductionSheaf_iff
    {Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z a, Fr z * a = a * Fr z} {hi : Function.Injective Fr}
    {hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi}
    {hS : ∀ m, ∀ z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m,
      Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m} :
    IsReductionSheaf hμ hS A ι ↔ Fr = locusFrobenius Q d hℓ hℓ1 hq ∧
      IsCentralReductionSheaf hℓ hℓ1 hq ξ (FramedLocusRing.action Q d)
        (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ hFr A ι := by
  refine and_congr_right fun e => ?_
  subst e
  exact and_congr_right fun _ => exists_congr fun _ => ⟨And.right, fun h =>
    ⟨fun m hm f _ => eq_algebraMap_of_isFraction (h.1 m hm f 0 _), h⟩⟩

end Supplements

end
