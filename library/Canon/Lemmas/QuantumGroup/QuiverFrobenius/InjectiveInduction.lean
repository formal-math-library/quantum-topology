/-
Injectivity of the Frobenius map of a quiver, from that of its single arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusMatrix
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Twist
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Injectivity by induction on the arrows

If the Frobenius map of every quiver with one arrow is injective and the algebra of a quiver
splits at a least arrow, then the Frobenius map of every finite quiver is injective.

* `QuantumGroup.QuiverFrobenius.IsFrobeniusHom`: a map sending the coordinate functions to the
  Frobenius matrices.
* `QuantumGroup.QuiverFrobenius.injective_of_arrows`: the induction.
-/

noncomputable section

universe u v w

open Matrix SourceTargetQuiver
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

variable {k : Type w} [Field k] {q : kˣ} (ℓ : ℕ)
  (C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N))

/-- A homomorphism sending the coordinate functions to the matrices `frobMatrix`. -/
def IsFrobeniusHom {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    {d : Q.I₀ → ℕ}
    (φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d) : Prop :=
  ∀ e, φ (MvPolynomial.X e) = frobMatrix q Q d ℓ C e.1 e.2.1 e.2.2

/-- The algebra of a quiver without arrows maps to the ground field. -/
theorem algebraMap_injective_of_isEmpty {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
    [LinearOrder Q.I₁] [IsEmpty Q.I₁] (d : Q.I₀ → ℕ) :
    Function.Injective (algebraMap k (LocalizedQuantumQuiverAlgebra q Q d)) := by
  have h : IsLocalizedFamily q (fun _ => 0 : Q.MatrixFamily d k) (fun _ => 0) (fun _ => 0) :=
    ⟨⟨fun e => isEmptyElim e, fun e => isEmptyElim e, fun x => x.elim isEmptyElim isEmptyElim⟩,
      fun e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e,
      fun e => isEmptyElim e⟩
  intro a b hab
  simpa using congrArg (localizedLift _ _ _ h) hab

/-- The inclusion of the coordinate functions of a set of arrows. -/
def subquiverEntry (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ) (p : Q.I₁ → Prop) :
    (subquiver Q p).Entry d → Q.Entry d
  | ⟨.inl e, ij⟩ => ⟨.inl e.1, ij⟩
  | ⟨.inr e, ij⟩ => ⟨.inr e.1, ij⟩

variable {ℓ C}

theorem IsFrobeniusHom.comp_rename {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
    [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
    {φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d}
    (hφ : IsFrobeniusHom ℓ C φ) {p : Q.I₁ → Prop}
    {ψ : MvPolynomial ((subquiver Q p).Entry d) k →ₐ[k]
      LocalizedQuantumQuiverAlgebra q (subquiver Q p) d}
    (hψ : IsFrobeniusHom ℓ C ψ) :
    φ.comp (MvPolynomial.rename (subquiverEntry Q d p)) = (subquiverMap q Q d p).comp ψ := by
  refine MvPolynomial.algHom_ext fun e => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, hφ, hψ, map_frobMatrix]
  rcases e with ⟨e | e, i, j⟩ <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Splitting at a least arrow passes injectivity from the two parts to the quiver. -/
theorem injective_of_split {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    {d : Q.I₀ → ℕ} {p p' : Q.I₁ → Prop} (hc : ∀ e, p' e ↔ ¬ p e)
    (hsplit : Function.Injective (splitMap q Q d p p'))
    {φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d}
    (hφ : IsFrobeniusHom ℓ C φ)
    {ψ : MvPolynomial ((subquiver Q p).Entry d) k →ₐ[k]
      LocalizedQuantumQuiverAlgebra q (subquiver Q p) d}
    (hψ : IsFrobeniusHom ℓ C ψ) (hψi : Function.Injective ψ)
    {χ : MvPolynomial ((subquiver Q p').Entry d) k →ₐ[k]
      LocalizedQuantumQuiverAlgebra q (subquiver Q p') d}
    (hχ : IsFrobeniusHom ℓ C χ) (hχi : Function.Injective χ) : Function.Injective φ := by
  classical
  let μ := Algebra.TensorProduct.productMap
    (MvPolynomial.rename (R := k) (subquiverEntry Q d p))
    (MvPolynomial.rename (R := k) (subquiverEntry Q d p'))
  have hμ : Function.Surjective μ := by
    intro z
    suffices z ∈ μ.range from this
    induction z using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add a b ha hb => exact add_mem ha hb
    | mul_X a e ha =>
      refine mul_mem ha ?_
      obtain ⟨e | e, i, j⟩ := e <;> by_cases he : p e
      · exact ⟨MvPolynomial.X ⟨.inl ⟨e, he⟩, (i, j)⟩ ⊗ₜ 1, by simp [μ, subquiverEntry]⟩
      · exact ⟨1 ⊗ₜ MvPolynomial.X ⟨.inl ⟨e, (hc e).2 he⟩, (i, j)⟩, by simp [μ, subquiverEntry]⟩
      · exact ⟨MvPolynomial.X ⟨.inr ⟨e, he⟩, (i, j)⟩ ⊗ₜ 1, by simp [μ, subquiverEntry]⟩
      · exact ⟨1 ⊗ₜ MvPolynomial.X ⟨.inr ⟨e, (hc e).2 he⟩, (i, j)⟩, by simp [μ, subquiverEntry]⟩
  have hcomp : ∀ t, φ (μ t) =
      splitMap q Q d p p' (TensorProduct.map ψ.toLinearMap χ.toLinearMap t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, splitMap_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        map_mul, ← AlgHom.comp_apply φ, ← AlgHom.comp_apply φ, hφ.comp_rename hψ,
        hφ.comp_rename hχ]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hmap : Function.Injective (TensorProduct.map ψ.toLinearMap χ.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat _ _ hψi hχi
  intro a b hab
  obtain ⟨a, rfl⟩ := hμ a
  obtain ⟨b, rfl⟩ := hμ b
  rw [hcomp, hcomp] at hab
  rw [hmap (hsplit hab)]

/-- **Injectivity for every finite quiver follows from that for single arrows.** -/
theorem injective_of_arrows {V : Type u} [DecidableEq V] (d : V → ℕ)
    (hex : ∀ (I : Type v) [LinearOrder I] (s t : I → V), Finite I →
      ∃ φ : MvPolynomial ((SourceTargetQuiver.mk V I s t).Entry d) k →ₐ[k]
        LocalizedQuantumQuiverAlgebra q ⟨V, I, s, t⟩ d, IsFrobeniusHom ℓ C φ)
    (hsplit : ∀ (I : Type v) [LinearOrder I] (s t : I → V) (e₀ : I), (∀ e, e₀ ≤ e) →
      Function.Injective (splitMap q ⟨V, I, s, t⟩ d (· ≠ e₀) (· = e₀)))
    (hone : ∀ (I : Type v) [LinearOrder I] (s t : I → V), Nonempty (Unique I) →
      ∀ φ, IsFrobeniusHom ℓ C (Q := ⟨V, I, s, t⟩) (d := d) φ → Function.Injective φ) :
    ∀ (I : Type v) [LinearOrder I] (s t : I → V), Finite I →
      ∀ φ, IsFrobeniusHom ℓ C (Q := ⟨V, I, s, t⟩) (d := d) φ → Function.Injective φ := by
  intro I _ s t hI φ hφ
  obtain ⟨n, hn⟩ : ∃ n, Nat.card I = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    classical
    have : Fintype I := Fintype.ofFinite I
    rcases isEmpty_or_nonempty I with hI' | hI'
    · have : IsEmpty ((SourceTargetQuiver.mk V I s t).Entry d) :=
        ⟨fun e => e.1.elim hI'.false hI'.false⟩
      intro a b hab
      have : IsEmpty (SourceTargetQuiver.mk V I s t).I₁ := hI'
      obtain ⟨x, rfl⟩ := MvPolynomial.C_surjective _ a
      obtain ⟨y, rfl⟩ := MvPolynomial.C_surjective _ b
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes] at hab
      rw [algebraMap_injective_of_isEmpty (Q := SourceTargetQuiver.mk V I s t) d hab]
    · by_cases h1 : Subsingleton I
      · exact hone I s t ⟨uniqueOfSubsingleton hI'.some⟩ φ hφ
      · rw [not_subsingleton_iff_nontrivial] at h1
        let e₀ := (Finset.univ : Finset I).min' Finset.univ_nonempty
        have he₀ : ∀ e, e₀ ≤ e := fun e => Finset.min'_le _ _ (Finset.mem_univ e)
        have hlt : Nat.card {e : I // e ≠ e₀} < n := by
          rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_lt (p := (· ≠ e₀)) (x := e₀) (by simp)
        obtain ⟨ψ, hψ⟩ := hex {e : I // e ≠ e₀} (fun e => s e) (fun e => t e) inferInstance
        obtain ⟨χ, hχ⟩ := hex {e : I // e = e₀} (fun e => s e) (fun e => t e) inferInstance
        exact injective_of_split (fun e => by simp) (hsplit I s t e₀ he₀) hφ hψ
          (ih _ hlt {e : I // e ≠ e₀} (fun e => s e) (fun e => t e) inferInstance ψ hψ rfl) hχ
          (hone _ _ _ ⟨Unique.subtypeEq e₀⟩ χ hχ)

end QuantumGroup.QuiverFrobenius
