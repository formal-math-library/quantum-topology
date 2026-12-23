/-
The adjoint action on the reflection algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PlaneCross
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVertex

/-!
# The adjoint action on the reflection algebra

A bialgebra with a representation of rank `N` and a dual one, such that the R-matrix of `gl_N`
intertwines the tensor square of the representation with its opposite, acts on the reflection
algebra: the generating matrix `A` transforms as an endomorphism of the representation.

## Main results

* `QuantumGroup.QuiverFrobenius.IsExchangePair.adjointHom`: `A ↦ S A S⁻¹` for the matrix `S` of
  coefficients of the representation.
* `QuantumGroup.QuiverFrobenius.IsExchangePair.exists_adjointAction`: the action.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

/-- Homomorphisms keep inverse matrices. -/
theorem map_mul_map_eq_one {k : Type*} [CommRing k] {m : Type*} [Fintype m] [DecidableEq m]
    {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] (f : B →ₐ[k] C)
    {A A' : Matrix m m B} (hA : A * A' = 1) : A.map f * A'.map f = 1 :=
  (Matrix.map_mul (f := f)).symm.trans ((congrArg (fun X => X.map f) hA).trans
    (Matrix.map_one f (map_zero f) (map_one f)))

/-- The product of two conjugates. -/
theorem conj_mul_conj {m : Type*} [Fintype m] [DecidableEq m] {B : Type*} [Ring B]
    {M M' L L' A A' : Matrix m m B} (hL : L' * L = 1) (hA : A * A' = 1) (hM : M * M' = 1) :
    M * A * L' * (L * A' * M') = 1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L', hL, Matrix.one_mul, ← Matrix.mul_assoc A, hA, Matrix.one_mul, hM]

section Adjoint

variable {q : ℂˣ} {H : Type*} [Ring H] [Bialgebra ℂ H] {N : ℕ}
  {ρ σ : H →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ} (h : IsExchangePair q ρ σ)
include h

/-- The exchange of the coefficients of the representation and its dual. -/
theorem IsExchangePair.exch (A : Type*) [Ring A] [Algebra ℂ A] :
    Exch (rMat q N) (rMat q⁻¹ N) (rowCoeff A ρ) (colCoeff A σ) (rowCoeff A ρ) (colCoeff A σ) := by
  have e := (isExchangeFamily_extendRep (fun _ : Unit => N) q () A h).exch_self ()
  simpa only [extendRep_self] using e

/-- The reflection equation is kept by `A ↦ S A S⁻¹` for the matrix `S` of coefficients in the
convolution algebra. -/
theorem IsExchangePair.isReflection {A : Type*} [Ring A] [Algebra ℂ A]
    {F : Matrix (Fin N) (Fin N) A} (hF : IsReflection q F) :
    IsReflection q (rowCoeff A ρ * F.map (constHom (k := ℂ) (H := H)) * colCoeff A σ) := by
  have hc : ∀ i j a b, Commute (F.map (constHom (k := ℂ) (H := H)) i j) (rowCoeff A ρ a b) :=
    fun i j a b => by
      rw [Matrix.map_apply]
      exact commute_constHom_rowCoeff _ _ a b
  have h1 := hF.map q (constHom (k := ℂ) (H := H) (A := A))
  have h2 := h.exch A
  have h3 := h2.inv
  unfold IsReflection at h1 ⊢
  exact reflection_gauge h1 h2 h2 h3 hc hc hc hc

/-- The map `A ↦ S A S⁻¹` keeps inverse matrices. -/
theorem IsExchangePair.conj_mul_conj {A : Type*} [Ring A] [Algebra ℂ A]
    {F F' : Matrix (Fin N) (Fin N) A} (hF : F * F' = 1) :
    rowCoeff A ρ * F.map (constHom (k := ℂ) (H := H)) * colCoeff A σ *
      (rowCoeff A ρ * F'.map (constHom (k := ℂ) (H := H)) * colCoeff A σ) = 1 := by
  have h1 := map_mul_map_eq_one (constHom (k := ℂ) (H := H) (A := A)) hF
  exact QuiverFrobenius.conj_mul_conj (h.exch A).s'_mul h1 (h.exch A).s_mul

/-- `A ↦ S A S⁻¹` as an algebra map to the convolution algebra. -/
def IsExchangePair.adjointHom :
    ReflectionAlgebra q N →ₐ[ℂ] WithConv (H →ₗ[ℂ] ReflectionAlgebra q N) :=
  reflectionLift _ (rowCoeff _ ρ * (reflInv q N).map constHom * colCoeff _ σ)
    (h.isReflection (isReflection_reflGen q).1)
    (h.conj_mul_conj (isReflection_reflGen q).2.1) (h.conj_mul_conj (isReflection_reflGen q).2.2)

/-- The generating matrix transforms as an endomorphism. -/
theorem IsExchangePair.isGaugedBy_reflGen : IsGaugedBy ρ σ h.adjointHom (reflGen q N) :=
  Matrix.ext fun i j => reflectionLift_gen _ _ _ i j

/-- The inverse of the generating matrix transforms as an endomorphism. -/
theorem IsExchangePair.isGaugedBy_reflInv : IsGaugedBy ρ σ h.adjointHom (reflInv q N) :=
  Matrix.ext fun i j => reflectionLift_inv _ _ _ i j

omit h in
/-- The entries of the matrix and its inverse generate the reflection algebra. -/
theorem adjoin_reflGen_union (k : Type*) [CommRing k] (q : kˣ) (N : ℕ) :
    Algebra.adjoin k (Set.range (fun x : Fin N × Fin N => reflGen q N x.1 x.2) ∪
      Set.range (fun x : Fin N × Fin N => reflInv q N x.1 x.2)) = ⊤ := by
  have h : (RingQuot.mkAlgHom k (ReflectionRel q N)).range = ⊤ :=
    (AlgHom.range_eq_top _).2 (RingQuot.mkAlgHom_surjective k _)
  rw [← Algebra.map_top, ← FreeAlgebra.adjoin_range_ι, AlgHom.map_adjoin, ← Set.range_comp] at h
  refine eq_top_iff.2 (h.ge.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨⟨b, u⟩, rfl⟩
  cases b
  exacts [.inr ⟨u, rfl⟩, .inl ⟨u, rfl⟩]

/-- The adjoint action on the reflection algebra. -/
theorem IsExchangePair.exists_adjointAction :
    ∃ τ : Bialgebra.ModuleAlgebra ℂ H (ReflectionAlgebra q N),
      ∀ x a, τ.act x a = (h.adjointHom a).ofConv x := by
  have hs : Algebra.adjoin ℂ (gaugedEntries (V := Unit) (d := fun _ => N) (H := fun _ => H)
      (fun _ _ => ρ) (fun _ _ => σ) fun _ => h.adjointHom) = ⊤ := by
    refine eq_top_iff.2 ((adjoin_reflGen_union ℂ q N).ge.trans (Algebra.adjoin_mono ?_))
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨(), (), reflGen q N, x.1, x.2, fun _ => h.isGaugedBy_reflGen, rfl⟩
    · exact ⟨(), (), reflInv q N, x.1, x.2, fun _ => h.isGaugedBy_reflInv, rfl⟩
  obtain ⟨τ, hτ, -⟩ := exists_moduleAlgebra_of_gauge (V := Unit) (d := fun _ => N)
    (H := fun _ => H) (fun _ _ => ρ) (fun _ _ => σ) (fun _ => h.adjointHom) hs
    (fun u w _ huw => absurd (Subsingleton.elim u w) huw)
    (fun u w _ huw => absurd (Subsingleton.elim u w) huw)
  exact ⟨τ (), hτ ()⟩

end Adjoint

end QuantumGroup.QuiverFrobenius
