import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction

/-!
# The Maslov index of a direct sum, and of triples with a repetition

The index is additive on orthogonal direct sums, and vanishes when two of the subspaces agree.
-/

noncomputable section

open Module LinearMap

namespace Canon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {ω : LinearMap.BilinForm ℝ V} {ω' : LinearMap.BilinForm ℝ W} {Ω : LinearMap.BilinForm ℝ U}

/-- A triple whose last two subspaces agree has index zero. -/
theorem maslovIndex_self_right (hω : ω.IsAlt) (A B : Submodule ℝ V) :
    maslovIndex ω A B B = 0 := by
  rw [← maslovIndex_rotate hω, maslovIndex_self hω]

/-- A triple whose first and last subspaces agree has index zero. -/
theorem maslovIndex_self_outer (hω : ω.IsAlt) (A B : Submodule ℝ V) :
    maslovIndex ω A B A = 0 := by
  rw [← maslovIndex_rotate hω, maslovIndex_self_right hω]

/-- On an orthogonal direct sum the index of sums of subspaces is the sum of the indices. -/
theorem maslovIndex_directSum (p : U →ₗ[ℝ] V) (q : U →ₗ[ℝ] W)
    (hpq : ∀ v w, ∃ u, p u = v ∧ q u = w)
    (hΩ : ∀ x y, Ω x y = ω (p x) (p y) + ω' (q x) (q y))
    (A B C : Submodule ℝ V) (A' B' C' : Submodule ℝ W) :
    maslovIndex Ω (A.comap p ⊓ A'.comap q) (B.comap p ⊓ B'.comap q) (C.comap p ⊓ C'.comap q) =
      maslovIndex ω A B C + maslovIndex ω' A' B' C' := by
  let f : maslovSpace (A.comap p ⊓ A'.comap q) (B.comap p ⊓ B'.comap q)
      (C.comap p ⊓ C'.comap q) →ₗ[ℝ] maslovSpace A B C × maslovSpace A' B' C' :=
    { toFun := fun x => (⟨(p x.1.1, p x.1.2), ⟨x.2.1.1.1, x.2.1.2.1⟩, by
          simpa using x.2.2.1⟩, ⟨(q x.1.1, q x.1.2), ⟨x.2.1.1.2, x.2.1.2.2⟩, by
          simpa using x.2.2.2⟩)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  have hf : Function.Surjective f := by
    rintro ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, hc⟩, ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hc'⟩⟩
    obtain ⟨x, hx, hx'⟩ := hpq a a'
    obtain ⟨y, hy, hy'⟩ := hpq b b'
    refine ⟨⟨(x, y), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩, ?_⟩
    all_goals simp_all [f]
  have h : maslovForm Ω (A.comap p ⊓ A'.comap q) (B.comap p ⊓ B'.comap q)
      (C.comap p ⊓ C'.comap q) = ((maslovForm ω A B C).prod (maslovForm ω' A' B' C')).comp f :=
    QuadraticMap.ext fun x => by simp [f, hΩ]
  obtain ⟨h₁, h₂⟩ := QuadraticForm.sigPos_prod_and_sigNeg_prod (maslovForm ω A B C)
    (maslovForm ω' A' B' C')
  rw [maslovIndex, maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf, h₁, h₂]
  push_cast
  ring

end Canon

end
