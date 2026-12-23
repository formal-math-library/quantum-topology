import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum

/-!
# The Maslov index of subspaces that project to two pieces

If on a subspace the form is the sum of two forms read through two projections, the index of three
subspaces of it that are cut out by conditions on the projections is the sum of the two indices,
whatever the common kernel of the projections.
-/

noncomputable section

namespace Canon

variable {T : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {b₀ : LinearMap.BilinForm ℝ T} {b : LinearMap.BilinForm ℝ V} {b' : LinearMap.BilinForm ℝ W}

/-- The index on a subspace with two projections. -/
theorem maslovIndex_eq_add_of_lift {U : Submodule ℝ T} (p : U →ₗ[ℝ] V) (q : U →ₗ[ℝ] W)
    (h₀ : ∀ x y : U, b₀ x y = b (p x) (p y) + b' (q x) (q y))
    {A B C : Submodule ℝ V} {A' B' C' : Submodule ℝ W}
    (hA : ∀ v ∈ A, ∀ w ∈ A', ∃ u, p u = v ∧ q u = w)
    (hB : ∀ v ∈ B, ∀ w ∈ B', ∃ u, p u = v ∧ q u = w) :
    maslovIndex b₀ ((A.comap p ⊓ A'.comap q).map U.subtype)
        ((B.comap p ⊓ B'.comap q).map U.subtype) ((C.comap p ⊓ C'.comap q).map U.subtype) =
      maslovIndex b A B C + maslovIndex b' A' B' C' := by
  have hU : ∀ {S : Submodule ℝ U} {x : T}, x ∈ S.map U.subtype → ∃ h : x ∈ U, ⟨x, h⟩ ∈ S := by
    rintro S _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  let X := maslovSpace ((A.comap p ⊓ A'.comap q).map U.subtype)
    ((B.comap p ⊓ B'.comap q).map U.subtype) ((C.comap p ⊓ C'.comap q).map U.subtype)
  have h₁ : ∀ x : X, x.1.1 ∈ U := fun x ↦ (hU x.2.1.1).1
  have h₂ : ∀ x : X, x.1.2 ∈ U := fun x ↦ (hU x.2.1.2).1
  let α : X →ₗ[ℝ] U :=
    ((LinearMap.fst ℝ T T).comp X.subtype).codRestrict U h₁
  let β : X →ₗ[ℝ] U :=
    ((LinearMap.snd ℝ T T).comp X.subtype).codRestrict U h₂
  have hα : ∀ x, α x ∈ A.comap p ⊓ A'.comap q := fun x ↦ (hU x.2.1.1).2
  have hβ : ∀ x, β x ∈ B.comap p ⊓ B'.comap q := fun x ↦ (hU x.2.1.2).2
  have hαβ : ∀ x, α x + β x ∈ C.comap p ⊓ C'.comap q := fun x ↦ (hU x.2.2).2
  let f : X →ₗ[ℝ] maslovSpace A B C × maslovSpace A' B' C' :=
    LinearMap.prod
      (((p.comp α).prod (p.comp β)).codRestrict _ fun x ↦
        ⟨⟨(hα x).1, (hβ x).1⟩, show p (α x) + p (β x) ∈ C from (map_add p _ _).symm ▸ (hαβ x).1⟩)
      (((q.comp α).prod (q.comp β)).codRestrict _ fun x ↦
        ⟨⟨(hα x).2, (hβ x).2⟩, show q (α x) + q (β x) ∈ C' from (map_add q _ _).symm ▸ (hαβ x).2⟩)
  have hf : Function.Surjective f := by
    rintro ⟨⟨⟨v, w⟩, ⟨hv, hw⟩, hc⟩, ⟨⟨v', w'⟩, ⟨hv', hw'⟩, hc'⟩⟩
    obtain ⟨x, rfl, rfl⟩ := hA v hv v' hv'
    obtain ⟨y, rfl, rfl⟩ := hB w hw w' hw'
    refine ⟨⟨(x.1, y.1), ⟨⟨x, ⟨hv, hv'⟩, rfl⟩, ⟨y, ⟨hw, hw'⟩, rfl⟩⟩, x + y, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · show p (x + y) ∈ C
      rw [map_add]
      exact hc
    · show q (x + y) ∈ C'
      rw [map_add]
      exact hc'
  have h : maslovForm b₀ ((A.comap p ⊓ A'.comap q).map U.subtype)
      ((B.comap p ⊓ B'.comap q).map U.subtype) ((C.comap p ⊓ C'.comap q).map U.subtype) =
      ((maslovForm b A B C).prod (maslovForm b' A' B' C')).comp f :=
    QuadraticMap.ext fun x ↦ h₀ (β x) (α x)
  obtain ⟨e₁, e₂⟩ := QuadraticForm.sigPos_prod_and_sigNeg_prod (maslovForm b A B C)
    (maslovForm b' A' B' C')
  rw [maslovIndex, maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hf,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hf, e₁, e₂]
  push_cast
  ring

end Canon

end
