/-
Bases of the groups in an exact sequence two of which are given in coordinates.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Uniqueness

/-!
# Exact sequences with groups in coordinates

In an exact sequence `0 → A₀ → C₀ → B₀ → A₁ → C₁ → B₁ → 0` the groups `B₀` and `B₁` can be replaced
by free groups on finite sets that are isomorphic to them.

## Main statements

* `RefinedNotions.DeterminantSequence.corresponds_basisFun_iff`: standard bases of free groups.
* `RefinedNotions.DeterminantSequence.exists_corresponds_of_bases`: bases corresponding to given ones.
-/

open Function Module Set StatementNotions.OpenModuli

universe w

noncomputable section

namespace RefinedNotions.DeterminantSequence

section Maps

variable {A₀ B₀ C₀ A₁ B₁ C₁ B₀' B₁' : Type w} [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁] [AddCommGroup B₀'] [AddCommGroup B₁']
  {f₀ : A₀ →ₗ[ℤ] C₀} {g₀ : C₀ →ₗ[ℤ] B₀} {δ : B₀ →ₗ[ℤ] A₁} {f₁ : A₁ →ₗ[ℤ] C₁} {g₁ : C₁ →ₗ[ℤ] B₁}
  {p q r t e : ℕ} {x₀ : Basis (Fin p) ℤ A₀} {x₁ : Basis (Fin (p + q)) ℤ C₀}
  {x₂ : Basis (Fin (r + q)) ℤ B₀} {x₃ : Basis (Fin (r + t)) ℤ A₁} {x₄ : Basis (Fin (t + e)) ℤ C₁}
  {x₅ : Basis (Fin e) ℤ B₁}

/-- Two of the groups can be replaced by isomorphic ones. -/
theorem Corresponds.map (H : Corresponds f₀ g₀ δ f₁ g₁ x₀ x₁ x₂ x₃ x₄ x₅) (E₀ : B₀ ≃ₗ[ℤ] B₀')
    (E₁ : B₁ ≃ₗ[ℤ] B₁') : Corresponds f₀ (E₀ ∘ₗ g₀) (δ ∘ₗ E₀.symm) f₁ (E₁ ∘ₗ g₁) x₀ x₁ (x₂.map E₀)
      x₃ x₄ (x₅.map E₁) := by
  have key {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →ₗ[ℤ] V)
      (g : V →ₗ[ℤ] W) (x : ExteriorAlgebra ℤ U) : ExteriorAlgebra.map (g ∘ₗ f) x =
        ExteriorAlgebra.map g (ExteriorAlgebra.map f x) := by
    rw [← ExteriorAlgebra.map_comp_map]
    rfl
  obtain ⟨u, hu, w, hw, v, hv, u', hu', l₁, l₂, l₃, l₄, l₅⟩ := H
  refine ⟨u, hu, ExteriorAlgebra.map E₀.toLinearMap w, ?_, v, hv, u', hu', l₁, ?_, ?_, l₄, ?_⟩
  · clear l₂ l₃
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hw ⊢
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, (ExteriorAlgebra.map_apply_ιMulti _ _).symm⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx => simpa using Submodule.smul_mem _ r hx
  · rw [key, ← map_mul, ← l₂]
    exact (ExteriorAlgebra.map_apply_ιMulti E₀.toLinearMap x₂).symm
  · rw [← key, l₃, LinearMap.comp_assoc]
    simp
  · rw [key, ← l₅]
    exact (ExteriorAlgebra.map_apply_ιMulti E₁.toLinearMap x₅).symm

theorem corresponds_map_iff (E₀ : B₀ ≃ₗ[ℤ] B₀') (E₁ : B₁ ≃ₗ[ℤ] B₁') :
    Corresponds f₀ (E₀ ∘ₗ g₀) (δ ∘ₗ E₀.symm) f₁ (E₁ ∘ₗ g₁) x₀ x₁ (x₂.map E₀) x₃ x₄ (x₅.map E₁) ↔
      Corresponds f₀ g₀ δ f₁ g₁ x₀ x₁ x₂ x₃ x₄ x₅ := by
  refine ⟨fun H => ?_, fun H => H.map E₀ E₁⟩
  have key {V W : Type w} [AddCommGroup V] [AddCommGroup W] {n : ℕ} (x : Basis (Fin n) ℤ V)
      (E : V ≃ₗ[ℤ] W) : (x.map E).map E.symm = x := Basis.eq_of_apply_eq fun i => by simp
  have h := H.map E₀.symm E₁.symm
  rw [key, key] at h
  convert h using 1 <;> ext <;> simp

end Maps

section Coordinates

variable {A₀ B₀ C₀ A₁ B₁ C₁ : Type} [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁] {f₀ : A₀ →ₗ[ℤ] C₀} {g₀ : C₀ →ₗ[ℤ] B₀}
  {δ : B₀ →ₗ[ℤ] A₁} {f₁ : A₁ →ₗ[ℤ] C₁} {g₁ : C₁ →ₗ[ℤ] B₁} {p q r t e : ℕ}
  {x₀ : Basis (Fin p) ℤ A₀} {x₁ : Basis (Fin (p + q)) ℤ C₀} {x₃ : Basis (Fin (r + t)) ℤ A₁}
  {x₄ : Basis (Fin (t + e)) ℤ C₁}

/-- Two of the groups can be replaced by free groups on finite sets, with their standard bases. -/
theorem corresponds_basisFun_iff {ι : Type} [Finite ι] (s : ι ≃ Fin (r + q))
    (E₀ : B₀ ≃ₗ[ℤ] (ι → ℤ)) (E₁ : B₁ ≃ₗ[ℤ] (Fin e → ℤ)) :
    Corresponds f₀ (E₀ ∘ₗ g₀) (δ ∘ₗ E₀.symm) f₁ (E₁ ∘ₗ g₁) x₀ x₁ ((Pi.basisFun ℤ ι).reindex s) x₃ x₄
        (Pi.basisFun ℤ (Fin e)) ↔
      Corresponds f₀ g₀ δ f₁ g₁ x₀ x₁ ((Basis.ofEquivFun E₀).reindex s) x₃ x₄ (.ofEquivFun E₁) := by
  classical
  rw [← corresponds_map_iff E₀ E₁, show ((Basis.ofEquivFun E₀).reindex s).map E₀ =
    (Pi.basisFun ℤ ι).reindex s from Basis.eq_of_apply_eq fun _ => by simp,
    show (Basis.ofEquivFun E₁).map E₁ = Pi.basisFun ℤ (Fin e) from
      Basis.eq_of_apply_eq fun _ => by simp]

end Coordinates

section Existence

variable {A₀ B₀ C₀ A₁ B₁ C₁ : Type w} [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁] {f₀ : A₀ →ₗ[ℤ] C₀} {g₀ : C₀ →ₗ[ℤ] B₀}
  {δ : B₀ →ₗ[ℤ] A₁} {f₁ : A₁ →ₗ[ℤ] C₁} {g₁ : C₁ →ₗ[ℤ] B₁}

/-- Given bases of all groups but the first and the fourth correspond to bases of these two, if the
first group is not zero, or if the groups with given bases are. -/
theorem exists_corresponds_of_bases [Module.Finite ℤ A₀] [Module.Free ℤ A₀] [Module.Finite ℤ A₁]
    [Module.Free ℤ A₁] (h₀ : Injective f₀) (h₁ : Exact f₀ g₀) (h₂ : Exact g₀ δ) (h₃ : Exact δ f₁)
    (h₄ : Exact f₁ g₁) (h₅ : Surjective g₁) {ι ι' ι'' : Type*} {k m n e : ℕ} (c₀ : Basis ι ℤ C₀)
    (s₀ : ι ≃ Fin m) (b₀ : Basis ι' ℤ B₀) (s : ι' ≃ Fin k) (c₁ : Basis ι'' ℤ C₁) (s₁ : ι'' ≃ Fin n)
    (b₁ : Basis (Fin e) ℤ B₁) (H : Subsingleton A₀ →
      Subsingleton C₀ ∧ Subsingleton B₀ ∧ Subsingleton C₁ ∧ Subsingleton B₁) :
    ∃ (p q r u : ℕ) (e₀ : m = p + q) (e₁ : k = r + q) (e₂ : n = u + e) (a₀ : Basis (Fin p) ℤ A₀)
      (a₁ : Basis (Fin (r + u)) ℤ A₁), Corresponds f₀ g₀ δ f₁ g₁ a₀
        (c₀.reindex (s₀.trans (finCongr e₀))) (b₀.reindex (s.trans (finCongr e₁))) a₁
          (c₁.reindex (s₁.trans (finCongr e₂))) b₁ := by
  have := Module.Finite.of_basis (c₀.reindex s₀)
  have := Module.Finite.of_basis (b₀.reindex s)
  have := Module.Free.of_basis b₀
  have := Module.Free.of_basis c₁
  have := Module.Finite.of_basis b₁
  have := Module.Free.of_basis b₁
  obtain ⟨p, q, r, u, e', x₀, x₃, x₂, x₅, x₁, x₄, k₀, k₁, k₂, k₃, k₄⟩ :=
    exists_bases_of_exact h₀ h₁ h₂ h₃ h₄ h₅
  obtain rfl := Fin.equiv_iff_eq.1 ⟨b₁.indexEquiv x₅⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨(c₀.reindex s₀).indexEquiv x₁⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨(b₀.reindex s).indexEquiv x₂⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨(c₁.reindex s₁).indexEquiv x₄⟩
  have hx := corresponds_of_adapted k₀ k₁ k₂ k₃ k₄
  refine ⟨p, q, r, u, rfl, rfl, rfl, ?_⟩
  rcases subsingleton_or_nontrivial A₀ with h | h
  · obtain ⟨_, _, _, _⟩ := H h
    have key {V : Type w} [AddCommGroup V] [Subsingleton V] {l : ℕ} (v v' : Basis (Fin l) ℤ V) :
        v = v' := Basis.eq_of_apply_eq fun _ => Subsingleton.elim _ _
    rw [key x₁, key x₂, key x₄, key x₅] at hx
    exact ⟨x₀, x₃, hx⟩
  · obtain ⟨i⟩ := x₀.index_nonempty
    obtain ⟨ε, hε⟩ := ((x₁.isUnit_det (c₀.reindex s₀)).mul (x₄.isUnit_det (c₁.reindex s₁))).mul
      ((x₂.isUnit_det (b₀.reindex s)).mul (x₅.isUnit_det b₁))
    obtain ⟨a, ha⟩ := exists_det_eq x₀ i ε
    refine ⟨a, x₃, hx.of_det_eq ?_⟩
    have h₂ := Int.isUnit_mul_self ((x₂.isUnit_det (b₀.reindex s)).mul (x₅.isUnit_det b₁))
    rw [ha, hε, x₃.det_self]
    exact (by intro a b h; linear_combination -a * h : ∀ a b : ℤ, b * b = 1 → a = b * (a * b * 1))
      _ _ h₂

end Existence

end RefinedNotions.DeterminantSequence

end
