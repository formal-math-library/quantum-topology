import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Evaluation of arrows of a simplicial set at the vertices of `Δ¹`

Facts on the internal hom `Hom(Δ¹, X)` of simplicial sets and on maps into standard simplices,
stated over Mathlib alone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

variable {X : SSet.{u}}

/-- Evaluating a family of arrows `f : A ⟶ Hom(Δ¹, X)` at a vertex `v` of `Δ¹` is restricting
the uncurried map `Δ¹ × A ⟶ X` to `{v} × A`. -/
theorem comp_lift_const_comp_ev {A : SSet.{u}} (f : A ⟶ (ihom Δ[1]).obj X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    f ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      lift (const v) (𝟙 A) ≫ MonoidalClosed.uncurry f := by
  rw [MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluating the family of arrows `Δ¹ × A ⟶ X`, seen as a map `A ⟶ Hom(Δ¹, X)`, at a vertex
`v` of `Δ¹` is restricting it to `{v} × A`. -/
theorem curry_comp_lift_const_comp_ev {A : SSet.{u}} (h : Δ[1] ⊗ A ⟶ X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    MonoidalClosed.curry h ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      lift (const v) (𝟙 A) ≫ h := by
  rw [comp_lift_const_comp_ev, MonoidalClosed.uncurry_curry]

/-- The `i`-th vertex of a simplex of a standard simplex is its value at `i`. -/
theorem stdSimplex.map_const_apply_zero {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x) 0 = x i := by
  rw [stdSimplex.map_apply]
  rfl

/-- Two maps into a standard simplex that agree on vertices are equal. -/
theorem stdSimplex.hom_ext_of_vertices {K : SSet.{u}} {n : ℕ} {f g : K ⟶ Δ[n]}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext m σ
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun i => ?_
  refine (stdSimplex.map_const_apply_zero _ i).symm.trans
    (Eq.trans ?_ (stdSimplex.map_const_apply_zero _ i))
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ
  exact congrArg (fun t : (Δ[n] : SSet.{u}) _⦋0⦌ => t 0) (hf.symm.trans ((h _).trans hg))

/-- Two maps `Δ¹ × A ⟶ Δⁿ` that agree on `{0} × A` and on `{1} × A` are equal. -/
theorem stdSimplex.hom_ext_of_ends {A : SSet.{u}} {n : ℕ} {h h' : Δ[1] ⊗ A ⟶ Δ[n]}
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ h =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ h')
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ h =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ h') : h = h' := by
  refine stdSimplex.hom_ext_of_vertices fun w => ?_
  obtain ⟨e, a⟩ := w
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  fin_cases i
  · exact congrArg (fun k : A ⟶ Δ[n] => k.app (op ⦋0⦌) a) h₀
  · exact congrArg (fun k : A ⟶ Δ[n] => k.app (op ⦋0⦌) a) h₁

/-- A map `Δ¹ ⟶ Δⁿ` sends the vertex `0` to a vertex below the image of the vertex `1`. -/
theorem stdSimplex.le_of_const_comp {n : ℕ} (k : (Δ[1] : SSet.{u}) ⟶ Δ[n]) {a b : Fin (n + 1)}
    (h₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ k =
      (SSet.const (stdSimplex.obj₀Equiv.symm a) : Δ[0] ⟶ Δ[n]))
    (h₁ : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ k =
      (SSet.const (stdSimplex.obj₀Equiv.symm b) : Δ[0] ⟶ Δ[n])) : a ≤ b := by
  have e₀ := congrArg yonedaEquiv h₀
  have e₁ := congrArg yonedaEquiv h₁
  rw [← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at e₀
  rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at e₁
  have m := stdSimplex.monotone_apply (yonedaEquiv k) (Fin.zero_le 1)
  have a₀ := congrArg stdSimplex.obj₀Equiv e₀
  have a₁ := congrArg stdSimplex.obj₀Equiv e₁
  rw [Equiv.apply_symm_apply] at a₀ a₁
  rw [← a₀, ← a₁]
  exact m

/-- The edge of a standard simplex from `a` to `b`, as a map out of `Δ¹`, sends the vertex `0`
to `a`. -/
theorem stdSimplex.const_zero_comp_edge {A : SSet.{u}} {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) ≫
      yonedaEquiv.symm (stdSimplex.edge n a b hab) =
        SSet.const (stdSimplex.obj₀Equiv.symm a) := by
  rw [const_comp]
  rfl

/-- The edge of a standard simplex from `a` to `b`, as a map out of `Δ¹`, sends the vertex `1`
to `b`. -/
theorem stdSimplex.const_one_comp_edge {A : SSet.{u}} {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) ≫
      yonedaEquiv.symm (stdSimplex.edge n a b hab) =
        SSet.const (stdSimplex.obj₀Equiv.symm b) := by
  rw [const_comp]
  rfl

/-- The projection `Δ¹ × Δ⁰ ⟶ Δ¹` followed by its section is the identity. -/
theorem fst_comp_lift_id_from (K : SSet.{u}) :
    fst K Δ[0] ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) = 𝟙 (K ⊗ Δ[0]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Restricting along the section `K ⟶ K × Δ⁰` after a constant map into the first factor. -/
theorem const_comp_lift_id_from {K : SSet.{u}} (v : K _⦋0⦌) :
    (const v : Δ[0] ⟶ K) ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) =
      lift (const v) (𝟙 Δ[0]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An arrow of a standard simplex goes up: a vertex of `Hom(Δ¹, Δⁿ)` whose value at the vertex
`0` of `Δ¹` is `a` and whose value at the vertex `1` is `b` has `a ≤ b`. -/
theorem stdSimplex.le_of_comp_ev {n : ℕ} (f : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj Δ[n])
    {a b : Fin (n + 1)}
    (h₀ : f ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Δ[n] =
      SSet.const (stdSimplex.obj₀Equiv.symm a))
    (h₁ : f ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Δ[n] =
      SSet.const (stdSimplex.obj₀Equiv.symm b)) : a ≤ b := by
  refine stdSimplex.le_of_const_comp
    (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry f) ?_ ?_
  · rw [← Category.assoc, const_comp_lift_id_from, ← comp_lift_const_comp_ev, h₀]
  · rw [← Category.assoc, const_comp_lift_id_from, ← comp_lift_const_comp_ev, h₁]

end SSet
