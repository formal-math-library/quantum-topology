/-
Products in determinant lines along short exact sequences.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.ShortExact

/-!
# Products in determinant lines

A short exact sequence `d' → d → d''` of two-term complexes gives a product of the determinant
lines of `d'` and `d''` in the one of `d`.  The product is associative, and it is natural for maps
of short exact sequences that are bijective on cohomology.

## Main statements

* `StatementNotions.OpenModuli.IsProduct`: an element of the line of `d` is the product of two others.
* `StatementNotions.OpenModuli.exists_isProduct`, `StatementNotions.OpenModuli.IsProduct.unique`.
* `StatementNotions.OpenModuli.IsProduct.assoc`: associativity.
-/

open DetCohomology Matrix

namespace StatementNotions.OpenModuli

universe u v

variable {R : Type u} [CommRing R]
  {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d' : N₀ →ₗ[R] N₁} {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁}

/-- The element `ω` of the determinant line of `d` is the product of `ω'` and `ω''` along the
sequence `d' → d → d''`. -/
def IsProduct (α : Square d' d) (β : Square d d'') (ω' : detLine d') (ω'' : detLine d'')
    (ω : detLine d) : Prop :=
  ∀ (a' : Res d') (a'' : Res d'') (A : Adapted α β a'.1 a''.1) (hA : A.approx.IsQuis),
    ω.1 ⟨A.approx, hA⟩ = TwoTerm.Hom.extSign a'.1.cx a''.1.cx * (ω'.1 a' * ω''.1 a'')

section Product

variable {α : Square d' d} {β : Square d d''} {ω' : detLine d'} {ω'' : detLine d''}
  {ω η : detLine d}

/-- Products exist. -/
theorem exists_isProduct (h : IsShortExact α β) (a' : Res d') (a'' : Res d'') (ω' : detLine d')
    (ω'' : detLine d'') : ∃ ω, IsProduct α β ω' ω'' ω := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_detLineMul h a' a''
  exact ⟨μ ω' ω'', fun b' b'' B _ => hμ b' b'' B ω' ω''⟩

/-- Elements of a determinant line with the same value at one resolution are equal. -/
theorem detLine_ext {ω η : detLine d} (a : Res d) (h : ω.1 a = η.1 a) : ω = η :=
  (detLineEquiv a).injective h

/-- Products are unique. -/
theorem IsProduct.unique (hω : IsProduct α β ω' ω'' ω) (hη : IsProduct α β ω' ω'' η)
    (h : IsShortExact α β) (a' : Res d') (a'' : Res d'') : ω = η := by
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := a''.1) h a'.2
  exact detLine_ext ⟨A.approx, A.isQuis h a'.2 a''.2⟩ ((hω a' a'' A _).trans (hη a' a'' A _).symm)

/-- One adapted resolution decides whether an element is a product. -/
theorem isProduct_of_eq (h : IsShortExact α β) {a' : Res d'} {a'' : Res d''}
    (A : Adapted α β a'.1 a''.1) (hA : A.approx.IsQuis)
    (hω : ω.1 ⟨A.approx, hA⟩ = TwoTerm.Hom.extSign a'.1.cx a''.1.cx * (ω'.1 a' * ω''.1 a'')) :
    IsProduct α β ω' ω'' ω := by
  obtain ⟨η, hη⟩ := exists_isProduct h a' a'' ω' ω''
  rwa [detLine_ext ⟨A.approx, hA⟩ (hω.trans (hη a' a'' A hA).symm)]

end Product

/-- The value of an element of a determinant line does not change if the bases of a resolution are
renumbered in the same order. -/
theorem detLine_apply_cast (ω : detLine d) {a b : Res d} (h₀ : b.1.cx.rk₀ = a.1.cx.rk₀)
    (h₁ : b.1.cx.rk₁ = a.1.cx.rk₁) (hd : ∀ x, (b.1.cx.d *ᵥ x) ∘ Fin.cast h₁.symm =
      a.1.cx.d *ᵥ (x ∘ Fin.cast h₀.symm))
    (hψ₀ : ∀ x, b.1.ψ₀ x = a.1.ψ₀ (x ∘ Fin.cast h₀.symm))
    (hψ₁ : ∀ y, b.1.ψ₁ y = a.1.ψ₁ (y ∘ Fin.cast h₁.symm)) : ω.1 b = ω.1 a := by
  obtain ⟨⟨⟨n₀, n₁, D⟩, ψ₀, ψ₁, hc⟩, hb⟩ := b
  dsimp only at h₀ h₁ hd hψ₀ hψ₁
  subst h₀ h₁
  obtain rfl : D = a.1.cx.d := Matrix.mulVec_injective (funext hd)
  obtain rfl : ψ₀ = a.1.ψ₀ := LinearMap.ext hψ₀
  obtain rfl : ψ₁ = a.1.ψ₁ := LinearMap.ext hψ₁
  rfl

theorem splitVec_mulVec_natAdd {m n k : ℕ} (M : Matrix (Fin (m + n)) (Fin k) R) (x : Fin k → R) :
    splitVec R m n (M *ᵥ x) =
      (M.submatrix (Fin.castAdd n) id *ᵥ x, M.submatrix (Fin.natAdd m) id *ᵥ x) :=
  rfl

theorem fromCols_submatrix_mulVec {m n k : ℕ} (M : Matrix (Fin k) (Fin m) R)
    (N : Matrix (Fin k) (Fin n) R) (x : Fin (m + n) → R) :
    (fromCols M N).submatrix id finSumFinEquiv.symm *ᵥ x =
      M *ᵥ (splitVec R m n x).1 + N *ᵥ (splitVec R m n x).2 := by
  ext i
  simp [splitVec, mulVec, dotProduct, Fin.sum_univ_add]

theorem splitVec_comp_cast {a b c : ℕ} (h : a + b + c = a + (b + c)) (x : Fin (a + (b + c)) → R) :
    splitVec R a b (splitVec R (a + b) c (x ∘ Fin.cast h)).1 =
        ((splitVec R a (b + c) x).1, (splitVec R b c (splitVec R a (b + c) x).2).1) ∧
      (splitVec R (a + b) c (x ∘ Fin.cast h)).2 =
        (splitVec R b c (splitVec R a (b + c) x).2).2 := by
  refine ⟨rfl, funext fun i => congrArg x (Fin.ext ?_)⟩
  simp [Nat.add_assoc]

section Assoc

variable {A₀ A₁ B₀ B₁ C₀ C₁ E₀ E₁ F₀ F₁ : Type v} [AddCommGroup A₀] [AddCommGroup A₁]
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup E₀]
  [AddCommGroup E₁] [AddCommGroup F₀] [AddCommGroup F₁] [Module R A₀] [Module R A₁] [Module R B₀]
  [Module R B₁] [Module R C₀] [Module R C₁] [Module R E₀] [Module R E₁] [Module R F₀] [Module R F₁]
  {d₁ : A₀ →ₗ[R] A₁} {d₂ : B₀ →ₗ[R] B₁} {d₃ : C₀ →ₗ[R] C₁} {d₁₂ : E₀ →ₗ[R] E₁}
  {d₂₃ : F₀ →ₗ[R] F₁} {α₁₂ : Square d₁ d₁₂} {β₁₂ : Square d₁₂ d₂} {α₂₃ : Square d₂ d₂₃}
  {β₂₃ : Square d₂₃ d₃} {α : Square d₁₂ d} {β : Square d d₃} {α' : Square d₁ d}
  {β' : Square d d₂₃} {ω₁ : detLine d₁} {ω₂ : detLine d₂} {ω₃ : detLine d₃} {ω₁₂ : detLine d₁₂}
  {ω₂₃ : detLine d₂₃} {ω : detLine d}

/-- Products in determinant lines are associative. -/
theorem IsProduct.assoc (h₁₂ : IsShortExact α₁₂ β₁₂) (h₂₃ : IsShortExact α₂₃ β₂₃)
    (h : IsShortExact α β) (h' : IsShortExact α' β') (hα : α₁₂.comp α = α')
    (hβ : β'.comp β₂₃ = β) (hαβ : α.comp β' = β₁₂.comp α₂₃) (a₁ : Res d₁) (a₂ : Res d₂)
    (a₃ : Res d₃) (p₁₂ : IsProduct α₁₂ β₁₂ ω₁ ω₂ ω₁₂) (p₂₃ : IsProduct α₂₃ β₂₃ ω₂ ω₃ ω₂₃)
    (p : IsProduct α β ω₁₂ ω₃ ω) : IsProduct α' β' ω₁ ω₂₃ ω := by
  subst hα hβ
  have hαβ₀ : ∀ x, β'.φ₀ (α.φ₀ x) = α₂₃.φ₀ (β₁₂.φ₀ x) := fun x =>
    LinearMap.congr_fun (congrArg Square.φ₀ hαβ) x
  have hαβ₁ : ∀ x, β'.φ₁ (α.φ₁ x) = α₂₃.φ₁ (β₁₂.φ₁ x) := fun x =>
    LinearMap.congr_fun (congrArg Square.φ₁ hαβ) x
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := a₂.1) h₁₂ a₁.2
  let r₁₂ : Res d₁₂ := ⟨A.approx, A.isQuis h₁₂ a₁.2 a₂.2⟩
  obtain ⟨B⟩ := Adapted.exists_adapted (a' := r₁₂.1) (a'' := a₃.1) h r₁₂.2
  let C : Adapted α₂₃ β₂₃ a₂.1 a₃.1 :=
    { e := B.e.submatrix (Fin.natAdd a₁.1.cx.rk₁) id
      g₀ := β'.φ₀.comp B.g₀
      g₁ := β'.φ₁.comp B.g₁
      proj₀ := B.proj₀
      proj₁ := B.proj₁
      comm' := fun x => by
        rw [LinearMap.comp_apply, β'.comm, B.comm', map_add, hαβ₁]
        congr 2
        simp only [r₁₂, Adapted.approx, LinearMap.comp_apply, LinearEquiv.coe_coe,
          splitVec_mulVec_natAdd, LinearMap.coprod_apply, map_add, A.proj₁,
          h₁₂.exact₁.apply_apply_eq_zero, zero_add] }
  let r₂₃ : Res d₂₃ := ⟨C.approx, C.isQuis h₂₃ a₂.2 a₃.2⟩
  let D : Adapted (α₁₂.comp α) β' a₁.1 r₂₃.1 :=
    { e := (fromCols A.e (B.e.submatrix (Fin.castAdd a₂.1.cx.rk₁) id)).submatrix id
        finSumFinEquiv.symm
      g₀ := ((α.φ₀.comp A.g₀).coprod B.g₀).comp (splitVec R _ _).toLinearMap
      g₁ := ((α.φ₁.comp A.g₁).coprod B.g₁).comp (splitVec R _ _).toLinearMap
      proj₀ := fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, map_add,
          hαβ₀, A.proj₀, r₂₃, C]
      proj₁ := fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, map_add,
          hαβ₁, A.proj₁, r₂₃, C]
      comm' := fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, map_add,
          α.comm, A.comm', B.comm', r₂₃, C, r₁₂, Adapted.approx, splitVec_submatrix_mulVec,
          fromCols_submatrix_mulVec, Square.comp]
        simp only [splitVec_mulVec_natAdd]
        abel }
  refine isProduct_of_eq h' D (D.isQuis h' a₁.2 r₂₃.2) ?_
  have key := detLine_apply_cast ω (a := ⟨B.approx, B.isQuis h r₁₂.2 a₃.2⟩)
    (b := ⟨D.approx, D.isQuis h' a₁.2 r₂₃.2⟩) (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm
    ?_ ?_ ?_
  · rw [key, p r₁₂ a₃ B, p₁₂ a₁ a₂ A, p₂₃ a₂ a₃ C]
    simp only [TwoTerm.Hom.extSign, r₁₂, r₂₃, add_mul, mul_add, pow_add]
    ring
  · intro x
    have hx := splitVec_comp_cast (Nat.add_assoc a₁.1.cx.rk₀ a₂.1.cx.rk₀ a₃.1.cx.rk₀) x
    have hy := splitVec_comp_cast (Nat.add_assoc a₁.1.cx.rk₁ a₂.1.cx.rk₁ a₃.1.cx.rk₁)
      (D.approx.cx.d *ᵥ x)
    refine (splitVec R _ _).injective (Prod.ext ((splitVec R _ _).injective ?_) ?_)
    · refine hy.1.trans ?_
      simp only [D, Adapted.approx, splitVec_submatrix_mulVec, r₂₃, r₁₂, C, map_add, hx,
        fromCols_submatrix_mulVec]
      simp only [splitVec_mulVec_natAdd, Prod.mk_add_mk, add_assoc]
    · refine hy.2.trans ?_
      simp only [D, Adapted.approx, splitVec_submatrix_mulVec, r₂₃, r₁₂, C, hx]
  · intro x
    have hx := splitVec_comp_cast (Nat.add_assoc a₁.1.cx.rk₀ a₂.1.cx.rk₀ a₃.1.cx.rk₀) x
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, map_add,
      Square.comp, r₁₂, r₂₃, add_assoc, hx]
  · intro x
    have hx := splitVec_comp_cast (Nat.add_assoc a₁.1.cx.rk₁ a₂.1.cx.rk₁ a₃.1.cx.rk₁) x
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, map_add,
      Square.comp, r₁₂, r₂₃, add_assoc, hx]

end Assoc

end StatementNotions.OpenModuli
