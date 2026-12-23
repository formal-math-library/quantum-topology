import Canon.Lemmas.CategoryTheory.LocalizesAt
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPair
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionHom
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Basic

/-!
# Generators on the charts of the projective line

Let a category be glued from two parts, as sheaves on the product of a space with the projective
line are glued from those on the two charts. Let there be objects on the charts on which the
operators of the charts act on the right, as they do on the sheaves of operators. Then the maps from
these to the restrictions of an object are the sections over the charts of a sheaf on the projective
line, with a derivation along the line.

## Main definitions

* `CategoryTheory.LineOperators`: the algebras of operators on the charts.
* `CategoryTheory.Triangulated.LineGenerators`: the objects on the charts.
* `CategoryTheory.Triangulated.LineGenerators.lineSheaf`: the sheaf on the projective line.
* `CategoryTheory.Triangulated.LineGenerators.formMap`: its derivation.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

open Category

/-- The algebras of operators on the charts of the product of a space with the projective line, with
coordinates `t` and `1 / t`, and on their intersection. -/
structure LineOperators {k D E₀ E₁ E : Type*} [Field k] [Ring D] [Algebra k D] [Ring E₀]
    [Algebra k E₀] [Ring E₁] [Algebra k E₁] [Ring E] [Algebra k E] (φ₀ : D →ₐ[k] E₀)
    (φ₁ : D →ₐ[k] E₁) (ψ₀ : E₀ →ₐ[k] E) (ψ₁ : E₁ →ₐ[k] E) where
  /-- The coordinate `t`. -/
  t₀ : E₀
  /-- The coordinate `1 / t`. -/
  t₁ : E₁
  /-- The derivation by `t`. -/
  d₀ : E₀
  /-- The derivation by `1 / t`. -/
  d₁ : E₁
  ψ_φ : ∀ P, ψ₀ (φ₀ P) = ψ₁ (φ₁ P)
  φ_t₀ : ∀ P, φ₀ P * t₀ = t₀ * φ₀ P
  φ_t₁ : ∀ P, φ₁ P * t₁ = t₁ * φ₁ P
  φ_d₀ : ∀ P, φ₀ P * d₀ = d₀ * φ₀ P
  φ_d₁ : ∀ P, φ₁ P * d₁ = d₁ * φ₁ P
  d_t₀ : d₀ * t₀ = t₀ * d₀ + 1
  d_t₁ : d₁ * t₁ = t₁ * d₁ + 1
  t₀_t₁ : ψ₀ t₀ * ψ₁ t₁ = 1
  t₁_t₀ : ψ₁ t₁ * ψ₀ t₀ = 1
  ψ_d₁ : ψ₁ d₁ = -(ψ₀ t₀ * ψ₀ t₀ * ψ₀ d₀)

namespace Triangulated

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀] {C₁ : Type u₂} [Category.{v₂} C₁]
  [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀₁] {k D E₀ E₁ E : Type*}
  [Field k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀] [Ring E₁] [Algebra k E₁] [Ring E]
  [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁} {ψ₀ : E₀ →ₐ[k] E} {ψ₁ : E₁ →ₐ[k] E}
  [Linear k C₀] [Linear k C₁] [Linear k C₀₁]

/-- Objects on the charts of the projective line and on their intersection on which the operators
act on the right. -/
structure LineGenerators (S₀ : C₀ ⥤ C₀₁) (S₁ : C₁ ⥤ C₀₁) (L : LineOperators φ₀ φ₁ ψ₀ ψ₁) where
  /-- The object on the chart with coordinate `t`. -/
  V₀ : C₀
  /-- The object on the chart with coordinate `1 / t`. -/
  V₁ : C₁
  /-- The object on the intersection. -/
  V : C₀₁
  /-- The operators on the chart with coordinate `t`. -/
  ρ₀ : E₀ →ₐ[k] (End V₀)ᵐᵒᵖ
  /-- The operators on the chart with coordinate `1 / t`. -/
  ρ₁ : E₁ →ₐ[k] (End V₁)ᵐᵒᵖ
  /-- The operators on the intersection. -/
  ρ : E →ₐ[k] (End V)ᵐᵒᵖ
  /-- The restriction from the chart with coordinate `t`. -/
  e₀ : V ≅ S₀.obj V₀
  /-- The restriction from the chart with coordinate `1 / t`. -/
  e₁ : V ≅ S₁.obj V₁
  ρ_e₀ : ∀ Q, (ρ (ψ₀ Q)).unop ≫ e₀.hom = e₀.hom ≫ S₀.map (ρ₀ Q).unop
  ρ_e₁ : ∀ Q, (ρ (ψ₁ Q)).unop ≫ e₁.hom = e₁.hom ≫ S₁.map (ρ₁ Q).unop
  localizes₀ : S₀.LocalizesAt (ρ₀ L.t₀).unop
  localizes₁ : S₁.LocalizesAt (ρ₁ L.t₁).unop

namespace LineGenerators

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C] [Linear k C] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁}
  {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁} (P : GluedPair R₀ R₁ S₀ S₁) {L : LineOperators φ₀ φ₁ ψ₀ ψ₁}
  (V : LineGenerators S₀ S₁ L) {A : Type*} [Ring A] [Algebra k A] {G : C} (α : A →ₐ[k] End G)
  [R₁.Additive] [R₁.Linear k] [S₁.Additive] [S₁.Linear k]

/-- Sections over the intersection. -/
abbrev Sections (_ : GluedPair R₀ R₁ S₀ S₁) : Type _ :=
  ActionHom (V.ρ.comp (ψ₀.comp φ₀)) ((S₁.mapEndAlgHom _).comp ((R₁.mapEndAlgHom G).comp α))

/-- Multiplication by the coordinate on the intersection. -/
def coord : V.Sections α P ≃ₗ[A ⊗[k] D] V.Sections α P :=
  LinearEquiv.ofLinearMap
    (ActionHom.smulEnd _ V.ρ (ψ₀ L.t₀) fun Q => by
      rw [AlgHom.comp_apply, ← map_mul, ← map_mul, L.φ_t₀])
    (ActionHom.smulEnd _ V.ρ (ψ₁ L.t₁) fun Q => by
      rw [AlgHom.comp_apply, L.ψ_φ, ← map_mul, ← map_mul, L.φ_t₁])
    (LinearMap.ext fun (x : V.V ⟶ S₁.obj (R₁.obj G)) => by
      change (V.ρ (ψ₀ L.t₀)).unop ≫ (V.ρ (ψ₁ L.t₁)).unop ≫ x = x
      rw [← ActionHom.unop_mul_comp, L.t₀_t₁, map_one]
      exact id_comp _)
    (LinearMap.ext fun (x : V.V ⟶ S₁.obj (R₁.obj G)) => by
      change (V.ρ (ψ₁ L.t₁)).unop ≫ (V.ρ (ψ₀ L.t₀)).unop ≫ x = x
      rw [← ActionHom.unop_mul_comp, L.t₁_t₀, map_one]
      exact id_comp _)

theorem coord_pow_apply (n : ℕ) (x : V.V ⟶ S₁.obj (R₁.obj G)) :
    (V.coord P α ^ n) x = (V.ρ (ψ₀ L.t₀ ^ n)).unop ≫ x := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, map_one]
    exact (Category.id_comp x).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', ActionHom.unop_mul_comp, ← ih]
    rfl

/-- Sections over the chart with coordinate `1 / t`. -/
abbrev Sections₁ (_ : GluedPair R₀ R₁ S₀ S₁) : Type _ :=
  ActionHom (V.ρ₁.comp φ₁) ((R₁.mapEndAlgHom G).comp α)

variable [R₀.Additive] [R₀.Linear k]

/-- Sections over the chart with coordinate `t`. -/
abbrev Sections₀ (_ : GluedPair R₀ R₁ S₀ S₁) : Type _ :=
  ActionHom (V.ρ₀.comp φ₀) ((R₀.mapEndAlgHom G).comp α)

variable [S₀.Additive]

/-- **The sheaf on the projective line** of the maps from the generators to an object. -/
def lineSheaf : LineSheaf (A ⊗[k] D) (V.Sections₀ α P) (V.Sections₁ α P) (V.Sections α P) where
  coord₀ := ActionHom.smulEnd _ V.ρ₀ L.t₀ L.φ_t₀
  coord₁ := ActionHom.smulEnd _ V.ρ₁ L.t₁ L.φ_t₁
  coord := V.coord P α
  res₀ := ActionHom.linearMap (AddMonoidHom.mk' (fun x => V.e₀.hom ≫ S₀.map x ≫ (P.iso G).hom)
    (by simp)) (fun a x => by
      have h := P.natural (α a)
      change _ ≫ S₀.map (x ≫ R₀.map (α a)) ≫ _ = (_ ≫ _ ≫ _) ≫ S₁.map (R₁.map (α a))
      simp [h]) fun Q x => by
        have h := V.ρ_e₀ (φ₀ Q)
        change _ ≫ S₀.map ((V.ρ₀ (φ₀ Q)).unop ≫ x) ≫ _ = (V.ρ (ψ₀ (φ₀ Q))).unop ≫ _
        simp [reassoc_of% h]
  res₁ := ActionHom.linearMap (AddMonoidHom.mk' (fun x => V.e₁.hom ≫ S₁.map x)
    (by simp)) (fun a x => by
      change _ ≫ S₁.map (x ≫ R₁.map (α a)) = (_ ≫ _) ≫ S₁.map (R₁.map (α a))
      simp) fun Q x => by
        have h := V.ρ_e₁ (φ₁ Q)
        change _ ≫ S₁.map ((V.ρ₁ (φ₁ Q)).unop ≫ x) = (V.ρ (ψ₀ (φ₀ Q))).unop ≫ _
        simp [L.ψ_φ, reassoc_of% h]
  res₀_coord₀ := fun (x : V.V₀ ⟶ R₀.obj G) => by
    have h := V.ρ_e₀ L.t₀
    change V.e₀.hom ≫ S₀.map ((V.ρ₀ L.t₀).unop ≫ x) ≫ _ =
      (V.ρ (ψ₀ L.t₀)).unop ≫ V.e₀.hom ≫ S₀.map x ≫ _
    simp [reassoc_of% h]
  coord_res₁ := fun (x : V.V₁ ⟶ R₁.obj G) => by
    have h := V.ρ_e₁ L.t₁
    change (V.ρ (ψ₀ L.t₀)).unop ≫ V.e₁.hom ≫ S₁.map ((V.ρ₁ L.t₁).unop ≫ x) =
      V.e₁.hom ≫ S₁.map x
    rw [S₁.map_comp, ← reassoc_of% h, ← ActionHom.unop_mul_comp, L.t₀_t₁, map_one]
    exact id_comp _
  exists_res₀ := fun (y : V.V ⟶ S₁.obj (R₁.obj G)) => by
    obtain ⟨N, x, hx⟩ := V.localizes₀.exists_map_eq (V.e₀.inv ≫ y ≫ (P.iso G).inv)
    refine ⟨N, x, ?_⟩
    have h := V.ρ_e₀ (L.t₀ ^ N)
    rw [coord_pow_apply, ← map_pow]
    change V.e₀.hom ≫ S₀.map x ≫ _ = _
    rw [← MulOpposite.unop_pow, ← map_pow] at hx
    rw [← hx]
    simp only [assoc, Iso.inv_hom_id, comp_id]
    rw [← reassoc_of% h, V.e₀.hom_inv_id_assoc]
  exists_res₁ := fun (y : V.V ⟶ S₁.obj (R₁.obj G)) => by
    obtain ⟨N, x, hx⟩ := V.localizes₁.exists_map_eq (V.e₁.inv ≫ y)
    refine ⟨N, x, ?_⟩
    have h := V.ρ_e₁ (L.t₁ ^ N)
    change (V.coord P α ^ N) (V.e₁.hom ≫ S₁.map x) = _
    rw [← MulOpposite.unop_pow, ← map_pow] at hx
    rw [coord_pow_apply, ← hx, ← reassoc_of% h, V.e₁.hom_inv_id_assoc, ← ActionHom.unop_mul_comp,
      map_pow, pow_mul_pow_eq_one _ L.t₀_t₁, map_one]
    exact id_comp _
  exists_coord₀ := fun (x : V.V₀ ⟶ R₀.obj G) hx => by
    obtain ⟨N, hN⟩ := V.localizes₀.exists_pow_comp_eq_zero x (by
      change V.e₀.hom ≫ S₀.map x ≫ (P.iso G).hom = 0 at hx
      rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at hx)
    refine ⟨N, ?_⟩
    rw [ActionHom.smulEnd_pow_apply, map_pow]
    exact hN
  exists_coord₁ := fun (x : V.V₁ ⟶ R₁.obj G) hx => by
    obtain ⟨N, hN⟩ := V.localizes₁.exists_pow_comp_eq_zero x (by
      change V.e₁.hom ≫ S₁.map x = 0 at hx
      rwa [Preadditive.IsIso.comp_left_eq_zero] at hx)
    refine ⟨N, ?_⟩
    rw [ActionHom.smulEnd_pow_apply, map_pow]
    exact hN

/-- **The derivation along the line.** -/
def formMap : (V.lineSheaf P α).FormMap where
  op₀ := ActionHom.smulEnd _ V.ρ₀ L.d₀ L.φ_d₀
  op₁ := ActionHom.smulEnd _ V.ρ₁ L.d₁ L.φ_d₁
  op := ActionHom.smulEnd _ V.ρ (ψ₀ L.d₀) fun Q => by
    rw [AlgHom.comp_apply, ← map_mul, ← map_mul, L.φ_d₀]
  res₀_op₀ := fun (x : V.V₀ ⟶ R₀.obj G) => by
    have h := V.ρ_e₀ L.d₀
    change V.e₀.hom ≫ S₀.map ((V.ρ₀ L.d₀).unop ≫ x) ≫ _ =
      (V.ρ (ψ₀ L.d₀)).unop ≫ V.e₀.hom ≫ S₀.map x ≫ _
    simp [reassoc_of% h]
  res₁_op₁ := fun (x : V.V₁ ⟶ R₁.obj G) => by
    have h := V.ρ_e₁ L.d₁
    change V.e₁.hom ≫ S₁.map ((V.ρ₁ L.d₁).unop ≫ x) =
      -((V.ρ (ψ₀ L.t₀)).unop ≫ (V.ρ (ψ₀ L.t₀)).unop ≫ (V.ρ (ψ₀ L.d₀)).unop ≫ V.e₁.hom ≫ S₁.map x)
    rw [S₁.map_comp, ← reassoc_of% h, L.ψ_d₁, map_neg, ← ActionHom.unop_mul_comp,
      ← ActionHom.unop_mul_comp]
    exact Preadditive.neg_comp ((V.ρ _).unop : V.V ⟶ V.V) (V.e₁.hom ≫ S₁.map x)

end LineGenerators

end Triangulated

end CategoryTheory

end
