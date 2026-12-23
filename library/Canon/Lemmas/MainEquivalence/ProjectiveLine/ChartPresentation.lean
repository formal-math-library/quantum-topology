import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartGenerators
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartImages
import Canon.Lemmas.MainEquivalence.ProjectiveLine.DerivationTriangle
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Direct images along the projective line from the charts

Let the inverse image of the sheaf of operators on the base be presented on the charts of the
projective line by the derivations along the line. Then the maps from it to an object are the
cohomology of the direct image of the object, and those on the charts are extensions of horizontal
sections over the charts by forms modulo exact ones.

## Main definitions

* `CategoryTheory.Triangulated.LineGenerators.Presentation`: the presentation.
* `CategoryTheory.Triangulated.LineGenerators.Presentation.chartImages`: the extensions.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] {C₁ : Type u₂}
  [Category.{v₂} C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]

namespace GluedPair

variable {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  (P : GluedPair R₀ R₁ S₀ S₁) [HasShift C ℤ] [HasShift C₁ ℤ] [HasShift C₀₁ ℤ] [R₁.CommShift ℤ]
  [S₁.CommShift ℤ]

/-- Restrictions to the intersection commute with translation. -/
def shiftIso (_ : GluedPair R₀ R₁ S₀ S₁) (G : C) :
    (S₁.obj (R₁.obj G))⟦(1 : ℤ)⟧ ≅ S₁.obj (R₁.obj (G⟦(1 : ℤ)⟧)) :=
  ((S₁.commShiftIso (1 : ℤ)).app _).symm ≪≫ S₁.mapIso ((R₁.commShiftIso (1 : ℤ)).app G).symm

theorem shiftIso_naturality {G G' : C} (f : G ⟶ G') :
    (S₁.map (R₁.map f))⟦(1 : ℤ)⟧' ≫ (P.shiftIso G').hom =
      (P.shiftIso G).hom ≫ S₁.map (R₁.map (f⟦(1 : ℤ)⟧' )) := by
  simp [shiftIso, ← Functor.map_comp, Functor.commShiftIso_inv_naturality_assoc]

variable [HasShift C₀ ℤ] [R₀.CommShift ℤ] [S₀.CommShift ℤ]

/-- The agreement of the two parts on the intersection is compatible with translation. -/
def CommutesWithShift : Prop :=
  ∀ G, S₀.map ((R₀.commShiftIso (1 : ℤ)).hom.app G) ≫ (S₀.commShiftIso (1 : ℤ)).hom.app _ ≫
    (P.iso G).hom⟦(1 : ℤ)⟧' = (P.iso (G⟦(1 : ℤ)⟧)).hom ≫
      S₁.map ((R₁.commShiftIso (1 : ℤ)).hom.app G) ≫ (S₁.commShiftIso (1 : ℤ)).hom.app _

variable {P} in
theorem CommutesWithShift.map_inv_comp_iso (hP : P.CommutesWithShift) (G : C) :
    S₀.map ((R₀.commShiftIso (1 : ℤ)).inv.app G) ≫ (P.iso (G⟦(1 : ℤ)⟧)).hom =
      (S₀.commShiftIso (1 : ℤ)).hom.app _ ≫ (P.iso G).hom⟦(1 : ℤ)⟧' ≫ (P.shiftIso G).hom := by
  have h := hP G
  rw [← cancel_epi (S₀.map ((R₀.commShiftIso (1 : ℤ)).hom.app G)), reassoc_of% h,
    ← S₀.map_comp_assoc, Iso.hom_inv_id_app, S₀.map_id, id_comp]
  simp [shiftIso, ← S₁.map_comp]

end GluedPair

namespace LineGenerators

variable [Preadditive C] [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] {R₀ : C ⥤ C₀}
  {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁} {k D E₀ E₁ E : Type*} [Field k] [Ring D]
  [Algebra k D] [Ring E₀] [Algebra k E₀] [Ring E₁] [Algebra k E₁] [Ring E] [Algebra k E]
  {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁} {ψ₀ : E₀ →ₐ[k] E} {ψ₁ : E₁ →ₐ[k] E}
  {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} [Linear k C] [Linear k C₀] [Linear k C₁] [Linear k C₀₁]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasShift C₀₁ ℤ] [R₀.Additive] [R₀.Linear k] [R₁.Additive] [R₁.Linear k]

/-- **A presentation** of the restrictions of an object to the charts by the derivations along the
line. -/
structure Presentation (V : LineGenerators S₀ S₁ L) (P : GluedPair R₀ R₁ S₀ S₁) {X : C}
    (σ : D →ₐ[k] (End X)ᵐᵒᵖ) where
  /-- The generator on the chart with coordinate `t`. -/
  q₀ : V.V₀ ⟶ R₀.obj X
  /-- The generator on the chart with coordinate `1 / t`. -/
  q₁ : V.V₁ ⟶ R₁.obj X
  /-- The connecting map on the chart with coordinate `t`. -/
  δ₀ : R₀.obj X ⟶ V.V₀⟦(1 : ℤ)⟧
  /-- The connecting map on the chart with coordinate `1 / t`. -/
  δ₁ : R₁.obj X ⟶ V.V₁⟦(1 : ℤ)⟧
  triangle₀ : IsDerivationTriangle φ₀ V.ρ₀ (R₀.mapRight σ) L.d₀ q₀ δ₀
  triangle₁ : IsDerivationTriangle φ₁ V.ρ₁ (R₁.mapRight σ) L.d₁ q₁ δ₁
  e_q : V.e₀.hom ≫ S₀.map q₀ ≫ (P.iso X).hom = V.e₁.hom ≫ S₁.map q₁
  eq_zero : ∀ f : V.V⟦(1 : ℤ)⟧ ⟶ S₀.obj (R₀.obj X), f = 0

namespace Presentation

variable {V : LineGenerators S₀ S₁ L} {P : GluedPair R₀ R₁ S₀ S₁} {X : C}
  {σ : D →ₐ[k] (End X)ᵐᵒᵖ} (p : V.Presentation P σ) [S₀.CommShift ℤ]

/-- The connecting map on the intersection. -/
def δ : S₀.obj (R₀.obj X) ⟶ V.V⟦(1 : ℤ)⟧ :=
  S₀.map p.δ₀ ≫ (S₀.commShiftIso (1 : ℤ)).hom.app _ ≫ V.e₀.inv⟦(1 : ℤ)⟧'

variable [HasZeroObject C₀₁] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁]
  [S₀.Additive] [S₀.Linear k] [S₀.IsTriangulated]

/-- The triangle on the intersection. -/
theorem triangle : IsDerivationTriangle (ψ₀.comp φ₀) V.ρ (S₀.mapRight (R₀.mapRight σ)) (ψ₀ L.d₀)
    (V.e₀.hom ≫ S₀.map p.q₀) p.δ where
  distinguished := by
    refine isomorphic_distinguished _ (S₀.map_distinguished _ p.triangle₀.distinguished) _
      (Triangle.isoMk _ _ V.e₀ V.e₀ (Iso.refl _) (V.ρ_e₀ L.d₀) (comp_id _) ?_)
    change (S₀.map p.δ₀ ≫ (S₀.commShiftIso (1 : ℤ)).hom.app _ ≫ V.e₀.inv⟦(1 : ℤ)⟧' ) ≫
      V.e₀.hom⟦(1 : ℤ)⟧' = 𝟙 _ ≫ S₀.map p.δ₀ ≫ (S₀.commShiftIso (1 : ℤ)).hom.app _
    simp [← Functor.map_comp]
  φ_d Q := by rw [AlgHom.comp_apply, ← map_mul, ← map_mul, L.φ_d₀]
  ρ_q Q := by
    have h := V.ρ_e₀ (φ₀ Q)
    rw [AlgHom.comp_apply, reassoc_of% h, ← S₀.map_comp, p.triangle₀.ρ_q, S₀.map_comp, assoc]
    rfl
  eq_zero := p.eq_zero

variable [S₁.CommShift ℤ] [S₁.IsTriangulated]

/-- The connecting map from the other chart: `d(1 / t) = -t ^ (-2) dt`. -/
theorem iso_comp_δ₁ : (P.iso X).hom ≫ S₁.map p.δ₁ ≫ (S₁.commShiftIso (1 : ℤ)).hom.app _ =
    -(p.δ ≫ ((V.ρ (ψ₁ L.t₁ * ψ₁ L.t₁)).unop ≫ V.e₁.hom)⟦(1 : ℤ)⟧' ) := by
  have hT : Triangle.mk (S₁.map (V.ρ₁ L.d₁).unop) (S₁.map p.q₁)
      (S₁.map p.δ₁ ≫ (S₁.commShiftIso (1 : ℤ)).hom.app _) ∈ distTriang C₀₁ :=
    S₁.map_distinguished _ p.triangle₁.distinguished
  have hd : (V.ρ (ψ₀ L.d₀)).unop ≫ V.e₁.hom =
      (-((V.ρ (ψ₁ L.t₁ * ψ₁ L.t₁)).unop ≫ V.e₁.hom)) ≫ S₁.map (V.ρ₁ L.d₁).unop := by
    have h : ψ₀ L.d₀ = -(ψ₁ L.t₁ * ψ₁ L.t₁ * ψ₁ L.d₁) := by
      rw [L.ψ_d₁, mul_neg, neg_neg, mul_assoc, mul_assoc, ← mul_assoc (ψ₁ L.t₁) (ψ₀ L.t₀),
        L.t₁_t₀, one_mul, ← mul_assoc, L.t₁_t₀, one_mul]
    rw [Preadditive.neg_comp, assoc, ← V.ρ_e₁, ← ActionHom.unop_mul_comp, h, map_neg]
    exact Preadditive.neg_comp ((V.ρ _).unop : V.V ⟶ V.V) _
  have h := comp_shift_eq_of_comm p.triangle.distinguished hT (fun x => by
    have h := p.eq_zero (x ≫ (P.iso X).inv)
    rwa [Preadditive.IsIso.comp_right_eq_zero] at h) hd ((assoc _ _ _).trans p.e_q)
  rw [Functor.map_neg, Preadditive.comp_neg] at h
  exact h.symm

variable {A : Type*} [Ring A] [Algebra k A] {G : C} (α : A →ₐ[k] End G) [HasShift C ℤ]
  [(shiftFunctor C (1 : ℤ)).Additive] [(shiftFunctor C (1 : ℤ)).Linear k] [R₀.CommShift ℤ]
  [R₁.CommShift ℤ] [S₁.Additive] [S₁.Linear k] (hP : P.CommutesWithShift)

/-- The action on the translate of an object. -/
abbrev shiftAction : A →ₐ[k] End (G⟦(1 : ℤ)⟧) := ((shiftFunctor C (1 : ℤ)).mapEndAlgHom G).comp α

/-- **The direct images from the charts.** -/
def chartImages : (V.formMap P α).ChartImages (V.formMap P (shiftAction α))
    (ActionHom (R₀.mapRight σ) ((R₀.mapEndAlgHom _).comp (shiftAction α)))
    (ActionHom (R₁.mapRight σ) ((R₁.mapEndAlgHom _).comp (shiftAction α)))
    (ActionHom (S₀.mapRight (R₀.mapRight σ))
      ((S₁.mapEndAlgHom _).comp ((R₁.mapEndAlgHom _).comp (shiftAction α)))) where
  i₀ := p.triangle₀.connecting ((R₀.commShiftIso (1 : ℤ)).app G).symm fun a =>
    (R₀.commShiftIso (1 : ℤ)).inv.naturality (α a)
  i₁ := p.triangle₁.connecting ((R₁.commShiftIso (1 : ℤ)).app G).symm fun a =>
    (R₁.commShiftIso (1 : ℤ)).inv.naturality (α a)
  i := p.triangle.connecting (P.shiftIso G) fun a => P.shiftIso_naturality (α a)
  p₀ := p.triangle₀.horizontal _
  p₁ := p.triangle₁.horizontal _
  p := p.triangle.horizontal _
  r₀ := ActionHom.linearMap (AddMonoidHom.mk' (fun x => S₀.map x ≫ (P.iso _).hom) (by simp))
    (fun a x => by
      have h := P.natural ((α a)⟦(1 : ℤ)⟧' )
      change S₀.map (x ≫ R₀.map ((α a)⟦(1 : ℤ)⟧' )) ≫ _ =
        (_ ≫ _) ≫ S₁.map (R₁.map ((α a)⟦(1 : ℤ)⟧' ))
      simp [h]) fun Q x => by
        change S₀.map (R₀.map (σ Q).unop ≫ x) ≫ _ = S₀.map (R₀.map (σ Q).unop) ≫ _
        simp
  r₁ := ActionHom.linearMap (AddMonoidHom.mk' (fun x => (P.iso _).hom ≫ S₁.map x) (by simp))
    (fun a x => by
      change _ ≫ S₁.map (x ≫ R₁.map ((α a)⟦(1 : ℤ)⟧' )) =
        (_ ≫ _) ≫ S₁.map (R₁.map ((α a)⟦(1 : ℤ)⟧' ))
      simp) fun Q x => by
        have h := P.natural (σ Q).unop
        change _ ≫ S₁.map (R₁.map (σ Q).unop ≫ x) = S₀.map (R₀.map (σ Q).unop) ≫ _
        simp [reassoc_of% h]
  exact_op_i₀ := p.triangle₀.exact_smulEnd_connecting _ _
  exact_op_i₁ := p.triangle₁.exact_smulEnd_connecting _ _
  exact_op_i := p.triangle.exact_smulEnd_connecting _ _
  exact_i_p₀ := p.triangle₀.exact_connecting_horizontal _ _
  exact_i_p₁ := p.triangle₁.exact_connecting_horizontal _ _
  exact_i_p := p.triangle.exact_connecting_horizontal _ _
  exact_p_op₀ := p.triangle₀.exact_horizontal_smulEnd
  exact_p_op₁ := p.triangle₁.exact_horizontal_smulEnd
  exact_p_op := p.triangle.exact_horizontal_smulEnd
  r_i₀ := fun (x : V.V₀ ⟶ R₀.obj G) => by
    change S₀.map (p.δ₀ ≫ x⟦(1 : ℤ)⟧' ≫ (R₀.commShiftIso (1 : ℤ)).inv.app G) ≫ (P.iso _).hom =
      p.δ ≫ (V.e₀.hom ≫ S₀.map x ≫ (P.iso G).hom)⟦(1 : ℤ)⟧' ≫ (P.shiftIso G).hom
    rw [S₀.map_comp, S₀.map_comp, assoc, assoc, hP.map_inv_comp_iso, δ, Functor.map_comp,
      Functor.map_comp, S₀.commShiftIso_hom_naturality_assoc]
    simp only [assoc]
    rw [← Functor.map_comp_assoc _ V.e₀.inv, Iso.inv_hom_id, Functor.map_id, id_comp]
  r_i₁ := fun (x : V.V₁ ⟶ R₁.obj G) => by
    change (P.iso _).hom ≫ S₁.map (p.δ₁ ≫ x⟦(1 : ℤ)⟧' ≫ (R₁.commShiftIso (1 : ℤ)).inv.app G) =
      -(p.δ ≫ ((V.ρ (ψ₁ L.t₁)).unop ≫ (V.ρ (ψ₁ L.t₁)).unop ≫ V.e₁.hom ≫ S₁.map x)⟦(1 : ℤ)⟧' ≫
        (P.shiftIso G).hom)
    have h := p.iso_comp_δ₁
    have h1 : p.δ ≫ ((V.ρ (ψ₁ L.t₁)).unop ≫ (V.ρ (ψ₁ L.t₁)).unop ≫ V.e₁.hom ≫
        S₁.map x)⟦(1 : ℤ)⟧' ≫ (P.shiftIso G).hom =
          (p.δ ≫ ((V.ρ (ψ₁ L.t₁ * ψ₁ L.t₁)).unop ≫ V.e₁.hom)⟦(1 : ℤ)⟧' ) ≫
            (S₁.map x)⟦(1 : ℤ)⟧' ≫ (P.shiftIso G).hom := by
      rw [← ActionHom.unop_mul_comp]
      simp only [Functor.map_comp, assoc]
    rw [h1, ← Preadditive.neg_comp, ← h]
    simp [GluedPair.shiftIso]
  p_r₀ := fun (x : R₀.obj X ⟶ R₀.obj (G⟦(1 : ℤ)⟧)) => by
    change (V.e₀.hom ≫ S₀.map p.q₀) ≫ S₀.map x ≫ (P.iso _).hom =
      V.e₀.hom ≫ S₀.map (p.q₀ ≫ x) ≫ (P.iso _).hom
    simp
  p_r₁ := fun (x : R₁.obj X ⟶ R₁.obj (G⟦(1 : ℤ)⟧)) => by
    have h := p.e_q
    change (V.e₀.hom ≫ S₀.map p.q₀) ≫ (P.iso _).hom ≫ S₁.map x = V.e₁.hom ≫ S₁.map (p.q₁ ≫ x)
    rw [assoc, reassoc_of% h, S₁.map_comp]

end Presentation

end LineGenerators

end CategoryTheory.Triangulated

end
