import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartPresentation
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Covectors
import Canon.Lemmas.MainEquivalence.ProjectiveLine.MayerVietoris

/-!
# Covectors of direct images of objects along the projective line

Let a triangulated category be glued from two parts, as crystals on the product of a space with the
projective line are glued from those on the two charts. The direct image of an object has a covector
in some degree if and only if the object has one that vanishes along the line, at some point of the
line, in the preceding degree.

## Main definitions and results

* `DifferentialFrame.IsLineFrame`: frames of the operators on a chart.
* `CategoryTheory.Triangulated.LineGenerators.Presentation.isCharacteristic_iff`: the covectors.
-/

noncomputable section

open scoped TensorProduct

/-- A frame of the operators on the product with a line, with coefficients in an algebra, that
extends a frame of the operators on the base. -/
structure DifferentialFrame.IsLineFrame {k A D E T : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring D] [Algebra k D] [Ring E] [Algebra k E] [CommRing T] {n : ℕ}
    (Φ : DifferentialFrame T (A ⊗[k] D) n)
    (Ψ : DifferentialFrame (Polynomial T) (A ⊗[k] E) (n + 1)) (φ : D →ₐ[k] E) (t d : E) : Prop where
  der_last_C : ∀ r, Ψ.der (Fin.last n) (Polynomial.C r) = 0
  der_last_X : Ψ.der (Fin.last n) Polynomial.X = 1
  coeff_C : ∀ r, Ψ.coeff (Polynomial.C r) =
    Algebra.TensorProduct.map (AlgHom.id k A) φ (Φ.coeff r)
  coeff_X : Ψ.coeff Polynomial.X = 1 ⊗ₜ t
  op_castSucc : ∀ i : Fin n, Ψ.op i.castSucc =
    Algebra.TensorProduct.map (AlgHom.id k A) φ (Φ.op i)
  op_last : Ψ.op (Fin.last n) = 1 ⊗ₜ d

namespace CategoryTheory

open Category Limits Pretriangulated DifferentialFrame

/-- The maps from an object on which the operators on the product with a line act on the right. -/
theorem ActionHom.isLineChart {k A D E T C : Type*} [Field k] [Ring A] [Algebra k A] [Ring D]
    [Algebra k D] [Ring E] [Algebra k E] [CommRing T] [Category* C] [Preadditive C] [Linear k C]
    {X G : C} {φ : D →ₐ[k] E} (ρ : E →ₐ[k] (End X)ᵐᵒᵖ) (α : A →ₐ[k] End G) {n : ℕ}
    {Φ : DifferentialFrame T (A ⊗[k] D) n}
    {Ψ : DifferentialFrame (Polynomial T) (A ⊗[k] E) (n + 1)} {t d : E}
    (h : IsLineFrame Φ Ψ φ t d) (ht : ∀ P, φ P * t = t * φ P) (hd : ∀ P, φ P * d = d * φ P) :
    letI := moduleOfComp (φ := φ) α ρ
    IsLineChart Φ Ψ (smulEnd α ρ t ht) (smulEnd α ρ d hd) :=
  letI := moduleOfComp (φ := φ) α ρ
  { der_last_C := h.der_last_C
    der_last_X := h.der_last_X
    coeff_C_smul r x := by
      rw [h.coeff_C]
      exact DFunLike.congr_fun (action_map α φ ρ _) x
    coeff_X_smul x := by
      rw [h.coeff_X]
      exact action_one_tmul ρ α t x
    op_smul i x := by
      rw [h.op_castSucc]
      exact DFunLike.congr_fun (action_map α φ ρ _) x
    op_last_smul x := by
      rw [h.op_last]
      exact action_one_tmul ρ α d x }

universe u v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {P : Triangulated.GluedPair R₀ R₁ S₀ S₁} [S₀.Additive] [S₁.Additive] [Preadditive C]
  {k D E₀ E₁ E : Type*} [Field k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀] [Ring E₁]
  [Algebra k E₁] [Ring E] [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁} {ψ₀ : E₀ →ₐ[k] E}
  {ψ₁ : E₁ →ₐ[k] E} {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} [Linear k C] [Linear k C₀] [Linear k C₁]
  [Linear k C₀₁] [R₀.Additive] [R₁.Additive] [R₀.Linear k] [R₁.Linear k] [S₀.Linear k]
  [S₁.Linear k] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive]
  [Pretriangulated C₀] [HasZeroObject C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [HasZeroObject C₀₁]
  [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁]
  [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₀.IsTriangulated] [S₁.IsTriangulated] [(shiftFunctor C (1 : ℤ)).Linear k]

namespace Triangulated.LineGenerators.Presentation

/-- **Covectors of the direct image of an object along the projective line**: they come from the
covectors of the object that vanish along the line. -/
theorem isCharacteristic_iff [R₀.IsLeftAdjoint] [R₁.IsLeftAdjoint] {V : LineGenerators S₀ S₁ L}
    {X : C} {σ : D →ₐ[k] (End X)ᵐᵒᵖ} (p : V.Presentation P σ) (hP : P.CommutesWithShift) {A : Type*}
    [Ring A] [Algebra k A] {G : C} (α : A →ₐ[k] End G) {T K : Type u} [CommRing T]
    [IsNoetherianRing T] [Algebra ℚ T] [Field K] [IsAlgClosed K] {n : ℕ}
    {Φ : DifferentialFrame T (A ⊗[k] D) n}
    {Ψ₀ : DifferentialFrame (Polynomial T) (A ⊗[k] E₀) (n + 1)}
    {Ψ₁ : DifferentialFrame (Polynomial T) (A ⊗[k] E₁) (n + 1)}
    (h₀ : IsLineFrame Φ Ψ₀ φ₀ L.t₀ L.d₀) (h₁ : IsLineFrame Φ Ψ₁ φ₁ L.t₁ L.d₁) {q : T →+* K}
    {ζ : Fin n → K} {u u₀ u₁ v : K} (hu : lineCovector q ζ u ∉
      Ψ₀.characteristicPrimes (ActionHom V.ρ₀ ((R₀.mapEndAlgHom _).comp α)))
    (hu₀ : lineCovector q ζ u₀ ∉
      Ψ₀.characteristicPrimes (ActionHom V.ρ₀ ((R₀.mapEndAlgHom _).comp (shiftAction α))))
    (hu₁ : lineCovector q ζ u₁ ∉
      Ψ₁.characteristicPrimes (ActionHom V.ρ₁ ((R₁.mapEndAlgHom _).comp (shiftAction α))))
    (hv : lineCovector q ζ v ∉ Ψ₀.characteristicPrimes
      (ActionHom V.ρ₀ ((R₀.mapEndAlgHom _).comp (shiftAction (shiftAction α))))) :
    Φ.IsCharacteristic (ActionHom σ (shiftAction (shiftAction α))) q ζ ↔
      (∃ w, lineCovector q ζ w ∈
        Ψ₀.characteristicPrimes (ActionHom V.ρ₀ ((R₀.mapEndAlgHom _).comp (shiftAction α)))) ∨
      ∃ w, lineCovector q ζ w ∈
        Ψ₁.characteristicPrimes (ActionHom V.ρ₁ ((R₁.mapEndAlgHom _).comp (shiftAction α))) := by
  obtain ⟨κ, hκ, hκ', hκe⟩ := P.exists_connecting
  let _ {H : C₀} (β : A →ₐ[k] End H) : Module (A ⊗[k] E₀) (ActionHom (V.ρ₀.comp φ₀) β) :=
    ActionHom.moduleOfComp β V.ρ₀
  let _ {H : C₁} (β : A →ₐ[k] End H) : Module (A ⊗[k] E₁) (ActionHom (V.ρ₁.comp φ₁) β) :=
    ActionHom.moduleOfComp β V.ρ₁
  let δ : ActionHom (S₀.mapRight (R₀.mapRight σ))
      ((S₁.mapEndAlgHom _).comp ((R₁.mapEndAlgHom _).comp (shiftAction α))) →ₗ[A ⊗[k] D]
        ActionHom σ (shiftAction (shiftAction α)) :=
    ActionHom.linearMap (κ X _) (fun a x => hκ' x ((α a)⟦(1 : ℤ)⟧' )) fun Q x => hκ (σ Q).unop x
  let r : ActionHom σ (shiftAction (shiftAction α)) →ₗ[A ⊗[k] D]
      ActionHom (R₀.mapRight σ) ((R₀.mapEndAlgHom _).comp (shiftAction (shiftAction α))) ×
        ActionHom (R₁.mapRight σ) ((R₁.mapEndAlgHom _).comp (shiftAction (shiftAction α))) :=
    LinearMap.prod (ActionHom.linearMap R₀.mapAddHom (fun a x => R₀.map_comp _ _)
      fun Q x => R₀.map_comp _ _) (ActionHom.linearMap R₁.mapAddHom (fun a x => R₁.map_comp _ _)
      fun Q x => R₁.map_comp _ _)
  have hr : Function.Exact r (p.chartImages (shiftAction α) hP).diff := fun x =>
    ⟨fun h => (P.exists_map_eq_of_difference_eq_zero h).imp fun f hf => Prod.ext hf.1 hf.2, by
      rintro ⟨f, rfl⟩
      exact P.difference_map f⟩
  have hd : ψ₀ L.d₀ * ψ₀ L.t₀ = ψ₀ L.t₀ * ψ₀ L.d₀ + 1 := by
    rw [← map_mul, L.d_t₀, map_add, map_mul, map_one]
  have h := LineSheaf.FormMap.ChartImages.isCharacteristic_iff (p.chartImages α hP)
    (p.chartImages (shiftAction α) hP) (hκe X _).1 (δ := δ) (σ := r) (hκe X _).2 hr
    (ActionHom.isLineChart _ _ h₀ L.φ_t₀ L.φ_d₀) (ActionHom.unop_comp_unop_comp V.ρ hd)
    (ActionHom.isLineChart _ _ h₀ L.φ_t₀ L.φ_d₀) (ActionHom.isLineChart _ _ h₁ L.φ_t₁ L.φ_d₁)
    (ActionHom.unop_comp_unop_comp V.ρ hd) (ActionHom.isLineChart _ _ h₀ L.φ_t₀ L.φ_d₀)
    (ActionHom.unop_comp_unop_comp V.ρ₁ L.d_t₁) (q := q) (ζ := ζ) (u := u) (u₀ := u₀) (u₁ := u₁)
    (v := v)
  exact h hu hu₀ hu₁ hv

end Triangulated.LineGenerators.Presentation

end CategoryTheory

end
