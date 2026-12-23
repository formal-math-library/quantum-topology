import Mathlib.RepresentationTheory.FDRep
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

open CategoryTheory MonoidalCategory

noncomputable section

namespace NT.Witnesses.NumberTheory.Motive.Abelian

section Res

variable (V : Type*) [Category V] [MonoidalCategory V] {G H : Type*} [Monoid G] [Monoid H]
  (f : G →* H)

/-- Restriction `Action V H ⥤ Action V G` along `f : G →* H` is (strictly) monoidal. -/
def resCoreMonoidal : (Action.res V f).CoreMonoidal where
  εIso := Action.mkIso (Iso.refl _) fun g => by
    change (𝟙_ (Action V G)).ρ g ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙_ (Action V H)).ρ (f g)
    simp
  μIso X Y := Action.mkIso (Iso.refl _) fun g => by
    change ((Action.res V f).obj X ⊗ (Action.res V f).obj Y).ρ g ≫ 𝟙 _ =
      𝟙 _ ≫ (X ⊗ Y).ρ (f g)
    simp only [Category.comp_id, Category.id_comp]
    rfl
  μIso_hom_natural_left _ _ := by ext; dsimp [Action.res, Action.mkIso]; simp
  μIso_hom_natural_right _ _ := by ext; dsimp [Action.res, Action.mkIso]; simp
  associativity _ _ _ := by ext; dsimp [Action.res, Action.mkIso]; simp
  left_unitality _ := by ext; dsimp [Action.res, Action.mkIso]; simp
  right_unitality _ := by ext; dsimp [Action.res, Action.mkIso]; simp

instance resMonoidal : (Action.res V f).Monoidal := (resCoreMonoidal V f).toMonoidal

@[simp] theorem res_μ_hom (X Y : Action V H) :
    (Functor.LaxMonoidal.μ (Action.res V f) X Y).hom = 𝟙 _ := rfl

@[simp] theorem res_ε_hom : (Functor.LaxMonoidal.ε (Action.res V f)).hom = 𝟙 _ := rfl

instance resBraided [BraidedCategory V] : (Action.res V f).Braided where
  braided X Y := by
    ext
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Res

/-- `K = ℚ(ζ₄) = ℚ(i)`, the splitting field of the quadratic character `χ₄`. -/
abbrev K : Type := CyclotomicField 4 ℚ

/-- `Gal(K/ℚ) ≃ (ℤ/4)ˣ`, `σ ↦ a` with `σ(ζ₄) = ζ₄ᵃ`. -/
def galEquiv : (K ≃ₐ[ℚ] K) ≃* (ZMod 4)ˣ :=
  haveI : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  @IsCyclotomicExtension.autEquivPow 4 _ ℚ _ K _ _ _
    (CyclotomicField.isCyclotomicExtension 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))

/-- The quadratic character `χ₄ : Gal(ℚ(i)/ℚ) → {±1} ⊆ ℚˣ = Ĝ(ℚ)` of `ℚ(i)/ℚ`: a Langlands
parameter `Gal(K/ℚ) → ᴸGL₁`, the parameter of the Dirichlet character `χ₄` mod 4. -/
def quadraticCharacter : (K ≃ₐ[ℚ] K) →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ).toMonoidHom).comp
    (ZMod.χ₄.toUnitHom.comp galEquiv.toMonoidHom)

/-- Complex conjugation (`ζ₄ ↦ ζ₄³ = ζ₄⁻¹`) acts through `χ₄` by `-1`: the parameter is not
trivial. -/
theorem quadraticCharacter_conj : quadraticCharacter (galEquiv.symm (-1)) = -1 := by
  simp only [quadraticCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  ext
  simp
  decide

/-- The section `γ ↦ (χ₄(γ), γ)` of `ᴸGL₁ = ℚˣ × Gal(K/ℚ) → Gal(K/ℚ)`. -/
def parameterSection : (K ≃ₐ[ℚ] K) →* ℚˣ × (K ≃ₐ[ℚ] K) :=
  quadraticCharacter.prod (MonoidHom.id _)

/-- `κ : infl ⋙ T ≅ 𝟭`, from `pr₂ ∘ (χ₄, id) = id`. -/
def quadraticκ : Action.res (FGModuleCat ℚ) (MonoidHom.snd ℚˣ (K ≃ₐ[ℚ] K)) ⋙
    Action.res (FGModuleCat ℚ) parameterSection ≅ 𝟭 (FDRep ℚ (K ≃ₐ[ℚ] K)) :=
  NatIso.ofComponents (fun X => Action.mkIso (Iso.refl X.V) fun _ => rfl) fun _ => by
    apply Action.Hom.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm

instance : NatTrans.IsMonoidal quadraticκ.hom where
  unit := by
    apply Action.Hom.ext
    rfl
  tensor X Y := by
    apply Action.Hom.ext
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _
    simp

end NT.Witnesses.NumberTheory.Motive.Abelian
