/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SchemeProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SystemProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SmoothValues

/-!
# Products of values on smooth schemes that compose

Products of values on smooth spaces that compose are products on the underlying schemes, with the
products and projections of schemes.

## Main definitions

* `SatakeTheory.PullbackComp.smooth`: pullbacks along maps of smooth schemes.
* `SatakeTheory.SystemProducts.toSchemeProducts`: the products on the schemes.
-/

noncomputable section

universe u v₂ u₂

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSatake MonoidalCategory
open DerivedGeometry.Prestack (schemeDeRham)

namespace SatakeTheory

/-- Coherent pullbacks along the images of maps. -/
def PullbackComp.comap {ℬ 𝒱 : Type*} [Category* ℬ] [Category* 𝒱] {𝒞 : ℬ → Type u₂}
    [∀ X, Category.{v₂} (𝒞 X)] [∀ X, MonoidalCategory (𝒞 X)]
    {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X} [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal]
    (κ : PullbackComp pull) {o : 𝒱 → ℬ} (m : ∀ {P Q : 𝒱}, (P ⟶ Q) → (o P ⟶ o Q))
    (hm : ∀ {P Q R : 𝒱} (f : P ⟶ Q) (g : Q ⟶ R), m f ≫ m g = m (f ≫ g)) :
    PullbackComp (𝒞 := fun P => 𝒞 (o P)) fun {_ _} f => pull (m f) where
  iso {_ _ _ _ _ _} w A := κ.iso ((hm _ _).trans (congrArg m w)) A
  naturality _ := κ.naturality _
  map_μ _ := κ.map_μ _
  iso_iso _ _ _ _ := κ.iso_iso _ _ _ _

section Associator

variable {k : Type u} [Field k] [CharZero k] (P Q R : SmoothSpace k)

/-- The first factor of three. -/
theorem assocV_smoothFst : (smoothAssociatorSystem k).assocV P Q R ≫
      smoothFst P (((smoothExternalSystem k).tensor.obj Q).obj R) =
    smoothFst (((smoothExternalSystem k).tensor.obj P).obj Q) R ≫ smoothFst P Q :=
  SmoothSpace.hom_ext (prod.lift_fst _ _)

/-- The middle factor of three. -/
theorem assocV_smoothSnd_smoothFst : (smoothAssociatorSystem k).assocV P Q R ≫
      smoothSnd P (((smoothExternalSystem k).tensor.obj Q).obj R) ≫ smoothFst Q R =
    smoothFst (((smoothExternalSystem k).tensor.obj P).obj Q) R ≫ smoothSnd P Q :=
  SmoothSpace.hom_ext ((prod.lift_snd_assoc _ _ _).trans (prod.lift_fst _ _))

/-- The last factor of three. -/
theorem assocV_smoothSnd_smoothSnd : (smoothAssociatorSystem k).assocV P Q R ≫
      smoothSnd P (((smoothExternalSystem k).tensor.obj Q).obj R) ≫ smoothSnd Q R =
    smoothSnd (((smoothExternalSystem k).tensor.obj P).obj Q) R :=
  SmoothSpace.hom_ext ((prod.lift_snd_assoc _ _ _).trans (prod.lift_snd _ _))

variable {P Q R}

/-- The first factor of a product of the last two. -/
theorem assocV_tmap_smoothFst {U : SmoothSpace k}
    (μ : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ U) :
    ((smoothAssociatorSystem k).assocV P Q R ≫ (smoothExternalSystem k).tmap (𝟙 P) μ) ≫
      smoothFst P U = smoothFst _ R ≫ smoothFst P Q := by
  rw [Category.assoc, tmap_smoothFst, Category.comp_id, assocV_smoothFst]

/-- The product of the last two factors. -/
theorem assocV_tmap_smoothSnd {U : SmoothSpace k}
    (μ : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ U) :
    ((smoothAssociatorSystem k).assocV P Q R ≫ (smoothExternalSystem k).tmap (𝟙 P) μ) ≫
      smoothSnd P U = ((smoothAssociatorSystem k).assocV P Q R ≫ smoothSnd P _) ≫ μ := by
  rw [Category.assoc, tmap_smoothSnd, Category.assoc]

end Associator

variable {k : Type u} [Field k] [CharZero k] {𝒞 : Prestack k → Type u₂}
  [∀ X, Category.{v₂} (𝒞 X)] [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)]
  {pull : ∀ {X Y : Prestack k}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {Y : ℕ → ℕ → SmoothSpace k}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c →
    (((smoothExternalSystem k).tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ}
  {K : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 ((schemeDeRham k).obj (Y a b).toOver)}
  {z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h)}

/-- Pullbacks along maps of smooth schemes. -/
def PullbackComp.smooth :
    PullbackComp (𝒞 := fun P : SmoothSpace k => 𝒞 ((schemeDeRham k).obj P.toOver))
      fun {P Q} (f : P ⟶ Q) => pull ((schemeDeRham k).map f.map) :=
  κ.comap (𝒱 := SmoothSpace k) (o := fun P => (schemeDeRham k).obj P.toOver)
    (fun {P Q} (f : P ⟶ Q) => (schemeDeRham k).map f.map)
    fun {P Q R} (f : P ⟶ Q) (g : Q ⟶ R) => ((schemeDeRham k).map_comp f.map g.map).symm

/-- Products of values on smooth schemes that compose. -/
def SystemProducts.toSchemeProducts
    (P : SystemProducts κ.smooth (smoothAssociatorSystem k) smoothFst smoothSnd μ s z) :
    SchemeProducts κ (Y := fun a b => (Y a b).toOver) (fun hab hbc => (μ hab hbc).map) s z where
  toHom i j l {a b c} hab hbc hi hj hl := P.toHom i j l hab hbc hi hj hl
  toHom_smul hab hbc hi hj hl r p := P.toHom_smul hab hbc hi hj hl r p
  injective i j l := P.injective i j l
  unit := P.unit
  assoc {i j g l J J' _ _} m p q m' p' q' h := by
    obtain ⟨n₀, hn⟩ := P.assoc m p q m' p' q' h
    refine ⟨n₀, fun {a b c e} hab hbc hce hi hj hg hl hm hm' q₁₂ q₂₃ q₁₃ d₀ d₁ d₂ s₃ t₁ t₂ t₃
      u₁ u₂ u₃ v₁ v₂ v₃ => ?_⟩
    have hab' : a ≤ b := by omega
    have hbc' : b ≤ c := by omega
    have hce' : c ≤ e := by omega
    have h₁ := congrArg SmoothSpace.Hom.map (assocV_smoothSnd_smoothFst (Y c e) (Y b c) (Y a b))
    have h₂ := congrArg SmoothSpace.Hom.map (assocV_smoothSnd_smoothSnd (Y c e) (Y b c) (Y a b))
    have h₃ := congrArg SmoothSpace.Hom.map (tmap_smoothFst (μ hbc' hce') (𝟙 (Y a b)))
    have h₄ := congrArg SmoothSpace.Hom.map (tmap_smoothSnd (μ hbc' hce') (𝟙 (Y a b)))
    have h₅ := congrArg SmoothSpace.Hom.map (assocV_tmap_smoothFst (P := Y c e) (μ hab' hbc'))
    have h₆ := congrArg SmoothSpace.Hom.map (assocV_tmap_smoothSnd (P := Y c e) (μ hab' hbc'))
    have e₀ : ((smoothAssociatorSystem k).assocV (Y c e) (Y b c) (Y a b) ≫ smoothSnd _ _).map =
        d₀ :=
      prod.hom_ext ((Category.assoc _ _ _).trans (h₁.trans u₁.symm))
        ((Category.assoc _ _ _).trans (h₂.trans u₂.symm))
    have e₁ : ((smoothExternalSystem k).tmap (μ hbc' hce') (𝟙 (Y a b))).map = d₁ :=
      prod.hom_ext (h₃.trans (s₃.trans t₁.symm)) (h₄.trans ((Category.comp_id _).trans t₂.symm))
    have e₂ : ((smoothAssociatorSystem k).assocV (Y c e) (Y b c) (Y a b) ≫
        (smoothExternalSystem k).tmap (𝟙 (Y c e)) (μ hab' hbc')).map = d₂ :=
      prod.hom_ext (h₅.trans v₁.symm) (h₆.trans ((congrArg (· ≫ _) e₀).trans (u₃.trans v₂.symm)))
    subst e₀ e₁ e₂ s₃ t₃ u₃
    exact hn hab hbc hce hi hj hg hl hm hm' rfl rfl rfl rfl (SmoothSpace.hom_ext t₁)
      (SmoothSpace.hom_ext t₂) rfl (SmoothSpace.hom_ext u₁) (SmoothSpace.hom_ext u₂) rfl
      (SmoothSpace.hom_ext v₁) (SmoothSpace.hom_ext v₂) (SmoothSpace.hom_ext v₃)

end SatakeTheory

end
