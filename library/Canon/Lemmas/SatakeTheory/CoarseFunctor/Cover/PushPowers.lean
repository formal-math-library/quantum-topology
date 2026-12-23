import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionPush
import Canon.Lemmas.CategoryTheory.Monoidal.ExteriorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PlacedPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowersOfFunctors

/-!
# Tensor powers of pushforwards

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let an
object over `T` have a pushforward in `D`.  Its tensor powers are the pushforwards of the exterior
powers on the powers of `T`, and permutations of the factors are permutations of the projections.

## Main definitions and results

* `CategoryTheory.HasPush.pow`: exterior powers have pushforwards.
* `CategoryTheory.HasPush.powIso`: the pushforwards of exterior powers are tensor powers.

-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep CategoryTheory.GradedSystem

noncomputable section

namespace CategoryTheory.HasPush

open SatakeTheory.CoarseFunctor

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U T A : S} {d : T ⟶ U} {c : 𝒜 T} [CartesianMonoidalCategory S] [BraidedCategory S] [MonObj U]
  [IsCommMonObj U] {D : Type*} [Category* D] {E : D ⥤ 𝒜 U} [E.IsEquivalence] [HasConvolution F U]
  (h : HasPush F d c E) {n : ℕ} {p : Fin n → (A ⟶ T)}
  (hp : ∀ {B : S} (q : Fin n → (B ⟶ T)), ∃! f : B ⟶ A, ∀ j, f ≫ p j = q j)

/-- The exterior power as a tensor power of a graded system. -/
def powSystemIso : placed F ((tensorPow (placed F d c) n).degree (powIndex F d c n p))
    ((tensorPow (placed F d c) n).obj (powIndex F d c n p)) ≅
      ((tensorReflected (E ⋙ overBase F U)).ι ⋙ (represented F U).ι).obj (tensorPow h.obj n) :=
  ofIsUniversal (isUniversal_powIndex hp) ≪≫
    tensorPowIso ((tensorReflected (E ⋙ overBase F U)).ι ⋙ (represented F U).ι) h.obj n

include h hp in
/-- Exterior powers have pushforwards. -/
theorem pow : HasPush F ((tensorPow (placed F d c) n).degree (powIndex F d c n p))
    ((tensorPow (placed F d c) n).obj (powIndex F d c n p)) E :=
  (tensorReflected _).prop_of_iso (ObjectProperty.isoMk _ (h.powSystemIso hp)).symm
    (tensorPow h.obj n).property

/-- **Tensor powers of a pushforward** are pushforwards of exterior powers. -/
def powIso :
    letI := convolution F E
    (h.pow hp).push ≅ tensorPow h.push n :=
  (tensorReflection _).mapIso (X := (h.pow hp).obj) (Y := tensorPow h.obj n)
      (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (h.powSystemIso hp))) ≪≫
    (tensorPowIso (Reflected.reflection (E ⋙ overBase F U)) h.obj n).symm

section Maps

variable {c₁ : 𝒜 T} (h₁ : HasPush F d c₁ E) {r : A ⟶ A} {w : r ≫ _ = _} {f : _ ⟶ (F.map r).obj _}
  (γ : tensorPow h.obj n ⟶ tensorPow h₁.obj n)

/-- Maps of tensor powers as maps of pushforwards. -/
theorem pushMap_comp_powIso
    (hγ : placedMap r w f ≫ (h₁.powSystemIso hp).hom = (h.powSystemIso hp).hom ≫ γ.hom.hom) :
    letI := convolution F E
    ∀ {g : tensorPow h.push n ⟶ tensorPow h₁.push n}
      (_ : g ≫ (tensorPowIso (Reflected.reflection (E ⋙ overBase F U)) h₁.obj n).hom =
        (tensorPowIso (Reflected.reflection (E ⋙ overBase F U)) h.obj n).hom ≫
          (Reflected.reflection _).map γ),
      (h.pow hp).pushMap (h₁.pow hp) r w f ≫ (h₁.powIso hp).hom = (h.powIso hp).hom ≫ g := by
  let := convolution F E
  intro g hg
  let G := tensorReflection (E ⋙ overBase F U)
  have h₂ : G.map ((h.pow hp).map (h₁.pow hp) r w f) ≫
      G.map (ObjectProperty.homMk (ObjectProperty.homMk (h₁.powSystemIso hp).hom) :
        (h₁.pow hp).obj ⟶ tensorPow h₁.obj n) =
      G.map (ObjectProperty.homMk (ObjectProperty.homMk (h.powSystemIso hp).hom) :
        (h.pow hp).obj ⟶ tensorPow h.obj n) ≫ G.map γ := by
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hγ))
  have h₃ : G.map γ ≫ (tensorPowIso (Reflected.reflection (E ⋙ overBase F U)) h₁.obj n).inv =
      (tensorPowIso (Reflected.reflection (E ⋙ overBase F U)) h.obj n).inv ≫ g :=
    (Iso.comp_inv_eq _).2 (((Iso.inv_comp_eq _).2 hg).symm.trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

end Maps

/-- **Permutations of the factors** are pushforwards of arrows over relabellings of the tuple. -/
theorem exists_pushMap_permPow {σ : Equiv.Perm (Fin n)} {s : A ⟶ A}
    (hs' : (tensorPow (placed F d c) n).restrict s (powIndex F d c n p) =
      powIndex F d c n fun j => p (σ.symm j)) :
    letI := convolution F E
    letI := symmetricConvolution F E
    ∃ (w : s ≫ _ = _) (f : _ ⟶ (F.map s).obj _),
      f ≫ ((tensorPow (placed F d c) n).iso s hs').hom =
          valueAt (permPow (placed F d c) n σ).hom (permPow_powIndex n σ p) ∧
        (h.pow hp).pushMap (h.pow hp) s w f ≫ (h.powIso hp).hom =
          (h.powIso hp).hom ≫ (permPow h.push n σ).hom := by
  let J := (tensorReflected (E ⋙ overBase F U)).ι ⋙ (represented F U).ι
  let i := ofIsUniversal (isUniversal_powIndex (F := F) (d := d) (c := c) hp)
  let φ := (h.powSystemIso hp).hom ≫ J.map (permPow h.obj n σ).hom ≫ (h.powSystemIso hp).inv
  have aux {X Y Z : GradedSystem F U} (i : X ≅ Y) (j : Y ≅ Z) {g : Y ⟶ Y} {g' : Z ⟶ Z}
      (hg : g ≫ j.hom = j.hom ≫ g') :
      ((i ≪≫ j).hom ≫ g' ≫ (i ≪≫ j).inv) ≫ i.hom = i.hom ≫ g ∧
        ((i ≪≫ j).hom ≫ g' ≫ (i ≪≫ j).inv) ≫ (i ≪≫ j).hom = (i ≪≫ j).hom ≫ g' :=
    ⟨by simp [← reassoc_of% hg], by simp⟩
  obtain ⟨h₁, h₀⟩ := aux i _ (permPow_comp_tensorPowIso J h.obj n σ)
  have h₂ : (tensorPow (placed F d c) n).restrict (𝟙 A) (powIndex F d c n p) =
      powIndex F d c n p :=
    (restrict_powIndex _ n p).trans (congrArg _ (funext fun j => Category.id_comp (p j)))
  have h₃ : powIndex F d c n (fun j => φ.index (𝟙 A) ≫ p j) = powIndex F d c n (p ∘ σ.symm) :=
    (restrict_powIndex _ n p).symm.trans ((congrArg (fun ψ => ψ.index (𝟙 A)) h₁).trans
      ((congrArg (permPow (placed F d c) n σ).hom.index h₂).trans (permPow_powIndex n σ p)))
  have h₄ : φ.index (𝟙 A) = s :=
    (hp fun j => p (σ.symm j)).unique (congrFun ((bijective_powIndex A n).1 h₃))
      (congrFun ((bijective_powIndex A n).1 ((restrict_powIndex s n p).symm.trans hs')))
  obtain ⟨w, f, hf⟩ := exists_placedMap φ h₄
  exact ⟨w, f, comp_iso_eq_valueAt (isUniversal_powIndex hp) (permPow (placed F d c) n σ).hom
    ((congrArg (· ≫ _) hf.symm).trans h₁) hs' (permPow_powIndex n σ p), h.pushMap_comp_powIso hp h
      (permPow h.obj n σ).hom ((congrArg (· ≫ _) hf.symm).trans h₀)
        (permPow_comp_tensorPowIso (Reflected.reflection _) h.obj n σ)⟩

end CategoryTheory.HasPush

end
