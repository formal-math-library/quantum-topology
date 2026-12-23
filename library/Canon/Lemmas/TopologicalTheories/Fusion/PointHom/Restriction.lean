/-
Module transformations determined by their restriction to free objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategory

/-!
# Restriction to free objects

Let a module have a free retraction whose images dominate: every 1-morphism between free objects
is a retract of an image.  Then restriction along the free module 2-functor is bijective on
module modifications.

* `FarTopology.Fusion.preFunctor_bijective`: the bijection.
* `FarTopology.Fusion.bijective_app_free_unit`: modifications are their component at the free
  object on the unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {A₀ : Type*} [Bicategory A₀] {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (R : FreeRetraction k A)
  {F G : ModuleTwoFunctor A B}

/-- Coherence around a naturality square. -/
theorem square_normalise {D : Type*} [Bicategory D] {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (p : c ⟶ d) (q : a ⟶ b) (n : f ≫ p ≅ q ≫ g) :
    (α_ (𝟙 a) (f ≫ 𝟙 c) p).hom ≫
      (𝟙 a ◁ ((α_ f (𝟙 c) p).hom ≫ f ◁ ((λ_ p).hom ≫ (ρ_ p).inv) ≫ (α_ f p (𝟙 d)).inv ≫
        n.hom ▷ 𝟙 d ≫ (α_ q g (𝟙 d)).hom)) ≫
      (α_ (𝟙 a) q (g ≫ 𝟙 d)).inv ≫
      (𝟙 a ◁ ((ρ_ q).inv ≫ q ◁ (λ_ (𝟙 b)).inv ≫ (α_ q (𝟙 b) (𝟙 b)).inv ≫
          ((ρ_ q).hom ≫ (λ_ q).inv) ▷ 𝟙 b ≫ (α_ (𝟙 a) q (𝟙 b)).hom) ≫
        (α_ (𝟙 a) (𝟙 a) (q ≫ 𝟙 b)).inv ≫ (λ_ (𝟙 a)).hom ▷ (q ≫ 𝟙 b) ≫
          (λ_ (q ≫ 𝟙 b)).hom) ▷ (g ≫ 𝟙 d) ≫
      (α_ q (𝟙 b) (g ≫ 𝟙 d)).hom =
    𝟙 ((𝟙 a ≫ f ≫ 𝟙 c) ≫ p) ⊗≫ n.hom ⊗≫ 𝟙 (q ≫ 𝟙 b ≫ g ≫ 𝟙 d) := by
  bicategory

/-- The intertwining at an object is the naturality at the section, up to coherence. -/
theorem intertwine_app (θ : F ⟶ G) (m : M) :
    let P := R.free.obj (R.forget.obj m)
    let Fs : F.obj m ⟶ F.obj P := F.map (R.sect.trans.app m)
    let Gs : G.obj m ⟶ G.obj P := G.map (R.sect.trans.app m)
    let p : F.obj P ⟶ G.obj P := θ.trans.app P
    let q : F.obj m ⟶ G.obj m := θ.trans.app m
    let n : Fs ≫ p ≅ q ≫ Gs := θ.trans.naturality (R.sect.trans.app m)
    let X : F.obj m ⟶ F.obj P := 𝟙 (F.obj m) ≫ Fs ≫ 𝟙 (F.obj P)
    let Y : G.obj m ⟶ G.obj P := 𝟙 (G.obj m) ≫ Gs ≫ 𝟙 (G.obj P)
    let E : X ≫ p ⟶ q ≫ Y := ((R.intertwine F G).hom.app θ).1.as.app m
    E = 𝟙 ((𝟙 (F.obj m) ≫ Fs ≫ 𝟙 (F.obj P)) ≫ p) ⊗≫ n.hom ⊗≫
      𝟙 (q ≫ 𝟙 (G.obj m) ≫ Gs ≫ 𝟙 (G.obj P)) := by
  intro P Fs Gs p q n X Y E
  exact square_normalise Fs Gs p q n

/-- Naturality at a 1-morphism passes to its retracts. -/
theorem natural_of_retract {F G : A₀ ⥤ᵖ N} {φ ψ : Pseudofunctor.StrongTrans F G} {a b : A₀}
    {t T : a ⟶ b} (h : Retract t T) (Da : φ.app a ⟶ ψ.app a) (Db : φ.app b ⟶ ψ.app b)
    (hT : F.map T ◁ Db ≫ (ψ.naturality T).hom = (φ.naturality T).hom ≫ Da ▷ G.map T) :
    F.map t ◁ Db ≫ (ψ.naturality t).hom = (φ.naturality t).hom ≫ Da ▷ G.map t := by
  have e : ψ.app a ◁ G.map₂ h.i ≫ ψ.app a ◁ G.map₂ h.r = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, ← G.map₂_comp, h.retract, G.map₂_id,
      Bicategory.whiskerLeft_id]
  calc F.map t ◁ Db ≫ (ψ.naturality t).hom
      = F.map t ◁ Db ≫ (ψ.naturality t).hom ≫ ψ.app a ◁ G.map₂ h.i ≫
          ψ.app a ◁ G.map₂ h.r := by rw [e, Category.comp_id]
    _ = F.map₂ h.i ▷ φ.app b ≫ (F.map T ◁ Db ≫ (ψ.naturality T).hom) ≫
          ψ.app a ◁ G.map₂ h.r := by
        rw [← ψ.naturality_naturality_assoc, whisker_exchange_assoc, Category.assoc]
    _ = (φ.naturality t).hom ≫ (φ.app a ◁ G.map₂ h.i ≫ Da ▷ G.map T) ≫
          ψ.app a ◁ G.map₂ h.r := by
        rw [hT]
        simp only [Category.assoc]
        rw [φ.naturality_naturality_assoc]
    _ = _ := by rw [whisker_exchange, Category.assoc, e, Category.comp_id]

/-- A retraction around two natural isomorphisms. -/
theorem retract_conj {D : Type*} [Bicategory D] {a b c d : D} {X : a ⟶ c} {Y : b ⟶ d}
    {Y' : d ⟶ b} {p p' : c ⟶ d} {q q' : a ⟶ b} {i : 𝟙 b ⟶ Y ≫ Y'} {π : Y ≫ Y' ⟶ 𝟙 b}
    (h : i ≫ π = 𝟙 _) {e : X ≫ p ⟶ q ≫ Y} {f : q ≫ Y ⟶ X ≫ p} (hfe : f ≫ e = 𝟙 _)
    {e' : X ≫ p' ⟶ q' ≫ Y} (Dc : p ⟶ p') (Da : q ⟶ q') (hsq : X ◁ Dc ≫ e' = e ≫ Da ▷ Y) :
    ((ρ_ q).inv ≫ q ◁ i ≫ (α_ q Y Y').inv ≫ f ▷ Y') ≫ (X ◁ Dc) ▷ Y' ≫
      e' ▷ Y' ≫ (α_ q' Y Y').hom ≫ q' ◁ π ≫ (ρ_ q').hom = Da := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc (X ◁ Dc), hsq, ← comp_whiskerRight_assoc f, reassoc_of% hfe,
    associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
  calc _ = (ρ_ q).inv ≫ q ◁ i ≫ (q ◁ π ≫ Da ▷ 𝟙 b) ≫ (ρ_ q').hom := by
        rw [whisker_exchange, Category.assoc]
    _ = (ρ_ q).inv ≫ q ◁ (i ≫ π) ≫ (ρ_ q).hom ≫ Da := by
        simp only [Category.assoc, Bicategory.whiskerLeft_comp, rightUnitor_naturality]
    _ = Da := by rw [h]; simp

variable (hdom : ∀ {c d : C} (t : R.free.obj c ⟶ R.free.obj d),
    ∃ f : c ⟶ d, Nonempty (Retract t (R.free.map f)))

include hdom in
/-- **Restriction to free objects is bijective on module modifications.** -/
theorem preFunctor_bijective (φ ψ : F ⟶ G) :
    Function.Bijective fun Γ : φ ⟶ ψ => (preFunctor R.free F G).map Γ := by
  let σ := R.intertwine F G
  let Y' := R.retrFrom G
  let ι := retractIncl σ (R.unitIncl G)
  let π := retractProj σ (R.unitProj G)
  have hret : ι ≫ π = 𝟙 _ := retractIncl_retractProj σ _ _ (R.unitIncl_unitProj G)
  let Ψ := fun {φ ψ : F ⟶ G} (Δ : (preFunctor R.free F G).obj φ ⟶ (preFunctor R.free F G).obj ψ) =>
    (postcomp F Y').map ((precomp (R.forget.comp (R.free.comp G)) (R.sectTo F)).map
      ((preFunctor R.forget (R.free.comp F) (R.free.comp G)).map Δ))
  refine ⟨fun Γ Γ' h => ?_, fun Δ => ⟨ι.app φ ≫ Ψ Δ ≫ π.app ψ, ?_⟩⟩
  · have n : ∀ Γ : φ ⟶ ψ, Γ = ι.app φ ≫ Ψ ((preFunctor R.free F G).map Γ) ≫ π.app ψ := fun Γ => by
      have h₁ : Γ ≫ ι.app ψ = ι.app φ ≫ Ψ ((preFunctor R.free F G).map Γ) := ι.naturality Γ
      rw [← reassoc_of% h₁]
      exact ((congrArg (Γ ≫ ·) (NatTrans.congr_app hret ψ)).trans (Category.comp_id _)).symm
    rw [n Γ, n Γ']
    exact congrArg (fun Δ => ι.app φ ≫ Ψ Δ ≫ π.app ψ) h
  · refine modification_ext fun c => ?_
    let m := R.free.obj c
    let P := R.free.obj (R.forget.obj m)
    let s : m ⟶ P := R.sect.trans.app m
    let E := fun θ : F ⟶ G => ((σ.hom.app θ).1.as.app m)
    obtain ⟨f, ⟨hf⟩⟩ := hdom (c := c) (d := R.forget.obj m) s
    have hnat : F.map s ◁ Δ.1.as.app (R.forget.obj m) ≫ (ψ.trans.naturality s).hom =
        (φ.trans.naturality s).hom ≫ Δ.1.as.app c ▷ G.map s :=
      natural_of_retract (φ := φ.trans) (ψ := ψ.trans) hf _ _ (Δ.1.as.naturality f)
    let X : F.obj m ⟶ F.obj P := 𝟙 (F.obj m) ≫ F.map s ≫ 𝟙 (F.obj P)
    let Y : G.obj m ⟶ G.obj P := 𝟙 (G.obj m) ≫ G.map s ≫ 𝟙 (G.obj P)
    let e : X ≫ φ.trans.app P ⟶ φ.trans.app m ≫ Y := (σ.hom.app φ).1.as.app m
    let e' : X ≫ ψ.trans.app P ⟶ ψ.trans.app m ≫ Y := (σ.hom.app ψ).1.as.app m
    let Dc : φ.trans.app P ⟶ ψ.trans.app P := Δ.1.as.app (R.forget.obj m)
    let Da : φ.trans.app m ⟶ ψ.trans.app m := Δ.1.as.app c
    have he : e = 𝟙 _ ⊗≫ (φ.trans.naturality s).hom ⊗≫ 𝟙 _ := intertwine_app R φ m
    have he' : e' = 𝟙 _ ⊗≫ (ψ.trans.naturality s).hom ⊗≫ 𝟙 _ := intertwine_app R ψ m
    have hnat' : F.map s ◁ Dc ≫ (ψ.trans.naturality s).hom =
        (φ.trans.naturality s).hom ≫ Da ▷ G.map s := hnat
    have hsq : X ◁ Dc ≫ e' = e ≫ Da ▷ Y := by
      rw [he, he']
      calc _ = 𝟙 _ ⊗≫ (F.map s ◁ Dc ≫ (ψ.trans.naturality s).hom) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [hnat']; bicategory
    exact retract_conj (congrArg (fun t => t.1.as.app m) (R.unitIncl_unitProj G))
      (congrArg (fun t => t.1.as.app m) (σ.inv_hom_id_app φ)) Dc Da hsq

include hdom in
/-- **Modifications are their component at the free object on the unit.** -/
theorem bijective_app_free_unit (φ ψ : F ⟶ G) :
    Function.Bijective fun Γ : φ ⟶ ψ => Γ.1.as.app (R.free.obj MC.tensorUnit.unit) := by
  let E := evalFunctor (R.free.comp F) (R.free.comp G) MC.tensorUnit.unit
  exact (Function.Bijective.comp (g := fun Δ => E.map Δ)
    ⟨E.map_injective, E.map_surjective⟩ (preFunctor_bijective R hdom φ ψ) :)

end FarTopology.Fusion

end
