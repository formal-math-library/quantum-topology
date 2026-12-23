import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Exchange
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.OfIso
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Balance
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.CompositeComparisons

/-!
# Composites as induced module categories

A composite of `C` and `D` over `B` is, as a right module category over `C`, induced from `D`
along the image of `B`: acting on the images of `D` exhibits it as the balanced Deligne–Kelly
product of `D` and `C`, the factors being exchanged by the half-braidings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
  {A : Type u₄} [Category.{v₄} A] [MonoidalCategory A]
  {h : A ⥤ C} [h.Monoidal] {g : C ⥤ X} [g.Monoidal] {L : A ⥤ D} [L.Monoidal]
  (R : D ⥤ X) [R.Monoidal] (θ : h ⋙ g ≅ L ⋙ R) [NatTrans.IsMonoidal θ.hom]

/-- A monoidal functor is linear for the right actions through two monoidal functors identified
monoidally along it. -/
@[instance_reducible]
def rightLinearOfMonoidal :
    letI := MonoidalCategory.selRightfAction X
    letI := MonoidalCategory.selRightfAction D
    letI := restrictRightAction g X
    letI := restrictRightAction h X
    letI := restrictRightAction L D
    R.RightLinear A :=
  letI := MonoidalCategory.selRightfAction X
  letI := MonoidalCategory.selRightfAction D
  letI := restrictRightAction g X
  letI := restrictRightAction h X
  letI := restrictRightAction L D
  rightLinearOfIso (fun d a ↦ whiskerLeftIso (R.obj d) (θ.app a) ≪≫
      Functor.Monoidal.μIso R d (L.obj a))
    (fun d {a a'} f ↦ by
      change R.obj d ◁ g.map (h.map f) ≫ R.obj d ◁ θ.hom.app a' ≫ μ R d (L.obj a') =
        (R.obj d ◁ θ.hom.app a ≫ μ R d (L.obj a)) ≫ R.map (d ◁ L.map f)
      have h' := θ.hom.naturality f
      dsimp at h'
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, h', MonoidalCategory.whiskerLeft_comp_assoc,
        μ_natural_right, Category.assoc])
    (fun {d d'} f a ↦ by
      change R.map f ▷ g.obj (h.obj a) ≫ R.obj d' ◁ θ.hom.app a ≫ μ R d' (L.obj a) =
        (R.obj d ◁ θ.hom.app a ≫ μ R d (L.obj a)) ≫ R.map (f ▷ L.obj a)
      erw [← whisker_exchange_assoc, μ_natural_left, Category.assoc])
    (fun d a b ↦ by
      have ht := NatTrans.IsMonoidal.tensor (τ := θ.hom) a b
      simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj] at ht
      change (R.obj d ◁ θ.hom.app (a ⊗ b) ≫ μ R d (L.obj (a ⊗ b))) ≫
          R.map (d ◁ δ L a b ≫ (α_ d (L.obj a) (L.obj b)).inv) =
        (R.obj d ◁ g.map (δ h a b) ≫ R.obj d ◁ δ g (h.obj a) (h.obj b) ≫ (α_ _ _ _).inv) ≫
          (R.obj d ◁ θ.hom.app a ≫ μ R d (L.obj a)) ▷ g.obj (h.obj b) ≫
            R.obj (d ⊗ L.obj a) ◁ θ.hom.app b ≫ μ R (d ⊗ L.obj a) (L.obj b)
      have e : θ.hom.app (a ⊗ b) = g.map (δ h a b) ≫ δ g (h.obj a) (h.obj b) ≫
          (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ μ R (L.obj a) (L.obj b) ≫ R.map (μ L a b) := by
        rw [← ht]; simp [← Functor.map_comp_assoc]
      rw [e]
      have hL : R.map (d ◁ μ L a b) ≫ R.map (d ◁ δ L a b) = 𝟙 _ := by
        simp [← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp]
      simp [tensorHom_def, reassoc_of% hL]
      rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc])
    (fun d ↦ by
      have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
      simp only [Functor.LaxMonoidal.comp_ε] at hu
      have e : θ.hom.app (𝟙_ A) = g.map (η h) ≫ η g ≫ ε R ≫ R.map (ε L) := by
        rw [← hu]; simp [← Functor.map_comp_assoc]
      change R.obj d ◁ g.map (η h) ≫ R.obj d ◁ η g ≫ (ρ_ (R.obj d)).hom =
        (R.obj d ◁ θ.hom.app (𝟙_ A) ≫ μ R d (L.obj (𝟙_ A))) ≫
          R.map (d ◁ η L ≫ (ρ_ d).hom)
      rw [e]
      have hL : R.map (d ◁ ε L) ≫ R.map (d ◁ η L) = 𝟙 _ := by
        simp [← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp]
      simp [reassoc_of% hL])

variable {ι : Type*} {X' : Type u₂} [Category.{v₂} X'] [MonoidalCategory X'] (Φ : X' ⥤ X)
  [Φ.Monoidal] {l r : ι → X'}

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A] in
/-- A middle morphism between two whiskering objects, moved past the second one by a crossing. -/
theorem middle_between {θ : ∀ i, Φ.obj (l i) ≅ Φ.obj (r i)} (i : ι) (y u : X')
    {κ : l i ⊗ y ⟶ y ⊗ l i} {κ' : y ⊗ r i ⟶ r i ⊗ y} {κ'' : r i ⊗ y ⟶ y ⊗ r i}
    (hκ' : κ' ≫ κ'' = 𝟙 _)
    (hb : δ Φ (l i) y ≫ (θ i).hom ▷ Φ.obj y ≫ μ Φ (r i) y =
      Φ.map κ ≫ whiskeredMiddle Φ (fun i ↦ (θ i).hom) y i ≫ Φ.map κ') :
    δ Φ u (r i) ▷ Φ.obj y ≫ (α_ _ _ _).hom ≫
        Φ.obj u ◁ ((θ i).inv ▷ Φ.obj y ≫ μ Φ (l i) y) ≫ μ Φ u (l i ⊗ y) ≫
          Φ.map (u ◁ κ ≫ (α_ u y (l i)).inv) ≫
            whiskeredMiddle Φ (fun i ↦ (θ i).hom) (u ⊗ y) i =
      μ Φ (u ⊗ r i) y ≫ Φ.map ((α_ u (r i) y).hom ≫ u ◁ κ'' ≫ (α_ u y (r i)).inv) := by
  have hw := whiskerLeft_whiskeredMiddle Φ (fun i ↦ (θ i).hom) u y i
  have h₁ : (θ i).inv ▷ Φ.obj y ≫ μ Φ (l i) y ≫ Φ.map κ ≫
      whiskeredMiddle Φ (fun i ↦ (θ i).hom) y i = μ Φ (r i) y ≫ Φ.map κ'' := by
    have e := congrArg (fun t ↦ (θ i).inv ▷ Φ.obj y ≫ μ Φ (l i) y ≫ t ≫ Φ.map κ'') hb
    simp only [Category.assoc, ← Φ.map_comp, hκ', CategoryTheory.Functor.map_id,
      Category.comp_id, Functor.Monoidal.μ_δ_assoc, inv_hom_whiskerRight_assoc] at e
    exact e.symm
  have h₂ : Φ.map (α_ u y (l i)).inv ≫ whiskeredMiddle Φ (fun i ↦ (θ i).hom) (u ⊗ y) i =
      δ Φ u (y ⊗ l i) ≫ Φ.obj u ◁ whiskeredMiddle Φ (fun i ↦ (θ i).hom) y i ≫
        μ Φ u (y ⊗ r i) ≫ Φ.map (α_ u y (r i)).inv := by
    rw [reassoc_of% hw, ← Φ.map_comp]
    simp
  have h₃ : μ Φ u (l i ⊗ y) ≫ Φ.map (u ◁ κ) ≫ δ Φ u (y ⊗ l i) = Φ.obj u ◁ Φ.map κ := by
    rw [← μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₂, reassoc_of% h₃, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, h₁]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
  have h₄ := Functor.LaxMonoidal.associativity (F := Φ) u (r i) y
  rw [← cancel_epi (μ Φ u (r i) ▷ Φ.obj y), Functor.Monoidal.whiskerRight_μ_δ_assoc,
    ← reassoc_of% h₄]

end

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {X : CentralAlgebra A E}
  (γ : CentralAlgebraComposition C D X)

/-- The images of the first factor act cocontinuously linearly. -/
theorem isCocontinuousLinear_inclLeft :
    IsCocontinuousLinear k (inclLeft C.carrier D.carrier ⋙ γ.proj) :=
  (γ.cocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The images of the second factor act cocontinuously linearly. -/
theorem isCocontinuousLinear_inclRight :
    IsCocontinuousLinear k (inclRight C.carrier D.carrier ⋙ γ.proj) :=
  (γ.cocontinuousBilinear.cocontinuousLinear_left (𝟙_ C.carrier)).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The images of the second factor are linear over the middle category. -/
@[instance_reducible]
noncomputable def secondLinear :
    letI := MonoidalCategory.selRightfAction X.carrier
    letI := MonoidalCategory.selRightfAction D.carrier
    letI := restrictRightAction (inclLeft C.carrier D.carrier ⋙ γ.proj) X.carrier
    letI := restrictRightAction C.rightFunctor X.carrier
    letI := restrictRightAction D.leftFunctor D.carrier
    (inclRight C.carrier D.carrier ⋙ γ.proj).RightLinear B.carrier :=
  letI := γ.middle_isMonoidal
  rightLinearOfMonoidal (h := C.rightFunctor) (g := inclLeft C.carrier D.carrier ⋙ γ.proj)
    (L := D.leftFunctor) (inclRight C.carrier D.carrier ⋙ γ.proj) γ.middle

end CentralAlgebraComposition

namespace CentralAlgebra

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)

/-- The half-braidings swap the two actions of the second braided category on a central algebra. -/
noncomputable def rightSwap :
    letI := MonoidalCategory.selfLeftAction C.carrier
    letI := MonoidalCategory.selRightfAction C.carrier
    letI := restrictLeftAction C.rightFunctor C.carrier
    letI := restrictRightAction C.rightFunctor C.carrier
    ActionSwap (fun a b : B.carrier ↦ (β_ b a).symm) C.carrier :=
  letI := MonoidalCategory.selfLeftAction C.carrier
  letI := MonoidalCategory.selRightfAction C.carrier
  letI := BimoduleCategory.regular k C.carrier
  ActionSwap.ofCentered (CenteredStructure.regular k C.central.right) _ fun a b ↦
    congrArg Center.Hom.f (show (β_ (C.central.right.obj a) (C.central.right.obj b)).hom =
      μ C.central.right a b ≫ C.central.right.map (β_ b a).inv ≫ δ C.central.right b a by
        rw [reassoc_of% (C.central.right_braided a b), Functor.Monoidal.μ_δ, Category.comp_id])

/-- The half-braidings swap the two actions of the first braided category on a central algebra. -/
noncomputable def leftSwap :
    letI := MonoidalCategory.selfLeftAction C.carrier
    letI := MonoidalCategory.selRightfAction C.carrier
    letI := restrictLeftAction C.leftFunctor C.carrier
    letI := restrictRightAction C.leftFunctor C.carrier
    ActionSwap (fun a b : A.carrier ↦ ((β_ a b).symm).symm) C.carrier :=
  letI := MonoidalCategory.selfLeftAction C.carrier
  letI := MonoidalCategory.selRightfAction C.carrier
  letI := BimoduleCategory.regular k C.carrier
  ActionSwap.ofCentered (CenteredStructure.regular k C.central.left) _ fun a b ↦
    congrArg Center.Hom.f (show (β_ (C.central.left.obj a) (C.central.left.obj b)).hom =
      μ C.central.left a b ≫ C.central.left.map (β_ a b).hom ≫ δ C.central.left b a by
        rw [reassoc_of% (Functor.LaxBraided.braided (F := C.central.left) a b),
          Functor.Monoidal.μ_δ, Category.comp_id])

end CentralAlgebra

namespace CentralAlgebraComposition

open MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {X : CentralAlgebra A E}
  (γ : CentralAlgebraComposition C D X)

/-- The images of `D` act on those of `C` to give the pure tensors. -/
noncomputable def pairSplit (c : C.carrier) (d : D.carrier) :
    γ.proj.obj (𝟙_ C.carrier, d) ⊗ γ.proj.obj (c, 𝟙_ D.carrier) ≅ γ.proj.obj (c, d) :=
  Functor.Monoidal.μIso γ.proj (𝟙_ C.carrier, d) (c, 𝟙_ D.carrier) ≪≫
    γ.proj.mapIso ((λ_ c).prod (ρ_ d))

theorem pairSplit_hom (c : C.carrier) (d : D.carrier) :
    (γ.pairSplit c d).hom = μ γ.proj (𝟙_ C.carrier, d) (c, 𝟙_ D.carrier) ≫
      γ.proj.map ((λ_ c).hom ×ₘ (ρ_ d).hom) :=
  rfl

theorem pairSplit_naturality {c c' : C.carrier} (f : c ⟶ c') {d d' : D.carrier} (g : d ⟶ d') :
    (γ.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ g) ⊗ₘ γ.proj.map (f ×ₘ 𝟙 (𝟙_ D.carrier))) ≫
        (γ.pairSplit c' d').hom =
      (γ.pairSplit c d).hom ≫ γ.proj.map (f ×ₘ g) := by
  rw [pairSplit_hom, pairSplit_hom, μ_natural_assoc, Category.assoc, ← γ.proj.map_comp,
    ← γ.proj.map_comp]
  refine congrArg (_ ≫ ·) (congrArg γ.proj.map (Prod.ext ?_ ?_))
  · change (𝟙 (𝟙_ C.carrier) ⊗ₘ f) ≫ (λ_ c').hom = (λ_ c).hom ≫ f
    simp
  · change (g ⊗ₘ 𝟙 (𝟙_ D.carrier)) ≫ (ρ_ d').hom = (ρ_ d).hom ≫ g
    simp

/-- Moving `B` between the factors of a split pair agrees with the balancing, read backwards along
the half-braidings. -/
theorem pairSplit_balance (d : D.carrier) (b : B.carrier) (c : C.carrier) :
    (δ (inclRight C.carrier D.carrier ⋙ γ.proj) d (D.leftFunctor.obj b) ≫
          γ.proj.obj (𝟙_ C.carrier, d) ◁ γ.middle.inv.app b) ▷
            γ.proj.obj (c, 𝟙_ D.carrier) ≫
        (α_ _ _ _).hom ≫ γ.proj.obj (𝟙_ C.carrier, d) ◁
          μ (inclLeft C.carrier D.carrier ⋙ γ.proj) (C.rightFunctor.obj b) c ≫
        (γ.pairSplit ((C.central.right.obj b).1 ⊗ c) d).hom ≫
        γ.proj.map (((C.central.right.obj b).2.β c).hom ×ₘ 𝟙 d) ≫
          (middleBalance γ.middle c b d).hom ≫
            γ.proj.map (𝟙 c ×ₘ ((D.central.left.obj b).2.β d).hom) =
      (γ.pairSplit c (d ⊗ (D.central.left.obj b).1)).hom := by
  let R := (C.central.right.obj b).1
  let L := (D.central.left.obj b).1
  let u : C.carrier × D.carrier := (𝟙_ C.carrier, d)
  let y : C.carrier × D.carrier := (c, 𝟙_ D.carrier)
  let l : B.carrier → C.carrier × D.carrier :=
    fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier)
  let r : B.carrier → C.carrier × D.carrier :=
    fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)
  let e₀ : ((𝟙_ C.carrier, d ⊗ L) : C.carrier × D.carrier) ⟶ u ⊗ r b :=
    (λ_ (𝟙_ C.carrier)).inv ×ₘ 𝟙 _
  let e₁ : l b ⊗ y ⟶ (R ⊗ c, 𝟙_ D.carrier) := 𝟙 _ ×ₘ (λ_ (𝟙_ D.carrier)).hom
  let e : u ⊗ y ⟶ (c, d) := (λ_ c).hom ×ₘ (ρ_ d).hom
  let κ'' : r b ⊗ y ⟶ y ⊗ r b :=
    ((𝟙_ (DrinfeldCenter C.carrier)).2.β c).hom ×ₘ
      ((D.central.left.obj b).2.β (𝟙_ D.carrier)).hom
  have hκ : crossRight b y ≫ κ'' = 𝟙 _ :=
    Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)
  have hm := middle_between (l := l) (r := r) γ.proj (θ := fun b ↦ γ.middle.app b) b y u hκ
    (γ.middle_whiskerRight b y)
  have hδ : δ (inclRight C.carrier D.carrier ⋙ γ.proj) d (D.leftFunctor.obj b) =
      γ.proj.map e₀ ≫ δ γ.proj u (r b) := by
    rw [comp_δ]
    refine congrArg (γ.proj.map · ≫ _) (Prod.ext ?_ ?_) <;> simp [e₀] <;> rfl
  have hμ : μ (inclLeft C.carrier D.carrier ⋙ γ.proj) (C.rightFunctor.obj b) c =
      μ γ.proj (l b) y ≫ γ.proj.map e₁ := by
    rw [comp_μ]
    refine congrArg (_ ≫ γ.proj.map ·) (Prod.ext ?_ ?_) <;> simp [e₁] <;> rfl
  have hbal : γ.proj.map (((C.central.right.obj b).2.β c).hom ×ₘ 𝟙 d) ≫
      (middleBalance γ.middle c b d).hom ≫
        γ.proj.map (𝟙 c ×ₘ ((D.central.left.obj b).2.β d).hom) =
      γ.proj.map (((C.central.right.obj b).2.β c).hom ×ₘ (ρ_ d).inv) ≫
        whiskeredMiddle (l := l) (r := r) γ.proj (fun b ↦ γ.middle.hom.app b) (c, d) b ≫
          γ.proj.map ((ρ_ c).hom ×ₘ 𝟙 (d ⊗ L)) := by
    have key : ∀ {x₁ x₂ x₂' x₃ x₄ x₄' x₅ : C.carrier × D.carrier} {f₁ : x₁ ⟶ x₂} {f₂ : x₂ ⟶ x₃}
        {f : x₁ ⟶ x₃} {w : γ.proj.obj x₃ ⟶ γ.proj.obj x₄} {g₁ : x₄ ⟶ x₄'} {g₂ : x₄' ⟶ x₅}
        {g : x₄ ⟶ x₅}, f₁ ≫ f₂ = f → g₁ ≫ g₂ = g →
        γ.proj.map f₁ ≫ (γ.proj.map f₂ ≫ w ≫ γ.proj.map g₁) ≫ γ.proj.map g₂ =
          γ.proj.map f ≫ w ≫ γ.proj.map g := fun hf hg ↦ by
      rw [← hf, ← hg, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
    rw [middleBalance_eq_whiskeredMiddle (fun b y ↦ γ.middle_whiskerRight b y) c b d]
    exact key (x₂' := (c, d)) (Prod.ext (Category.comp_id _) (Category.id_comp _))
      (Prod.ext (Category.comp_id _) (Iso.inv_hom_id _))
  rw [hbal, hδ, hμ, pairSplit_hom, pairSplit_hom]
  change (((γ.proj.map e₀ ≫ δ γ.proj u (r b)) ≫ γ.proj.obj u ◁ γ.middle.inv.app b) ▷
      γ.proj.obj y) ≫ (α_ _ _ _).hom ≫ γ.proj.obj u ◁ (μ γ.proj (l b) y ≫ γ.proj.map e₁) ≫
    (μ γ.proj u (R ⊗ c, 𝟙_ D.carrier) ≫ γ.proj.map ((λ_ (R ⊗ c)).hom ×ₘ (ρ_ d).hom)) ≫
      γ.proj.map (((C.central.right.obj b).2.β c).hom ×ₘ (ρ_ d).inv) ≫ _ = _
  have hf : u ◁ e₁ ≫ ((λ_ (R ⊗ c)).hom ×ₘ (ρ_ d).hom) ≫
      (((C.central.right.obj b).2.β c).hom ×ₘ (ρ_ d).inv) =
        (u ◁ crossLeft b y ≫ (α_ u y (l b)).inv) ≫ e ▷ l b := by
    refine Prod.ext ?_ ?_
    · change 𝟙_ C.carrier ◁ 𝟙 _ ≫ (λ_ (R ⊗ c)).hom ≫ ((C.central.right.obj b).2.β c).hom =
        (𝟙_ C.carrier ◁ ((C.central.right.obj b).2.β c).hom ≫ (α_ _ _ _).inv) ≫ (λ_ c).hom ▷ _
      simp [R]
    · change d ◁ (λ_ _).hom ≫ (ρ_ d).hom ≫ (ρ_ d).inv =
        (d ◁ ((λ_ (𝟙_ D.carrier)).hom ≫ (ρ_ _).inv) ≫ (α_ _ _ _).inv) ≫ (ρ_ d).hom ▷ _
      simp
  have hg : e₀ ▷ y ≫ ((α_ u (r b) y).hom ≫ u ◁ κ'' ≫ (α_ u y (r b)).inv) ≫ e ▷ r b ≫
      ((ρ_ c).hom ×ₘ 𝟙 (d ⊗ L)) = ((λ_ c).hom ×ₘ (ρ_ (d ⊗ L)).hom) := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ C.carrier)).inv ▷ c ≫ ((α_ _ _ _).hom ≫
          𝟙_ C.carrier ◁ ((λ_ c).hom ≫ (ρ_ c).inv) ≫ (α_ _ _ _).inv) ≫
            (λ_ c).hom ▷ _ ≫ (ρ_ c).hom = (λ_ c).hom
      monoidal
    · change 𝟙 _ ▷ _ ≫ ((α_ d L _).hom ≫ d ◁ ((D.central.left.obj b).2.β (𝟙_ D.carrier)).hom ≫
          (α_ _ _ _).inv) ≫ (ρ_ d).hom ▷ _ ≫ 𝟙 _ = (ρ_ (d ⊗ L)).hom
      rw [DrinfeldCenter.halfBraiding_unit]
      monoidal
  simp only [comp_whiskerRight, Category.assoc]
  erw [associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_right_assoc, ← γ.proj.map_comp_assoc,
    ← γ.proj.map_comp_assoc, Category.assoc (u ◁ e₁), hf, γ.proj.map_comp, Category.assoc,
    whiskeredMiddle_naturality_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hm
  erw [reassoc_of% hm]
  rw [μ_natural_left_assoc, ← γ.proj.map_comp, ← γ.proj.map_comp, ← γ.proj.map_comp]
  exact congrArg (_ ≫ γ.proj.map ·) hg

/-- As a right module category over `C`, a composite of `C` and `D` is induced from `D`. -/
theorem isBalancedDeligneKellyProduct_inducedRight
    (h₁ : letI := MonoidalCategory.selRightfAction X.carrier
      letI := restrictRightAction (inclLeft C.carrier D.carrier ⋙ γ.proj) X.carrier
      ∀ c : C.carrier, IsRightExactLinear k (MonoidalRightAction.actionRight X.carrier c))
    (h₂ : letI := MonoidalCategory.selRightfAction X.carrier
      letI := restrictRightAction (inclLeft C.carrier D.carrier ⋙ γ.proj) X.carrier
      ∀ x : X.carrier, IsRightExactLinear k
        (MonoidalRightAction.actionLeft C.carrier x : C.carrier ⥤ X.carrier)) :
    letI := MonoidalCategory.selRightfAction X.carrier
    letI := MonoidalCategory.selRightfAction D.carrier
    letI := MonoidalCategory.selfLeftAction C.carrier
    letI := restrictRightAction (inclLeft C.carrier D.carrier ⋙ γ.proj) X.carrier
    letI := restrictRightAction D.leftFunctor D.carrier
    letI := restrictLeftAction C.rightFunctor C.carrier
    (BalancedFunctor.inducedBalanced C.rightFunctor (inclRight C.carrier D.carrier ⋙ γ.proj)
      γ.secondLinear h₁ h₂
      γ.isCocontinuousLinear_inclRight.isRightExactLinear).IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selRightfAction X.carrier
  let := MonoidalCategory.selRightfAction D.carrier
  let := MonoidalCategory.selRightfAction C.carrier
  let := MonoidalCategory.selfLeftAction C.carrier
  let := MonoidalCategory.selfLeftAction D.carrier
  let := restrictRightAction (inclLeft C.carrier D.carrier ⋙ γ.proj) X.carrier
  let := restrictRightAction D.leftFunctor D.carrier
  let := restrictLeftAction C.rightFunctor C.carrier
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  let := γ.middle_isMonoidal
  have hE := γ.universal.exchange C.rightSwap D.leftSwap
  let I := BalancedFunctor.inducedBalanced C.rightFunctor
    (inclRight C.carrier D.carrier ⋙ γ.proj) γ.secondLinear h₁ h₂
    γ.isCocontinuousLinear_inclRight.isRightExactLinear
  let E := BalancedFunctor.exchange γ.balancedProj C.rightSwap D.leftSwap
  let ψ : E.toFunctor ≅ I.toFunctor := (NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents (fun c ↦ γ.pairSplit c d) fun {c c'} f ↦ by
      change γ.proj.obj (𝟙_ C.carrier, d) ◁ γ.proj.map (f ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
          (γ.pairSplit c' d).hom = (γ.pairSplit c d).hom ≫ γ.proj.map (f ×ₘ 𝟙 d)
      rw [← γ.pairSplit_naturality f (𝟙 d)]
      exact congrArg (· ≫ _) ((id_tensorHom _ _).symm.trans
        (congrArg (· ⊗ₘ _) (γ.proj.map_id _).symm)))
    fun {d d'} g ↦ NatTrans.ext (funext fun c ↦ by
      change γ.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ g) ▷ γ.proj.obj (c, 𝟙_ D.carrier) ≫
          (γ.pairSplit c d').hom = (γ.pairSplit c d).hom ≫ γ.proj.map (𝟙 c ×ₘ g)
      rw [← γ.pairSplit_naturality (𝟙 c) g]
      exact congrArg (· ≫ _) ((tensorHom_id _ _).symm.trans
        (congrArg (_ ⊗ₘ ·) (γ.proj.map_id _).symm)))).symm
  have key : ∀ d b c, (E.balance d b c).hom ≫ (ψ.hom.app d).app (b ⊙ₗ c) =
      (ψ.hom.app (d ⊙ᵣ b)).app c ≫ (I.balance d b c).hom := fun d b c ↦ by
    change (E.balance d b c).hom ≫ (γ.pairSplit ((C.central.right.obj b).1 ⊗ c) d).inv =
      (γ.pairSplit c (d ⊗ (D.central.left.obj b).1)).inv ≫ (I.balance d b c).hom
    have hsquare : ∀ {y₁ y₂ z₁ z₂ : X.carrier} (e : z₁ ≅ z₂) (p : y₂ ≅ z₂) (q : y₁ ≅ z₁)
        (f : y₁ ⟶ y₂), f ≫ p.hom ≫ e.inv = q.hom → e.hom ≫ p.inv = q.inv ≫ f :=
      fun e p q f h ↦ by
        rw [Iso.eq_inv_comp, ← h]
        simp
    refine hsquare _ _ _ _ (Eq.trans ?_ (γ.pairSplit_balance d b c))
    change (((δ (inclRight C.carrier D.carrier ⋙ γ.proj) d (D.leftFunctor.obj b) ≫
          γ.proj.obj (𝟙_ C.carrier, d) ◁ γ.middle.inv.app b) ▷
            γ.proj.obj (c, 𝟙_ D.carrier)) ≫
        (α_ _ _ _).hom ≫ γ.proj.obj (𝟙_ C.carrier, d) ◁
          μ (inclLeft C.carrier D.carrier ⋙ γ.proj) (C.rightFunctor.obj b) c) ≫
        (γ.pairSplit ((C.central.right.obj b).1 ⊗ c) d).hom ≫
        γ.proj.map (((C.central.right.obj b).2.β c).hom ×ₘ 𝟙 d) ≫
          (middleBalance γ.middle c b d).hom ≫
            γ.proj.map (𝟙 c ×ₘ ((D.central.left.obj b).2.β d).hom) = _
    simp only [Category.assoc]
  have := X.toPresentableLinearCategory.isLocallyPresentable
  refine hE.of_iso
    { hom := { toNatTrans := ψ.hom, comm := key }
      inv := { toNatTrans := ψ.inv
               comm := fun d b c ↦ (CommSq.horiz_inv (f := (ψ.app (d ⊙ᵣ b)).app c)
                 (i := (ψ.app d).app (b ⊙ₗ c)) ⟨(key d b c).symm⟩).w.symm }
      hom_inv_id := BalancedFunctor.hom_ext ψ.hom_inv_id
      inv_hom_id := BalancedFunctor.hom_ext ψ.inv_hom_id } ⟨fun d ↦ ?_, fun c ↦ ?_⟩
  · exact (hE.isCocontinuousBilinear.cocontinuousLinear_left d).of_iso (ψ.app d)
  · exact (hE.isCocontinuousBilinear.cocontinuousLinear_right c).of_iso
      ((flipFunctor _ _ _).mapIso ψ |>.app c)

end CentralAlgebraComposition

end Canon
