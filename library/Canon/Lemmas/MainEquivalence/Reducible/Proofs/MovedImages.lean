import Canon.Lemmas.MainEquivalence.Reducible.ProductsOfFunctions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MovedFunctions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TelescopeImages

/-!
# Functions that move labels, under monoidal functors

A telescope of products given by functions has an image under monoidal functors.  To multiply with
the image of a function that is made of the functions of the labels moves the labels of the image.

## Main definitions

* `SatakeTheory.MainEquivalence.LabelTelescope.ofIso`: telescopes for isomorphic objects.

## Main results

* `SatakeTheory.MainEquivalence.LabelTelescope.HasValues.exists_movesLabels`
-/

noncomputable section

universe w v' v u' u

open CategoryTheory Limits Pretriangulated MonoidalCategory BraidRep _root_.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Transport

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {J : 𝒟} {C : 𝒞}
  {ι : Ψ.obj J ⟶ C} {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} {Z Z' : 𝒯}

/-- A telescope for an isomorphic object. -/
def LabelTelescope.ofIso (T : LabelTelescope.{w} ι Q Z) (i : Z ≅ Z') :
    LabelTelescope.{w} ι Q Z' where
  label := T.label
  part := T.part
  toPart := T.toPart
  isInvariantSum := T.isInvariantSum
  step := T.step
  degree := T.degree
  vector := T.vector
  toPart_step := T.toPart_step
  proj m := T.proj m ≫ i.hom
  exists_triangle := by
    obtain ⟨a, b, hT, ha⟩ := T.exists_triangle
    exact ⟨a ≫ i.hom, i.inv ≫ b, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _)
      (Iso.refl _) i.symm ((Category.comp_id _).trans (Category.id_comp _).symm)
        (((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) i.hom_inv_id).trans
          (Category.comp_id a))).trans (Category.id_comp a).symm)
            ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))),
      fun m => by rw [← ha, Category.assoc]⟩

/-- Endomorphisms that move labels, for an isomorphic object. -/
theorem LabelTelescope.MovesLabels.ofIso {T : LabelTelescope.{w} ι Q Z} {f : Z ⟶ Z}
    (h : T.MovesLabels f) (i : Z ≅ Z') : (T.ofIso i).MovesLabels (i.inv ≫ f ≫ i.hom) := by
  intro m n
  have h' : (T.ofIso i).toPart m n ≫ (T.ofIso i).proj m ≫ i.inv ≫ f ≫ i.hom =
      (T.toPart m n ≫ T.proj m ≫ f) ≫ i.hom := by
    simp [LabelTelescope.ofIso]
  rw [h']
  refine (AddSubgroup.closure_le (K := (AddSubgroup.closure _).comap
    (Preadditive.rightComp _ i.hom))).2 ?_ (h m n)
  rintro _ ⟨m', e, κ, rfl⟩
  exact AddSubgroup.subset_closure ⟨m', e, κ, (Category.assoc _ _ _).trans
    (congrArg _ (Category.assoc _ _ _))⟩

end Transport

variable {𝒟₀ 𝒟 : Type*} [Category* 𝒟₀] [MonoidalCategory 𝒟₀] [Category* 𝒟] [MonoidalCategory 𝒟]
  {𝒞₀ 𝒞 : Type u} [Category.{v} 𝒞₀] [MonoidalCategory 𝒞₀] [SymmetricCategory 𝒞₀] [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} [Ψ₀.Monoidal] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal]
  {J₀ : 𝒟₀} {C₀ : 𝒞₀} {ι₀ : Ψ₀.obj J₀ ⟶ C₀} {J : 𝒟} {C : 𝒞} {ι : Ψ.obj J ⟶ C}
  {𝒯₀ 𝒯 : Type u'} [Category.{v'} 𝒯₀] [Preadditive 𝒯₀] [HasZeroObject 𝒯₀] [HasShift 𝒯₀ ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯₀ n).Additive] [Pretriangulated 𝒯₀] [HasCoproducts.{w} 𝒯₀]
  [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q₀ : 𝒞₀ ⥤ 𝒯₀} {Q : 𝒞 ⥤ 𝒯} {𝒲₀ 𝒲 : Type*} [Category* 𝒲₀] [MonoidalCategory 𝒲₀] [Category* 𝒲]
  [MonoidalCategory 𝒲] {F₀ : 𝒞₀ ⥤ 𝒲₀} [F₀.Monoidal] {F : 𝒞 ⥤ 𝒲} [F.Monoidal] {A₀ : 𝒞₀}
  {T₀ : LabelTelescope.{w} ι₀ Q₀ (Q₀.obj A₀)} {B : 𝒞₀ ⥤ 𝒞} [B.Braided] {P : 𝒯₀ ⥤ 𝒯}
  (q : Q₀ ⋙ P ≅ B ⋙ Q) {Λ : 𝒟₀ ⥤ 𝒟} [Λ.Monoidal] {θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ} [NatTrans.IsMonoidal θ.hom]
  {j : Λ.obj J₀ ≅ J} {c : B.obj C₀ ≅ C}

include q in
/-- **Telescopes under monoidal functors, with the functions that move labels.** -/
theorem LabelTelescope.HasValues.exists_movesLabels [Preadditive 𝒞] [Preadditive 𝒲₀] [Preadditive 𝒲]
    [F.Additive] [Q.Additive] [IsIdempotentComplete 𝒯₀] [HasColimitsOfShape (Discrete ℕ) 𝒯₀]
    (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯₀, IsIso (n • 𝟙 X)) [P.CommShift ℤ] [P.IsTriangulated]
    [PreservesColimitsOfShape (Discrete ℕ) P] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) P]
    (hj : θ.hom.app J₀ ≫ Ψ.map j.hom ≫ ι = B.map ι₀ ≫ c.hom)
    -- the values of the telescope
    {β₀ : F₀.obj A₀ ⟶ 𝟙_ 𝒲₀} {l₀ : 𝒟₀} {φ₀ : (Ψ₀ ⋙ F₀).obj l₀ ⟶ 𝟙_ 𝒲₀} {γ₀ : F₀.obj C₀ ⟶ 𝟙_ 𝒲₀}
    (h : T₀.HasValues F₀ β₀ φ₀ γ₀) {K : 𝒲₀ ⥤ 𝒲} [K.Monoidal] [K.Additive] (Θ : F₀ ⋙ K ≅ B ⋙ F)
    [NatTrans.IsMonoidal Θ.hom]
    (hβ : ∀ N, Function.Injective fun g : N ⟶ B.obj A₀ => F.map g ≫ Θ.inv.app A₀ ≫ K.map β₀ ≫ η K)
    {Z : 𝒯} (i : Q.obj (B.obj A₀) ≅ Z) :
    ∃ T : LabelTelescope.{w} ι Q Z, ∀ (f : 𝟙_ 𝒲 ⟶ 𝟙_ 𝒲) (g : B.obj A₀ ⟶ B.obj A₀),
      F.map g ≫ Θ.inv.app A₀ ≫ K.map β₀ ≫ η K = (Θ.inv.app A₀ ≫ K.map β₀ ≫ η K) ≫ f →
      (∃ (U₀ : 𝒟₀) (χ₀ : (Ψ₀ ⋙ F₀).obj U₀ ⟶ 𝟙_ 𝒲₀) (κ : 𝟙_ 𝒟 ⟶ Λ.obj U₀),
        χ₀ ∈ AddSubgroup.closure {f | ∃ (j e : ℕ) (κ : U₀ ⟶ tensorPow l₀ j ⊗ tensorPow J₀ e),
          f = (Ψ₀ ⋙ F₀).map κ ≫ δ (Ψ₀ ⋙ F₀) _ _ ≫ (functionPower (Ψ₀ ⋙ F₀) φ₀ j ⊗ₘ
            functionPower (Ψ₀ ⋙ F₀) (F₀.map ι₀ ≫ γ₀) e) ≫ (λ_ _).hom} ∧
        f = ε (Ψ ⋙ F) ≫ (Ψ ⋙ F).map κ ≫ F.map (θ.inv.app U₀) ≫ Θ.inv.app _ ≫ K.map χ₀ ≫ η K) →
      T.MovesLabels (i.inv ≫ Q.map g ≫ i.hom) := by
  obtain ⟨T, hT⟩ := T₀.exists_hasImage q (Iso.refl (B.obj A₀)) h𝒯 hj
  have hE {X : 𝒞₀} {Y : 𝒞} (e : B.obj X ≅ Y) (x : F₀.obj X ⟶ 𝟙_ 𝒲₀) :
      Θ.hom.app X ≫ F.map e.hom ≫ F.map e.inv ≫ Θ.inv.app X ≫ K.map x ≫ η K = K.map x ≫ η K := by
    rw [← F.map_comp_assoc, e.hom_inv_id, F.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  have hT' : T.HasValues F (Θ.inv.app A₀ ≫ K.map β₀ ≫ η K)
      (F.map (θ.inv.app l₀) ≫ Θ.inv.app _ ≫ K.map φ₀ ≫ η K)
      (F.map c.inv ≫ Θ.inv.app C₀ ≫ K.map γ₀ ≫ η K) :=
    h.of_hasImage hT (by simp) (hE (θ.app l₀) φ₀) (hE c γ₀)
  refine ⟨T.ofIso i, fun f g hg ⟨U₀, χ₀, κ, hχ, hf⟩ => (hT'.movesLabels hβ hg ?_).ofIso i⟩
  rw [hf]
  refine mem_closure_of_mem_closure (Θ := Θ) hχ (hE (θ.app l₀) φ₀) j ?_ (hE (θ.app U₀) χ₀) κ
  have h₁ : F.map (B.map ι₀) ≫ Θ.inv.app C₀ = Θ.inv.app _ ≫ K.map (F₀.map ι₀) :=
    Θ.inv.naturality ι₀
  rw [← F.map_comp_assoc, Category.assoc, hj, F.map_comp, Category.assoc, ← F.map_comp_assoc c.hom,
    c.hom_inv_id, F.map_id, Category.id_comp, reassoc_of% h₁, Iso.hom_inv_id_app_assoc, K.map_comp,
    Category.assoc]

end SatakeTheory.MainEquivalence

end
