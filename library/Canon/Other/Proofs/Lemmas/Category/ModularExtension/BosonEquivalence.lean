import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalBoson
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.LagrangianEquivalence

/-!
# An odd boson identifies two extensions

Let two braided categories map to a braided category `Q` with commuting images, the second with
reversed braiding, and stay fully faithful in the modules over a commutative algebra `A` of `Q`.
A local boson over `A` joining no two values of either functor is condensed by a second step, after
which both are fully faithful. When their images then agree, the categories are braided equivalent
compatibly with any common subcategory.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

namespace Canon

universe v u v₁ u₁ v₂ u₂ w' w

open CentralAlgebra

/-- A morphism between images of products, read between products of images, goes to one of the
same kind under a second monoidal functor. -/
theorem map_μ_map_δ {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] {C₂ : Type u₂}
    [Category.{v₂} C₂] [MonoidalCategory C₂] {C₃ : Type w} [Category.{w'} C₃] [MonoidalCategory C₃]
    (F : C₁ ⥤ C₂) [F.Monoidal] (G : C₂ ⥤ C₃) [G.Monoidal] {X Y X' Y' : C₁}
    (t : X ⊗ Y ⟶ X' ⊗ Y') :
    μ G (F.obj X) (F.obj Y) ≫ G.map (μ F X Y ≫ F.map t ≫ δ F X' Y') ≫
        δ G (F.obj X') (F.obj Y') =
      μ (F ⋙ G) X Y ≫ (F ⋙ G).map t ≫ δ (F ⋙ G) X' Y' := by
  simp

namespace ModuleCompletion

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

/-- Two free modules cross by the image of the braiding. -/
theorem freeCentre_β_free (X Y : Q) :
    ((freeCentre A X).2.β ((free (centralOf A)).obj Y)).hom =
      μ (free (centralOf A)) X Y ≫ (free (centralOf A)).map (β_ X Y).hom ≫
        δ (free (centralOf A)) Y X := by
  refine Karoubi.hom_ext _ _ ?_
  refine (freeCentre_β_hom_f A X _).trans ?_
  have e : ∀ {P R : FreeModule (centralOf A)} (t : P ⟶ R),
      𝟙 P ≫ t = (𝟙 P ≫ 𝟙 P) ≫ t ≫ 𝟙 R ≫ 𝟙 R := fun t => by simp
  exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id (⟨X⟩ : FreeModule (centralOf A))
    (⟨Y⟩ : FreeModule (centralOf A)))).trans (e _)

end ModuleCompletion

open ModuleCompletion

namespace BosonData

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] [Preadditive Q]
  [MonoidalPreadditive Q] [Linear ℂ Q] [MonoidalLinear ℂ Q] [HasFiniteBiproducts Q] {A : Q}
  [MonObj A] [IsCommMonObj A] (b : BosonData (LocalModules A))

/-- Modules over `A`, followed by condensation of a local boson. -/
abbrev condenseFree : Q ⥤ ModuleCompletion b.centralAlgebra :=
  free (centralOf A) ⋙ free b.centralAlgebra

/-- The crossing of a value of the condensation with all modules. -/
abbrev condenseCrossing (X : Q) (Z : ModuleCompletion b.centralAlgebra) :
    b.condenseFree.obj X ⊗ Z ⟶ Z ⊗ b.condenseFree.obj X :=
  ((liftCentre (freeCentre A X) (b.freeCentre_crossing X)).2.β Z).hom

omit [Linear ℂ Q] [MonoidalLinear ℂ Q] in
/-- Between values of the condensation the crossing is the braiding. -/
theorem condenseCrossing_obj (X Y : Q) :
    b.condenseCrossing X (b.condenseFree.obj Y) =
      μ b.condenseFree X Y ≫ b.condenseFree.map (β_ X Y).hom ≫ δ b.condenseFree Y X := by
  refine (liftCentre_β_free (freeCentre A X) (b.freeCentre_crossing X)
    ((free (centralOf A)).obj Y)).trans ?_
  rw [freeCentre_β_free]
  exact map_μ_map_δ (free (centralOf A)) (free b.centralAlgebra) (β_ X Y).hom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive D] [Linear ℂ D]
  (J : C ⥤ Q) [J.Braided] [J.Additive] [J.Linear ℂ] (J' : D ⥤ Q) [J'.Monoidal] [J'.Additive]
  [J'.Linear ℂ]
  {B : Type w} [Category.{w'} B] [MonoidalCategory B]

/-- Two categories mapping with commuting images, the second with reversed braiding, are braided
equivalent when condensing a local boson makes their images agree and the boson joins no two
values of either. -/
theorem exists_braidedEquivalenceUnder
    (hrev : ∀ n m, μ J' n m ≫ J'.map (β_ m n).inv =
      (β_ (J'.obj n) (J'.obj m)).hom ≫ μ J' m n)
    (hcomm : ∀ x m, (β_ (J.obj x) (J'.obj m)).hom ≫ (β_ (J'.obj m) (J.obj x)).hom = 𝟙 _)
    [(J ⋙ free (centralOf A)).Full] [(J ⋙ free (centralOf A)).Faithful]
    [(J' ⋙ free (centralOf A)).Full] [(J' ⋙ free (centralOf A)).Faithful]
    (h : ∀ x y (g : (free (centralOf A)).obj (J.obj x) ⟶
      (free (centralOf A)).obj (J.obj y) ⊗ b.obj.obj), g = 0)
    (h' : ∀ x y (g : (free (centralOf A)).obj (J'.obj x) ⟶
      (free (centralOf A)).obj (J'.obj y) ⊗ b.obj.obj), g = 0)
    (himage : (J ⋙ b.condenseFree).essImage = (J' ⋙ b.condenseFree).essImage)
    (K : B ⥤ C) [K.Monoidal] (L : B ⥤ D) [L.Monoidal]
    (θ : K ⋙ J ⋙ free (centralOf A) ≅ L ⋙ J' ⋙ free (centralOf A))
    [NatTrans.IsMonoidal θ.hom] :
    ∃ (Φ : C ⥤ D) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear ℂ) (_ : Φ.IsEquivalence)
      (k : K ⋙ Φ ≅ L), NatTrans.IsMonoidal k.hom := by
  obtain ⟨hf₁, hf₂⟩ := b.full_and_faithful_comp_free (J ⋙ free (centralOf A)) h
  obtain ⟨hg₁, hg₂⟩ := b.full_and_faithful_comp_free (J' ⋙ free (centralOf A)) h'
  let i := J ⋙ b.condenseFree
  let j := J' ⋙ b.condenseFree
  have : i.Full := hf₁
  have : i.Faithful := hf₂
  have : j.Full := hg₁
  have : j.Faithful := hg₂
  let F := b.condenseFree
  have hFJ : ∀ x y, b.condenseCrossing (J.obj x) (i.obj y) =
      μ i x y ≫ i.map (β_ x y).hom ≫ δ i y x := fun x y => by
    refine (b.condenseCrossing_obj (J.obj x) (J.obj y)).trans ?_
    have e : (β_ (J.obj x) (J.obj y)).hom = μ J x y ≫ J.map (β_ x y).hom ≫ δ J y x := by
      rw [Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [e]
    exact map_μ_map_δ J b.condenseFree _
  have hFJ' : ∀ n m, b.condenseCrossing (J'.obj n) (j.obj m) =
      μ j n m ≫ j.map (β_ m n).inv ≫ δ j m n := fun n m => by
    refine (b.condenseCrossing_obj (J'.obj n) (J'.obj m)).trans ?_
    have e : (β_ (J'.obj n) (J'.obj m)).hom = μ J' n m ≫ J'.map (β_ m n).inv ≫ δ J' m n := by
      rw [reassoc_of% hrev, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [e]
    exact map_μ_map_δ J' b.condenseFree _
  let F' := free (centralOf A)
  let G := free b.centralAlgebra
  let η : K ⋙ i ≅ L ⋙ j := Functor.isoWhiskerLeft K (Functor.associator J F' G).symm ≪≫
    (Functor.associator K (J ⋙ F') G).symm ≪≫ Functor.isoWhiskerRight θ G ≪≫
      Functor.associator L (J' ⋙ F') G ≪≫ Functor.isoWhiskerLeft L (Functor.associator J' F' G)
  have : NatTrans.IsMonoidal η.hom := by
    simp only [η, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    repeat' refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    all_goals infer_instance
  exact CommonImage.exists_braidedEquivalenceUnder i j himage ℂ
    (fun x m => b.condenseCrossing (J.obj x) (j.obj m))
    (fun x Z => b.condenseCrossing (J.obj x) Z)
    (fun x _ _ g => (liftCentre (freeCentre A (J.obj x)) _).2.naturality g) hFJ (fun _ _ => rfl)
    (fun n Z => b.condenseCrossing (J'.obj n) Z)
    (fun n _ _ g => (liftCentre (freeCentre A (J'.obj n)) _).2.naturality g) hFJ'
    (fun x n => by
      change b.condenseCrossing (J.obj x) (F.obj (J'.obj n)) ≫
        b.condenseCrossing (J'.obj n) (F.obj (J.obj x)) = 𝟙 _
      rw [condenseCrossing_obj, condenseCrossing_obj]
      simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
      rw [← F.map_comp_assoc, hcomm, F.map_id, Category.id_comp, Functor.Monoidal.μ_δ])
    K L η

end BosonData

end Canon
