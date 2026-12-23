import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Transformations of cocones on a surface

Morphisms of cocones which need not be invertible: natural transformations of the values which
commute with renumbering, splitting and forgetting. They carry the morphisms between colimit
preserving functors out of the factorization homology.

## Main definitions

* `Canon.DiscCocone.Transformation`: the transformations, the morphisms of `Canon.DiscCoconeCat`.
* `Canon.DiscCocone.postcompTransformations`: composition with colimit preserving linear functors.
-/

open CategoryTheory Limits

noncomputable section

namespace Canon

universe w v u vE uE uM uD

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- A transformation of cocones. -/
@[ext]
structure DiscCocone.Transformation (σ σ' : DiscCocone k A E o) where
  /-- The transformations of the values. -/
  app : ∀ r, σ.value r ⟶ σ'.value r
  relabel_comm : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)), (σ.relabel τ).hom ≫ app r =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp)
      (Functor.whiskerRight (app r)
        ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ))) ≫ (σ'.relabel τ).hom
  fuse_comm : ∀ r, (σ.fuse r).hom ≫ Functor.whiskerRight (app (r + 1))
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)) =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.pair r).precomp)
      (app (r + 2)) ≫ (σ'.fuse r).hom
  unit_comm : ∀ r, (σ.unit r).hom ≫ Functor.whiskerRight (app (r + 1))
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)) =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.drop r).precomp)
      (app r) ≫ (σ'.unit r).hom

variable (k A E o) in
/-- The cocones on a surface with their transformations. -/
structure DiscCoconeCat where
  /-- The cocone. -/
  cocone : DiscCocone k A E o

instance : Category (DiscCoconeCat k A E o) where
  Hom X Y := X.cocone.Transformation Y.cocone
  id X :=
    { app := fun _ => 𝟙 _
      relabel_comm := fun τ => by simp
      fuse_comm := fun r => by simp
      unit_comm := fun r => by simp }
  comp f g :=
    { app := fun r => f.app r ≫ g.app r
      relabel_comm := fun τ => by
        simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp, Category.assoc]
        rw [← g.relabel_comm τ, ← Category.assoc, f.relabel_comm τ, Category.assoc]
      fuse_comm := fun r => by
        simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp, Category.assoc]
        rw [← g.fuse_comm r, ← Category.assoc, f.fuse_comm r, Category.assoc]
      unit_comm := fun r => by
        simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp, Category.assoc]
        rw [← g.unit_comm r, ← Category.assoc, f.unit_comm r, Category.assoc] }
  id_comp f := DiscCocone.Transformation.ext (funext fun r => Category.id_comp _)
  comp_id f := DiscCocone.Transformation.ext (funext fun r => Category.comp_id _)
  assoc f g h := DiscCocone.Transformation.ext (funext fun r => Category.assoc _ _ _)

/-- An isomorphism of cocones is a transformation. -/
def DiscCocone.Hom.toTransformation {σ σ' : DiscCocone k A E o} (f : σ.Hom σ') :
    σ.Transformation σ' where
  app r := (f.iso r).hom
  relabel_comm := f.relabel_comm
  fuse_comm := f.fuse_comm
  unit_comm := f.unit_comm

section Universal

variable {D : PresentableLinearCategory.{w, v, uD} k}

/-- Composition of a cocone with colimit preserving linear functors and their transformations. -/
def DiscCocone.postcompTransformations (σ : DiscCocone k A D o)
    (E : PresentableLinearCategory.{w, v, uD} k) :
    ObjectProperty.FullSubcategory (fun Φ : D.carrier ⥤ E.carrier =>
      ∃ _ : Φ.Additive, Φ.Linear k ∧ PreservesColimitsOfSize.{v, v} Φ) ⥤
      DiscCoconeCat k A E o where
  obj Φ :=
    ⟨haveI := Φ.2.1
     haveI := Φ.2.2.1
     haveI := Φ.2.2.2
     σ.postcomp Φ.1⟩
  map η :=
    { app := fun r =>
        Functor.whiskerLeft (σ.value r) ((Functor.whiskeringRight _ _ _).map η.hom)
      relabel_comm := fun τ => by ext e X; exact η.hom.naturality _
      fuse_comm := fun r => by ext e X; exact η.hom.naturality _
      unit_comm := fun r => by ext e X; exact η.hom.naturality _ }
  map_id Φ := DiscCocone.Transformation.ext (funext fun r => by ext; rfl)
  map_comp η θ := DiscCocone.Transformation.ext (funext fun r => by ext; rfl)

/-- The universal property with transformations: composition with the cocone is an equivalence from
the colimit preserving linear functors to the cocones with their transformations. -/
def DiscCocone.IsUniversal (σ : DiscCocone k A D o) : Prop :=
  ∀ E : PresentableLinearCategory.{w, v, uD} k, (σ.postcompTransformations E).IsEquivalence

end Universal

end Canon

end
