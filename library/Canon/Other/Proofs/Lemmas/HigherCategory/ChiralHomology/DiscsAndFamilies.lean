import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyTuple

/-!
# Discs and families

The cylinder over little discs and the category of tuples of tame framed members: discs map to a
tuple by the discs in its members, and nothing maps from tuples to discs. It carries the left
extension of an algebra over little discs to all pieces of framed bordisms at once.
-/

open CategoryTheory MonoidalCategory Opposite

namespace Canon

variable {n : ℕ}

/-- An object of the category of discs and families: a family of discs or a tuple of tame framed
members. -/
def DiscsAndFamilies (n : ℕ) : Type := SegalGamma ⊕ FamilyTuple n

/-- A family of discs or a tuple of members as an object. -/
def DiscsAndFamilies.of (x : SegalGamma ⊕ FamilyTuple n) : DiscsAndFamilies n := x

/-- The family of discs or tuple of members under an object. -/
def DiscsAndFamilies.obj (x : DiscsAndFamilies n) : SegalGamma ⊕ FamilyTuple n := x

/-- An `l`-simplex of a space of maps in the cylinder over little discs and tuples of members. -/
inductive DiscsAndFamiliesHom (n : ℕ) :
    SegalGamma ⊕ FamilyTuple n → SegalGamma ⊕ FamilyTuple n → ℕ → Type
  | discs {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) :
      DiscsAndFamiliesHom n (.inl X) (.inl Y) l
  | embedding {X : SegalGamma} {T : FamilyTuple n} {l : ℕ} (d : DiscsInMembers T.member X l) :
      DiscsAndFamiliesHom n (.inl X) (.inr T) l
  | families {T T' : FamilyTuple n} {l : ℕ} (φ : T ⟶ T') :
      DiscsAndFamiliesHom n (.inr T) (.inr T') l

namespace DiscsAndFamiliesHom

variable {X Y Z W : SegalGamma ⊕ FamilyTuple n} {l l' : ℕ}

/-- The identity of an object. -/
def id (n : ℕ) : ∀ (X : SegalGamma ⊕ FamilyTuple n) (l : ℕ), DiscsAndFamiliesHom n X X l
  | .inl X, l => .discs (RectilinearFamily.id n X l)
  | .inr T, _ => .families (𝟙 T)

/-- Composition in the cylinder. -/
noncomputable def comp : ∀ {X Y Z : SegalGamma ⊕ FamilyTuple n},
    DiscsAndFamiliesHom n X Y l → DiscsAndFamiliesHom n Y Z l → DiscsAndFamiliesHom n X Z l
  | _, _, _, .discs f, .discs g => .discs (f.comp g)
  | _, _, _, .discs f, .embedding d => .embedding (d.precomp f)
  | _, _, _, .embedding d, .families φ => .embedding (d.postcomp φ)
  | _, _, _, .families φ, .families ψ => .families (φ ≫ ψ)

/-- The pullback along a continuous map of simplices. -/
noncomputable def comap (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    ∀ {X Y : SegalGamma ⊕ FamilyTuple n},
      DiscsAndFamiliesHom n X Y l → DiscsAndFamiliesHom n X Y l'
  | _, _, .discs f => .discs (f.comap u)
  | _, _, .embedding d => .embedding (d.comap u)
  | _, _, .families φ => .families φ

theorem comap_comp (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : DiscsAndFamiliesHom n X Y l) (g : DiscsAndFamiliesHom n Y Z l) :
    (f.comp g).comap u = (f.comap u).comp (g.comap u) := by
  cases f <;> cases g
  · exact congrArg DiscsAndFamiliesHom.discs (RectilinearFamily.comap_comp _ _ u)
  · exact congrArg DiscsAndFamiliesHom.embedding (DiscsInMembers.comap_precomp _ _ u)
  · exact congrArg DiscsAndFamiliesHom.embedding (DiscsInMembers.comap_postcomp _ _ u)
  · rfl

theorem id_comp (f : DiscsAndFamiliesHom n X Y l) : (id n X l).comp f = f := by
  cases f <;> simp [comp, id, RectilinearFamily.id_comp, DiscsInMembers.precomp_id]

theorem comp_id (f : DiscsAndFamiliesHom n X Y l) : f.comp (id n Y l) = f := by
  cases f <;> simp [comp, id, RectilinearFamily.comp_id, DiscsInMembers.postcomp_id]

theorem comp_assoc (f : DiscsAndFamiliesHom n X Y l) (g : DiscsAndFamiliesHom n Y Z l)
    (h : DiscsAndFamiliesHom n Z W l) : (f.comp g).comp h = f.comp (g.comp h) := by
  cases f <;> cases g <;> cases h <;>
    simp [comp, RectilinearFamily.comp_assoc, DiscsInMembers.precomp_precomp,
      DiscsInMembers.postcomp_postcomp, DiscsInMembers.precomp_postcomp]

end DiscsAndFamiliesHom

namespace DiscsAndFamilies

/-- The simplicial set of maps in the category of discs and families. -/
noncomputable def homSpace (n : ℕ) (X Y : SegalGamma ⊕ FamilyTuple n) : SSet.{0} where
  obj L := DiscsAndFamiliesHom n X Y L.unop.len
  map u := ↾DiscsAndFamiliesHom.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change DiscsAndFamiliesHom.comap _ f = f
    rw [unop_id, TopologicalSimplex.map_id]
    cases f <;> rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change DiscsAndFamiliesHom.comap _ f =
      DiscsAndFamiliesHom.comap _ (DiscsAndFamiliesHom.comap _ f)
    rw [unop_comp, TopologicalSimplex.map_comp]
    cases f <;> rfl

theorem comap_id (X : SegalGamma ⊕ FamilyTuple n) {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (DiscsAndFamiliesHom.id n X l).comap u = DiscsAndFamiliesHom.id n X l' := by
  cases X <;> rfl

noncomputable instance : EnrichedCategory SSet.{0} (DiscsAndFamilies n) where
  Hom X Y := homSpace n X.obj Y.obj
  id X :=
    { app := fun L ↦ ↾fun _ ↦ DiscsAndFamiliesHom.id n X.obj L.unop.len
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (comap_id X.obj (TopologicalSimplex.map u.unop)).symm }
  comp _ _ _ :=
    { app := fun _ ↦ ↾fun p ↦ DiscsAndFamiliesHom.comp p.1 p.2
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (DiscsAndFamiliesHom.comap_comp (TopologicalSimplex.map u.unop) p.1 p.2).symm }
  id_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    DiscsAndFamiliesHom.id_comp f)
  comp_id _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    DiscsAndFamiliesHom.comp_id f)
  assoc _ _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    DiscsAndFamiliesHom.comp_assoc p.1 p.2.1 p.2.2)

/-- The coherent nerve of the category of discs and families. -/
noncomputable def nerve (n : ℕ) : SSet.{0} :=
  SimplicialNerve (ForgetEnrichment SSet.{0} (DiscsAndFamilies n))

/-- The finite pointed set under an object. -/
def index : SegalGamma ⊕ FamilyTuple n → SegalGamma
  | .inl X => X
  | .inr T => T.index

/-- The map of pointed sets under a simplex of maps. -/
def indexMap : ∀ {X Y : SegalGamma ⊕ FamilyTuple n} {l : ℕ},
    DiscsAndFamiliesHom n X Y l → (index X ⟶ index Y)
  | _, _, _, .discs f => f.map
  | _, _, _, .embedding d => d.map
  | _, _, _, .families φ => φ.map

/-- The projection to finite pointed sets. -/
noncomputable def toGamma (n : ℕ) : CoherentProjection (DiscsAndFamilies n) SegalGamma where
  obj X := index X.obj
  map f := indexMap f
  map_restrict u f := by
    change indexMap (DiscsAndFamiliesHom.comap _ f) = indexMap f
    cases f <;> rfl
  map_id X L := by
    rcases X with X | T <;> rfl
  map_comp f g := by
    change indexMap (DiscsAndFamiliesHom.comp f g) = indexMap f ≫ indexMap g
    cases f <;> cases g <;> rfl

/-- The tuples of members inside discs and families. -/
noncomputable def ofFamilies (n : ℕ) :
    CoherentInclusion (DiscsAndFamilies n) (FamilyTuple n) where
  obj T := DiscsAndFamilies.of (.inr T)
  map φ _ := DiscsAndFamiliesHom.families φ
  map_restrict _ _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The inclusion of little discs as the disc side of the cylinder. -/
noncomputable def inclDiscs (n : ℕ) : LittleDiscs.nerve n ⟶ DiscsAndFamilies.nerve n where
  app m := ↾fun σ ↦
    { obj := fun x ↦ ForgetEnrichment.of SSet.{0}
        (DiscsAndFamilies.of (.inl (LittleDiscs.vertexIndex σ x.as.down)) : DiscsAndFamilies n)
      map := fun x y ↦ σ.map x y ≫
        { app := fun L ↦ ↾fun f ↦ DiscsAndFamiliesHom.discs f
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
      map_id := fun x ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (σ.map_id x)).trans
        (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))
      map_comp := fun x y z ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (σ.map_comp x y z)).trans
          (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))) }
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun σ ↦ rfl

end DiscsAndFamilies

end Canon
