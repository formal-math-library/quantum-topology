import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscTameness

/-!
# Tuples of tame framed members

A tuple is a simplex with a finite indexed family of framed members over it whose fibres have
transports along the contractions of the simplex, so that they are tame. A map of tuples is a map
of simplices and a map of pointed index sets such that each member with a target is an open part of
the pullback of it and members with one target are disjoint. Discs in a tuple are carried along
maps of tuples.
-/

open CategoryTheory Set

namespace Canon

/-- A finite tuple of framed members with transports over one simplex. -/
structure FamilyTuple (n : ℕ) where
  /-- The simplex over which the members lie. -/
  simplex : SimplexCategory
  /-- The finite pointed set indexing the tuple. -/
  index : SegalGamma
  /-- The members of the tuple. -/
  member : Fin index.card → FramedMember n simplex
  transports : ∀ i, (member i).HasTransports

namespace FamilyTuple

variable {n : ℕ}

/-- The members of a tuple are tame. -/
theorem tame (T : FamilyTuple n) (i : Fin T.index.card) : (T.member i).IsTame :=
  (T.transports i).isTame

/-- A map of tuples: a map of simplices and a map of pointed sets such that each member with a
target is an open part of its pullback and members with one target are disjoint. -/
@[ext]
structure Hom (T T' : FamilyTuple n) where
  /-- The map of simplices. -/
  simplexMap : T.simplex ⟶ T'.simplex
  /-- The map of finite pointed sets. -/
  map : T.index ⟶ T'.index
  isOpenPart : ∀ i j, map.toFun i = some j →
    (T.member i).IsOpenPart simplexMap (T'.member j)
  disjoint : ∀ i i' j, i ≠ i' → map.toFun i = some j → map.toFun i' = some j →
    Disjoint (T.member i).carrier (T.member i').carrier

/-- The identity of a tuple. -/
def Hom.id (T : FamilyTuple n) : Hom T T where
  simplexMap := 𝟙 _
  map := 𝟙 _
  isOpenPart i j h := by
    obtain rfl : i = j := Option.some.inj h
    exact FramedMember.IsOpenPart.refl _
  disjoint i i' j hne h h' := absurd ((Option.some.inj h).trans (Option.some.inj h').symm) hne

/-- The composite of two maps of tuples. -/
def Hom.comp {T T' T'' : FamilyTuple n} (φ : Hom T T') (ψ : Hom T' T'') : Hom T T'' where
  simplexMap := φ.simplexMap ≫ ψ.simplexMap
  map := φ.map ≫ ψ.map
  isOpenPart i j h := by
    obtain ⟨k, hk, hj⟩ := Option.bind_eq_some_iff.1 h
    exact (φ.isOpenPart i k hk).comp (ψ.isOpenPart k j hj)
  disjoint i i' j hne h h' := by
    obtain ⟨k, hk, hj⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k', hk', hj'⟩ := Option.bind_eq_some_iff.1 h'
    by_cases hkk : k = k'
    · subst hkk
      exact φ.disjoint i i' k hne hk hk'
    · exact Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1
        (ψ.disjoint k k' j hkk hj hj') ((φ.isOpenPart i k hk).mem hp)
        ((φ.isOpenPart i' k' hk').mem hp')

instance : Category (FamilyTuple n) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

@[ext]
theorem hom_ext {T T' : FamilyTuple n} {φ ψ : T ⟶ T'} (h : φ.simplexMap = ψ.simplexMap)
    (h' : φ.map = ψ.map) : φ = ψ :=
  Hom.ext h h'

@[simp] theorem id_map (T : FamilyTuple n) : (𝟙 T : T ⟶ T).map = 𝟙 T.index := rfl

@[simp] theorem id_simplexMap (T : FamilyTuple n) : (𝟙 T : T ⟶ T).simplexMap = 𝟙 T.simplex := rfl

@[simp] theorem comp_map {T T' T'' : FamilyTuple n} (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    (φ ≫ ψ).map = φ.map ≫ ψ.map := rfl

@[simp] theorem comp_simplexMap {T T' T'' : FamilyTuple n} (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    (φ ≫ ψ).simplexMap = φ.simplexMap ≫ ψ.simplexMap := rfl

end FamilyTuple

namespace DiscsInMembers

variable {n l l' : ℕ} {X X' : SegalGamma} {T T' T'' : FamilyTuple n}

/-- Composition with a map of tuples: the discs stay, their parameters are moved by the map of
simplices and their targets are composed. -/
noncomputable def postcomp (d : DiscsInMembers T.member X l) (φ : T ⟶ T') :
    DiscsInMembers T'.member X l where
  map := d.map ≫ φ.map
  base := (TopologicalSimplex.map φ.simplexMap).comp d.base
  disc i h := d.disc i (Option.isSome_iff_ne_none.1 (DiscsInOpens.isSome_of_comp_ne_none h))
  inside i h j hj := by
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 hj
    exact (d.inside i _ k hk).postcomp (φ.isOpenPart k j hk')
  disjoint i i' h h' hne he x y s heq := by
    obtain ⟨k, hk, hkn⟩ := DiscsInOpens.exists_of_comp_ne_none h
    obtain ⟨k', hk', -⟩ := DiscsInOpens.exists_of_comp_ne_none h'
    by_cases hkk : k = k'
    · exact d.disjoint i i' _ _ hne (hk.trans ((congrArg some hkk).trans hk'.symm)) x y s heq
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hkn
      have he' : (d.map.toFun i).bind φ.map.toFun = (d.map.toFun i').bind φ.map.toFun := he
      rw [hk, hk'] at he'
      exact Set.disjoint_left.1 (φ.disjoint k k' c hkk hc (he'.symm.trans hc))
        ((d.inside i _ k hk).mem x s) (heq ▸ (d.inside i' _ k' hk').mem y s)

theorem postcomp_id (d : DiscsInMembers T.member X l) : d.postcomp (𝟙 T) = d := by
  refine DiscsInMembers.ext (Category.comp_id _) ?_ fun _ _ _ ↦ rfl
  show (TopologicalSimplex.map (𝟙 T.simplex)).comp d.base = d.base
  rw [TopologicalSimplex.map_id]
  rfl

theorem postcomp_postcomp (d : DiscsInMembers T.member X l) (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    (d.postcomp φ).postcomp ψ = d.postcomp (φ ≫ ψ) := by
  refine DiscsInMembers.ext (Category.assoc _ _ _) ?_ fun _ _ _ ↦ rfl
  show _ = (TopologicalSimplex.map (φ.simplexMap ≫ ψ.simplexMap)).comp d.base
  rw [TopologicalSimplex.map_comp]
  rfl

theorem precomp_postcomp (d : DiscsInMembers T.member X l) (f : RectilinearFamily n X' X l)
    (φ : T ⟶ T') : (d.precomp f).postcomp φ = (d.postcomp φ).precomp f :=
  DiscsInMembers.ext (Category.assoc _ _ _) rfl fun _ _ _ ↦ rfl

theorem comap_postcomp (d : DiscsInMembers T.member X l) (φ : T ⟶ T')
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (d.postcomp φ).comap u = (d.comap u).postcomp φ :=
  DiscsInMembers.ext rfl rfl fun _ _ _ ↦ rfl

end DiscsInMembers

end Canon
