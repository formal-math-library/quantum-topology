import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsAndFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpensInMembers

/-!
# Discs and opens of one manifold inside discs and families

For a framed manifold in `ℝ^N × ℝ^n` the category of discs and open subsets maps to the category of
discs and families, strictly compatibly with little discs, with tuples of open subsets and with
the projections to finite pointed sets. The universal extension of an algebra is restricted to the
manifold along this map.

## Main definitions

* `Canon.OpenTuple.toFamilyTuple`: tuples of open subsets as tuples of members over the point.
* `Canon.DiscsAndOpens.toFamilies`: the map of coherent nerves.
-/

open CategoryTheory MonoidalCategory Opposite

namespace Canon

variable {n N l l' : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}

namespace OpenTuple

/-- A tuple of open subsets as a tuple of members over the point. -/
noncomputable def familyTuple (U : OpenTuple M.carrier) : FamilyTuple n where
  simplex := SimplexCategory.mk 0
  index := U.index
  member := U.openMember
  transports i := FramedMember.hasTransports_of_len_eq_zero _ rfl

/-- A map of tuples of open subsets as a map of tuples of members. -/
noncomputable def familyTupleMap {U V : OpenTuple M.carrier} (φ : U ⟶ V) :
    U.familyTuple ⟶ V.familyTuple where
  simplexMap := 𝟙 _
  map := φ.1
  isOpenPart i j h := FramedSubmanifold.openMember_isOpenPart (φ.2.1 i j h)
  disjoint i i' j hne h h' := FramedSubmanifold.disjoint_openMember (φ.2.2 i i' j hne h h')

/-- Tuples of open subsets among tuples of members, functorially. -/
noncomputable def toFamilyTuple (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    OpenTuple M.carrier ⥤ FamilyTuple n where
  obj := familyTuple
  map := familyTupleMap
  map_id _ := FamilyTuple.Hom.ext rfl rfl
  map_comp _ _ := FamilyTuple.Hom.ext (Category.comp_id _).symm rfl

end OpenTuple

theorem DiscsInOpens.toMembers_postcomp {X : SegalGamma} {U V : OpenTuple M.carrier}
    (d : DiscsInOpens M X U l) (φ : U ⟶ V) :
    (d.postcomp φ).toMembers =
      DiscsInMembers.postcomp (T := U.familyTuple) d.toMembers (OpenTuple.familyTupleMap φ) :=
  DiscsInMembers.ext rfl
    (ContinuousMap.ext fun _ ↦ (Bordism.eq_point₀ _).symm) fun _ _ _ ↦ rfl

namespace DiscsAndOpens

/-- The object of discs and families of one of discs and opens. -/
noncomputable def familiesObj :
    SegalGamma ⊕ OpenTuple M.carrier → SegalGamma ⊕ FamilyTuple n
  | .inl X => .inl X
  | .inr U => .inr U.familyTuple

/-- A simplex of maps of discs and opens among discs and families. -/
noncomputable def familiesHom : ∀ {X Y : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ},
    DiscsAndOpensHom M X Y l → DiscsAndFamiliesHom n (familiesObj X) (familiesObj Y) l
  | _, _, _, .discs f => .discs f
  | _, _, _, .embedding d => .embedding d.toMembers
  | _, _, _, .opens φ => .families (OpenTuple.familyTupleMap φ)

theorem familiesHom_comap {X Y : SegalGamma ⊕ OpenTuple M.carrier}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) (f : DiscsAndOpensHom M X Y l) :
    familiesHom (f.comap u) = (familiesHom f).comap u := by
  cases f <;> rfl

theorem familiesHom_id (X : SegalGamma ⊕ OpenTuple M.carrier) :
    familiesHom (DiscsAndOpensHom.id M X l) = DiscsAndFamiliesHom.id n (familiesObj X) l := by
  cases X with
  | inl X => rfl
  | inr U => exact congrArg DiscsAndFamiliesHom.families ((OpenTuple.toFamilyTuple M).map_id U)

theorem familiesHom_comp {X Y Z : SegalGamma ⊕ OpenTuple M.carrier}
    (f : DiscsAndOpensHom M X Y l) (g : DiscsAndOpensHom M Y Z l) :
    familiesHom (f.comp g) = (familiesHom f).comp (familiesHom g) := by
  cases f <;> cases g
  · rfl
  · exact congrArg DiscsAndFamiliesHom.embedding (DiscsInOpens.toMembers_precomp _ _)
  · exact congrArg DiscsAndFamiliesHom.embedding (DiscsInOpens.toMembers_postcomp _ _)
  · exact congrArg DiscsAndFamiliesHom.families ((OpenTuple.toFamilyTuple M).map_comp _ _)

/-- Discs and opens of `M` to discs and families, as a simplicial functor. -/
noncomputable def familiesFunctor (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} (DiscsAndOpens M))
      (ForgetEnrichment SSet.{0} (DiscsAndFamilies n)) where
  obj x := ForgetEnrichment.of SSet.{0}
    (DiscsAndFamilies.of (familiesObj (DiscsAndOpens.obj (ForgetEnrichment.to SSet.{0} x))))
  map x y :=
    { app := fun _ ↦ ↾fun f ↦ familiesHom f
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun f ↦
        familiesHom_comap (TopologicalSimplex.map u.unop) f }
  map_id x := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    familiesHom_id _)
  map_comp x y z := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    familiesHom_comp p.1 p.2)

/-- The map of coherent nerves from discs and opens of `M` to discs and families. -/
noncomputable def toFamilies (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    DiscsAndOpens.nerve M ⟶ DiscsAndFamilies.nerve n where
  app m := ↾fun σ ↦ σ.comp SSet.{0} (familiesFunctor M)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem ofOpens_toFamilies (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    (ofOpens M).ofNerve ≫ toFamilies M =
      nerveMap (OpenTuple.toFamilyTuple M) ≫ (DiscsAndFamilies.ofFamilies n).ofNerve :=
  rfl

theorem familiesObj_index (X : SegalGamma ⊕ OpenTuple M.carrier) :
    DiscsAndFamilies.index (familiesObj X) = index X := by
  cases X <;> rfl

theorem indexMap_familiesHom {X Y : SegalGamma ⊕ OpenTuple M.carrier}
    (f : DiscsAndOpensHom M X Y l) :
    DiscsAndFamilies.indexMap (familiesHom f) =
      eqToHom (familiesObj_index X) ≫ indexMap f ≫ eqToHom (familiesObj_index Y).symm := by
  cases f <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem toFamilies_toGamma (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    toFamilies M ≫ (DiscsAndFamilies.toGamma n).toNerve = (toGamma M).toNerve := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ familiesObj_index _) fun i j f ↦ ?_
  exact indexMap_familiesHom _

end DiscsAndOpens

end Canon
