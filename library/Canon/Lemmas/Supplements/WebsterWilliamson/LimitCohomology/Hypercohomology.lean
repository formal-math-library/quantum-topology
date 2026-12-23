import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.FiniteSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions

/-!
# Hypercohomology as a limit

Let `O` be the ring of integers of a finite extension of the field of `ℓ`-adic numbers. The members
of a constructible complex with coefficients in `O` are complexes of sheaves of modules over the
rings `O / ℓ ^ m`. The limit of their cohomology groups is the hypercohomology of the complex,
before the extension of the coefficients to the algebraic closure of the `ℓ`-adic numbers.

## Main definition

* `WebsterWilliamson.Adic.memberCohomology S F E j`: the projective system of the cohomology of the
  members of a complex.

## Main result

* `WebsterWilliamson.Adic.nonempty_hypercohomology_iso_lim`
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

universe w

namespace WebsterWilliamson

/-- A cone over a sequence of representations is a limit, if every compatible family of elements
comes from a unique element. -/
theorem nonempty_isLimit_of_existsUnique {R G : Type*} [CommRing R] [Monoid G]
    {D : ℕᵒᵖ ⥤ Rep.{w} R G} {c : Cone D} (h : ∀ x : ∀ m : ℕ, D.obj (op m),
      (∀ m, D.map (homOfLE m.le_succ).op (x (m + 1)) = x m) →
        ∃! y : c.pt, ∀ m, c.π.app (op m) y = x m) : Nonempty (IsLimit c) := by
  have := reflectsSmallestLimits_of_reflectsLimits (forget₂ (Rep.{w} R G) (ModuleCat.{w} R))
  have := reflectsLimitsOfShape_of_reflectsIsomorphisms (J := ℕᵒᵖ) (G := forget (ModuleCat.{w} R))
  obtain ⟨hc⟩ := (Types.isLimit_iff ((forget₂ (Rep.{w} R G) (ModuleCat.{w} R) ⋙
    forget (ModuleCat.{w} R)).mapCone c)).2 fun x hx ↦ by
      obtain ⟨y, hy, hy'⟩ := h (fun m ↦ x (op m)) fun m ↦ hx _
      exact ⟨y, fun m ↦ hy m.unop, fun z hz ↦ hy' z fun m ↦ hz (op m)⟩
  exact ⟨isLimitOfReflects (forget₂ (Rep.{w} R G) (ModuleCat.{w} R))
    (isLimitOfReflects (forget (ModuleCat.{w} R)) hc)⟩

/-- Let a functor be the limit of a diagram of functors at the values of `Φ`. Then its composite
with `Φ` is the limit functor of the diagram. -/
theorem nonempty_iso_lim {J A B D : Type*} [Category* J] [Category* A] [Category* B] [Category* D]
    [HasLimitsOfShape J B] {T : J ⥤ A ⥤ B} (c : Cone T) (Φ : D ⥤ A)
    (hc : ∀ X, Nonempty (IsLimit (((evaluation A B).obj (Φ.obj X)).mapCone c))) :
    Nonempty (Φ ⋙ c.pt ≅ Φ ⋙ T.flip ⋙ lim) := by
  let h X := (hc X).some
  refine ⟨NatIso.ofComponents (fun X ↦ (h X).conePointUniqueUpToIso (limit.isLimit _))
    fun {X Y} f ↦ limit.hom_ext fun j ↦ ?_⟩
  have h₁ X := (h X).conePointUniqueUpToIso_hom_comp (limit.isLimit (T.flip.obj (Φ.obj X))) j
  have h₂ : limMap (T.flip.map (Φ.map f)) ≫ limit.π (T.flip.obj (Φ.obj Y)) j =
    limit.π (T.flip.obj (Φ.obj X)) j ≫ (T.obj j).map (Φ.map f) := limMap_π _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ Y)).trans ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h₂).symm.trans (Category.assoc _ _ _).symm)
  exact ((c.π.app j).naturality (Φ.map f)).trans
    ((congrArg (· ≫ _) (h₁ X)).symm.trans (Category.assoc _ _ _))

namespace WeilModule

open Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] (R : Type) [CommRing R] (j : ℤ)

/-- The maps between the cohomology of the members of complexes of systems. -/
def memberTower : ℕᵒᵖ ⥤ Plus (WeilSystem S F R) ⥤ Rep.{1} R (Multiplicative ℤ) :=
  Functor.ofOpSequence (X := fun m ↦ (member S F R m).mapDerivedPlus ⋙ derivedSections S F R j)
    fun m ↦ Functor.whiskerRight (NatTrans.mapDerivedPlus (memberMap S F R m)) _

theorem memberTower_map (m : ℕ) : (memberTower S F R j).map (homOfLE m.le_succ).op =
    Functor.whiskerRight (NatTrans.mapDerivedPlus (memberMap S F R m)) (derivedSections S F R j) :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

theorem toDerivedSections_comp (m : ℕ) : toDerivedSections S F R j (m + 1) ≫
      Functor.whiskerRight (NatTrans.mapDerivedPlus (memberMap S F R m)) (derivedSections S F R j) =
    toDerivedSections S F R j m := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  exact (Functor.whiskerRight_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerRight · (Plus.homologyFunctor _ j))
      (Supplements.Towers.derivedComp_comp (memberMap S F R m) (toSections_comp S F R m)))

/-- The maps from the cohomology of a complex of systems to that of its members. -/
def memberCone : Cone (memberTower S F R j) where
  pt := derivedPushforward S F R j
  π := NatTrans.ofOpSequence (toDerivedSections S F R j) fun m ↦ (Category.id_comp _).trans
    ((toDerivedSections_comp S F R j m).symm.trans
      (congrArg (_ ≫ ·) (memberTower_map S F R j m).symm))

variable {S F R}

/-- The cohomology of a complex of systems is the limit of that of its members, if that of the
members is finite. -/
theorem nonempty_isLimit_memberCone {K : Plus (WeilSystem S F R)}
    (hK : ∀ m, Finite ((derivedSections S F R (j - 1)).obj
      ((member S F R m).mapDerivedPlus.obj K))) :
    Nonempty (IsLimit (((evaluation _ _).obj K).mapCone (memberCone S F R j))) :=
  nonempty_isLimit_of_existsUnique fun x hx ↦ existsUnique_derivedPushforward hK fun m ↦ by
    refine Eq.trans ?_ (hx m)
    exact congr(($(memberTower_map S F R j m)).app K (x (m + 1))).symm

end WeilModule

namespace Adic

open FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (j : ℤ)

/-- The cohomology of the members of a complex of modules over the rings `O / ℓ ^ m`, as a
projective system of representations of the Weil group. -/
def memberCohomology :
    Plus (ModuleSystem S F E) ⥤ ℕᵒᵖ ⥤ Rep.{1} (IntegerRing E) (Multiplicative ℤ) :=
  (adicι S F E).mapDerivedPlus ⋙ (WeilModule.memberTower S F _ j).flip

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- **The hypercohomology of a constructible complex is the limit of the cohomology of its
members**, after extension of the coefficients to the algebraic closure of the `ℓ`-adic numbers. -/
theorem nonempty_hypercohomology_iso_lim :
    Nonempty (ofLattice S F E ⋙ hypercohomology S F E j ≅ (constructibleComplex S F E).ι ⋙
      memberCohomology S F E j ⋙ lim ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) := by
  obtain ⟨e⟩ := FurtherNotions.WebsterWilliamson.nonempty_derivedPushforward_iso S F E j
  obtain ⟨i⟩ := nonempty_iso_lim (WeilModule.memberCone S F (IntegerRing E) j)
    ((constructibleComplex S F E).ι ⋙ (adicι S F E).mapDerivedPlus) fun K ↦
      WeilModule.nonempty_isLimit_memberCone j fun m ↦ finite_derivedSections K.property m _
  let a : (constructibleComplex S F E).ι ⋙ derivedPushforward S F E j ≅
      (constructibleComplex S F E).ι ⋙ memberCohomology S F E j ⋙ lim :=
    Functor.isoWhiskerLeft _ e ≪≫ i
  exact ⟨FurtherNotions.WebsterWilliamson.hypercohomologyLatticeIso S F E j ≪≫
    Functor.isoWhiskerRight a (extendRep _ _ _)⟩

end Adic

end WebsterWilliamson
