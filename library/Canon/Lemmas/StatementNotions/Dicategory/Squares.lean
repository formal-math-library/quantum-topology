/-
Squares of 1-cells of a dicategory object and their classes.
-/
import Canon.StatementNotions.Dicategory.HoCat
import Canon.StatementNotions.Dicategory.MoveEnds

/-!
# Squares of 1-cells

An isomorphism of 1-cells over isomorphisms of 0-cells gives a commutative square of classes of
1-morphisms, whose vertical sides are the 1-morphisms that the isomorphisms of 0-cells give.

## Main results

* `StatementNotions.HomBicategory.HasSquare.commutes`: the square of classes commutes.
* `StatementNotions.HoCat.oneClass_companionOne_comp`: isomorphisms of 0-cells compose
  as the 1-morphisms that they give.
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

open HomBicategory HomotopyTwoCategory HoCat

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a a' b b' c c' : C.C₀.carrier}

namespace HoCat

/-- Two 1-morphisms have one class when classes of 2-morphisms are inverse between them. -/
theorem oneClass_eq_iff {D E : HomBicategory C a b} : oneClass D = oneClass E ↔
    Nonempty ((⟨D⟩ : HomotopyOneCategory (HomBicategory C a b)) ≅ ⟨E⟩) :=
  HomotopyOneCategory.pi0_mk_eq_iff

/-- Isomorphic 1-cells over identities have one class. -/
theorem oneClass_eq_of_hasSquare {D E : HomBicategory C a b}
    (h : HasSquare C (𝟙 a) (𝟙 b) D.1 E.1) : oneClass D = oneClass E := by
  obtain ⟨e, hs, ht⟩ := h
  exact oneClass_eq_iff.2 ⟨companionIso e (hs.isEqToHom (IsEqToHom.refl _))
    (ht.isEqToHom (IsEqToHom.refl _))⟩

end HoCat

namespace HomBicategory

/-- A 1-morphism is isomorphic to itself over identities. -/
theorem HasSquare.refl (D : HomBicategory C a b) : HasSquare C (𝟙 a) (𝟙 b) D.1 D.1 := by
  obtain ⟨D, rfl, rfl⟩ := D
  exact ⟨Iso.refl D, isEqUpTo_of_eq (C.s₀.toFunctor.map_id D),
    isEqUpTo_of_eq (C.t₀.toFunctor.map_id D)⟩

/-- The square of the identities of isomorphic 0-cells. -/
theorem HasSquare.idCell₁ (φ : a ≅ a') : HasSquare C φ.hom φ.hom (C.idCell₁ a) (C.idCell₁ a') :=
  ⟨C.id₁.toFunctor.mapIso φ, isEqUpTo_map (congrArg Hom.toFunctor C.id₁_source) φ.hom,
    isEqUpTo_map (congrArg Hom.toFunctor C.id₁_target) φ.hom⟩

/-- Squares with a common side compose. -/
theorem HasSquare.compH {D D' E E' : C.C₁.carrier} {φ : a ⟶ a'} {ψ : b ⟶ b'} {χ : c ⟶ c'}
    (h : HasSquare C φ ψ D D') (h' : HasSquare C ψ χ E E') (e : C.tgt₀ D = C.src₀ E)
    (e' : C.tgt₀ D' = C.src₀ E') : HasSquare C φ χ (C.compH D E e) (C.compH D' E' e') := by
  obtain ⟨i, hs, ht⟩ := h
  obtain ⟨j, hs', ht'⟩ := h'
  refine ⟨C.hcomp.toFunctor.mapIso (StrictPullback.isoMk (x := ⟨D, E, e⟩) (y := ⟨D', E', e'⟩) i j
    ((ht.trans hs'.symm).comm _ _)), ?_, ?_⟩
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.hcomp_source) _).trans hs
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.hcomp_target) _).trans ht'

/-- A 1-cell is isomorphic to the one with its ends moved. -/
theorem hasSquare_moveEnds (D : C.C₁.carrier) (φ : C.src₀ D ≅ a) (ψ : C.tgt₀ D ≅ b) :
    HasSquare C φ.hom ψ.hom D (moveEnds D φ ψ).1 :=
  (exists_moveEnds D φ ψ).choose_spec

/-- An identity is isomorphic to the 1-morphism of an isomorphism `φ`, over an identity and `φ`. -/
theorem hasSquare_companionOne (φ : a ⟶ b) :
    HasSquare C (𝟙 a) φ (C.idCell₁ a) (companionOne φ).1 := by
  have := C.isIso₀ φ
  refine (hasSquare_moveEnds _ _ _).congr ?_ ?_
  · exact IsEqToHom.isEqUpTo ⟨C.src₀_idCell₁ a, rfl⟩ (C.src₀_idCell₁ a)
  · exact ⟨C.tgt₀_idCell₁ a, rfl, by simp⟩

/-- The 1-morphism of an isomorphism `φ` is isomorphic to an identity over `φ` and an identity. -/
theorem companionOne_hasSquare (φ : a ⟶ b) :
    HasSquare C φ (𝟙 b) (companionOne φ).1 (C.idCell₁ b) := by
  have := C.isIso₀ φ
  refine ((IsomorphicOver.symm (φ := Iso.refl a) (ψ := asIso φ) (hasSquare_companionOne φ)).trans
    (HasSquare.idCell₁ (asIso φ))).congr ?_ ?_
  · simpa using isEqUpTo_refl _
  · simpa using isEqUpTo_refl _

/-- The square of classes that an isomorphism of 1-cells gives commutes. -/
theorem HasSquare.commutes {D : HomBicategory C a b} {E : HomBicategory C a' b'} {φ : a ⟶ a'}
    {ψ : b ⟶ b'} (h : HasSquare C φ ψ D.1 E.1) :
    oneClass D ≫ oneClass (companionOne ψ) = oneClass (companionOne φ) ≫ oneClass E := by
  refine Eq.trans (Category.id_comp (oneClass D ≫ oneClass (companionOne ψ))).symm
    (Eq.trans ?_ (congrArg (oneClass (companionOne φ) ≫ ·) (Category.comp_id (oneClass E))))
  exact oneClass_eq_of_hasSquare (D := hcomp (idOne C a) (hcomp D (companionOne ψ)))
    (E := hcomp (companionOne φ) (hcomp E (idOne C b')))
    ((hasSquare_companionOne φ).compH (h.compH (companionOne_hasSquare ψ) _ _) _ _)

end HomBicategory

namespace HoCat

/-- The 1-morphism of an identity is an identity. -/
theorem oneClass_companionOne_id (a : C.C₀.carrier) :
    oneClass (companionOne (𝟙 a)) = 𝟙 (⟨a⟩ : HoCat C) :=
  oneClass_eq_of_hasSquare (companionOne_hasSquare (𝟙 a))

/-- The 1-morphism of a composite is the composite of the 1-morphisms. -/
theorem oneClass_companionOne_comp (φ : a ⟶ b) (ψ : b ⟶ c) :
    oneClass (companionOne (φ ≫ ψ)) = oneClass (companionOne φ) ≫ oneClass (companionOne ψ) := by
  have := C.isIso₀ φ
  have h : HasSquare C (𝟙 a) ψ (companionOne φ).1 (companionOne (φ ≫ ψ)).1 :=
    ((IsomorphicOver.symm (φ := Iso.refl a) (ψ := asIso φ) (hasSquare_companionOne φ)).trans
      (hasSquare_companionOne (φ ≫ ψ))).congr (by simpa using isEqUpTo_refl _)
        (by simpa using isEqUpTo_refl _)
  rw [h.commutes, oneClass_companionOne_id, Category.id_comp]

end HoCat

end StatementNotions
