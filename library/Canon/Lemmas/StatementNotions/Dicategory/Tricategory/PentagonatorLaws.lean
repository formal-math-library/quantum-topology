/-
The two ways to move the brackets of a fourfold composite in a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorPentagon
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorSystem
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Companionships
import Canon.StatementNotions.Dicategory.Tricategory.Associator

/-!
# Laws of the pentagonator

Companions of isomorphisms of 1-cells are marked 2-morphisms, and their comparisons are canonical.
So the isomorphism between the two ways to move the brackets of a fourfold composite is the
comparison of their markings, and it is a modification that satisfies the axiom on composites of
five.

## Main results

* `StatementNotions.HomBicategory.compare_associators`: the isomorphism is the comparison of the
  markings.
* `StatementNotions.HomBicategory.pentagonator_naturality`: it is a modification.
* `StatementNotions.HomBicategory.associahedron`: the axiom on composites of five.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open AlgebraicTricategory hiding pasteNat idNat
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d e : ZeroCell C}

section

variable {D E G : HomBicategory C a b} {F H : HomBicategory C b c}

/-- The arrow of a composite of marked 2-morphisms. -/
theorem leftUnitor_comp_markedArrow (f : D ⟶ E) (g : E ⟶ G) [mf : (companions C a b).Marked f]
    [mg : (companions C a b).Marked g] (w) :
    (λ_ (𝟙 D)).hom.1 ≫ (markedArrow (f ≫ g)).1 = stack (f := 𝟙 D) (g := 𝟙 D) (markedArrow f).1
      (C.id₂.toFunctor.map (mf.tight : Tight D E).1.hom ≫ (markedArrow g).1) w := by
  let tf : Tight D E := mf.tight
  let tg : Tight E G := mg.tight
  have hg := (isOver_idMap tf.1.hom).comp (markedArrow g).2
  have hg' := hg.congr (ψ' := (tf.trans tg).1.hom) (Category.comp_id _) rfl
  have k₁ := (corresponds_marked f).whiskerRight w (tf.isOver_refl_arrow.composable hg')
  have k₂ := (((corresponds_id (f := 𝟙 D) (f' := 𝟙 E) (C.id₂.toFunctor.map tf.1.hom)).trans
    (corresponds_marked g)).whiskerLeft (h := 𝟙 D) (h' := tf.companion) (d := tf.arrow.hom)
      (tf.isOver_refl_arrow.composable hg') (tf.isOver_refl_arrow.composable (tf.isOver_shift tg)))
  have k := k₁.comp (k₂.comp (corresponds_companionComp tf tg))
  have k' := (Category.id_comp _).symm.trans (corresponds_marked (f ≫ g))
  refine (cancel_mono (toCellIso (Companions.Marked.iso (K := companions C a b)
    (f := f ≫ g))).hom).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k'.symm).trans (Eq.trans ?_ k))
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]
  rfl

namespace Companionship

variable {f f' : D ⟶ E} {g : E ⟶ G} {h : F ⟶ H} [mf : (companions C a b).Marked f]
  [mf' : (companions C a b).Marked f'] [mg : (companions C a b).Marked g]
  [mh : (companions C b c).Marked h]

/-- A composite of marked 2-morphisms, as a companion. -/
theorem comp_eq_markedArrow {p : Companionship (mf.tight : Tight D E) f}
    {q : Companionship (mg.tight : Tight E G) g} (hp : p.1.hom = (markedArrow f).1)
    (hq : q.1.hom = (markedArrow g).1) : (p.comp q).1.hom = (markedArrow (f ≫ g)).1 := by
  have k := leftUnitor_comp_markedArrow f g (hp ▸ hq ▸ composable_after p q)
  refine (cancel_epi (toCellIso (λ_ (𝟙 D))).hom).1 (Eq.trans ?_ k.symm)
  refine (Iso.hom_inv_id_assoc (toCellIso (λ_ (𝟙 D))) _).trans ?_
  simp only [← hp, ← hq]
  rfl

/-- Marked 2-morphisms side by side, as a companion. -/
theorem beside_eq_markedArrow {p : Companionship (mf.tight : Tight D E) f}
    {q : Companionship (mh.tight : Tight F H) h} (hp : p.1.hom = (markedArrow f).1)
    (hq : q.1.hom = (markedArrow h).1) :
    (p.beside q).1.hom = (markedArrow (HomBicategory.beside f h)).1 := by
  have k := mapId_comp_markedArrow f h
  refine (cancel_epi (toCellIso ((composition C a b c).mapId (D, F))).hom).1
    (Eq.trans ?_ k.symm)
  refine (Iso.hom_inv_id_assoc (toCellIso ((composition C a b c).mapId (D, F))) _).trans ?_
  exact besideOver_congr p.isOver q.isOver (markedArrow f).2 (markedArrow h).2 hp hq

/-- The comparison of two marked 2-morphisms as companions is canonical. -/
theorem isCanonical_compare {p : Companionship (mf.tight : Tight D E) f}
    {q : Companionship (mf'.tight : Tight D E) f'} (h : mf.tight = mf'.tight)
    (hp : p.1.hom = (markedArrow f).1) (hq : q.1.hom = (markedArrow f').1) :
    (companions C a b).IsCanonical (compare p q h).hom := by
  refine ⟨⟨h, ?_⟩⟩
  have k : Corresponds (markedArrow f).1 (markedArrow f').1 (𝟙 (𝟙 D)) (compare p q h).hom := by
    rw [← hp, ← hq]
    exact (Category.id_comp _).trans (Iso.hom_inv_id_assoc _ _).symm
  have : IsIso (markedArrow f).1 := hp ▸ p.1.isIso_hom
  exact (k.comp (corresponds_marked f')).unique ((corresponds_marked f).comp
    (corresponds_eqToHom h))

/-- The companion of an isomorphism, as a marked 2-morphism. -/
theorem companion_eq_markedArrow (φ : Tight D E) :
    (companion φ).1.hom = (markedArrow φ.companion (mf := ⟨φ, Iso.refl _⟩)).1 :=
  (Category.comp_id _).symm

/-- An identity, as a marked 2-morphism. -/
theorem id_eq_markedArrow (D : HomBicategory C a b) :
    (Companionship.id D).1.hom = (markedArrow (𝟙 D)).1 :=
  (Tight.refl D).arrow.hom_inv_id.symm

end Companionship

end

/-- The associator of 1-morphisms is marked. -/
instance markedAssocOne (A : HomBicategory C a b) (B : HomBicategory C b c)
    (D : HomBicategory C c d) : (companions C a d).Marked (assocOne A B D) :=
  ⟨assocTight A B D, Iso.refl _⟩

section

open Companionship

/-- The isomorphism between the two ways to move the brackets of a fourfold composite is
canonical. -/
instance isCanonical_compare_associators (A : HomBicategory C a b) (B : HomBicategory C b c)
    (D : HomBicategory C c d) (E : HomBicategory C d e) : (companions C a e).IsCanonical
      ((threeAssociators A B D E).compare (twoAssociators A B D E)
        (assocTight_pentagon A B D E)).hom :=
  isCanonical_compare (assocTight_pentagon A B D E)
    (comp_eq_markedArrow
      (beside_eq_markedArrow (companion_eq_markedArrow (assocTight A B D)) (id_eq_markedArrow E))
      (comp_eq_markedArrow
        (companion_eq_markedArrow (assocTight A (HomBicategory.hcomp B D) E))
        (beside_eq_markedArrow (id_eq_markedArrow A)
          (companion_eq_markedArrow (assocTight B D E)))))
    (comp_eq_markedArrow
      (companion_eq_markedArrow (assocTight (HomBicategory.hcomp A B) D E))
      (companion_eq_markedArrow (assocTight A B (HomBicategory.hcomp D E))))

/-- It is the comparison of the markings. -/
theorem compare_associators (A : HomBicategory C a b) (B : HomBicategory C b c)
    (D : HomBicategory C c d) (E : HomBicategory C d e) :
    (threeAssociators A B D E).compare (twoAssociators A B D E) (assocTight_pentagon A B D E) =
      (associatorCompanions C).pentagonIso A B D E := by
  have h : (threeAssociators A B D E).compare (twoAssociators A B D E)
      (assocTight_pentagon A B D E) =
        (companions C a e).comparison _ _ (assocTight_pentagon A B D E) :=
    Iso.ext (Companions.IsCanonical.eq (K := companions C a e) _ _
      (hθ := Companions.isCanonical_comparison _ _ _ (assocTight_pentagon A B D E)))
  exact h

/-- It is a modification. -/
theorem pentagonator_naturality {A A' : HomBicategory C a b} {B B' : HomBicategory C b c}
    {D D' : HomBicategory C c d} {E E' : HomBicategory C d e} (f : A ⟶ A') (g : B ⟶ B')
    (h : D ⟶ D') (k : E ⟶ E') :
    HomBicategory.beside (HomBicategory.beside (HomBicategory.beside f g) h) k ◁
        ((threeAssociators A' B' D' E').compare (twoAssociators A' B' D' E')
          (assocTight_pentagon A' B' D' E')).hom ≫
        (AlgebraicTricategory.pasteNat (assocNat (associator C) (HomBicategory.beside f g) h k)
          (assocNat (associator C) f g (HomBicategory.beside h k))).hom =
      (AlgebraicTricategory.pasteNat (compNat (composition C) (assocNat (associator C) f g h)
          (AlgebraicTricategory.idNat k))
          (AlgebraicTricategory.pasteNat
            (assocNat (associator C) f (HomBicategory.beside g h) k)
            (compNat (composition C) (AlgebraicTricategory.idNat f)
              (assocNat (associator C) g h k)))).hom ≫
        ((threeAssociators A B D E).compare (twoAssociators A B D E)
          (assocTight_pentagon A B D E)).hom ▷
            HomBicategory.beside f (HomBicategory.beside g (HomBicategory.beside h k)) := by
  rw [compare_associators, compare_associators]
  exact (associatorCompanions C).pentagonIso_naturality f g h k

variable (C) in
/-- The axiom on composites of five. -/
theorem associahedron : Associahedron (comp := composition C) (associator := associator C)
    fun A B D E => (threeAssociators A B D E).compare (twoAssociators A B D E)
      (assocTight_pentagon A B D E) := by
  intro a b c d e o A B D E F
  have h := (associatorCompanions C).associahedron A B D E F
  simp only [← compare_associators] at h
  exact h

end

end StatementNotions.HomBicategory
