/-
The associator of a tricategory from companions.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.Bicategory.Companions.Natural
import Canon.Lemmas.StatementNotions.Tricategory.BifunctorCompanions
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# The associator of a tricategory from companions

Let bicategories with companions be the morphisms between objects, with a composition that is
compatible with the companions, and let the associator be a natural family of squares. If tight
morphisms and cores satisfy the pentagon equation, the comparisons of the markings are a
pentagonator. It satisfies the axiom on composites of five, because canonical 2-morphisms are
unique.

## Main definitions

* `StatementNotions.AssociatorCompanions K comp`: the data.
* `StatementNotions.AssociatorCompanions.associator`: the associator.
* `StatementNotions.AssociatorCompanions.pentagonIso`: the pentagonator.

## Main results

* `StatementNotions.AssociatorCompanions.pentagonIso_naturality`: the pentagonator is a modification.
* `StatementNotions.AssociatorCompanions.associahedron`: the axiom on composites of five.
-/

universe t s w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace StatementNotions

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  (K : ∀ a b, Companions.{t, s} (Hom a b)) (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c)
  [P : ∀ a b c, BifunctorCompanions (K a b) (K b c) (K a c) (comp a b c)] {a b c d e : Obj}

section Marked

variable {A A' : Hom a b} {B B' : Hom b c} {D D' : Hom c d} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D')
  [mf : (K a b).Marked f] [mg : (K b c).Marked g] [mh : (K c d).Marked h]

/-- The composite of three marked 1-morphisms is marked. -/
instance markedAssocSource : (K a d).Marked ((assocSource comp a b c d).map ((f ×ₘ g) ×ₘ h)) :=
  inferInstanceAs ((K a d).Marked ((comp a c d).map ((comp a b c).map (f ×ₘ g) ×ₘ h)))

/-- The composite of three marked 1-morphisms is marked. -/
instance markedAssocTarget : (K a d).Marked ((assocTarget comp a b c d).map ((f ×ₘ g) ×ₘ h)) :=
  inferInstanceAs ((K a d).Marked ((comp a b d).map (f ×ₘ (comp b c d).map (g ×ₘ h))))

end Marked

/-- The data of an associator in bicategories with companions and a composition. -/
structure AssociatorCompanions where
  /-- The squares of the associator. -/
  assoc (a b c d : Obj) : (K a d).Natural (assocSource comp a b c d) (assocTarget comp a b c d)
  exists_equivalence {a b c d : Obj} (X : (Hom a b × Hom b c) × Hom c d) :
    ∃ e : (assocSource comp a b c d).obj X ≌ (assocTarget comp a b c d).obj X,
      e.hom = (K a d).companion ((assoc a b c d).app X)
  assoc_canonical {a b c d : Obj} {A A' : Hom a b} {B B' : Hom b c} {D D' : Hom c d}
    (φ : (K a b).Tight A A') (ψ : (K b c).Tight B B') (χ : (K c d).Tight D D') :
    (K a d).IsCanonical ((K a d).cell _ _ ((assoc a b c d).core
        (((K a b).companion φ ×ₘ (K b c).companion ψ) ×ₘ (K c d).companion χ))
      ((assoc a b c d).isOver _)).hom
  pentagon_app {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (D : Hom c d) (E : Hom d e) :
    (K a e).trans ((P a d e).tight ((assoc a b c d).app ((A, B), D)) ((K d e).refl E))
        ((K a e).trans ((assoc a b d e).app ((A, compObj comp B D), E))
          ((P a b e).tight ((K a b).refl A) ((assoc b c d e).app ((B, D), E)))) =
      (K a e).trans ((assoc a c d e).app ((compObj comp A B, D), E))
        ((assoc a b c e).app ((A, B), compObj comp D E))
  pentagon_core {a b c d e : Obj} {A A' : Hom a b} {B B' : Hom b c} {D D' : Hom c d}
    {E E' : Hom d e} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : E ⟶ E') :
    (K a e).transCore ((P a d e).core ((assoc a b c d).core ((f ×ₘ g) ×ₘ h))
          ((K d e).idCore k))
        ((K a e).transCore ((assoc a b d e).core ((f ×ₘ compHom comp g h) ×ₘ k))
          ((P a b e).core ((K a b).idCore f) ((assoc b c d e).core ((g ×ₘ h) ×ₘ k)))) =
      (K a e).transCore ((assoc a c d e).core ((compHom comp f g ×ₘ h) ×ₘ k))
        ((assoc a b c e).core ((f ×ₘ g) ×ₘ compHom comp h k))

namespace AssociatorCompanions

variable {K comp} (M : AssociatorCompanions K comp)

/-- The associator. -/
abbrev associator (a b c d : Obj) :
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d) :=
  equivalenceOfTrans (M.assoc a b c d).toStrongTrans M.exists_equivalence

/-- A component of the associator is marked. -/
instance markedAssocApp (A : Hom a b) (B : Hom b c) (D : Hom c d) :
    (K a d).Marked (assocApp M.associator A B D) :=
  ⟨(M.assoc a b c d).app ((A, B), D), Iso.refl _⟩

section Canonical

variable {A A' : Hom a b} {B B' : Hom b c} {D D' : Hom c d}

omit M in
/-- A composite of canonical isomorphisms is canonical. -/
instance isCanonical_compHomIso {f f' : A ⟶ A'} {g g' : B ⟶ B'} [(K a b).Marked f]
    [(K a b).Marked f'] [(K b c).Marked g] [(K b c).Marked g'] (e : f ≅ f') (e' : g ≅ g')
    [(K a b).IsCanonical e.hom] [(K b c).IsCanonical e'.hom] :
    (K a c).IsCanonical (compHomIso comp e e').hom :=
  BifunctorCompanions.isCanonical_map₂Iso e e'

omit M in
/-- The comparison of a composite of identities is canonical. -/
instance isCanonical_compIdIso (A : Hom a b) (B : Hom b c) :
    (K a c).IsCanonical (compIdIso comp A B).hom :=
  BifunctorCompanions.isCanonical_mapId A B

omit M in
/-- The comparison of two compositions is canonical. -/
instance isCanonical_compTensorator {A'' : Hom a b} {B'' : Hom b c} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') [(K a b).Marked f] [(K a b).Marked f'] [(K b c).Marked g]
    [(K b c).Marked g'] : (K a c).IsCanonical (compTensorator comp f f' g g').hom :=
  @Companions.isCanonical_inv _ _ (K a c) _ _ ((comp a b c).map ((f ≫ f') ×ₘ (g ≫ g')))
    ((comp a b c).map (f ×ₘ g) ≫ (comp a b c).map (f' ×ₘ g')) _ _
    ((comp a b c).mapComp (f ×ₘ g) (f' ×ₘ g'))
    (BifunctorCompanions.isCanonical_mapComp f f' g g')

/-- The associator at marked 2-morphisms is canonical. -/
instance isCanonical_assocNat (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') [mf : (K a b).Marked f]
    [mg : (K b c).Marked g] [mh : (K c d).Marked h] :
    (K a d).IsCanonical (assocNat M.associator f g h).hom := by
  let e : ((f ×ₘ g) ×ₘ h : ((A, B), D) ⟶ ((A', B'), D')) ≅
      ((K a b).companion mf.tight ×ₘ (K b c).companion mg.tight) ×ₘ (K c d).companion mh.tight :=
    Iso.prod (Iso.prod mf.iso mg.iso) mh.iso
  exact (M.assoc a b c d).isCanonical_of_iso e (mf := markedAssocSource K comp f g h)
    (mf' := markedAssocSource K comp _ _ _) (mg := markedAssocTarget K comp f g h)
    (mg' := markedAssocTarget K comp _ _ _)
    (hF := BifunctorCompanions.isCanonical_map₂ (T := comp a c d) ((comp a b c).map₂ (f := f ×ₘ g)
      (g := (K a b).companion mf.tight ×ₘ (K b c).companion mg.tight)
      (mf.iso.hom ×ₘ mg.iso.hom)) mh.iso.hom)
    (hG := BifunctorCompanions.isCanonical_map₂ (T := comp a b d) mf.iso.inv
      ((comp b c d).map₂ (g := g ×ₘ h)
        (f := (K b c).companion mg.tight ×ₘ (K c d).companion mh.tight)
        (mg.iso.inv ×ₘ mh.iso.inv)))
    (hcell := M.assoc_canonical mf.tight mg.tight mh.tight)

end Canonical

/-- The comparison of the two sides of a pentagon. -/
def pentagonIso (A : Hom a b) (B : Hom b c) (D : Hom c d) (E : Hom d e) :
    compHom comp (assocApp M.associator A B D) (𝟙 E) ≫
        assocApp M.associator A (compObj comp B D) E ≫
        compHom comp (𝟙 A) (assocApp M.associator B D E) ≅
      assocApp M.associator (compObj comp A B) D E ≫
        assocApp M.associator A B (compObj comp D E) :=
  (K a e).comparison _ _ (M.pentagon_app A B D E)

/-- The comparison of the two sides of a pentagon is canonical. -/
instance isCanonical_pentagonIso (A : Hom a b) (B : Hom b c) (D : Hom c d) (E : Hom d e) :
    (K a e).IsCanonical (M.pentagonIso A B D E).hom :=
  Companions.isCanonical_comparison (K a e) _ _ (M.pentagon_app A B D E)

section Squares

variable {A A' : Hom a b} {B B' : Hom b c} {D D' : Hom c d} {E E' : Hom d e}

omit M in
/-- Composites of squares are squares. -/
theorem isSquare_compNat {p q p' q' : Hom a b} {r s r' s' : Hom b c} {u : p ⟶ p'} {u' : q ⟶ q'}
    {x : p ⟶ q} {x' : p' ⟶ q'} {v : r ⟶ r'} {v' : s ⟶ s'} {y : r ⟶ s} {y' : r' ⟶ s'}
    {mx : (K a b).Marked x} {mx' : (K a b).Marked x'} {my : (K b c).Marked y}
    {my' : (K b c).Marked y'} {σ : u ≫ x' ≅ x ≫ u'} {τ : v ≫ y' ≅ y ≫ v'} {m : (K a b).Core u u'}
    {n : (K b c).Core v v'} (hσ : (K a b).IsSquare σ m) (hτ : (K b c).IsSquare τ n) :
    (K a c).IsSquare (compNat comp σ τ) ((P a b c).core m n) :=
  BifunctorCompanions.isSquare hσ hτ

/-- The naturality square of the associator is a square. -/
theorem isSquare_assocNat (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    (K a d).IsSquare (assocNat M.associator f g h)
      ((M.assoc a b c d).core ((f ×ₘ g) ×ₘ h)) :=
  (K a d).isSquare_cell ((M.assoc a b c d).isOver _)

end Squares

/-- The pentagonator is a modification. -/
theorem pentagonIso_naturality {A A' : Hom a b} {B B' : Hom b c} {D D' : Hom c d} {E E' : Hom d e}
    (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : E ⟶ E') :
    compHom comp (compHom comp (compHom comp f g) h) k ◁ (M.pentagonIso A' B' D' E').hom ≫
        (AlgebraicTricategory.pasteNat (assocNat M.associator (compHom comp f g) h k)
          (assocNat M.associator f g (compHom comp h k))).hom =
      (AlgebraicTricategory.pasteNat
          (compNat comp (assocNat M.associator f g h) (AlgebraicTricategory.idNat k))
          (AlgebraicTricategory.pasteNat (assocNat M.associator f (compHom comp g h) k)
            (compNat comp (AlgebraicTricategory.idNat f) (assocNat M.associator g h k)))).hom ≫
        (M.pentagonIso A B D E).hom ▷ compHom comp f (compHom comp g (compHom comp h k)) := by
  have hs := (isSquare_compNat (M.isSquare_assocNat f g h) ((K d e).isSquare_idNat k)).paste
    ((M.isSquare_assocNat f (compHom comp g h) k).paste
      (isSquare_compNat ((K a b).isSquare_idNat f) (M.isSquare_assocNat g h k)))
  have ht := (M.isSquare_assocNat (compHom comp f g) h k).paste
    (M.isSquare_assocNat f g (compHom comp h k))
  exact (hs.congr (M.pentagon_core f g h k)).modification ht (M.pentagonIso A B D E).hom
    (M.pentagonIso A' B' D' E').hom

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The axiom on composites of five. -/
theorem associahedron : Associahedron (comp := comp) (associator := M.associator)
    M.pentagonIso := by
  intro a b c d e o A B D E F
  simp only [compIso3]
  exact Companions.IsCanonical.eq (K := K a o) _ _

end AssociatorCompanions

end StatementNotions
