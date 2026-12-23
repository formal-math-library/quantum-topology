import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.StatementNotions.WebsterWilliamson.Charts.HalfTwist
import Canon.StatementNotions.WebsterWilliamson.UnitTwist

/-!
# Twists of Weil sheaves on charts

A twist of a sheaf on the charts gives the twist of the projective system of the sheaf.

## Main definitions

* `WebsterWilliamson.toSystemTwistIso`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (u : Rˣ)

theorem unitTwist_map_chartMap (M : WeilSheaf S F R) {p q : LisseEtale S F} {m n : ℕ} (f : p ⟶ q)
    (h : m ≤ n) :
    ((unitTwist S F u).obj M).obj.map (chartMap f h).op = M.obj.map (chartMap f h).op :=
  (congrArg (· • _) (zpow_zero u)).trans (one_smul _ _)

theorem unitTwist_map_chartConj (M : WeilSheaf S F R) (p : LisseEtale S F) (m : ℕ) :
    ((unitTwist S F u).obj M).obj.map (p.chartConj m).op = u • M.obj.map (p.chartConj m).op :=
  congrArg (· • _) (zpow_one u)

/-- The projective system of a twisted sheaf. -/
def levelSystemTwistIso (M : WeilSheaf S F R) :
    levelSystem ((unitTwist S F u).obj M) ≅ levelSystem M :=
  NatIso.ofComponents (fun i ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun p ↦ Iso.refl (M.obj.obj (op (p.unop.toChart i.unop))))
      fun {p q} f ↦ by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact unitTwist_map_chartMap u M f.unop le_rfl)) fun {i j} h ↦ by
          refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact unitTwist_map_chartMap u M (𝟙 p.unop) h.unop.le

/-- The twists of Weil sheaves, on charts and as projective systems. -/
def toSystemTwistIso :
    unitTwist S F u ⋙ toSystem S F R ≅ toSystem S F R ⋙ Weil.unitTwist S F u :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (levelSystemTwistIso u M) (NatTrans.ext (funext fun i ↦ ObjectProperty.hom_ext _ (NatTrans.ext
      (funext fun p ↦ by
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact (unitTwist_map_chartConj u M p.unop i.unop).symm)))))) fun {M N} φ ↦ by
          refine ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (NatTrans.ext (funext fun i ↦
            ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_)))))
          exact (Category.comp_id _).trans (Category.id_comp _).symm

end WebsterWilliamson
