import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.StackSplit.Transformation

/-!
# The parts of the Picard stack of one degree split

If `W` represents the degree `d` part of the rigidified Picard functor of `(X, x)`, then the
stack of line bundles of degree `d` on the fibres is the product of `W` and the classifying stack
of `𝔾ₘ`, a line bundle going to the point of its class and to its restriction along `x`.

## Main definitions

* `AlgebraicGeometry.picardDegreeStack X d`, the stack of line bundles of fibre degree `d`.
* `AlgebraicGeometry.degreeSplitTrans`, its splitting.

## Main results

* `AlgebraicGeometry.isEquivalence_degreeSplitTrans_app`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {B : Scheme.{u}} (X : Over B)

/-- Degree `d` on the fibres, as a property of the points of the Picard stack. -/
def picardDegreeProperty (d : ℤ) : (picardStack X).ObjectProperty :=
  ⟨fun c L => HasFibreDegree (X := X) (S := c.as.unop) L.of.obj d⟩

instance (d : ℤ) : (picardDegreeProperty X d).IsClosedUnderMapObj where
  map_obj h f := h.pullback f.as.unop

/-- The stack of line bundles of degree `d` on the fibres. -/
def picardDegreeStack (d : ℤ) : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (picardDegreeProperty X d).fullsubcategory

/-- The inclusion of the stack of line bundles of one degree in the Picard stack. -/
def picardDegreeStackι (d : ℤ) :
    Pseudofunctor.StrongTrans (picardDegreeStack X d) (picardStack X) :=
  (picardDegreeProperty X d).ι

variable {X} (x : 𝟙_ (Over B) ⟶ X)
  (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))
  {d : ℤ} {W : Over B} (r : (picardDegreeFunctor x d).RepresentableBy W)

/-- The point of `W` of a line bundle of degree `d`. -/
def degreeClassPoint (c : (Over B)ᵒᵖ) (L : (picardDegreeStack X d).obj ⟨c⟩) :
    (yoneda.obj W).obj c :=
  r.homEquiv.symm
    ⟨classOf x hS L.obj.of, (exists_hasFibreDegree_classOf_iff x hS L.obj.of d).2 L.property⟩

lemma degreeClassPoint_eq_of_hom (c : (Over B)ᵒᵖ) {L L' : (picardDegreeStack X d).obj ⟨c⟩}
    (φ : L ⟶ L') : degreeClassPoint x hS r c L = degreeClassPoint x hS r c L' :=
  congrArg r.homEquiv.symm (Subtype.ext ((classOf_eq_classOf_iff x hS L.obj.of L'.obj.of).2
    (.of_iso ((ObjectProperty.ι _).mapIso φ.hom.iso))))

lemma degreeClassPoint_map {c c' : (Over B)ᵒᵖ} (f : c ⟶ c')
    (L : (picardDegreeStack X d).obj ⟨c⟩) :
    degreeClassPoint x hS r c' (((picardDegreeStack X d).map f.toLoc).toFunctor.obj L) =
      (yoneda.obj W).map f (degreeClassPoint x hS r c L) := by
  refine r.homEquiv.injective ?_
  change r.homEquiv (r.homEquiv.symm _) = r.homEquiv (f.unop ≫ r.homEquiv.symm _)
  rw [r.homEquiv_comp]
  refine (r.homEquiv.apply_symm_apply _).trans (Eq.trans ?_
    (congrArg ((picardDegreeFunctor x d).map f.unop.op) (r.homEquiv.apply_symm_apply _)).symm)
  exact Subtype.ext (classOf_pullback x hS f.unop L.obj.of)

/-- The splitting of the stack of line bundles of one degree. -/
def degreeSplitTrans : Pseudofunctor.StrongTrans (picardDegreeStack X d)
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm B)) :=
  Pseudofunctor.pointLift
    ((picardDegreeStackι X d).vcomp (lineBundleStackPullback (sectionAlongTrans x)))
    (degreeClassPoint x hS r) (degreeClassPoint_eq_of_hom x hS r) (degreeClassPoint_map x hS r)

/-- The stack of line bundles of one degree is the product of the scheme of their classes and
the classifying stack of `𝔾ₘ`. -/
theorem isEquivalence_degreeSplitTrans_app (c : LocallyDiscrete (Over B)ᵒᵖ) :
    ((degreeSplitTrans x hS r).app c).toFunctor.IsEquivalence where
  faithful := ⟨fun {L L'} {φ ψ} h => by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    refine (bijective_pullback_sectionAlong_map x hS L.obj.of.2 L'.obj.of.2
      (.of_iso ((ObjectProperty.ι _).mapIso φ.hom.iso))).1 ?_
    exact congrArg (fun t => t.2.iso.hom.hom) h⟩
  full := ⟨fun {L L'} t => by
    have hc : classOf x hS L.obj.of = classOf x hS L'.obj.of :=
      congrArg Subtype.val (r.homEquiv.symm.injective (Discrete.eq_of_hom t.1))
    obtain ⟨e, he⟩ := exists_iso_map_eq x hS L.obj.of.2 L'.obj.of.2
      ((classOf_eq_classOf_iff x hS L.obj.of L'.obj.of).1 hc)
      ((ObjectProperty.ι _).mapIso t.2.iso)
    refine ⟨ObjectProperty.homMk ⟨ObjectProperty.isoMk _ e⟩, Prod.ext (Subsingleton.elim _ _) ?_⟩
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact he⟩
  essSurj := ⟨fun ⟨⟨a⟩, N⟩ => by
    obtain ⟨L, hL, ⟨e⟩⟩ := exists_lineBundle_classOf_eq x hS (r.homEquiv a).1 N.of
    have hd : HasFibreDegree L.1 d := (exists_hasFibreDegree_classOf_iff x hS L d).1
      (hL.symm ▸ (r.homEquiv a).2)
    refine ⟨⟨⟨L⟩, hd⟩,
      ⟨Iso.prod (Discrete.eqToIso ?_) (Core.isoMk (ObjectProperty.isoMk _ e))⟩⟩
    exact (congrArg r.homEquiv.symm (Subtype.ext hL)).trans (r.homEquiv.symm_apply_apply a)⟩

end SatakeTheory.RankOne.AlgebraicGeometry

end
