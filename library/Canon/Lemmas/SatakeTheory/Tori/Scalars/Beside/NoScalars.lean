import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.MiddleOperation

/-!
# Operations without scalars

Without scalars nothing is new beside an operator, so the operations of scalars that stay, those of
scalars that become base colours, and the ones with both are the same.

## Main results

* `SatakeTheory.arrow_middleToColours`, `SatakeTheory.arrow_middleToLabel`: without scalars the maps of
  these operations are identities.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- A map of operations is an identity when both of its parts are. -/
lemma arrow_operation_eq_id {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ ρ' : Operation π}
    {f : ρ ⟶ ρ'} (hpre : Arrow.mk f.pre = Arrow.mk (𝟙 ρ'.src))
    (hpost : Arrow.mk f.post = Arrow.mk (𝟙 ρ.tgt)) : Arrow.mk f = Arrow.mk (𝟙 ρ) := by
  obtain ⟨a, z, w, r⟩ := ρ
  obtain ⟨b, z', g, r'⟩ := ρ'
  obtain ⟨pre, post, fac, hr⟩ := f
  dsimp only at pre post fac hr hpre hpost
  obtain rfl : a = b := congrArg Arrow.leftFunc.obj hpre
  obtain rfl : z' = z := congrArg Arrow.leftFunc.obj hpost
  obtain rfl := Arrow.mk_injective _ _ hpre
  obtain rfl := Arrow.mk_injective _ _ hpost
  obtain rfl : g = w := by simpa using fac
  obtain rfl : r' = r := Option.some_injective _ ((congrFun (positionMap_id _ _) r').symm.trans hr)
  rfl

section

variable {X : HeckeActionOperad.{w}} (h : X.scalars = MarkedFin.of 0)

include h

lemma arrow_besideAdd (F : HeckeActionOperad.{w} ⥤ PlainOperator.{w}) :
    Arrow.mk ((besideAdd F).app X) = Arrow.mk (𝟙 ((beside F).obj X)) := by
  obtain ⟨p, s, n⟩ := X
  dsimp only at h
  subst h
  exact congrArg Arrow.mk (congrArg (withScalars (𝟙 (F.obj _).operator))
    (noScalar_unique (𝟙 _)).symm)

lemma arrow_asColours : Arrow.mk (asColours.map (dropped.app X)) =
    Arrow.mk (𝟙 (asColours.obj X)) :=
  (congrArg asColours.mapArrow.obj (arrow_besideAdd h dropScalars)).trans
    (congrArg Arrow.mk (asColours.map_id X))

lemma arrow_labelToBoth : Arrow.mk (labelToBoth.app X) =
    Arrow.mk (𝟙 (scalarsAndColours.obj X)) := by
  obtain ⟨p, s, n⟩ := X
  dsimp only at h
  subst h
  have e : dropped.app (⟨p, MarkedFin.of 0, n⟩ : HeckeActionOperad.{w}) = 𝟙 _ :=
    Arrow.mk_injective _ _ (arrow_besideAdd rfl dropScalars)
  refine congrArg Arrow.mk ?_
  exact (congrArg (fun g => withScalars (asColours.map g) (𝟙 (MarkedFin.of 0))) e).trans
    (congrArg (withScalars · (𝟙 (MarkedFin.of 0))) (asColours.map_id _))

end

variable {κ : ColourScalarOperation.{u}} (h : κ.src.scalars = MarkedFin.of 0)
  (h' : κ.tgt.scalars = MarkedFin.of 0)

include h h'

/-- Without scalars the operation whose scalars are colours is the middle one. -/
theorem arrow_middleToColours :
    Arrow.mk (middleToColours.app κ) = Arrow.mk (𝟙 (middleOperation.obj κ)) :=
  arrow_operation_eq_id (arrow_asColours h) (arrow_besideAdd h' scalarsAsColours)

/-- Without scalars the operation with a further label is the middle one. -/
theorem arrow_middleToLabel (hκ : κ.IsNoScalar) :
    Arrow.mk (ColourScalarOperation.middleToLabel hκ) = Arrow.mk (𝟙 (middleOperation.obj κ)) :=
  arrow_operation_eq_id (arrow_besideAdd h _) (arrow_labelToBoth h')

end SatakeTheory
