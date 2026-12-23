import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SeenAtFields
import Canon.Lemmas.MainEquivalence.Truncation.FiniteTypePoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases

/-!
# Fibre products over an open part of the base

An object on a fibre product over an open part of the base is zero if it vanishes at all points over
fields, when the points of the whole fibre product come from algebras of finite type.

## Main results

* `MainEquivalence.isSeenAtFields_restrictPoints`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductSnd restrictPointsι)

namespace MainEquivalence

/-- **Fibre products over an open part of the base are seen at fields**, if the pairs over reduced
algebras come from algebras of finite type. -/
theorem isSeenAtFields_restrictPoints {k : Type u} [Field k] [CharZero k]
    {W V Q : ClassicalPrestack k} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory} {T : ObjectProperty Q.obj}
    {hT : ∀ {x y : Q.obj}, (x ⟶ y) → T x → T y} (hP : ∀ x : (fiberProduct b h).obj,
      IsReduced ((fiberProduct b h).p.obj x) → ∃ y : (fiberProduct b h).obj,
        Nonempty (y ⟶ x) ∧ Algebra.FiniteType k ((fiberProduct b h).p.obj y))
    (hO : Q.IsOpenPart T) :
    IsSeenAtFields (fiberProduct b ((restrictPointsι Q T hT).comp h)) := by
  refine isSeenAtFields_of_exists_hom fun x hx => ?_
  obtain ⟨y, ⟨m⟩, hy⟩ := hP ⟨x.fst, x.snd.obj, x.iso, x.isHomLift⟩ hx
  obtain ⟨z, hz, hz', ⟨n⟩⟩ := (hO.inverseImage (fiberProductSnd b h)).exists_finiteType m
    x.snd.property
  exact ⟨⟨z.fst, ⟨z.snd, hz⟩, z.iso, z.isHomLift⟩, ⟨⟨n.fst, ObjectProperty.homMk n.snd, n.w⟩⟩, hz'⟩

end MainEquivalence

end
