import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.PerfectTransfer

/-!
# Fibre products of perfect stacks

The fibre product of two maps of perfect Artin stacks is an Artin stack whose sheaves are those on
the fibre product of the path replacement of one map with the other.  So it is perfect once, on
the latter, pullback from the path replacement has a right adjoint preserving small colimits and
exterior products of dualisable sheaves detect zero objects (Ben-Zvi, Francis and Nadler,
Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.isPerfectArtinStack_fibreProduct_of_detection`: the reduction.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **A fibre product of perfect Artin stacks is perfect** once pushforward to the path
replacement preserves colimits and exterior products detect zero objects. -/
theorem isPerfectArtinStack_fibreProduct_of_detection
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y)
    (g : X₂ ⟶ Y) (hX₁ : IsPerfectArtinStack X₁) (hX₂ : IsPerfectArtinStack X₂)
    (hY : IsPerfectArtinStack Y)
    {hT₀ : Quasicategory (QCoh (Prestack.fibreProduct (pathReplacement.proj g) f) : SSet.{u + 1})}
    {hP₀ : Quasicategory (QCoh (pathReplacement g) : SSet.{u + 1})}
    {G : (⟨_, hT₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst (pathReplacement.proj g) f))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement g))))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X₁))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourPullback hq (fibreProduct.fst (pathReplacement.proj g) f)).obj (m i) ⊗
          (colourPullback hq (fibreProduct.snd (pathReplacement.proj g) f)).obj (n j) ⟶ Z)) →
          Limits.IsZero Z) :
    IsPerfectArtinStack (Prestack.fibreProduct f g) := by
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  have := hq.1.1
  have := quasicategory_moduleFamily k
  exact IsPerfectArtinStack.of_isEquivalence hq hsm hpres hst hmod hadj
    (fibreProduct.toFibreProductProj f g) (isArtinStack_fibreProduct f g hX₁.1 hX₂.1 hY.1)
    (qcoh_perfect_of_projections hq hsm hpres hst hmod hadj _ _
      (pathReplacement.isPerfectArtinStack hq hsm hpres hst hmod hadj g hX₂ hY) hX₁ adj hG hdet)
    (fibreProduct.isEquivalence_underlyingPullback_toFibreProductProj f g)

end SatakeTheory.RankOne.DerivedGeometry.Prestack
