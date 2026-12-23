import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# Classifying stacks of parabolic subgroups

Let `l` be a one-parameter group of a torus in an affine group `G`, `P` its attractor and `M` the
subgroup of its fixed points.  The classifying stack of `P` lies between those of `G` and `M`.

## Main definitions

* `MainEquivalence.IsLeviDatum φ l π ι ρ ζ`: the subgroups `M ⊆ P ⊆ G` and the quotient `P → M`.
* `MainEquivalence.ParabolicStack π ι ρ η ηM`: a classifying stack of `P` with its maps.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack SatakeTheory.Parabolic

noncomputable section

namespace MainEquivalence

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- `A` and `B` are the functions on the attractor `P` of the one-parameter group `l` and on the
subgroup `M` of its fixed points: `π` and `ι` are the inclusions of `P` in the group and of `M` in
`P`, `ρ` is the quotient `P → M`, and `ζ` is `l` as a one-parameter group of `M`. -/
structure IsLeviDatum (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) (π : H →ₐc[k] A)
    (ι : A →ₐc[k] B) (ρ : B →ₐc[k] A) (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ) : Prop where
  surjective : Function.Surjective π
  ker_eq : RingHom.ker π = attractorIdeal (innerAction φ) l
  ker_comp_eq : RingHom.ker (ι.comp π) = fixedIdeal (innerAction φ) l
  comp_eq : ι.comp ρ = BialgHom.id k B
  comp_comp_eq : ζ.comp (ι.comp π) = (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ

/-- A classifying stack of a parabolic subgroup between those of the group and of a Levi subgroup,
with the maps of the inclusions `π`, `ι` and of the quotient `ρ`. -/
structure ParabolicStack (π : H →ₐc[k] A) (ι : A →ₐc[k] B) (ρ : B →ₐc[k] A) {BG BM : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj) (ηM : classifyingPoints k B ⟶ BM.obj) where
  /-- The classifying stack. -/
  stack : Prestack k
  /-- Its map from the classifying prestack. -/
  toStack : classifyingPoints k A ⟶ stack.obj
  isClassifyingStack : IsClassifyingStack k A toStack
  /-- The map to the classifying stack of the group. -/
  toWhole : stack ⟶ BG
  isInduced_toWhole : IsInducedClassifyingMap π toStack η toWhole
  /-- The map from the classifying stack of the Levi subgroup. -/
  ofLevi : BM ⟶ stack
  isInduced_ofLevi : IsInducedClassifyingMap ι ηM toStack ofLevi
  /-- The map to the classifying stack of the Levi subgroup. -/
  toLevi : stack ⟶ BM
  isInduced_toLevi : IsInducedClassifyingMap ρ toStack ηM toLevi

end MainEquivalence

end
