import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.PointHomotopy

/-!
# Sheaves on the local systems of a parabolic subgroup and of its Levi subgroup

The Levi subgroup `M` of a parabolic subgroup `P` is a subgroup and a quotient of it.  So sheaves on
the `M`-local systems are those of their inverse images on the `P`-local systems that are reduced to
`M` at a point.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_inverseImage_iso`: homotopic maps.
* `MainEquivalence.ParabolicStack.nonempty_inverseImage_ofLevi`,
  `MainEquivalence.ParabolicStack.nonempty_inverseImage_toReducedSystems`: the two composites.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Homotopic maps have isomorphic inverse images.** -/
theorem SatakeTheory.MainEquivalence.nonempty_inverseImage_iso {U V : Prestack k} {f g : U ⟶ V}
    (h : AreNaturallyEquivalentOver V.proj (Hom.points f) (Hom.points g)) :
    Nonempty (inverseImage f ≅ inverseImage g) :=
  have ⟨_, _, h₀, h₁, hh, _⟩ := h
  nonempty_iso_sheafPullback
    (hh.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (Hom.points_proj f))) h₀ h₁

namespace MainEquivalence

variable {X : Over (Spec (CommRingCat.of k))} {H A B : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} (D : ParabolicStack π ι ρ η ηM)
  (x : point k ⟶ schemeDeRham X)

namespace ParabolicStack

variable (X) in
/-- The Levi subgroup is a quotient of the parabolic subgroup. -/
theorem nonempty_inverseImage_ofLevi (hM : IsClassifyingStack k B ηM)
    (h : ι.comp ρ = BialgHom.id k B) :
    Nonempty (inverseImage (localSystemsMap X D.toLevi) ⋙
      inverseImage (localSystemsMap X D.ofLevi) ≅ 𝟭 _) := by
  have h' := Tori.isInducedClassifyingMap_comp D.isInduced_ofLevi D.isInduced_toLevi
  rw [h] at h'
  obtain ⟨i⟩ := nonempty_inverseImage_iso (areNaturallyEquivalentOver_localSystemsMap X
    (Tori.areNaturallyEquivalentOver_of_induced hM hM h' (isInducedClassifyingMap_id ηM)))
  rw [localSystemsMap_id, localSystemsMap_comp] at i
  exact ⟨eqToIso (sheafPullback_comp _ _).symm ≪≫ i ≪≫ eqToIso (sheafPullback_id _)⟩

/-- From the local systems of the Levi subgroup to the reduced ones, and back. -/
theorem nonempty_inverseImage_toReducedSystems (hM : IsClassifyingStack k B ηM)
    (h : ι.comp ρ = BialgHom.id k B) :
    Nonempty (inverseImage (D.toLeviSystems X x) ⋙
      inverseImage (toReducedSystems x D.ofLevi) ≅ 𝟭 _) := by
  obtain ⟨e⟩ := D.nonempty_inverseImage_ofLevi X hM h
  have h' : toReducedSystems x D.ofLevi ≫ D.toLeviSystems X x =
      localSystemsMap X D.ofLevi ≫ localSystemsMap X D.toLevi :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (fibreProduct.lift_fst _ _ _))
  exact ⟨eqToIso ((sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback h').trans
    (sheafPullback_comp _ _))) ≪≫ e⟩

omit [CharZero k] in
/-- From the local systems of the Levi subgroup to those of the group. -/
theorem toReducedSystems_comp_toWholeSystems :
    toReducedSystems x D.ofLevi ≫ D.toWholeSystems X x =
      localSystemsMap X (D.ofLevi ≫ D.toWhole) :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (fibreProduct.lift_fst _ _ _))).trans
    (localSystemsMap_comp X _ _).symm

end ParabolicStack

end MainEquivalence

end
