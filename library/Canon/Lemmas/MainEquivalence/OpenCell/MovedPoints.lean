import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Cocycle
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# Points of a torsor moved by points of the group

The points of an affine group with values in an algebra act on the points of its torsors, simply
transitively on those over a given point of the base.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.moved`: the action.
* `AlgebraicGeometry.SchemeTorsor.exists_moved_eq`: it is transitive.
* `AlgebraicGeometry.SchemeTorsor.moved_comp`: maps of torsors along a map of groups.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra
open PositiveGradedBialgebra (pointHom)
open PositiveGradedBialgebra.Generators (specPointsEquiv specPointsEquiv_comp)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) {A B : Type u} [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B]

/-- A point of a torsor moved by a point of the group. -/
def moved (x : overSpec (k := CommRingCat.of k) A ⟶ E.tot) (g : Points k H A) :
    overSpec (k := CommRingCat.of k) A ⟶ E.tot :=
  lift x (specPointsEquiv A g) ≫ E.act

variable {E} {x y : overSpec (k := CommRingCat.of k) A ⟶ E.tot}

/-- Moving by a product. -/
theorem moved_mul (g g' : Points k H A) : E.moved x (g * g') = E.moved (E.moved x g) g' := by
  rw [moved, map_mul, E.action.act_mul]
  rfl

/-- Moving is natural. -/
theorem comp_moved (f : A →ₐ[k] B) (g : Points k H A) :
    overSpecMap (k := CommRingCat.of k) f ≫ E.moved x g =
      E.moved (overSpecMap f ≫ x) (pointsMap k H f g) := by
  rw [moved, comp_lift_assoc, specPointsEquiv_comp]
  rfl

/-- Moving keeps the point of the base. -/
theorem moved_proj (g : Points k H A) : E.moved x g ≫ E.proj = x ≫ E.proj := by
  rw [moved, Category.assoc, E.act_proj, lift_fst_assoc]

/-- Two points over the same point of the base differ by a point of the group. -/
theorem exists_moved_eq (h : x ≫ E.proj = y ≫ E.proj) : ∃ g : Points k H A, E.moved x g = y := by
  obtain ⟨g, hg⟩ := E.exists_lift_comp_act_eq h
  exact ⟨(specPointsEquiv A).symm g, by rw [moved, MulEquiv.apply_symm_apply, hg]⟩

/-- The point of the group is unique. -/
theorem moved_injective {g g' : Points k H A} (h : E.moved x g = E.moved x g') : g = g' :=
  (specPointsEquiv A).injective (E.eq_of_lift_comp_act_eq h)

variable {L : Type u} [CommRing L] [HopfAlgebra k L]

/-- A map of groups, on points of the spectra. -/
theorem specPointsEquiv_comap (π : H →ₐc[k] L) (m : Points k L A) :
    specPointsEquiv A m ≫ algHomEquivSpec (π : H →ₐ[k] L) =
      specPointsEquiv A (Points.comap π m) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map (CommRingCat.ofHom (pointHom m).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (π : H →ₐ[k] L).toRingHom) =
      Spec.map (CommRingCat.ofHom ((pointHom m).comp (π : H →ₐ[k] L)).toRingHom)
  rw [← Spec.map_comp]
  rfl

/-- A map of torsors along a map of groups, on moved points. -/
theorem moved_comp {π : H →ₐc[k] L} {Y' : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y'} {r : Q.tot ⟶ E.tot}
    (hr : Q.act ≫ r =
      lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (x : overSpec (k := CommRingCat.of k) A ⟶ Q.tot) (m : Points k L A) :
    Q.moved x m ≫ r = E.moved (x ≫ r) (Points.comap π m) := by
  rw [moved, Category.assoc, hr, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    specPointsEquiv_comap]
  rfl

end AlgebraicGeometry.SchemeTorsor

end
