import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedDirectImage
import Canon.Lemmas.MainEquivalence.Coefficients.TwistSums

/-!
# The calculus of twists

Twists of complexes of modules over the operators by exponentials of functions commute with direct
images, and the twist by a sum is the composite. So a twisted direct image can be computed in two
steps, and if a family of points contains another one up to a change of coordinates, twisted direct
images along the second are summands of those along the first.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exponentialTwistAdd`: sums.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_retract_coefficient`: two families of points.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.SmoothCrystals (twist twistAdd)

/-- If a left adjoint has a left inverse that is a left adjoint, every object is a retract of its
image under the monad. -/
theorem CategoryTheory.Adjunction.nonempty_retract_of_leftInverse {C D : Type*} [Category* C]
    [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {L' : D ⥤ C} {R' : C ⥤ D} (adj' : L' ⊣ R')
    (e : L ⋙ L' ≅ 𝟭 C) (X : C) : Nonempty (Retract X (R.obj (L.obj X))) := by
  have : (L ⋙ L').Full := Functor.Full.of_iso e.symm
  have : (L ⋙ L').Faithful := Functor.Faithful.of_iso e.symm
  let η := (adj.comp adj').unit.app X
  have h : adj.unit.app X ≫ R.map (adj'.unit.app (L.obj X)) = η := by simp [η]
  exact ⟨⟨adj.unit.app X, R.map (adj'.unit.app (L.obj X)) ≫ inv η, by rw [← Category.assoc, h,
    IsIso.hom_inv_id]⟩⟩

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]

/-- The twist by a sum is the composite of the twists. -/
def exponentialTwistAdd (ψ ψ' : A) :
    exponentialTwist (k := k) ψ ⋙ exponentialTwist ψ' ≅ exponentialTwist (ψ + ψ') :=
  (Functor.mapDerivedComp (twist (k := k) ψ) (twist ψ')).symm ≪≫ NatIso.mapDerived (twistAdd ψ ψ')

variable [Algebra.Smooth k B] {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]

/-- **Two families of points**: let `φ` and `π` be two maps from `A` to an algebra over `A` that
agree on `S`, with `φ` injective up to a left inverse. Then a direct image from `A` to `S` is a
summand of one from the larger family. -/
theorem nonempty_retract_directImage (f : S →ₐ[k] A) {π φ : A →ₐ[k] B} (h : φ.comp f = π.comp f)
    {ε : B →ₐ[k] A} (hε : ε.comp φ = AlgHom.id k A) {ψ : A} {χ : B} (hψ : φ ψ = χ + π ψ)
    (M : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) :
    Nonempty (Retract ((exponentialTwist ψ ⋙ directImage f).obj M)
      ((derivedPullback φ ⋙ exponentialTwist χ ⋙ directImage π ⋙ exponentialTwist ψ ⋙
        directImage f).obj M)) := by
  obtain ⟨e⟩ := (isInverseImageAlong_derivedPullback φ).nonempty_comp_iso hε.symm
    (isInverseImageAlong_derivedPullback ε) (isInverseImageAlong_derivedPullback _)
  obtain ⟨e'⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso
  obtain ⟨r⟩ := (directImageAdjunction φ).nonempty_retract_of_leftInverse (directImageAdjunction ε)
    (e ≪≫ e') ((exponentialTwist ψ).obj M)
  obtain ⟨a⟩ := nonempty_exponentialTwist_comp_derivedPullback φ ψ
  obtain ⟨b⟩ := nonempty_exponentialTwist_directImage π ψ
  let i : exponentialTwist (φ ψ) ⋙ directImage φ ⋙ directImage f ≅
      exponentialTwist χ ⋙ directImage π ⋙ exponentialTwist ψ ⋙ directImage f :=
    Functor.isoWhiskerLeft (exponentialTwist (φ ψ)) (directImageComp f φ).symm ≪≫
      eqToIso (by rw [hψ, h]) ≪≫
      Functor.isoWhiskerRight (exponentialTwistAdd χ (π ψ)).symm (directImage (π.comp f)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (exponentialTwist χ)
        (Functor.isoWhiskerLeft (exponentialTwist (π ψ)) (directImageComp f π) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b (directImage f) ≪≫
          Functor.associator _ _ _)
  let j : exponentialTwist ψ ⋙ derivedPullback φ ⋙ directImage φ ⋙ directImage f ≅
      derivedPullback φ ⋙ exponentialTwist χ ⋙ directImage π ⋙ exponentialTwist ψ ⋙
        directImage f :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a (directImage φ ⋙ directImage f) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (derivedPullback φ) i
  have r' := r.map (directImage f)
  exact ⟨r'.trans (.ofIso (j.app M))⟩

/-- **Coefficients at two families of points**: let a point `w'` of a prestack lie over a point `w`
by a map `g`, and let `π` be another map of the algebras. If `g` has a left inverse, a coefficient
at `w` is a summand of a direct image of a coefficient at `w'`. -/
theorem nonempty_retract_coefficient {X : ClassicalPrestack k} {w w' : X.obj}
    [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w')
    (f : S →ₐ[k] X.p.obj w) {π : X.p.obj w →ₐ[k] X.p.obj w'}
    (h : (X.p.map g).hom.comp f = π.comp f) {ε : X.p.obj w' →ₐ[k] X.p.obj w}
    (hε : ε.comp (X.p.map g).hom = AlgHom.id k _) {ψ : X.p.obj w} {χ : X.p.obj w'}
    (hψ : (X.p.map g).hom ψ = χ + π ψ)
    (F : StableHomotopy (Prestack.isStableCategory_qcoh X.deRham)) :
    Nonempty (Retract ((coefficient w f ψ).obj F)
      ((exponentialTwist ψ ⋙ directImage f).obj ((coefficient w' π χ).obj F))) := by
  obtain ⟨e⟩ := nonempty_chartComplex_iso g
  obtain ⟨r⟩ := nonempty_retract_directImage f h hε hψ ((chartComplex w).obj F)
  exact ⟨r.trans (.ofIso ((exponentialTwist χ ⋙ directImage π ⋙ exponentialTwist ψ ⋙
    directImage f).mapIso (e.app F)))⟩

end SatakeTheory.CoarseFunctor.Joint

end
