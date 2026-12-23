import Canon.Lemmas.MainEquivalence.Iwasawa.ReductionExtension
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Parabolic.LeviFamilies
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Modifications of bundles induced from a parabolic subgroup

Let `P` be a parabolic subgroup of a connected reductive group `G` and `T` a bundle under `P` on a
curve times an affine base.  Over a domain every modification of the bundle under `G` of `T` comes
from a modification of `T`, after an extension of the domain.

## Main results

* `MainEquivalence.exists_isPush_of_comp_eq`: modifications from reductions near the points.
* `MainEquivalence.exists_isPush_inducedModification`: modifications of the parabolic bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]

section Reductions

variable {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  (r : L →ₐc[k] H) [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f')

/-- The maps to the induced torsor on the punctured discs commute with changes of parameters. -/
theorem puncturedChange_comp_puncturedAlong :
    (puncturedChange x P hg).toAlgHom.comp (puncturedAlong r x P f).toAlgHom =
      (puncturedAlong r x P f').toAlgHom.comp (puncturedChange x _ hg).toAlgHom := by
  refine (puncturedRestriction x _ f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
      puncturedAlong_point, puncturedChange_point, puncturedAlong_point, ← Category.assoc,
      puncturedChange_point]
  · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]

/-- **Modifications of an induced bundle from reductions near the points.** -/
theorem exists_isPush_of_comp_eq [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
    {V : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {off : MapOver (graphsComplementι (paramTuple x f))
      ((inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P).pullback (offToBase x f)) V}
    {v : AffineRestriction V (discι (paramTuple x f))} {φ} (hφ : IsAffineModel off v φ)
    {Q : AffineTorsor k H (discRing (paramTuple x f'))}
    (p : HomAlong r (discHom (paramTuple_comp hg)) v.torsor Q)
    {q : AffineTorsor.Hom (IsScalarTower.toAlgHom k _ _) Q (puncturedTorsor x P f')}
    (h : q.toAlgHom.comp p.toAlgHom = (puncturedAlong r x P f').toAlgHom.comp
      ((puncturedChange x _ hg).toAlgHom.comp φ.toAlgHom)) :
    ∃ m : Modification B x P, Modification.IsPush g ⟨f, V, off⟩
      (inducedModification (algHomEquivSpec (r : L →ₐ[k] H)) m) := by
  obtain ⟨N, o, e, he, hq⟩ := Modification.exists_of_affineTorsor f' Q q
  obtain ⟨v'⟩ := exists_affineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
    (discι (paramTuple x f'))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o) v'
  obtain ⟨p', hp'⟩ : ∃ p' : HomAlong r (AlgHom.id k _) v'.torsor Q,
      algHomEquivSpec p'.toAlgHom ≫ v'.point = (⟨Q, e, he⟩ : AffineRestriction N _).point ≫
        toInducedAlong _ N :=
    exists_homAlong_point (alongInduced r N) v' ⟨Q, e, he⟩
  obtain ⟨a, ha, -⟩ := p'.existsUnique_comp_eq p
  have h2 : q.toAlgHom.comp p'.toAlgHom = (puncturedAlong r x P f').toAlgHom.comp ψ.toAlgHom :=
    comp_eq_of_isAffineModel r hq hψ hp'
  have h1 : ψ.toAlgHom.comp a.toAlgHom = (puncturedChange x _ hg).toAlgHom.comp φ.toAlgHom := by
    refine (puncturedAlong r x P f').toAlgHom_eq_of_comp_eq
      (p := homAlongId (ψ.comp a (χ := (IsScalarTower.toAlgHom k (discRing (paramTuple x f'))
        (puncturedRing (paramTuple x f'))).comp (discHom (paramTuple_comp hg))) fun _ ↦ rfl))
      (q := homAlongId ((puncturedChange x _ hg).comp φ
        (χ := (puncturedHom (paramTuple_comp hg)).comp (IsScalarTower.toAlgHom k _ _))
        fun _ ↦ rfl)) ?_
    change (puncturedAlong r x P f').toAlgHom.comp (ψ.toAlgHom.comp a.toAlgHom) =
      (puncturedAlong r x P f').toAlgHom.comp _
    rw [← AlgHom.comp_assoc, ← h2, AlgHom.comp_assoc, ha, h]
    rfl
  exact ⟨⟨f', N, o⟩, Modification.isPush_of_hom (M := ⟨f, V, off⟩)
    (M' := ⟨f', _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o⟩) hg hφ hψ a
      (DFunLike.congr_fun h1)⟩

end Reductions

/-- **Modifications of a bundle induced from a parabolic subgroup** come from modifications of the
bundle under this subgroup, over a larger domain. -/
theorem exists_isPush_inducedModification [CharZero k] {H Y : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Y] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] (hH : IsReductive k H) {B : BorelTorus k H Y} {l : Y →+ ℤ}
    (hl : B.IsDominant l) {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {T : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {D : Type u} [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    (g : Modification D x (inducedAlong (parabolicInclusion (innerAction B.torus) l) T)) :
    ∃ (D' : Type u) (_ : CommRing D') (_ : IsDomain D') (_ : Algebra k D')
      (_ : Algebra.FiniteType k D') (f : D →ₐ[k] D') (_ : Function.Injective f)
      (m : Modification D' x T),
      g.IsPush f (inducedModification (parabolicInclusion (innerAction B.torus) l) m) := by
  let J := attractorIdeal (innerAction B.torus) l
  let r : H →ₐc[k] H ⧸ J := Bialgebra.Quotient.mkBialgHom J
  have : IsMonHom (algHomEquivSpec (r : H →ₐ[k] H ⧸ J)) := BorelTorus.isMonHom_algHomEquivSpec r
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have : Algebra.FinitePresentation k (H ⧸ J) := .of_finiteType.1 inferInstance
  suffices H : ∀ g : Modification D x (inducedAlong (algHomEquivSpec (r : H →ₐ[k] H ⧸ J)) T),
      ∃ (D' : Type u) (_ : CommRing D') (_ : IsDomain D') (_ : Algebra k D')
        (_ : Algebra.FiniteType k D') (f : D →ₐ[k] D') (_ : Function.Injective f)
        (m : Modification D' x T),
        g.IsPush f (inducedModification (algHomEquivSpec (r : H →ₐ[k] H ⧸ J)) m) from H g
  rintro ⟨f, V, off⟩
  obtain ⟨v⟩ := exists_affineRestriction V (discι (paramTuple x f))
  obtain ⟨φ, hφ⟩ := exists_isAffineModel off v
  obtain ⟨D', _, _, _, _, e, he, h⟩ := exists_homAlong_disc hH B hl (discToPunctured x T f)
    ((puncturedAlong r x T f).compHom φ (χ := IsScalarTower.toAlgHom k _ _) fun _ => rfl)
  obtain ⟨Q, p, q, hpq⟩ := h (paramTuple_comp rfl) (puncturedChange x T rfl)
  obtain ⟨m, hm⟩ := exists_isPush_of_comp_eq r (g := e) rfl hφ p (q := q) (hpq.trans (by
    rw [← AlgHom.comp_assoc, ← puncturedChange_comp_puncturedAlong, AlgHom.comp_assoc]
    rfl))
  exact ⟨D', _, ‹_›, _, ‹_›, e, he, m, hm⟩

end MainEquivalence
