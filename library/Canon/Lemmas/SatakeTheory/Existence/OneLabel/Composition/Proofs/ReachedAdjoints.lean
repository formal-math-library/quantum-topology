import Canon.Lemmas.DerivedGeometry.IndProper.FunctorUnionSheaves
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose

/-!
# Universal left adjoints and points reached smooth locally

Let a fully faithful morphism of prestacks in groupoids reach the points of its target over reduced
algebras smooth locally.  Then universal left adjoints for crystals along maps out of the target
give such along the composites.

## Main results

* `SatakeTheory.isEquivalence_sheafPullback_mapLeft_restrictPointsι`: sheaves on base changes.
* `SatakeTheory.isUniversallyLeftAdjointable_deRhamMap_comp_of_reached`.
-/

universe u

open CategoryTheory Limits CartesianMonoidalCategory SSet Simplicial MonoidalCategory InfinityCat
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (deRhamMap_comp')
open DerivedGeometry.Prestack (dgPointsMap dgPoints sheafPullback fibreProduct
  IsUniversallyLeftAdjointable)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Z V : ClassicalPrestack k}

section Restrict

variable {P : ObjectProperty X.obj} (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b)
  (h : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (y : X.obj) (m : x ⟶ y), P y ∧ (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include h

/-- **Sheaves on base changes are those on the points with a property** that the points over reduced
algebras have smooth locally. -/
theorem isEquivalence_sheafPullback_mapLeft_restrictPointsι {W T : Prestack k} {g : X.deRham ⟶ W}
    {f : (restrictPoints X P hP).deRham ⟶ W} (t : T ⟶ W)
    (hf : deRhamMap (restrictPointsι X P hP) ≫ g = f) :
    (sheafPullback (fibreProduct.mapLeft (g := t) (deRhamMap (restrictPointsι X P hP))
      hf)).IsEquivalence := by
  subst hf
  let i := deRhamMap (restrictPointsι X P hP)
  let p := fibreProduct.fst g t
  let j : fibreProduct (i ≫ g) t ⟶ fibreProduct g t := fibreProduct.mapLeft (g := t) i rfl
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have sq : IsPullback (dgPointsMap (fibreProduct.fst (i ≫ g) t)) (dgPointsMap j) (dgPointsMap i)
      (dgPointsMap p) :=
    Prestack.isPullback_dgPointsMap_of_points (fibreProduct.isPullback_fst_mapLeft i g t)
      (fibreProduct.mapLeft_fst i rfl).symm
  have : Mono (dgPointsMap j) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) sq
      (mono_dgPointsMap_restrictPointsι P @hP)
  have hrange : Subcomplex.range (dgPointsMap j) = InfinityCat.fullSubcomplex _
      {z | (dgPointsMap p).app _ z ∈ X.reachedPoints (fun a : {a : X.obj // P a} => a.1)} :=
    range_of_isPullback sq ((range_dgPointsMap_restrictPointsι P @hP).trans
      (congrArg _ (Set.ext fun y => ⟨fun hy => ⟨⟨_, hy⟩, ⟨𝟙 _⟩⟩, fun ⟨a, ⟨f⟩⟩ => hP f a.2⟩)))
  have hb : dgPoints.algebra (fibreProduct g t) ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) =
      dgPointsMap p ≫ MarkedPair.baseAt (dgPoints.algebra X.deRham ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) := by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_lift, comp_const,
      comp_const, Category.comp_id, Prestack.dgPointsMap_algebra]
  refine Prestack.isEquivalence_sheafPullback_of_descends j ?_
  rw [hb, show dgPointsMap j = (Subcomplex.toRange (dgPointsMap j) ≫
    (Subcomplex.eqToIso hrange).hom) ≫ (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact (X.descends_reachedPoints_preimage (fun a : {a : X.obj // P a} => a.1) (fun x hx p => by
    obtain ⟨y, m, hy, hm⟩ := h x hx p
    exact ⟨⟨y, hy⟩, y, m, ⟨𝟙 y⟩, hm⟩) (dgPointsMap p) (Prestack.leftFibrations_dgPointsMap _
      (fibreProduct.leftFibrations_fst g t))).comp (MarkedPair.descends_of_isIso hq.1 _)

/-- **Universal left adjoints on the points with a property** that the points over reduced algebras
have smooth locally. -/
theorem isUniversallyLeftAdjointable_deRhamMap_restrictPointsι_comp
    {F : X.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hF : IsUniversallyLeftAdjointable (deRhamMap F)) :
    IsUniversallyLeftAdjointable (deRhamMap ((restrictPointsι X P hP).comp F)) :=
  (Prestack.isUniversallyLeftAdjointable_comp_iff_of_isEquivalence (deRhamMap_comp' _ _).symm
    fun t => isEquivalence_sheafPullback_mapLeft_restrictPointsι @hP h t _).2 hF

end Restrict

/-- **Universal left adjoints on a prestack that reaches the points smooth locally.** -/
theorem isUniversallyLeftAdjointable_deRhamMap_comp_of_reached
    (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) [G.toFunctor.Full] [G.toFunctor.Faithful]
    (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (y : X.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {F : X.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hF : IsUniversallyLeftAdjointable (deRhamMap F)) :
    IsUniversallyLeftAdjointable (deRhamMap (G.comp F)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let P : ObjectProperty X.obj := fun b => ∃ z, Nonempty (G.obj z ⟶ b)
  have hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b := fun φ ⟨z, ⟨ψ⟩⟩ => ⟨z, ⟨ψ ≫ φ⟩⟩
  let L := restrictPointsLift (P := P) (hP := hP) G fun z => ⟨z, ⟨𝟙 _⟩⟩
  have : L.toFunctor.Full := inferInstanceAs (P.lift G.toFunctor _).Full
  have : L.toFunctor.Faithful := inferInstanceAs (P.lift G.toFunctor _).Faithful
  have hL : LanglandsTheory.BunPicard.ReachesPoints L := fun b => by
    obtain ⟨z, ⟨ψ⟩⟩ := b.property
    obtain ⟨z', θ, hz, -, hθ⟩ := exists_vertical_hom G ψ
    exact ⟨z', P.homMk θ, IsHomLift.of_fac' _ _ _ hz rfl (hθ.trans
      ((congrArg _ (Category.comp_id _)).trans (Category.comp_id _)).symm)⟩
  rw [show G.comp F = L.comp ((restrictPointsι X P hP).comp F) from rfl,
    deRhamMap_comp']
  exact Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    (isWeakEquivalence_fibre_deRhamMap L fun R _ =>
      LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful L hL R)
    (isUniversallyLeftAdjointable_deRhamMap_restrictPointsι_comp @hP hG hF)

end SatakeTheory

end
