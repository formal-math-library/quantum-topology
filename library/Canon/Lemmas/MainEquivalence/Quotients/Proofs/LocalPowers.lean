import Canon.Lemmas.MainEquivalence.Commutators.Proofs.InvertibleCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.DenseTriviality
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SpectrumPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.Quotients.FiniteSections
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteOrder
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses

/-!
# Invertible crystals of finite order

An invertible crystal on a smooth domain has finite order if it is trivial on an algebra of finite
type that reaches the generic point: this algebra has a point in a finite cover of an open part, and
a finite group acts on the cover.

## Main results

* `MainEquivalence.isUnit_of_smoothLocally`: crystals that are invertible smooth locally.
* `MainEquivalence.exists_pow_eq_one_of_finiteType`: crystals that are trivial on an algebra.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry LanglandsSpectral
open SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (schemeDeRham SheafClasses pullbackClass)
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : CommAlgCat.{u} k}

/-- **A crystal on an affine scheme is invertible** if it is smooth locally. -/
theorem isUnit_of_smoothLocally {c : SheafClasses (affineBase B).deRham}
    (h : ∀ p : PrimeSpectrum B, ∃ (A : CommAlgCat.{u} k) (f : B ⟶ A), f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧
        IsUnit (pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op))) c)) : IsUnit c := by
  obtain ⟨E, hE⟩ := Quotient.exists_rep c
  have : (toSheafColours (affineBase B).deRham).IsEquivalence :=
    SatakeTheory.isEquivalence_toSheafColours _
  obtain ⟨M, hM⟩ : ∃ M, toSkeleton ((toSheafColours (affineBase B).deRham).obj M) = c :=
    ⟨_, (congr_toSkeleton_of_iso ((toSheafColours _).objObjPreimageIso E)).trans hE⟩
  refine (congrArg IsUnit hM).mp (isUnit_toSkeleton_of_family
    (ι := {i : Σ A : CommAlgCat.{u} k, (B ⟶ A) //
      IsUnit (pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map i.2.op))) c)})
    (Z := fun i => affineBase i.1.1) (fun i => ofFunctorMap (coyoneda.map i.1.2.op)) ?_ M
      fun i => ?_)
  · rintro ⟨R, φ⟩ - p
    obtain ⟨A, f, hf, hp, hu⟩ := h (PrimeSpectrum.comap φ.hom.toRingHom p)
    obtain ⟨C, i, j, hij, hi, hp'⟩ := SatakeTheory.exists_smooth_square φ f hf hp
    exact ⟨⟨⟨A, f⟩, hu⟩, ⟨C, j⟩, ⟨C, f ≫ j⟩, ⟨i, hij⟩, ⟨𝟙 _⟩, hi, hp'⟩
  · exact (congrArg IsUnit ((congrArg toSkeleton (Functor.congr_obj
      (sheafPullback_comp_toSheafColours _) M)).trans
        ((SatakeTheory.Tori.toSkeleton_colourPullback _ _).trans (congrArg _ hM)))).mpr i.2

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsDomain B] [Algebra.Smooth k B] {c : SheafClasses (affineBase B).deRham}

/-- **An invertible crystal on a smooth domain has finite order** if it is trivial on an algebra of
finite type that reaches the generic point. -/
theorem exists_pow_eq_one_of_finiteType (hc : IsUnit c) {A : CommAlgCat.{u} k} {f : B ⟶ A}
    (hf : f.hom.toRingHom.FiniteType) (hp : ⊥ ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom))
    (h : pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op))) c = 1) :
    ∃ m ≠ 0, c ^ m = 1 := by
  obtain ⟨g, hg, C, j, s, G, _, _, a, hs, hj, ha, haj, ht⟩ := exists_finite_section hf hp
  let D := schemeDeRham k
  let F := algSpec (CommRingCat.of k)
  have hF : F.FullyFaithful := algSpec.fullyFaithful
  have hτ (R : CommAlgCat.{u} k) : Function.Bijective (pullbackClass (deRhamMap (toSpec R))) :=
    have := isIso_deRhamMap_toSpec R
    SatakeTheory.bijective_pullbackClass (Prestack.isPointwiseEquivalence_of_isIso _)
  obtain ⟨l, rfl⟩ := (hτ B).2 c
  let i : B ⟶ .of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away g))
  have h₁ : pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map (i ≫ j).op)))
      (pullbackClass (deRhamMap (toSpec B)) l) = 1 := by
    have h₂ : deRhamMap (ofFunctorMap (coyoneda.map (i ≫ j).op)) =
        deRhamMap (ofFunctorMap (coyoneda.map s.op)) ≫
          deRhamMap (ofFunctorMap (coyoneda.map f.op)) :=
      (congrArg (fun φ : B ⟶ C => deRhamMap (ofFunctorMap (coyoneda.map φ.op))) hs.symm).trans
        ((coyoneda ⋙ functorDeRham k).map_comp s.op f.op)
    rw [h₂, ← Prestack.pullbackClass_pullbackClass, h, map_one]
  have h₃ : pullbackClass (D.map (F.map (i ≫ j).op)) l = 1 :=
    (hτ C).1 ((Prestack.pullbackClass_pullbackClass (deRhamMap (toSpec C)) _ l).trans
      ((congrArg (fun f => pullbackClass f l) (deRhamMap_comp_toSpec (i ≫ j)).symm).trans
        ((Prestack.pullbackClass_pullbackClass _ _ l).symm.trans (h₁.trans (map_one _).symm))))
  have h₄ : pullbackClass (D.map (F.map j.op)) (pullbackClass (D.map (F.map i.op)) l) = 1 :=
    (Prestack.pullbackClass_pullbackClass _ _ l).trans ((congrArg (fun f => pullbackClass f l)
      ((F ⋙ D).map_comp j.op i.op).symm).trans h₃)
  have : IsFinite (F.map j.op).left := (IsFinite.SpecMap_iff _).2 hj
  have hS : IsSeparatedFiniteType (F.obj (op (.of k (Localization.Away g)))) :=
    ⟨isSeparated_algSpec _, locallyOfFiniteType_algSpec _, inferInstanceAs (QuasiCompact
      (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away g)))))⟩
  have h₅ := pow_card_eq_one_of_isFinite (q := F.map j.op) hS (a := fun w => F.map (a w).op)
    (fun v w => by rw [← F.map_comp, ← op_comp, ha]) (fun w => by rw [← F.map_comp, ← op_comp, haj])
    (fun K _ _ _ y => by
      obtain ⟨y, rfl⟩ := hF.map_surjective y
      obtain ⟨x, hx, hx'⟩ := ht K y.unop
      refine ⟨F.map x.op, by rw [← F.map_comp, ← op_comp, hx, Quiver.Hom.op_unop], fun x' h => ?_⟩
      obtain ⟨x', rfl⟩ := hF.map_surjective x'
      obtain ⟨w, hw⟩ := hx' x'.unop (Quiver.Hom.op_inj (hF.map_injective
        ((F.map_comp _ _).trans h)))
      exact ⟨w, by rw [← F.map_comp, ← op_comp, hw, Quiver.Hom.op_unop]⟩) h₄
  have hl : IsUnit l := (isUnit_map_iff (MulEquiv.ofBijective _ (hτ B)) l).1 hc
  have h₆ : l ^ Nat.card G = 1 :=
    SatakeTheory.CoarseFunctor.Joint.eq_one_of_pullbackClass_away hg (hl.pow _)
      (B := Localization.Away g) ((map_pow _ _ _).trans h₅)
  exact ⟨Nat.card G, Nat.card_pos.ne', by rw [← map_pow, h₆, map_one]⟩

end MainEquivalence

end
