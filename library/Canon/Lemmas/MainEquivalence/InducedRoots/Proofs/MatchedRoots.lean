import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SignedFamilies
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedPoints
import Canon.MainEquivalence.InducedLoops

/-!
# Half-twisted crystals at chains with matched roots

Let two families of chains of modifications with roots be given, for two groups, such that the loops
of the chains of the first family are the images of those of the second.  Suppose an isomorphism
from the canonical root of a chain of the second family gives one for the first, naturally and
oddly.  Then the half-twisted crystals of a crystal on loops at the first family are those of its
pullback at the second: this is so on the double cover of these isomorphisms, and the crystals are
negated by the signs of the roots.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_signedCover_iso`: the families on the double cover.
* `SatakeTheory.MainEquivalence.nonempty_rootedCrystals_iso_of_roots`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsProj elementsPrestack)
open SatakeTheory.LocalHecke (localFibre inputCentre inputCentre_mul_self)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  (hH' : IsReductive k H') (π : H →ₐc[k] H') {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (F' : AdjointForm k H') {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  [Subsingleton (RootSet ρ)] {a : Fin ρ.src.index.card} (ha : (ρ.src.colour a).isHecke = true)
  (hr : ρ.hom.index a = some ρ.root)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hL' : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)
  (K' : Z.toBasedCategory ⥤ᵇ (localFibre hL' ρ).toBasedCategory)
  (hK' : ∀ z, hasSpinorChart 𝒜 F' (K'.obj z).1.chain)
  (W : Z.toBasedCategory ⥤ᵇ (spinorChains hH 𝒜 F hρ).toBasedCategory)

/-- The second family with signs. -/
@[reducible] def signedRoots :
    (signedPoints Z).toBasedCategory ⥤ᵇ (localFibre hL' ρ).toBasedCategory :=
  signedFamily (inputCentre_mul_self hL' ha) K'

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H')] [Subsingleton (RootSet ρ)] in
/-- Signs do not change maps of chains. -/
theorem localForget_map_signed {x y : (localFibre hL' ρ).obj} (m : x ⟶ y) (σ : ℤˣ) :
    (localForget hL' ρ).map (signed (inputCentre_mul_self hL' ha) m σ) =
      (localForget hL' ρ).map m := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [signed_one]
  · exact ((localForget hL' ρ).map_comp _ _).trans (Category.comp_id _)

omit [Subsingleton (RootSet ρ)] in
/-- Signs do not change loops. -/
theorem loopsOf_signedRoots :
    loopsOf hH' 𝒜 F' hρ hL' c (signedRoots ha hL' K') (fun z => hK' z.1) =
      (forgetSigns Z).comp (loopsOf hH' 𝒜 F' hρ hL' c K' hK') := by
  let C := chainsOf hL' (hasSpinorChart_of_hom hH' hρ) K' hK'
  have h : (chainsOf hL' (hasSpinorChart_of_hom hH' hρ) (signedRoots ha hL' K')
      fun z => hK' z.1).toFunctor = ((forgetSigns Z).comp C).toFunctor :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
      (ObjectProperty.hom_ext _ (localForget_map_signed ha hL' (K'.map f.1) _))
  exact (BasedFunctor.mk.injEq _ _ _ _).mpr
    (congrArg (· ⋙ (spinorLoops hH' 𝒜 F' hρ c).toFunctor) h)

/-- The isomorphisms from the canonical root, with signs. -/
@[reducible] def signedCover : (signedPoints Z).obj ⥤ Type u :=
  spinorFamilyRoots hH' 𝒜 F' hL' (signedRoots ha hL' K') fun z => hK' z.1

omit [Subsingleton (RootSet ρ)] in
/-- The images of isomorphisms from the canonical root, with signs. -/
theorem signedCover_map_val {a b : (signedPoints Z).obj} (f : a ⟶ b)
    (r : (signedCover hH' 𝒜 F' ha hL' K' hK').obj a) :
    ((signedCover hH' 𝒜 F' ha hL' K' hK').map f r).1 =
      ((spinorFamilyRoots hH' 𝒜 F' hL' K' hK').map f.1 r).1 ≫
        ((signPower (inputCentre_mul_self hL' ha) (signOfHom f)).1.app (K'.obj b.1)).1 := by
  have hq := factorsUniquely_toChain.{u, u + 1} (X := X) hH'
  let r₀ : (spinorFamilyRoots hH' 𝒜 F' hL' K' hK').obj a.1 := r
  let β := (signPower (inputCentre_mul_self hL' ha) (signOfHom f)).1.app (K'.obj b.1)
  have hβ : (RootedChainPoint.toChain k H' X).map β.1 = 𝟙 _ :=
    (congrArg (RootedChainPoint.toChain k H' X).map (Category.id_comp β.1).symm).trans
      ((congrArg Subtype.val (localForget_map_signed ha hL' (𝟙 (K'.obj b.1)) _)).trans
        ((RootedChainPoint.toChain k H' X).map_id _))
  have h₁ := LiftMap.comp_map hq r₀ f.1
  let t : (signedCover hH' 𝒜 F' ha hL' K' hK').obj b := ⟨(r₀.map hq f.1).1 ≫ β.1,
    ((RootedChainPoint.toChain k H' X).map_comp _ _).trans ((congrArg (_ ≫ ·) hβ).trans
      ((Category.comp_id _).trans (r₀.map hq f.1).2))⟩
  refine congrArg Subtype.val (LiftMap.eq_map hq r f (t := t) ?_).symm
  have h₂ := congrArg Subtype.val (localForget_map_signed ha hL' (K'.map f.1) (signOfHom f))
  refine Eq.trans (congrArg (· ≫ t.1) (congrArg (spinorRoot hH' 𝒜 F').map
    (ObjectProperty.hom_ext _ h₂))) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.1) h₁).trans (Category.assoc _ _ _))

include hr in
/-- They are a double cover. -/
theorem isDoubleCover_signedCover :
    IsDoubleCover (signedCentre Z) (signedCover hH' 𝒜 F' ha hL' K' hK') :=
  isDoubleCover_canonicalRoots hH' (spinorRootChain hH' 𝒜 F')
    ((signedRoots ha hL' K').toFunctor ⋙ Functor.Fiber.fiberInclusion) (fun z => hK' z.1)
      (eqToIso (signedRoots ha hL' K').w.symm) fun z =>
        (congrArg (fun m : K'.obj z.1 ⟶ K'.obj z.1 => RootedChainPoint.IsNegation m.1)
          (signedFamily_map_signedCentre _ K' z)).mpr (isNegation_inputCentre hL' ha hr _)

variable
  (η : ∀ x : (elementsPrestack Z (spinorFamilyRoots hH' 𝒜 F' hL' K' hK')).obj,
    IsReduced (Z.p.obj x.1) → ((spinorRoots hH 𝒜 F hρ hL).obj (W.obj x.1) ⟶ K.obj x.1))
  (hη : ∀ x hx, (localFibre hL ρ).p.map (η x hx) = eqToHom
    (((W.comp (spinorRoots hH 𝒜 F hρ hL)).w_obj x.1).trans (K.w_obj x.1).symm))
  (hnat : ∀ {x y : (elementsPrestack Z (spinorFamilyRoots hH' 𝒜 F' hL' K' hK')).obj} (hx hy)
    (f : x ⟶ y), (spinorRoots hH 𝒜 F hρ hL).map (W.map f.1) ≫ η y hy = η x hx ≫ K.map f.1)
  (hodd : ∀ {z} (hz : IsReduced (Z.p.obj z))
    (r r' : (spinorFamilyRoots hH' 𝒜 F' hL' K' hK').obj z),
    r'.1 = r.1 ≫ ((inputCentre hL' ha).1.app (K'.obj z)).1 →
      η ⟨z, r'⟩ hz = η ⟨z, r⟩ hz ≫ (inputCentre hL ha).1.app (K.obj z))

include η hη hnat hodd

omit [Subsingleton (RootSet ρ)] in
/-- Chains with roots isomorphic to the canonical ones, with signs. -/
theorem nonempty_signedCover_iso :
    Nonempty (crystalPullback ((elementsProj _ (signedCover hH' 𝒜 F' ha hL' K' hK')).comp
        ((forgetSigns Z).comp (W.comp (spinorRoots hH 𝒜 F hρ hL)))) ≅
      crystalPullback ((elementsProj _ (signedCover hH' 𝒜 F' ha hL' K' hK')).comp
        (signedRoots ha hL K))) := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  refine (areNaturallyEquivalent_dmodPullback_of_reduced
    (F := (elementsProj _ (signedCover hH' 𝒜 F' ha hL' K' hK')).comp
        ((forgetSigns Z).comp (W.comp (spinorRoots hH 𝒜 F hρ hL))))
    (G := (elementsProj _ (signedCover hH' 𝒜 F' ha hL' K' hK')).comp (signedRoots ha hL K))
    (fun x hx => η ⟨x.1.1, x.2⟩ hx) (fun x hx => hη ⟨x.1.1, x.2⟩ hx)
      fun {x y} hx hy f => ?_).nonempty_iso_hoFunctor
  let r := (spinorFamilyRoots hH' 𝒜 F' hL' K' hK').map f.1.1 x.2
  have h₁ := hnat (x := ⟨x.1.1, x.2⟩) (y := ⟨y.1.1, r⟩) hx hy ⟨f.1.1, rfl⟩
  have h₂ : y.2.1 = r.1 ≫ ((signPower (inputCentre_mul_self hL' ha) (signOfHom f.1)).1.app
      (K'.obj y.1.1)).1 := (congrArg Subtype.val f.2.symm).trans
    (signedCover_map_val hH' 𝒜 F' ha hL' K' hK' f.1 x.2)
  have h₃ : η ⟨y.1.1, y.2⟩ hy = η ⟨y.1.1, r⟩ hy ≫ (signPower (inputCentre_mul_self hL ha)
      (signOfHom f.1)).1.app (K.obj y.1.1) := by
    generalize signOfHom f.1 = σ at h₂
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have h : y.2 = r := Subtype.ext (h₂.trans ((congrArg (fun γ : (localFibre hL' ρ).baseCenter =>
        r.1 ≫ (γ.1.app (K'.obj y.1.1)).1) (map_one _)).trans (Category.comp_id _)))
      have e (s) (hs : s = r) : η ⟨y.1.1, s⟩ hy = η ⟨y.1.1, r⟩ hy := by
        subst hs
        rfl
      exact (e _ h).trans (signed_one (inputCentre_mul_self hL ha) _).symm
    · exact hodd hy r y.2 h₂
  exact (congrArg (_ ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

include hr

/-- **Crystals at chains whose roots are matched.**  Two families of chains with roots, for two
groups, where an isomorphism from the canonical root of a chain of the second family gives one for
the first, oddly and naturally over reduced algebras; and the loops of the first chains are the
images of those of the second.  Then the half-twisted crystals of a crystal on loops are those of
its pullback. -/
theorem nonempty_rootedCrystals_iso_of_roots
    (l : W.comp (spinorLoops hH 𝒜 F hρ c) ⟶
      (loopsOf hH' 𝒜 F' hρ hL' c K' hK').comp (LoopChain.induce π I)) :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ⋙ crystalPullback K ≅
      (crystalPullback (LoopChain.induce π I) ⋙ rootedCrystals hH' 𝒜 F' hρ hL' c) ⋙
        crystalPullback K') := by
  let Φ := elementsProj _ (signedCover hH' 𝒜 F' ha hL' K' hK')
  obtain ⟨e⟩ := nonempty_signedCover_iso hH hH' 𝒜 F F' hρ ha hL hL' K K' hK' W η hη hnat hodd
  obtain ⟨e'⟩ := nonempty_rootedCrystals_elements_iso hH' 𝒜 F' hρ hL' c (signedRoots ha hL' K')
    fun z => hK' z.1
  let D := Φ.comp (forgetSigns Z)
  have h {Y : ClassicalPrestack k} (G : (spinorChains hH 𝒜 F hρ).toBasedCategory ⥤ᵇ
      Y.toBasedCategory) : crystalPullback (Φ.comp ((forgetSigns Z).comp (W.comp G))) =
        crystalPullback G ⋙ crystalPullback (D.comp W) :=
    (congrArg crystalPullback ((BasedFunctor.comp_assoc Φ (forgetSigns Z) (W.comp G)).symm.trans
      (BasedFunctor.comp_assoc D W G).symm)).trans (crystalPullback_comp _ G)
  have h' : crystalPullback (Φ.comp (loopsOf hH' 𝒜 F' hρ hL' c (signedRoots ha hL' K')
      fun z => hK' z.1)) = crystalPullback (D.comp (loopsOf hH' 𝒜 F' hρ hL' c K' hK')) :=
    congrArg crystalPullback ((congrArg Φ.comp
      (loopsOf_signedRoots hH' 𝒜 F' hρ ha hL' c K' hK')).trans
        (BasedFunctor.comp_assoc Φ (forgetSigns Z) _).symm)
  let J : (loopPrestack k H' I).toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory :=
    LoopChain.induce π I
  obtain ⟨e₂⟩ : Nonempty (crystalPullback (W.comp (spinorLoops hH 𝒜 F hρ c)) ≅
      crystalPullback ((loopsOf hH' 𝒜 F' hρ hL' c K' hK').comp J)) :=
    have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
    (areNaturallyEquivalent_underlyingPullback_deRhamMap l).nonempty_iso_hoFunctor
  have h₂ : crystalPullback (spinorLoops hH 𝒜 F hρ c) ⋙ crystalPullback (D.comp W) =
      crystalPullback (W.comp (spinorLoops hH 𝒜 F hρ c)) ⋙ crystalPullback D :=
    (congrArg (crystalPullback (spinorLoops hH 𝒜 F hρ c) ⋙ ·) (crystalPullback_comp D W)).trans
      (congrArg (· ⋙ crystalPullback D) (crystalPullback_comp W _)).symm
  have h₃ : crystalPullback ((loopsOf hH' 𝒜 F' hρ hL' c K' hK').comp J) ⋙
      crystalPullback D = crystalPullback J ⋙
        crystalPullback (D.comp (loopsOf hH' 𝒜 F' hρ hL' c K' hK')) :=
    (congrArg (· ⋙ crystalPullback D) (crystalPullback_comp _ J)).trans
      (congrArg (crystalPullback J ⋙ ·) (crystalPullback_comp D _)).symm
  refine nonempty_iso_of_elements (inputCentre_mul_self hL ha) K (inputCentre_mul_self hL' ha) K'
    (isDoubleCover_signedCover hH' 𝒜 F' ha hr hL' K' hK')
    (fun N => negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N ⟨a, ha, hr⟩)
    (fun N => negatedAtInputs_rootedCrystals hH' 𝒜 F' hρ hL' c _ ⟨a, ha, hr⟩) ?_
  exact Functor.isoWhiskerLeft (rootedCrystals hH 𝒜 F hρ hL c) (e.symm ≪≫ eqToIso (h _)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (rootedCrystalsIso hH 𝒜 F hρ hL c) (crystalPullback (D.comp W)) ≪≫
        eqToIso h₂ ≪≫ Functor.isoWhiskerRight e₂ (crystalPullback D) ≪≫
          eqToIso (h₃.trans (congrArg (crystalPullback J ⋙ ·) h'.symm)) ≪≫
            Functor.isoWhiskerLeft (crystalPullback J) e'.symm ≪≫
              (Functor.associator _ _ _).symm

end SatakeTheory.MainEquivalence

end
