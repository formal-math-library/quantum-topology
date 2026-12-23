import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.OneColourFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.RatioValues
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit

/-!
# Actions of colours do not depend on the identification of the ratios

The ratios of a line on the stack of bundles are identified with relative determinants, up to the
choice of units.  The automorphic families of two such identifications agree over the operators with
at most one colour.  So their objects over the module with labels correspond, and the action of one
colour on them is the same.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1 and 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_changeRatio`
-/

universe u w

open CategoryTheory AlgebraicGeometry SSet Simplicial Limits InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory
  SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Base

variable {C D : Type w} [Category.{0} C] [Category.{0} D] {F : C ⥤ D} {A A' : SSet.{w}}
  {p : A ⟶ nerve D} {p' : A' ⟶ nerve D} (hp : IsCoCartesianFibration p)
  (hp' : IsCoCartesianFibration p') {e : pullback p (nerveMap F) ≅ pullback p' (nerveMap F)}
  (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _)

include hp hp' he

/-- **Families that agree over a part of their base** have isomorphic fibres there, and what is
carried in them corresponds. -/
theorem exists_fibreIso_of_pullbackIso :
    ∃ (E : ∀ x : C, (fibre p (nerveEquiv.symm (F.obj x)) : SSet.{w}) ≅
        fibre p' (nerveEquiv.symm (F.obj x)))
      (t : ∀ x : C, (fibre p (nerveEquiv.symm (F.obj x)) : SSet.{w}) ⟶ pullback p (nerveMap F)),
      (∀ x, t x ≫ pullback.fst _ _ = (fibre _ _).ι ∧
        (E x).hom ≫ (fibre _ _).ι = t x ≫ e.hom ≫ pullback.fst _ _) ∧
      ∀ {K : SSet.{w}} {x y : C} {f : x ⟶ y} {a : K ⟶ _} {b : K ⟶ _}, Carries p (F.map f) a b →
        Carries p' (F.map f) (a ≫ (E x).hom) (b ≫ (E y).hom) := by
  have s := IsPullback.of_hasPullback p (nerveMap F)
  have s' : IsPullback (e.hom ≫ pullback.fst _ _) (pullback.snd p (nerveMap F)) p' (nerveMap F) :=
    .of_iso (.of_hasPullback p' (nerveMap F)) e.symm (.refl _) (.refl _) (.refl _) (by simp)
      (by simp [← he]) (by simp) (by simp)
  choose θ hθ using fun x : C => exists_fibre_iso_of_isPullback s (s := nerveEquiv.symm x)
    (v := nerveEquiv.symm (F.obj x)) (ComposableArrows.ext₀ rfl)
  choose θ' hθ' using fun x : C => exists_fibre_iso_of_isPullback s' (s := nerveEquiv.symm x)
    (v := nerveEquiv.symm (F.obj x)) (ComposableArrows.ext₀ rfl)
  have hι {x : C} {K : SSet.{w}} (a : K ⟶ (fibre p (nerveEquiv.symm (F.obj x)) : SSet.{w})) :
      (a ≫ (θ x).inv) ≫ (θ x).hom = a :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (θ x).inv_hom_id).trans (Category.comp_id a))
  refine ⟨fun x => (θ x).symm ≪≫ θ' x, fun x => (θ x).inv ≫ (fibre _ _).ι, fun x => ⟨?_, ?_⟩,
    fun {K x y f a b} h => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg ((θ x).inv ≫ ·) (hθ x).symm).trans
      ((θ x).inv_hom_id_assoc _))
  · exact (Category.assoc _ _ _).trans ((congrArg ((θ x).inv ≫ ·) (hθ' x)).trans
      (Category.assoc _ _ _).symm)
  · have h₁ : Carries (pullback.snd p (nerveMap F)) f (a ≫ (θ x).inv) (b ≫ (θ y).inv) :=
      .of_isPullback s hp (hθ x) (hθ y) (θ y).isIso_hom
        ((congrArg₂ (Carries p _) (hι a) (hι b)).mpr h)
    exact (congrArg₂ (Carries p' _) (Category.assoc _ _ _) (Category.assoc _ _ _)).mp
      (h₁.comp_nerveMap s'.w (fun _ => hp'.isCoCartesianEdge_app_of_isPullback s') (hθ' x) (hθ' y))

end Base

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}

/-- **The action of colours does not depend on the identification of the ratios**, through
isomorphisms of the objects over the modules with labels. -/
theorem exists_changeRatio (hH : HopfAlgebra.IsReductive k H) {hχ : IsDetRatio χ}
    {hχ' : IsDetRatio χ'} (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) :
    ∃ E : ∀ s, (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (moduleObject.{u + 1} s)) : SSet.{u + 1}) ≅
        fibre (globalAutomorphicFamily.proj χ' hχ') (nerveEquiv.symm (moduleObject s)),
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (E 0).hom =
        globalAutomorphicFamily.fromBunSheaves χ' hχ' ∧
      (∀ {K : SSet.{u + 1}} {s t : ℕ} {f : moduleObject s ⟶ moduleObject t} {a b : K ⟶ _},
        Carries (globalAutomorphicFamily.proj χ hχ) f a b →
          Carries (globalAutomorphicFamily.proj χ' hχ') f (a ≫ (E s).hom) (b ≫ (E t).hom)) ∧
      ∀ {K : SSet.{u + 1}} {n s : ℕ} {e : Fin (n + 1) → Fin s} {c m a : K ⟶ _},
        IsAction χ hχ e c m a → IsAction χ' hχ' e c (m ≫ (E s).hom) (a ≫ (E s).hom) := by
  obtain ⟨w, hw, hw'⟩ := exists_ratioRoots hH hχ hχ'
  obtain ⟨e, he, hec, hei⟩ := exists_oneColourIso hχ hχ' w hw hw'
  obtain ⟨E, t, hE, hEc⟩ := exists_fibreIso_of_pullbackIso hA hA' he
  let M (s : ℕ) : IsOneColour.{u + 1}.FullSubcategory :=
    ⟨PlainOperator.moduleObject s, Nat.zero_le 1⟩
  let W (n s : ℕ) : IsOneColour.{u + 1}.FullSubcategory := ⟨⟨(heckeObject n).points, s⟩, le_rfl⟩
  refine ⟨fun s => E (M s), (cancel_mono (fibre _ _).ι).1 ?_, fun {K s t f a b} h =>
    hEc (f := (ObjectProperty.homMk f : M s ⟶ M t)) h, fun {K n s e c m a} ⟨g, hg, hga⟩ => ?_⟩
  · have h := hei _ (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ t (M 0)) (𝟙 _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hE (M 0)).1).trans
        (Category.id_comp _).symm))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hE (M 0)).2).trans
      ((Category.assoc _ _ _).symm.trans (h.trans (Category.id_comp _))))
  · have hc : (E (W n s)).hom ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ' hχ') _ =
        coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ) _ := by
      refine (cancel_mono (fibre _ _).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (coloursAt_ι _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (hE _).2).trans ?_))))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans hec)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (hE _).1).trans (coloursAt_ι _ _).symm)))
    refine ⟨g ≫ (E (W n s)).hom, ⟨?_, hEc (f := (ObjectProperty.homMk (forgetColours _ s) :
      W n s ⟶ M s)) hg.2⟩, hEc (f := (ObjectProperty.homMk (colourAction n e) : W n s ⟶ M s)) hga⟩
    exact (congrArg (AreNaturallyEquivalent · c) ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) hc))).mpr hg.1

end SatakeTheory.CoarseFunctor

end
