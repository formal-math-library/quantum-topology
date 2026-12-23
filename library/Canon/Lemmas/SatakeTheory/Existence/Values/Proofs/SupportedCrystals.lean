import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SupportedMaps

/-!
# Maps of crystals at the points of a closed subset

A map of complexes of D-modules bounded below is invertible on the crystals at the points over a
closed subset if composition with it is bijective on the maps from all D-modules supported there.

## Main results

* `SatakeTheory.exists_supportedComplex`: universal maps from supported complexes.
* `SatakeTheory.isIso_hoPullback_map_of_single`
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat DerivedCategory LanglandsTheory LanglandsTheory.CrystalPoint
open LanglandsTheory.Kashiwara (zeroCrystals)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {W : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule W.obj)] {U : W.obj.left.Opens} {D : ClassicalPrestack k}
  {Φ : D.toBasedCategory ⥤ᵇ (schemePrestack W.obj).toBasedCategory}
  {E : DerivedCategory (DModule W.obj) ⥤ HoCrystals (schemePrestack W.obj)}
  (hE : IsCrystalComparison W E)

/-- Supported crystals are those of supported complexes. -/
theorem IsCrystalComparison.exists_withCohomology (hE : IsCrystalComparison W E)
    {M : HoCrystals (schemePrestack W.obj)}
    (hM : M.as.as ∈ zeroCrystals (schemePrestack W.obj) {a | Set.range a.2.left ⊆ U}) :
    ∃ K, withCohomology (dModulesOff W U) K ∧ Nonempty (E.obj K ≅ M) := by
  have := hE.isEquivalence
  exact ⟨E.objPreimage M, (hE.withCohomology_dModulesOff_iff (E.objObjPreimageIso M)).2 hM,
    ⟨E.objObjPreimageIso M⟩⟩

variable (hff : ∀ a b : D.obj, IsReduced (D.p.obj b) →
    Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
  (hΦ : CoversLocus Φ {a | Set.range a.2.left ⊆ (U : Set W.obj.left)ᶜ})

include hE hff hΦ

/-- Every complex has a universal map from a supported one. -/
theorem exists_supportedComplex (C : DerivedCategory (DModule W.obj)) :
    ∃ (C' : DerivedCategory (DModule W.obj)) (u : C' ⟶ C), withCohomology (dModulesOff W U) C' ∧
      ∀ Q, withCohomology (dModulesOff W U) Q → Function.Bijective fun f : Q ⟶ C' => f ≫ u := by
  have := hE.isEquivalence
  obtain ⟨M, hM, ⟨e⟩⟩ := hΦ.exists_hoPullback_iso hff (cutOut_range W U)
    ((hoPullback Φ).obj (E.obj C))
  obtain ⟨C', hC', ⟨i⟩⟩ := hE.exists_withCohomology hM
  obtain ⟨v, hv⟩ := (hΦ.bijective_hoPullback_map hff (cutOut_range W U) hM).2 e.hom
  obtain ⟨u, hu⟩ := E.map_surjective (i.hom ≫ v)
  have hi : IsIso ((hoPullback Φ).map (E.map u)) := by
    rw [hu, Functor.map_comp, hv]
    infer_instance
  refine ⟨C', u, hC', fun Q hQ => ?_⟩
  have h (K) : Function.Bijective fun f : Q ⟶ K => (hoPullback Φ).map (E.map f) :=
    (hΦ.bijective_hoPullback_map hff (cutOut_range W U)
      ((hE.withCohomology_dModulesOff_iff (Iso.refl (E.obj Q))).1 hQ)).comp
        ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective Q K)
  refine (Function.Bijective.of_comp_iff' (h C) _).1 ?_
  have key : ((fun f : Q ⟶ C => (hoPullback Φ).map (E.map f)) ∘ fun f : Q ⟶ C' => f ≫ u) =
      (asIso ((hoPullback Φ).map (E.map u))).homToEquiv ∘
        fun f : Q ⟶ C' => (hoPullback Φ).map (E.map f) :=
    funext fun f => (congrArg (hoPullback Φ).map (E.map_comp f u)).trans
      ((hoPullback Φ).map_comp _ _)
  rw [key]
  exact (Equiv.bijective _).comp (h C')

/-- **Maps of crystals that are seen by supported D-modules**: let composition with a map of
complexes bounded below be bijective on the maps from modules supported off an open part, in all
degrees.  Then its map of crystals is an isomorphism on the complement. -/
theorem isIso_hoPullback_map_of_single {R K : DerivedCategory (DModule W.obj)} (c : R ⟶ K) (m : ℤ)
    [R.IsGE m] [K.IsGE m] (h : ∀ M, dModulesOff W U M → ∀ n : ℤ,
      Function.Bijective fun f : (singleFunctor (DModule W.obj) n).obj M ⟶ R => f ≫ c) :
    IsIso ((hoPullback Φ).map (E.map c)) := by
  have := hE.isEquivalence
  have key (X) : Function.Bijective
      fun f : X ⟶ (hoPullback Φ).obj (E.obj R) => f ≫ (hoPullback Φ).map (E.map c) := by
    obtain ⟨M, hM, ⟨e⟩⟩ := hΦ.exists_hoPullback_iso hff (cutOut_range W U) X
    obtain ⟨Q, hQ, ⟨i⟩⟩ := hE.exists_withCohomology hM
    let j : (hoPullback Φ).obj (E.obj Q) ≅ X := (hoPullback Φ).mapIso i ≪≫ e
    have hb (L) : Function.Bijective
        fun f : Q ⟶ L => j.inv ≫ (hoPullback Φ).map (E.map f) :=
      (j.homFromEquiv.bijective.comp (hΦ.bijective_hoPullback_map hff (cutOut_range W U)
        ((hE.withCohomology_dModulesOff_iff (Iso.refl (E.obj Q))).1 hQ))).comp
          ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective Q L)
    refine (Function.Bijective.of_comp_iff _ (hb R)).1 ?_
    refine Eq.mpr (congrArg Function.Bijective (funext fun f => ?_)) ((hb K).comp
      (bijective_comp_of_single dModulesOff_of_mono c m h
        (exists_supportedComplex hE hff hΦ) hQ))
    simp
  obtain ⟨s, hs⟩ := (key _).2 (𝟙 _)
  exact ⟨s, (key _).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))), hs⟩

end SatakeTheory

end
