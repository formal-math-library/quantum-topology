import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.TwoParts
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.CompleteTuples
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.OpenLabels
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenChains

/-!
# Maps of crystals on chains, on two charts of the curve

Let two affine opens with coordinates cover the curve.  Two maps of crystals on chains of bundles
are equal if they are equal on the charted Grassmannians of both opens, provided that there the
source is connective and the target is bounded below.

## Main definitions

* `SatakeTheory.LocalHecke.chartChains`: the chains of the charted points over an open.

## Main results

* `SatakeTheory.LocalHecke.eq_of_map_chartChains`: maps are seen on two charts.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry SSet Simplicial
  LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra
open DerivedGeometry.ClassicalPrestack (deRham dmodPullback restrictPointsι)
open DerivedGeometry.Prestack (dgPointsMap subprestack subprestackMap)
open LanglandsStatement.FactorisationOperation (identity Label)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OpenWindow

noncomputable section

namespace SatakeTheory

/-- Maps of crystals that agree after pullback along a composite agree after the second pullback, if
the first one is injective on maps between the pulled back crystals. -/
theorem map_eq_of_map_comp {k : Type u} [Field k] [CharZero k] {A B C : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    {M N : (Prestack.QCoh C.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : Function.Injective ((hoPullback F).map :
      (hoObj ((dmodPullback G).app _ M) ⟶ hoObj ((dmodPullback G).app _ N)) → _))
    {f g : hoObj M ⟶ hoObj N} (h : (hoPullback (F.comp G)).map f = (hoPullback (F.comp G)).map g) :
    (hoPullback G).map f = (hoPullback G).map g := by
  have key : ∀ T : hoFunctor.obj (Prestack.QCoh C.deRham : SSet.{u + 1}) ⥤ _,
      T = hoPullback G ⋙ hoPullback F → T.map f = T.map g →
        (hoPullback G ⋙ hoPullback F).map f = (hoPullback G ⋙ hoPullback F).map g := by
    rintro _ rfl h
    exact h
  exact hF (key _ (LanglandsTheory.hoPullback_comp F G).symm h)

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V : X.left.Opens}

/-- The chains over an open are those whose labelled points lie in it. -/
theorem setOf_liesIn : {a | liesIn hL V a} =
    (labelledPoints hL (identity (heckeColour.{u} 0))).openLocus fun _ => V :=
  Set.ext fun a => ⟨fun h _ => h _, fun h i => labelMap_eqToHom_symm a.2 i ▸ h _⟩

/-- The chains over an affine open are an affine part of all. -/
theorem exists_cutOut_liesIn [CharZero k] (hV : IsAffineOpen V) :
    ∃ h : CutOut (localFibre hL (identity (heckeColour.{u} 0)))
        ((labelledPoints hL (identity (heckeColour.{u} 0))).closedLocus fun _ => V)
        {a | liesIn hL V a},
      ∀ {Q : Prestack k} (t : Q ⟶ deRham _), IsAffineMorphism (dgPointsMap (subprestackMap Q
        (subprestack.preimage_closed h.deRhamSet_open_closed t))) := by
  rw [setOf_liesIn]
  exact ⟨PointLabels.cutOut_openLocus _ fun _ => hV,
    PointLabels.isAffineMorphism_openLocus fun _ => hV⟩

/-- Chains that are nowhere over one of two opens that cover the curve are over the other. -/
theorem liesIn_of_mem_closedLocus {V' : X.left.Opens} (hV : V ⊔ V' = ⊤)
    {a : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (ha : a ∈ (labelledPoints hL (identity (heckeColour.{u} 0))).closedLocus fun _ => V') :
    liesIn hL V a := by
  have h : a ∈ (labelledPoints hL (identity (heckeColour.{u} 0))).openLocus fun _ => V :=
    fun i q _ => by
      obtain ⟨j, hj⟩ := ha q
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      exact ((le_of_eq hV.symm : (⊤ : X.left.Opens) ≤ _) (Set.mem_univ _)).resolve_right hj
  rwa [← setOf_liesIn] at h

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

variable (V) in
/-- The chains of the charted points over an open, among all chains. -/
@[reducible] def chartChains : (chartedOpen V 𝒜 F hH).toBasedCategory ⥤ᵇ
    (localFibre hL (identity (heckeColour.{u} 0))).toBasedCategory :=
  (openChains hL hH 𝒜 F).comp (restrictPointsι _ (liesIn hL V) (liesIn_of_hom hL V))

/-- Maps of the restrictions of crystals to an open are those on its charted points. -/
theorem bijective_hoPullback_openChains_restrict (hV : IsAffineOpen V) {s : Γ(X.left, V)}
    (hs : IsCoordinate X.hom s) {b : ℤ}
    {M N : (Prestack.QCoh (localFibre hL (identity (heckeColour.{u} 0))).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (chartChains hL V hH 𝒜 F)).app _ M ∈
      leftOrthogonal _ {N | HasChartBound _ b N})
    (hN : HasChartBound _ b ((dmodPullback (chartChains hL V hH 𝒜 F)).app _ N)) :
    Function.Bijective ((hoPullback (openChains hL hH 𝒜 F)).map : (hoObj ((dmodPullback
      (restrictPointsι _ (liesIn hL V) (liesIn_of_hom hL V))).app _ M) ⟶ hoObj ((dmodPullback
        (restrictPointsι _ (liesIn hL V) (liesIn_of_hom hL V))).app _ N)) → _) := by
  rw [dmodPullback_comp_eq] at hM hN
  exact bijective_hoPullback_openChains_of_mem hL hH 𝒜 F hV hs
    (fun J N N' hN ⟨c, ⟨hc⟩⟩ => hasChartBound_of_isColimit hN hc)
    (fun N N' hN hN' => hN.of_isSuspension hN') hM hN

/-- There are no maps from the restriction of a connective crystal to loops. -/
theorem subsingleton_hom_restrict (hV : IsAffineOpen V) {s : Γ(X.left, V)}
    (hs : IsCoordinate X.hom s) {b : ℤ}
    {M C C' : (Prestack.QCoh (localFibre hL (identity (heckeColour.{u} 0))).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (chartChains hL V hH 𝒜 F)).app _ M ∈
      leftOrthogonal _ {N | HasChartBound _ b N})
    (hC : HasChartBound _ b ((dmodPullback (chartChains hL V hH 𝒜 F)).app _ C))
    (h : InfinityCat.IsSuspension _ C' C) :
    Subsingleton (hoObj ((dmodPullback (restrictPointsι _ (liesIn hL V)
      (liesIn_of_hom hL V))).app _ M) ⟶ hoObj ((dmodPullback
        (restrictPointsι _ (liesIn hL V) (liesIn_of_hom hL V))).app _ C')) := by
  have h' := isSuspension_underlyingPullback
    (ClassicalPrestack.deRhamMap (chartChains hL V hH 𝒜 F)) h
  have hs' := bijective_hoPullback_openChains_restrict hL hH 𝒜 F hV hs hM (hC.of_isSuspension h')
  have := hM _ hC _ h'
  rw [dmodPullback_comp_eq] at this
  exact @Function.Injective.subsingleton _ _ _ hs'.1 this

/-- **Maps of crystals on the chains are seen on two charts of the curve.** -/
theorem eq_of_map_chartChains {V₁ V₂ : X.left.Opens} (hV : V₁ ⊔ V₂ = ⊤) (hV₁ : IsAffineOpen V₁)
    (hV₂ : IsAffineOpen V₂) {s₁ : Γ(X.left, V₁)} {s₂ : Γ(X.left, V₂)} (hs₁ : IsCoordinate X.hom s₁)
    (hs₂ : IsCoordinate X.hom s₂) {b : ℤ}
    {M N : (Prestack.QCoh (localFibre hL (identity (heckeColour.{u} 0))).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hM₁ : (dmodPullback (chartChains hL V₁ hH 𝒜 F)).app _ M ∈
      leftOrthogonal _ {N | HasChartBound _ b N})
    (hN₁ : HasChartBound _ b ((dmodPullback (chartChains hL V₁ hH 𝒜 F)).app _ N))
    (hM₂ : (dmodPullback (chartChains hL V₂ hH 𝒜 F)).app _ M ∈
      leftOrthogonal _ {N | HasChartBound _ b N})
    (hN₂ : HasChartBound _ b ((dmodPullback (chartChains hL V₂ hH 𝒜 F)).app _ N))
    {f g : hoObj M ⟶ hoObj N}
    (h₁ : (hoPullback (chartChains hL V₁ hH 𝒜 F)).map f =
      (hoPullback (chartChains hL V₁ hH 𝒜 F)).map g)
    (h₂ : (hoPullback (chartChains hL V₂ hH 𝒜 F)).map f =
      (hoPullback (chartChains hL V₂ hH 𝒜 F)).map g) : f = g := by
  obtain ⟨hc₁, ha₁⟩ := exists_cutOut_liesIn hL hV₁
  obtain ⟨hc₂, ha₂⟩ := exists_cutOut_liesIn hL hV₂
  refine eq_of_two_restrictPoints hc₁ hc₂ (fun a ha => liesIn_of_mem_closedLocus hL hV ha)
    (ha₁ _) (ha₂ _) (liesIn_of_hom hL V₁) (liesIn_of_hom hL V₂) (fun C C' hC hC' => ?_) ?_ ?_
  · have h : HasChartBound _ b ((dmodPullback (chartChains hL V₂ hH 𝒜 F)).app _ C.as.as) :=
      hN₂.pullback_of_cutOut hc₁ _ hC
    exact subsingleton_hom_restrict hL hH 𝒜 F hV₂ hs₂ hM₂ h hC'
  · exact map_eq_of_map_comp _ _
      (bijective_hoPullback_openChains_restrict hL hH 𝒜 F hV₁ hs₁ hM₁ hN₁).1 h₁
  · exact map_eq_of_map_comp _ _
      (bijective_hoPullback_openChains_restrict hL hH 𝒜 F hV₂ hs₂ hM₂ hN₂).1 h₂

end LocalHecke

end SatakeTheory
