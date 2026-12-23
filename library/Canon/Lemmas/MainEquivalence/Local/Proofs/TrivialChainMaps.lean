import Canon.Lemmas.FurtherTheory.TStructure.Suspension
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdlePoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitJoins

/-!
# Maps from joins of units to a diagonal are seen at the trivial chains

Let a join of units be a sheaf over one colour and let `N` be a sheaf that is supported where two
labels agree, and whose inverse shift has the bound at the trivial chains.  Then a map from the join
to `N` is determined by its crystal at the trivial chains, even after a fixed map from the structure
sheaf.

## Main results

* `SatakeTheory.exists_injective_trivialCrystalHo_map`: maps that are seen at a chart.
* `SatakeTheory.OneLabelFunctor.exists_injective_trivialCrystalHo_map`: sheaves on a diagonal.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  InfinityCat
open DerivedGeometry.Prestack hiding dmodPullback
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap dmodPullback)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

/-- Isomorphic functors have the same equations between composites. -/
theorem comp_map_eq_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (θ : F ≅ G)
    {A N : C} {E : D} (η : E ⟶ G.obj A) {g g' : A ⟶ N}
    (h : (η ≫ θ.inv.app A) ≫ F.map g = (η ≫ θ.inv.app A) ≫ F.map g') :
    η ≫ G.map g = η ≫ G.map g' := by
  have key (g : A ⟶ N) : η ≫ G.map g = ((η ≫ θ.inv.app A) ≫ F.map g) ≫ θ.hom.app N := by simp
  rw [key, key, h]

/-- Functors that preserve small colimits keep suspensions. -/
theorem isSuspension_app {C D : SSet.{u + 1}} (hC : IsStableCategory C) (hD : IsStableCategory D)
    {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{u} F) {x y : C _⦋0⦌}
    (h : InfinityCat.IsSuspension C x y) :
    InfinityCat.IsSuspension D (F.app _ x) (F.app _ y) := by
  have := hC.quasicategory
  have := hD.quasicategory
  exact isSuspension_map (fun d v hv => (InfinityCat.preservesSmallColimits_iff _).1 hF
    (Λ[2, 0] : SSet.{u + 1}) (fun n => inferInstance) d v hv)
    (fun v hv => isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero hv) h

/-- An object is the suspension of its inverse shift. -/
theorem StableHomotopy.isSuspension {C : SSet.{u}} {hC : IsStableCategory C}
    (N : StableHomotopy hC) : InfinityCat.IsSuspension C (N⟦(-1 : ℤ)⟧).as.as N.as.as := by
  have := hC.quasicategory
  let _ := suspensionHasShift hC
  exact FurtherTheory.isShift_one_iff.1 ((isShift_iff (suspensionShiftIso hC) hC 1 _ _).2
    ⟨(shiftFunctorCompIsoId (StableHomotopy hC) (-1 : ℤ) 1 (neg_add_cancel 1)).app N⟩)

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}

/-- Maps from a unit on chains are seen at the trivial chains. -/
theorem IsChainUnit.injective_map_trivialFibre {ρ : FactorisationOperation.{u + 1}}
    {E F G : (QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌} (hE : IsChainUnit hL hH E)
    (hG : InfinityCat.IsSuspension _ G F) {B : Type u} [CommRing B] [Algebra k B]
    {x : (colourTuples X ρ.colour).obj (CommAlgCat.of k B)} (hx : IsTupleChart ρ.colour x)
    (h : HasContractibleMaps (chartCrystal hH x E) (chartCrystal hH x G)) :
    Function.Injective ((hoPullback (trivialFibre hL hH ρ)).map : (hoObj E ⟶ hoObj F) → _) := by
  rw [chartCrystal_eq, chartCrystal_eq] at h
  have h₁ := injective_hoPullback_trivialIdle (hH := hH) hx
    (isSuspension_underlyingPullback _ hG) h
  have h₂ := h₁.comp (bijective_map_idleFibreι (F := F) hE.zeroOver).1
  have e : hoPullback (trivialFibre hL hH ρ) =
      hoPullback (idleFibreι hL) ⋙ hoPullback (trivialIdle hL ρ hH) :=
    (congrArg (fun G => (hoFunctor.map G).toFunctor)
      (dmodPullback_comp_eq (trivialIdle hL ρ hH) (idleFibreι hL))).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
  rw [e]
  exact h₂

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

variable (hL) in
/-- The crystals at the trivial chains are those at the trivial chains over an operation. -/
theorem nonempty_trivialCrystalHo_iso_comp {Y W : FactorisationOperad.{u + 1}} (f : Y ⟶ W)
    (s : Fin W.index.card) : Nonempty (trivialCrystalHo hL hH W s ≅
      (colourCrystalHo hL hH W s ⋙ transportPullbackHo hL (toOutputIdentity s f)) ⋙
        hoPullback (trivialFibre hL hH ⟨Y, W, f, s⟩)) := by
  have := fun Z : ClassicalPrestack k => (isStableCategory_qcoh Z.deRham).quasicategory
  have h : AreNaturallyEquivalent (dmodPullback (trivialFibre hL hH (colourIdentity W s)) ≫
        dmodPullback (ofFunctorMap (restrictTuples X (toOutputIdentity s f))))
      (dmodPullback (localTransport hL (toOutputIdentity s f)) ≫
        dmodPullback (trivialFibre hL hH ⟨Y, W, f, s⟩)) := by
    obtain ⟨α⟩ := nonempty_trivialFibre_transport hL hH (toOutputIdentity s f)
    have h := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).symm
    rwa [← dmodPullback_comp_eq, ← dmodPullback_comp_eq]
  have e : dmodPullback (ofFunctorMap (restrictTuples X (toOutputIdentity s f))) = 𝟙 _ :=
    dmodPullback_based_id (ofFunctor (colourTuples X (W.colour s)))
  rw [e, Category.comp_id] at h
  obtain ⟨θ⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ W)
    (hD := isStableCategory_qcoh _) (h.comp_left (colourCrystal hL hH W s))
  exact ⟨θ ≪≫ eqToIso ((StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _).trans
    (congrArg (colourCrystalHo hL hH W s ⋙ ·)
      (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _)))⟩

section Joins

variable (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {s : Fin W.index.card} (hs : ∀ s', s' = s)
  {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) Y)}
  (hA : ∀ r, IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as))
  {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)} (hN : trivialCoaisle hL hH W (N⟦(-1 : ℤ)⟧))

include hs hA

/-- **Maps from joins of units** are seen on one map from the structure sheaf at the trivial chains
if there are no maps to the inverse shift at a chart. -/
theorem exists_injective_trivialCrystalHo_map {B : Type u} [CommRing B] [Algebra k B]
    {x : (colourTuples X (W.colour s)).obj (CommAlgCat.of k B)} (hx : IsTupleChart (W.colour s) x)
    (hN : ∀ {a G}, Nonempty (hoObj a ≅ hoObj (structureSheaf _)) →
      Nonempty ((trivialCrystalHo hL hH W s).obj (N⟦(-1 : ℤ)⟧) ≅ hoObj G) →
        HasContractibleMaps a ((dmodPullback (specToFunctor x)).app _ G)) :
    ∃ (E : StableHomotopy (isStableCategory_qcoh (ofFunctor (colourTuples X (W.colour s))).deRham))
      (η : E ⟶ (trivialCrystalHo hL hH W s).obj ((sheafTransport hq f).obj A)),
      Nonempty (E ≅ hoObj (structureSheaf _)) ∧ Function.Injective
        fun g : (sheafTransport hq f).obj A ⟶ N => η ≫ (trivialCrystalHo hL hH W s).map g := by
  obtain ⟨n, i, h, x', pr, b, t, hi, ht, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f s
  have hE : IsChainUnit hL hH (b.app _ A.as.as) :=
    .of_prod h (fun j => hA (i j)) (sheafClass_eq_prod ht A.as.as)
  have : (colourCrystalHo hL hH W s).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_colourCrystal hL hH hs)
  have hM := isSuspension_app (isStableCategory_fibreQCat _ _ W) (isStableCategory_qcoh _)
    (preservesSmallColimits_colourCrystal hL hH W s) N.isSuspension
  have hF := hE.injective_map_trivialFibre (isSuspension_underlyingPullback
    (deRhamMap (localTransport hL (toOutputIdentity s f))) hM) hx
      (hN hE.nonempty_chartCrystal_iso (nonempty_trivialCrystal_iso f s _))
  obtain ⟨θ⟩ := nonempty_trivialCrystalHo_iso_comp (hH := hH) hL f s
  let η := (hoPullback (trivialFibre hL hH ⟨Y, W, f, s⟩)).map (adj.homEquiv _ _ (φ.inv.app A))
  refine ⟨_, η ≫ θ.inv.app _, sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
    (hE.pullbackClass_eq.trans (sheafClass_structureSheaf _).symm)), fun g g' hg => ?_⟩
  refine (colourCrystalHo hL hH W s).map_injective
    ((cancel_epi (φ.app A).inv).1 ((adj.homEquiv _ _).injective (hF ?_)))
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  exact ((hoPullback _).map_comp _ _).trans ((comp_map_eq_of_iso θ η hg).trans
    ((hoPullback _).map_comp _ _).symm)

include hN in
/-- **Maps from joins of units to sheaves on a diagonal** are seen on one map from the structure
sheaf at the trivial chains. -/
theorem exists_injective_trivialCrystalHo_map_of_isSupportedOnDiagonal {i j : (W.colour s).Label}
    (hij : i ≠ j)
    (hN' : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) i j N) :
    ∃ (E : StableHomotopy (isStableCategory_qcoh (ofFunctor (colourTuples X (W.colour s))).deRham))
      (η : E ⟶ (trivialCrystalHo hL hH W s).obj ((sheafTransport hq f).obj A)),
      Nonempty (E ≅ hoObj (structureSheaf _)) ∧ Function.Injective
        fun g : (sheafTransport hq f).obj A ⟶ N => η ≫ (trivialCrystalHo hL hH W s).map g := by
  obtain ⟨B, _, _, _, x, D, τ, hx, hD, hτ⟩ := exists_tupleChart_derivation X hij
  refine exists_injective_trivialCrystalHo_map hq hs hA hx fun {a G} ha hg => ?_
  have hb := (hN s).of_iso hg.some
  refine hasContractibleMaps_of_isZero hD ha.some (fun n hn =>
    hx.chartsVanish (F := G) hb (by push_cast; lia)) ?_
  have h₀ := isZero_away_of_isSupportedOnDiagonal (hL := hL) (hH := hH) hq (N := N⟦(-1 : ℤ)⟧)
    (fun hr hC => by
      obtain ⟨e⟩ := ((hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).isExact
        hr.toIsUnaryMap).nonempty_negShiftIso N
      exact ((shiftFunctor _ (-1 : ℤ)).map_isZero (hN' hr hC)).of_iso e) hτ
  exact isZero_app_of_iso _ _ hg h₀

end Joins

namespace OneLabelFunctor

variable {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}
  {U : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) (steps 1))}
  (i : F.toFunctor.obj (𝟙_ C) ≅ ((hasColourStrata_sheafTransport
    (localLabelledSpace hL hH) hq).realisation.incl (steps 1)).obj U)
  (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom)
  (hU : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ U.as.as))
  {m : ℕ} {W : FactorisationOperad.{u + 1}} {f : steps m ⟶ W}
  {J : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)}
  (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f (((hasColourStrata_sheafTransport
    (localLabelledSpace hL hH) hq).realisation.incl W).obj J))
  {s : Fin W.index.card} (hs : ∀ s', s' = s)
  {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)} (hN : trivialCoaisle hL hH W (N⟦(-1 : ℤ)⟧))

include hi hU hJ hs hN

/-- **Maps from joins of units to sheaves on a diagonal** are seen on one map from the structure
sheaf at the trivial chains. -/
theorem exists_injective_trivialCrystalHo_map {a b : (W.colour s).Label} (hab : a ≠ b)
    (hN' : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) a b N) :
    ∃ (E : StableHomotopy (isStableCategory_qcoh (ofFunctor (colourTuples X (W.colour s))).deRham))
      (η : E ⟶ (trivialCrystalHo hL hH W s).obj J), Nonempty (E ≅ hoObj (structureSheaf _)) ∧
      Function.Injective fun g : J ⟶ N => η ≫ (trivialCrystalHo hL hH W s).map g := by
  obtain ⟨A, ⟨j⟩, hA⟩ := exists_isChainUnit i hi hU hJ
  obtain ⟨E, η, hE, hη⟩ :=
    exists_injective_trivialCrystalHo_map_of_isSupportedOnDiagonal hq hs hA hN hab hN'
  exact ⟨E, η ≫ (trivialCrystalHo hL hH W s).map j.hom, hE, fun g g' hg =>
    (cancel_epi j.hom).1 (hη (by simpa using hg))⟩

end OneLabelFunctor

end SatakeTheory

end
