import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs
import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.PositionBounds
import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Bounds by positions of sums

Sheaves over one label are crystals on the affine Grassmannian at a rational point, and sums go to
sums.  So the values of a functor that preserves finite sums are bounded by positions when those of
simple objects are coconnective there.

## Main results

* `SatakeTheory.mem_perverseCoconnective_of_isFiberSum`: sums of coconnective restrictions.
* `SatakeTheory.OneLabelFunctor.hasPositionBound`: all values are bounded by positions.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

open LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- Sheaves over one label as crystals on the affine Grassmannian at a rational point. -/
def fibreCrystal : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} 0))) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) :=
  colourCrystal hL hH _ (alone (heckeColour.{u} 0)) ≫ dmodPullback (grassmannianChains hL 0) ≫
    dmodPullback (grassmannianGerbeAt.inclusion x)

theorem preservesSmallColimits_fibreCrystal :
    SSet.PreservesSmallColimits.{u} (fibreCrystal hL hH x) := by
  have := (isEquivalence_toCrystals hL hH (FactorisationOperad.single (heckeColour.{u} 0))).1
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_colourCrystal hL hH _ _)
    (PresentableObj.preservesSmallColimits_comp
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
      (Prestack.preservesSmallColimits_underlyingPullback_field _))

/-- This is the restriction. -/
theorem nonempty_iso_fibreCrystal [InnerFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))]
    (M : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} 0))) : SSet.{u + 1}) _⦋0⦌)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))) :
    Nonempty (hoObj (fibreRestriction M.1 hM x) ≅ hoObj ((fibreCrystal hL hH x).app _ M)) := by
  obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL hH M hM
  have h₁ : (fibreCrystal hL hH x).app _ M = (dmodPullback (grassmannianGerbeAt.inclusion x)).app _
      ((dmodPullback (grassmannianChains hL 0)).app _ ((colourCrystal hL hH _
        (alone (heckeColour.{u} 0))).app _ M)) := rfl
  rw [h₁]
  let e' := (hoPullback (grassmannianGerbeAt.inclusion x)).mapIso e
  exact ⟨e'⟩

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))] {J : Type u}

/-- This on homotopy categories. -/
@[reducible] def fibreCrystalHo : StableHomotopy (isStableCategory_fibreQCat
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)
      (FactorisationOperad.single (heckeColour.{u} 0))) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (grassmannianGerbeAt (H := H) x).deRham) :=
  StableHomotopy.map _ _ (fibreCrystal hL hH x)

/-- **Coproducts of coconnective crystals** are coconnective. -/
theorem hasChartBound_fibreCrystal_of_isColimit {B : J → StableHomotopy
    (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (FactorisationOperad.single (heckeColour.{u} 0)))}
    {c : Cofan B} (hc : IsColimit c)
    (h : ∀ j, chartBounded (grassmannianGerbeAt x) 0 ((fibreCrystalHo hL hH x).obj (B j))) :
    chartBounded (grassmannianGerbeAt x) 0 ((fibreCrystalHo hL hH x).obj c.pt) := by
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} 0)))
  have hT := Prestack.isStableCategory_qcoh (grassmannianGerbeAt (H := H) x).deRham
  have := hT.quasicategory
  have : PreservesColimitsOfShape (Discrete J) (fibreCrystalHo hL hH x) :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _
      (isCocomplete_fibre_sheafFamily (leftFibrations_localPoints hL) _) (fun _ hS =>
        (preservesSmallColimits_iff _).1 (preservesSmallColimits_fibreCrystal hL hH x) _
          fun _ => hS) J
  exact chartBounded.of_isColimit _ hc fun j => h j.as

/-- The bound is that of the restriction. -/
theorem mem_perverseCoconnective_fibreRestriction_iff
    (M : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} 0))) : SSet.{u + 1}) _⦋0⦌)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))) :
    fibreRestriction M.1 hM x ∈ perverseCoconnective (grassmannianGerbeAt x) ↔
      chartBounded (grassmannianGerbeAt x) 0 ((fibreCrystalHo hL hH x).obj (hoObj M)) := by
  obtain ⟨e⟩ := nonempty_iso_fibreCrystal hL hH x M hM
  rw [mem_perverseCoconnective_iff_hasChartBound]
  change _ ↔ HasChartBound (grassmannianGerbeAt x) 0 ((fibreCrystal hL hH x).app _ M)
  exact ⟨fun h => h.of_retract (.ofIso e.symm), fun h => h.of_retract (.ofIso e)⟩

include hL hH in
/-- **Sums of sheaves with coconnective restrictions** have coconnective restrictions. -/
theorem mem_perverseCoconnective_of_isFiberSum {M : J → (localHeckeSheaves k H X) _⦋0⦌}
    {N : (localHeckeSheaves k H X) _⦋0⦌}
    {hM : ∀ j, (M j).1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    {hN : N.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    {i : ∀ j, HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) (M j) ⟶
      HomotopyCategory.mk N}
    (hi : ∀ j, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift
        (𝟙 (FactorisationOperad.single (heckeColour.{u} 0))) (i j))
    (h : IsFiberSum (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) (FactorisationOperad.single (heckeColour.{u} 0)) i)
    (hx : ∀ j, fibreRestriction (M j) (hM j) x ∈ perverseCoconnective (grassmannianGerbeAt x)) :
    fibreRestriction N hN x ∈ perverseCoconnective (grassmannianGerbeAt x) := by
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let s := nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} 0))
  have : Quasicategory (localHeckeSheaves k H X : SSet.{u + 1}) := quasicategory_of_innerFibration q
  let K : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (FactorisationOperad.single (heckeColour.{u} 0))) ⥤
    (indexFunctor q).Fiber (nerveEquiv s) := fibreToFiber q s
  have : K.IsEquivalence := isEquivalence_fibreToFiber q s
  have hv {A : (localHeckeSheaves k H X) _⦋0⦌}
      (hA : A.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) :
      A ∈ (fibre q s).obj _ := (vertex_mem_fibre_iff q s A).2 hA
  let m (j : J) : (fibre q s : SSet.{u + 1}) _⦋0⦌ := ⟨M j, hv (hM j)⟩
  let n : (fibre q s : SSet.{u + 1}) _⦋0⦌ := ⟨N, hv hN⟩
  let i' (j : J) : K.obj (hoObj (m j)) ⟶ K.obj (hoObj n) := ⟨i j, hi j⟩
  obtain ⟨hc⟩ := (isFiberSum_iff i').1 h
  obtain ⟨a, ha⟩ : ∃ a : ∀ j, (hoObj (m j) : StableHomotopy _) ⟶ hoObj n,
      (fun j => K.map (a j)) = i' :=
    ⟨fun j => K.preimage (i' j), funext fun j => K.map_preimage _⟩
  rw [← ha] at hc
  have hc' := isColimitOfReflects K ((isColimitMapCoconeCofanMkEquiv K _ a).symm hc)
  have h' := hasChartBound_fibreCrystal_of_isColimit hL hH x hc' fun j =>
    (mem_perverseCoconnective_fibreRestriction_iff hL hH x (m j) (hM j)).1 (hx j)
  exact (mem_perverseCoconnective_fibreRestriction_iff hL hH x n hN).2 h'

end

/-! ### Values of a monoidal functor -/

/-- The join of one step is the step. -/
theorem joinSteps_zero : joinSteps.{u} 0 1 = 𝟙 (steps 1) :=
  stepsHom_ext_of_imp (fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    fun (a : Fin 1) (a' : Fin 1) ⟨_, h⟩ => (lt_irrefl a' (Subsingleton.elim a a' ▸ h)).elim

/-- A value is the join of itself. -/
theorem OneLabelFunctor.isValueJoin_obj {C 𝒳 : Type*} [Category* C] [MonoidalCategory C]
    [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}} (F : OneLabelFunctor C P) (V : Fin 1 → C) :
    F.IsValueJoin V (joinSteps 0 1) (F.toFunctor.obj (V 0)) := by
  have := F.isHomLift_map (𝟙 (V 0))
  have h := IsHomLift.domain_eq P (𝟙 (steps 1)) (F.toFunctor.map (𝟙 (V 0)))
  have h' : P.IsStronglyCocartesian (𝟙 (steps 1)) (𝟙 (F.toFunctor.obj (V 0))) :=
    have := IsHomLift.id h
    inferInstance
  have e : positionMap (steps.{u} 1) (0 : Fin 1) = 𝟙 _ :=
    (positionMap_steps 0).trans ((Category.id_comp _).symm.trans (comp_singleStep_zero _))
  refine ⟨_, 𝟙 _, ⟨h, fun b => ?_⟩, joinSteps_zero ▸ h'⟩
  obtain rfl := Subsingleton.elim 0 b
  exact ⟨𝟙 _, e ▸ h'⟩

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}

/-- **The values of a monoidal functor are bounded by positions** when they are perverse on the
Grassmannian, and simple of the right weights for simple representations. -/
theorem OneLabelFunctor.hasPositionBound [PreservesFiniteCoproducts F.toFiber]
    (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A)
    (hperverse : ∀ {U : Fin 1 → FDComod.{u, u} k A} {M : (localHeckeSheaves k H X) _⦋0⦌},
      F.IsValueJoin U (joinSteps 0 1) (HomotopyCategory.mk M) →
        ∀ hM, IsShiftedPerverse (n := 0) M hM)
    (hsimple : ∀ {V : FDComod.{u, u} k A} {μ : Module.Dual ℤ Λ} {M}, Simple V →
      Pd.IsHighestWeight V μ → F.toFunctor.obj V = HomotopyCategory.mk M →
        ∀ hM x, IsSimpleOfWeightAt P M hM x μ.toAddMonoidHom) (V : FDComod.{u, u} k A)
    (hM : (F.toFunctor.obj V).as.as.1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) :
    HasPositionBound P (F.toFunctor.obj V).as.as hM := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  apply hasPositionBound_of_isPerverse (P := P) hH (hperverse (F.isValueJoin_obj fun _ => V) hM)
  intro x
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hA.isSemisimple_comod.isSemisimpleObject V
  have hc : IsColimit (Cofan.mk V fun j => b.ι j ≫ e.inv) :=
    hb.isColimit.ofIsoColimit (Cofan.ext e.symm fun _ => rfl)
  have hs := (isFiberSum_of_preservesFiniteCoproducts (F := F.toFiber) _ hc).comp_equiv
    Equiv.ulift.{u}
  have hS' (j : ULift.{u} (Fin n)) : (F.toFunctor.obj (S j.down)).as.as.1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)) := by
    have := F.isHomLift_map (𝟙 (S j.down))
    have h := IsHomLift.domain_eq (indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))) (𝟙 (steps 1))
        (F.toFunctor.map (𝟙 (S j.down)))
    exact nerveEquiv.injective h
  refine mem_perverseCoconnective_of_isFiberSum (leftFibrations_chains (X := X) hH).1 hH x
    (hM := hS') (fun j => F.isHomLift_map _) hs fun j => ?_
  obtain ⟨μ, hμ, -⟩ :=
    ((representationsOfReductiveGroups_proved k A _ hA Pd).2.1 (S j.down) (hS _)).2.1
  exact (hsimple (hS _) hμ rfl _ x).2.1.1.2

end SatakeTheory
