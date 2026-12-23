import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Unique.Values.ComoduleDuals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeWeights
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Local factors at a representation and its dual

Let two monoidal functors to half-twisted sheaves have the same value at the unit and the right
weights.  If their values at an irreducible representation and at its dual differ by classes of the
curve, over an open or everywhere, the two classes are inverse there.

## Main results

* `SatakeTheory.LocalHecke.pullbackClass_mul_eq_one`: over an open.
* `SatakeTheory.LocalHecke.mul_eq_one_of_stepClass`: everywhere.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.CrystalPoint (openDeRham)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- A product of a zero sheaf with a class is zero. -/
theorem isZero_of_sheafClass_eq_mul {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k}
    {K N : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {e : SheafClasses Y.deRham}
    (h : sheafClass K = e * sheafClass N) (hN : IsZero (hoObj N)) : IsZero (hoObj K) :=
  (Tori.isZero_iff_forall_homologyVanishes (hoObj K)).2 fun _ n =>
    valueVanishes_of_sheafClass_eq_mul h
      (fun m => (Tori.isZero_iff_forall_homologyVanishes (hoObj N)).1 hN _ m) n

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {U : X.left.Opens}

include hH hA in
/-- If classes of the curve are known from their product with a sheaf, those of an open are known
from their product with its restriction. -/
theorem injective_mul_classIn (hU : IsAffineOpen U) {y : (twistedIndex k H X).Fiber (steps 1)}
    (hy : Function.Injective fun c : SheafClasses (LanglandsStatement.schemeDeRham X) =>
      pullbackClass (kindCurve hL true) c * stepClass hL y) :
    Function.Injective fun c : SheafClasses (CrystalPoint.schemePrestack (openOver U)).deRham =>
      pullbackClass (curveIn hL U) c * classIn hL U y := by
  intro c d h
  obtain ⟨a, -, hmul, ha⟩ := exists_baseObjects (k := k) (H := H) (X := X) hL hH hA
  obtain ⟨push, hp, hpush⟩ := exists_pushedClasses hL hH hA hU
  obtain ⟨z, hz⟩ := exists_fiber_isAction (hasTuples_automorphicFamily hH hA) hmul (push c) y
  have hz' := classIn_eq_mul (U := U) hL ((ha _ _ _ y.2 z.2).1 hz)
  rw [hp] at hz'
  obtain ⟨L, -, -, -, hL'⟩ := hpush z
  have := hy ((hL' c y hz').symm.trans (hL' d y (hz'.trans h)))
  rw [← hp c, this, hp]

attribute [local instance] preadditiveCrystals

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)}
  (hHd : HopfAlgebra.IsReductive k A) (e : F.toFiber.obj (𝟙_ _) ≅ G.toFiber.obj (𝟙_ _))
  {a : SheafClasses (LanglandsStatement.schemeDeRham X) → TwistedHo k H X}
  (hmul : ∀ c d, IsBaseProduct (twistedIndex k H X) (a c) (a d) (a (c * d)))

include hH hA hHd e hmul in
/-- **Local factors at a representation and its dual** are inverse, for any restriction to crystals
that turns base objects into classes. -/
theorem map_mul_eq_one {Y : ClassicalPrestack k}
    {J : (twistedIndex k H X).Fiber (steps 1) ⥤ HoCrystals Y} {B : Prestack k} {g : Y.deRham ⟶ B}
    {σ : SheafClasses (LanglandsStatement.schemeDeRham X) →* SheafClasses B}
    (hJ : ∀ {c y z}, IsLocalAction (twistedIndex k H X) a J c y z ↔
      sheafClass (J.obj z).as.as = pullbackClass g (σ c) * sheafClass (J.obj y).as.as)
    {p : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hp : IsLocalUnit (twistedIndex k H X) a J p)
    (hff : ∀ V W : FDComod.{u, u} k A, Function.Bijective fun f : V ⟶ W => J.map (F.toFiber.map f))
    (hinj : Function.Injective fun c : SheafClasses B =>
      pullbackClass g c * sheafClass (J.obj (G.toFiber.obj (𝟙_ _))).as.as)
    {V : FDComod.{u, u} k A} [Simple V] [HasRightDual V]
    {c d : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hw : ∀ (W : FDComod.{u, u} k A) (y : (twistedIndex k H X).Fiber (steps 1))
      (s : J.obj (F.toFiber.obj W) ⟶ J.obj y) (t : J.obj y ⟶ J.obj (F.toFiber.obj W)), Simple W →
        s ≫ t = 𝟙 _ → IsAction (twistedIndex k H X) (a (c * d)) (G.toFiber.obj (𝟙_ _)).1 y.1 →
          Nonempty (W ≅ 𝟙_ _))
    (hc : IsLocalAction (twistedIndex k H X) a J c (G.toFiber.obj V) (F.toFiber.obj V))
    (hd : IsLocalAction (twistedIndex k H X) a J d (G.toFiber.obj (Vᘁ : FDComod.{u, u} k A))
      (F.toFiber.obj (Vᘁ : FDComod.{u, u} k A))) : σ (c * d) = 1 := by
  obtain ⟨i, r, hir⟩ := exists_unit_retract hHd.isSemisimple_comod (V := V)
  have key := OneLabelFunctor.isLocalAction_unit (hasTuples_automorphicFamily hH hA) hmul hp
    (fun V hV => exists_simple_retract hHd.isSemisimple_comod hV) hff
    exists_eq_comp_of_simple_comod hir hc hd hw fun Q hQ h h' => ?_
  · refine hinj ((hJ.1 key).symm.trans ((sheafClass_eq_iff.2 ⟨J.mapIso e⟩).trans ?_))
    exact ((congrArg (· * _) (map_one (pullbackClass g))).trans (one_mul _)).symm
  · let T := F.toFiber ⋙ J
    have : T.Full := ⟨fun f => (hff _ _).2 f⟩
    have : T.Faithful := ⟨fun h => (hff _ _).1 h⟩
    have hS := isStableCategory_qcoh B
    have := hS.quasicategory
    obtain ⟨z, hz⟩ := hS.exists_zero
    have hz' : IsZero (hoObj ((underlyingPullback g).app _ z)) :=
      Tori.isZero_sheafPullback g (N := hoObj z) (InfinityCat.isZero_hoObj hz)
    have hN := pullbackClass_sheafClass g z
    -- the product is the class of the zero sheaf
    have hcd : σ (c * d) = sheafClass z := by
      obtain ⟨K, hK⟩ := exists_sheafClass_eq
        (pullbackClass g (sheafClass z) * sheafClass (J.obj (G.toFiber.obj (𝟙_ _))).as.as)
      have hK' : IsZero (hoObj K) :=
        isZero_of_sheafClass_eq_mul (hK.trans ((congrArg (· * _) hN).trans (mul_comm _ _))) hz'
      exact hinj ((hJ.1 h).symm.trans ((sheafClass_eq_iff.2 ⟨(T.map_isZero hQ).iso hK'⟩).trans hK))
    have h₀ : IsZero (T.obj (V ⊗ (Vᘁ : FDComod.{u, u} k A))) :=
      isZero_of_sheafClass_eq_mul ((hJ.1 h').trans ((congrArg (· * _)
        ((congrArg _ hcd).trans hN)).trans (mul_comm _ _))) hz'
    refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) (Simple.not_isZero (𝟙_ (FDComod.{u, u} k A)))
    rw [← hir, (IsZero.of_full_of_faithful_of_isZero T _ h₀).eq_of_tgt i 0, zero_comp]

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  (hF : F.HasWeights P Pd) (hG : G.HasWeights P Pd)
  (hcan : Function.Injective fun c : SheafClasses (LanglandsStatement.schemeDeRham X) =>
    pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj (𝟙_ _)))
  {x : testScheme (CommAlgCat.of k k) ⟶ X} {V : FDComod.{u, u} k A} [Simple V] [HasRightDual V]
  {c d : SheafClasses (LanglandsStatement.schemeDeRham X)}

include hH hA hHd e hF hG hcan

/-- **Over an open** the local factors at a representation and its dual are inverse. -/
theorem pullbackClass_mul_eq_one (hU : IsAffineOpen U) (hx : Set.range x.left ⊆ U)
    (hff : ∀ V W : FDComod.{u, u} k A, Function.Bijective fun f : V ⟶ W =>
      (crystalsIn hL U).map (F.toFiber.map f))
    (hc : classIn hL U (F.toFiber.obj V) = pullbackClass (curveIn hL U)
      (pullbackClass (openDeRham U) c) * classIn hL U (G.toFiber.obj V))
    (hd : classIn hL U (F.toFiber.obj (Vᘁ : FDComod.{u, u} k A)) = pullbackClass (curveIn hL U)
      (pullbackClass (openDeRham U) d) * classIn hL U (G.toFiber.obj (Vᘁ : FDComod.{u, u} k A))) :
    pullbackClass (openDeRham U) (c * d) = 1 := by
  obtain ⟨a, -, hmul, ha⟩ := exists_baseObjects (k := k) (H := H) (X := X) hL hH hA
  have ha (c) (y z : (twistedIndex k H X).Fiber (steps 1)) :
      IsAction (twistedIndex k H X) (a c) y.1 z.1 ↔
        stepClass hL z = pullbackClass (kindCurve hL true) c * stepClass hL y := ha c _ _ y.2 z.2
  obtain ⟨p, -, hp⟩ := exists_isLocalUnit_crystalsIn hL hH hA ha hU
  have hJ {c y z} := isLocalAction_iff (U := U) (y := y) (x := z) (c := c) hL hH hA hmul ha
  exact map_mul_eq_one hH hA hHd e hmul hJ hp hff (injective_mul_classIn hL hH hA hU hcan)
    (fun W y s t hW hst hy => nonempty_iso_unit_of_retract hL hH hF hG hHd hx
      (classIn_eq_mul hL ((ha _ _ _).1 hy)) hst) (hJ.2 hc) (hJ.2 hd)

/-- **On the curve** the factors at a representation and its dual are inverse. -/
theorem mul_eq_one_of_stepClass (x : testScheme (CommAlgCat.of k k) ⟶ X) (hff : F.IsFullyFaithful)
    (hc : stepClass hL (F.toFiber.obj V) =
      pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj V))
    (hd : stepClass hL (F.toFiber.obj (Vᘁ : FDComod.{u, u} k A)) = pullbackClass
      (kindCurve hL true) d * stepClass hL (G.toFiber.obj (Vᘁ : FDComod.{u, u} k A))) :
    c * d = 1 := by
  obtain ⟨a, -, hmul, ha⟩ := exists_baseObjects (k := k) (H := H) (X := X) hL hH hA
  have ha (c) (y z : (twistedIndex k H X).Fiber (steps 1)) :
      IsAction (twistedIndex k H X) (a c) y.1 z.1 ↔
        sheafClass ((stepCrystals hL).obj z).as.as =
          pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c *
            sheafClass ((stepCrystals hL).obj y).as.as :=
    (ha c _ _ y.2 z.2).trans (stepClass_eq_mul_iff hL)
  have hex (c y) := exists_fiber_isAction (hasTuples_automorphicFamily hH hA) hmul c y
  have hone (y : (twistedIndex k H X).Fiber (steps 1)) :
      pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) 1 *
        sheafClass ((stepCrystals hL).obj y).as.as = sheafClass ((stepCrystals hL).obj y).as.as :=
    (congrArg (· * _) (map_one (pullbackClass _))).trans (one_mul _)
  have hJ {c : SheafClasses (LanglandsStatement.schemeDeRham X)}
      {y z : (twistedIndex k H X).Fiber (steps 1)} :
      IsLocalAction (twistedIndex k H X) a (stepCrystals hL) c y z ↔
        sheafClass ((stepCrystals hL).obj z).as.as =
          pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c *
            sheafClass ((stepCrystals hL).obj y).as.as := by
    refine ⟨fun ⟨w, hw, h⟩ => (sheafClass_eq_iff.2 h).trans ((ha _ _ _).1 hw), fun h => ?_⟩
    obtain ⟨w, hw⟩ := hex c y
    exact ⟨w, hw, sheafClass_eq_iff.1 (h.trans ((ha _ _ _).1 hw).symm)⟩
  have := hff.full_toFiber
  have := hff.faithful_toFiber
  refine map_mul_eq_one (F := F) (G := G) (σ := MonoidHom.id _) (p := 1) hH hA hHd e hmul hJ
    ⟨fun {y z} h => ?_, fun {y z w} h hw => ?_⟩ (fun V W => ?_) (fun c d h => ?_)
    (fun W y s t hW hst hy => ?_) (hJ.2 ((stepClass_eq_mul_iff hL).1 hc))
    (hJ.2 ((stepClass_eq_mul_iff hL).1 hd))
  · exact sheafClass_eq_iff.1 (((ha _ _ _).1 h).trans (hone y)).symm
  · exact (ha _ _ _).2 (((ha _ _ _).1 hw).trans (congrArg _ (sheafClass_eq_iff.2 h)))
  · exact ⟨(F.toFiber ⋙ stepCrystals hL).map_injective,
      (F.toFiber ⋙ stepCrystals hL).map_surjective⟩
  · obtain ⟨w, hw⟩ := hex c (G.toFiber.obj (𝟙_ _))
    have hw := (ha _ _ _).1 hw
    exact hcan (((stepClass_eq_mul_iff hL).2 hw).symm.trans ((stepClass_eq_mul_iff hL).2
      (hw.trans h)))
  · refine nonempty_iso_unit_of_retract hL hH hF hG hHd (U := ⊤) (x := x) (fun _ _ => trivial)
      (classIn_eq_mul hL ((stepClass_eq_mul_iff hL).2 ((ha _ _ _).1 hy)))
      (i := (hoPullback (chainsInι hL ⊤)).map s) (r := (hoPullback (chainsInι hL ⊤)).map t) ?_
    exact ((hoPullback (chainsInι hL ⊤)).map_comp s t).symm.trans ((congrArg _ hst).trans
      ((hoPullback (chainsInι hL ⊤)).map_id _))

end LocalHecke

end SatakeTheory

end
