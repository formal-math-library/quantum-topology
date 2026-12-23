import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.LocalFullness
import Canon.Lemmas.SatakeTheory.Unique.Values.LocalLines
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# Monoidal functors over an open of the curve

The values of a monoidal functor to half-twisted sheaves restrict to the chains over an affine open
of the curve.  The functor is full and faithful there as soon as it is so on maps to the unit.  Two
values differ over the open by a class of it exactly when they differ by a class of the curve after
the restriction, which is that of the direct image of the structure sheaf.

## Main results

* `SatakeTheory.LocalHecke.isLocalAction_iff`
* `SatakeTheory.LocalHecke.exists_isLocalUnit_crystalsIn`
* `SatakeTheory.LocalHecke.bijective_crystalsIn_map`
* `SatakeTheory.LocalHecke.exists_connectiveClass`
-/

universe v₁ u₁ u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.CrystalPoint (openDeRham)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)

noncomputable section

namespace SatakeTheory

/-- **A coproduct with only the trivial idempotents** is one of its terms. -/
theorem exists_isIso_of_isColimit {𝒟 ι : Type*} [Category* 𝒟] [HasZeroMorphisms 𝒟] {M : ι → 𝒟}
    {Y : 𝒟} {m : ∀ i, M i ⟶ Y} (hm : IsColimit (Cofan.mk Y m)) (hY : 𝟙 Y ≠ 0)
    (he : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) : ∃ i, IsIso (m i) := by
  classical
  by_contra! h
  refine hY (hm.hom_ext fun ⟨i⟩ => ?_)
  let r : Y ⟶ M i := hm.desc (Cofan.mk _ fun j => if h : i = j then eqToHom (h ▸ rfl) else 0)
  have hr : m i ≫ r = 𝟙 _ := (hm.fac _ ⟨i⟩).trans (by simp)
  have h₀ : r ≫ m i = 0 := (he _ (by simp [reassoc_of% hr])).resolve_right fun h' => h i ⟨r, hr, h'⟩
  change m i ≫ 𝟙 Y = m i ≫ 0
  rw [Category.comp_id, comp_zero, ← Category.id_comp (m i), ← hr, Category.assoc, h₀, comp_zero]

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {U : X.left.Opens}

/-- The class of the crystal of a half-twisted sheaf over an open. -/
@[reducible] def classIn (U : X.left.Opens) (y : (twistedIndex k H X).Fiber (steps 1)) :
    SheafClasses (chainsIn hL U).deRham :=
  sheafClass ((crystalsIn hL U).obj y).as.as

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Products with classes of the curve restrict to the open. -/
theorem classIn_eq_mul {y z : (twistedIndex k H X).Fiber (steps 1)}
    {c : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (h : stepClass hL z = pullbackClass (kindCurve hL true) c * stepClass hL y) :
    classIn hL U z = pullbackClass (curveIn hL U) (pullbackClass (openDeRham U) c) *
      classIn hL U y := by
  have e : pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL U))
      (pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c) =
        pullbackClass (curveIn hL U) (pullbackClass (openDeRham U) c) :=
    (pullbackClass_pullbackClass _ _ _).trans ((congrArg (pullbackClass · c)
      (curveIn_comp hL U).symm).trans (pullbackClass_pullbackClass _ _ _).symm)
  have h' := (congrArg (pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL U)))
    ((stepClass_eq_mul_iff hL).1 h)).trans (map_mul _ _ _)
  exact (pullbackClass_sheafClass _ _).symm.trans (h'.trans
    (congrArg₂ (· * ·) e (pullbackClass_sheafClass _ _)))

variable {a : SheafClasses (LanglandsStatement.schemeDeRham X) → TwistedHo k H X}
  (hmul : ∀ c d, IsBaseProduct (twistedIndex k H X) (a c) (a d) (a (c * d)))
  (ha : ∀ c (y z : (twistedIndex k H X).Fiber (steps 1)),
    IsAction (twistedIndex k H X) (a c) y.1 z.1 ↔
      stepClass hL z = pullbackClass (kindCurve hL true) c * stepClass hL y)

include hH hA hmul ha in
/-- Actions over an open are products of classes. -/
theorem isLocalAction_iff {y x : (twistedIndex k H X).Fiber (steps 1)}
    {c : SheafClasses (LanglandsStatement.schemeDeRham X)} :
    IsLocalAction (twistedIndex k H X) a (crystalsIn hL U) c y x ↔ classIn hL U x =
      pullbackClass (curveIn hL U) (pullbackClass (openDeRham U) c) * classIn hL U y := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact (sheafClass_eq_iff.2 h).trans (classIn_eq_mul hL ((ha _ _ _).1 hz))
  · intro h
    obtain ⟨z, hz⟩ := exists_fiber_isAction (hasTuples_automorphicFamily hH hA) hmul c y
    exact ⟨z, hz, sheafClass_eq_iff.1 (h.trans (classIn_eq_mul hL ((ha _ _ _).1 hz)).symm)⟩

include hH hA ha in
/-- The restriction to an affine open is that of the direct image of its structure sheaf. -/
theorem exists_isLocalUnit_crystalsIn (hU : IsAffineOpen U) :
    ∃ p, pullbackClass (openDeRham U) p = 1 ∧
      IsLocalUnit (twistedIndex k H X) a (crystalsIn hL U) p := by
  obtain ⟨push, hp, h⟩ := exists_pushedClasses hL hH hA hU
  have hone (x : (twistedIndex k H X).Fiber (steps 1)) {c} (hc : c = 1) :
      pullbackClass (curveIn hL U) c * classIn hL U x = classIn hL U x :=
    (congrArg (· * _) (by rw [hc, map_one])).trans (one_mul _)
  refine ⟨push 1, hp 1, fun {x y} hxy => sheafClass_eq_iff.1 ?_, fun {x y z} hxy hz => ?_⟩
  · exact ((classIn_eq_mul hL ((ha _ _ _).1 hxy)).trans (hone x (hp 1))).symm
  · obtain ⟨L, -, -, -, hL'⟩ := h x
    exact (ha _ _ _).2 ((((ha _ _ _).1 hz).trans (hL' 1 x (hone x rfl).symm).symm).trans
      (hL' 1 y ((sheafClass_eq_iff.2 hxy).trans (hone y rfl).symm)))

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (twistedIndex k H X)}

/-- **A monoidal functor is full and faithful over an open** of the curve as soon as it is so on
maps to the unit. -/
theorem bijective_crystalsIn_map [LeftRigidCategory C] (hU : IsAffineOpen U)
    (hF : F.KeepsUnits (hasTuples_automorphicFamily hH hA))
    (hend : ∀ {W : C} (g : W ⟶ W) [Mono g], IsIso g)
    (hunit : ∀ V : C, Function.Bijective fun f : V ⟶ 𝟙_ C =>
      (crystalsIn hL U).map (F.toFiber.map f)) (V W : C) :
    Function.Bijective fun f : V ⟶ W => (crystalsIn hL U).map (F.toFiber.map f) := by
  obtain ⟨a, hone, hmul, ha⟩ := exists_baseObjects (k := k) (H := H) (X := X) hL hH hA
  obtain ⟨push, -, h⟩ := exists_pushedClasses hL hH hA hU
  refine F.bijective_map_of_unit (α := push 1) hF hend hone hmul (fun W => ?_) hunit V W
  obtain ⟨L, i, hi, hL', h⟩ := h (F.toFiber.obj W)
  have hone : classIn hL U (F.toFiber.obj W) =
      pullbackClass (curveIn hL U) 1 * classIn hL U (F.toFiber.obj W) := by
    rw [map_one, one_mul]
  exact ⟨L, i, hi, (ha _ _ _ (F.toFiber.obj W).2 L.2).2 (h 1 _ hone), fun V => hL' _⟩

attribute [local instance] preadditiveCrystals

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Isotypic values over an open**: if the value at a simple object is a coproduct of products of
values of `G` with connective classes of the open, it is one of them. -/
theorem exists_connectiveClass {G : OneLabelFunctor C (twistedIndex k H X)} [Preadditive C]
    (hF : ∀ V W : C, Function.Bijective fun f : V ⟶ W => (crystalsIn hL U).map (F.toFiber.map f))
    {V : C} [Simple V] (hV : ∀ e : V ⟶ V, e ≠ 0 → IsIso e) {ι : Type*}
    {E : ι → (QCoh (CrystalPoint.schemePrestack (openOver U)).deRham : SSet.{u + 1}) _⦋0⦌}
    {W : ι → C} {M : ι → HoCrystals (chainsIn hL U)}
    {m : ∀ i, M i ⟶ (crystalsIn hL U).obj (F.toFiber.obj V)} (hm : IsColimit (Cofan.mk _ m))
    (h : ∀ i, IsConnectiveSheaf _ (E i) ∧ sheafClass (M i).as.as =
      pullbackClass (curveIn hL U) (sheafClass (E i)) * classIn hL U (G.toFiber.obj (W i))) :
    ∃ i, ∃ e ∈ Tori.connectiveClasses (CrystalPoint.schemePrestack (openOver U)).deRham,
      classIn hL U (F.toFiber.obj V) =
        pullbackClass (curveIn hL U) e * classIn hL U (G.toFiber.obj (W i)) := by
  let T := F.toFiber ⋙ crystalsIn hL U
  have : T.Full := ⟨fun f => (hF _ _).2 f⟩
  have : T.Faithful := ⟨fun h => (hF _ _).1 h⟩
  obtain ⟨i, hi⟩ := exists_isIso_of_isColimit (Y := T.obj V) hm (fun h => id_nonzero V
    (T.map_injective ((T.map_id V).trans (h.trans (T.map_zero _ _).symm)))) fun e he => by
      obtain ⟨f, rfl⟩ := T.map_surjective e
      have hf : f ≫ f = f := T.map_injective ((T.map_comp f f).trans he)
      refine or_iff_not_imp_left.2 fun h₀ => ?_
      have := hV f fun h => h₀ (h ▸ T.map_zero _ _)
      rw [(cancel_epi f).1 (hf.trans (Category.comp_id f).symm), T.map_id]
  exact ⟨i, _, ⟨E i, (h i).1, rfl⟩, (sheafClass_eq_iff.2 ⟨(asIso (m i)).symm⟩).trans (h i).2⟩

end LocalHecke

end SatakeTheory

end
