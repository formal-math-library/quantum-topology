import Canon.Lemmas.MainEquivalence.Action.Proofs.DualColours
import Canon.Lemmas.MainEquivalence.FieldPoints.KeptMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Colours

/-!
# Colours and the composite of a Langlands functor with its left adjoint

The composite of a functor with labels and its left adjoint commutes with the tensor products with
dualisable colours.  So if it keeps the maps from a sheaf on the local systems with a tuple of
points, it keeps those from the tensor products of this sheaf with the values of dualisable colours
at the points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.nonempty_tensorClass_comp_comp_iso`
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.keepsMapsFrom_valuesClass`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))} (hc : IsLabelledFunctor hS hG c c₁)
  (hH : HopfAlgebra.IsReductive k H) (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
  {e : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
    StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}
  (adj : e ⊣ StableHomotopy.map _ _ c₁)

include hc hH hone adj

/-- The composite of a functor with labels and its left adjoint commutes with the tensor products
with dualisable colours. -/
theorem IsLabelledFunctor.nonempty_tensorClass_comp_comp_iso (j : Labels.{u} m)
    (V A : sheafColours BG) [ExactPairing V A] :
    Nonempty (Tori.tensorClass (pullbackClass (restrictToTuple X BG _)
        (pullbackClass (Tori.entryValue X BG j) (toSkeleton V))) ⋙
          e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ≅
      (e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁) ⋙
        Tori.tensorClass (pullbackClass (restrictToTuple X BG _)
          (pullbackClass (Tori.entryValue X BG j) (toSkeleton V)))) := by
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG j) (toSkeleton V))
  obtain ⟨a, ha⟩ := exists_isSheafAction hS hG (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) O
  obtain ⟨i₁⟩ := hc.nonempty_tensorClass_comp_iso ha hH hone j V A hO adj
  obtain ⟨i₂⟩ := hc.nonempty_action_comp_iso ha
  rw [hO] at i₁ i₂
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁ _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e i₂ ≪≫ (Functor.associator _ _ _).symm⟩

/-- The tensor products with a dualisable colour keep maps. -/
theorem IsLabelledFunctor.keepsMapsFrom_tensorClass (j : Labels.{u} m) {v : SheafClasses BG}
    (hv : v ∈ dualisableClasses BG) {Z}
    (h : (e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁).keepsMapsFrom Z) :
    (e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁).keepsMapsFrom
      ((Tori.tensorClass (pullbackClass (restrictToTuple X BG _)
        (pullbackClass (Tori.entryValue X BG j) v))).obj Z) := by
  obtain ⟨V, A, ⟨_⟩, rfl⟩ := hv
  let _ : ExactPairing A V := BraidedCategory.exactPairing_swap V A
  obtain ⟨i⟩ := hc.nonempty_tensorClass_comp_comp_iso hH hone adj j A V
  let F := colourPullback (Tori.entryValue X BG j)
  let F' := colourPullback (restrictToTuple X BG (Labels.{u} m))
  let _ : ExactPairing (F.obj V) (F.obj A) := Functor.Monoidal.mapExactPairing F V A
  let _ : ExactPairing (F'.obj (F.obj V)) (F'.obj (F.obj A)) :=
    Functor.Monoidal.mapExactPairing F' _ _
  obtain ⟨a⟩ := nonempty_adjunction_tensorClass (F'.obj (F.obj V)) (F'.obj (F.obj A))
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at a
  exact Functor.keepsMapsFrom_obj a i h

/-- The tensor products with the values of dualisable colours at the points of a tuple keep
maps. -/
theorem IsLabelledFunctor.keepsMapsFrom_valuesClass {v : Labels.{u} m → SheafClasses BG}
    (hv : ∀ i, v i ∈ dualisableClasses BG) {Z}
    (h : (e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁).keepsMapsFrom Z) :
    (e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁).keepsMapsFrom
      ((Tori.tensorClass (valuesClass (Tori.universalMap X BG) v)).obj Z) := by
  let M := e ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁
  let w (i : Labels.{u} m) : SheafClasses (localSystemsWithTuples X BG (Labels.{u} m)) :=
    pullbackClass (restrictToTuple X BG _) (pullbackClass (Tori.entryValue X BG i) (v i))
  have hw : valuesClass (Tori.universalMap X BG) v = ∏ i, w i := Finset.prod_congr rfl fun i _ =>
    (congrArg (fun f : localSystemsWithTuples X BG (Labels.{u} m) ⟶ BG => pullbackClass f (v i))
      (Tori.restrictToTuple_entryValue X BG i).symm).trans (pullbackClass_pullbackClass _ _ _).symm
  rw [hw]
  suffices ∀ s : Finset (Labels.{u} m),
    M.keepsMapsFrom ((Tori.tensorClass (∏ i ∈ s, w i)).obj Z) from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := Tori.nonempty_tensorClass_one_iso
      (Y := localSystemsWithTuples X BG (Labels.{u} m))
    rw [Finset.prod_empty]
    exact M.keepsMapsFrom.prop_of_iso (i.app Z).symm h
  | insert j s hj ih =>
    obtain ⟨i⟩ := Tori.nonempty_tensorClass_mul_iso (∏ i ∈ s, w i) (w j)
    rw [Finset.prod_insert hj, mul_comm]
    exact M.keepsMapsFrom.prop_of_iso (i.app Z)
      (hc.keepsMapsFrom_tensorClass hH hone adj j (hv j) ih)

end SatakeTheory.CoarseFunctor
