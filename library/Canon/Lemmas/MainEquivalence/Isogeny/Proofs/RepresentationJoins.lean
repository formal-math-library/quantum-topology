import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules

/-!
# Representations of powers as retracts of joins

A representation of `Gⁿ⁺¹` gives an object of the family of representations over the Hecke colour
with `n + 1` labels.  It is a retract of an exterior product of representations of `G`, so for a
functor of one label whose values are given by representations the object is a retract of a join of
values.

## Main results

* `MainEquivalence.isTensorOfSheaves_of_prod`: tensor products of sheaves from their classes.
* `MainEquivalence.isValueJoin_of_exteriorClass`: exterior products are joins of values.
* `MainEquivalence.exists_isValueJoin_retract`: the object is a retract of a join of values.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  SatakeTheory
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- A sheaf whose class is a product of classes is the tensor product. -/
theorem isTensorOfSheaves_of_prod {k : Type u} [Field k] [CharZero k] {P : Prestack k}
    {K : SSet.{u + 1}} {r : ℕ} {A : Fin r → (QCoh P : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh P : SSet.{u + 1}) _⦋0⦌} (h : sheafClass N = ∏ i, sheafClass (A i)) :
    IsTensorOfSheaves (fun i => (SSet.const (A i) : K ⟶ _)) (SSet.const N) := by
  obtain ⟨_, _, _, h⟩ := exists_isPointwiseTensorOf_const (K := K) (isTensorOf_iff_sheafClass.2 h)
    (a := fun i => SSet.const (A i)) (b := SSet.const N) (fun i => SSet.const_comp _ _)
    (SSet.const_comp _ _)
  exact h.isTensorOfSheaves

private theorem exists_arrow_of_carries {D : Type (u + 1)} [Category.{0} D] {A B : SSet.{u + 1}}
    [Quasicategory A] {p : A ⟶ nerve D} {x y : D} {f : x ⟶ y}
    {a : (Δ[0] : SSet.{u + 1}) ⟶ fibre p (nerveEquiv.symm x)} {b : B _⦋0⦌}
    {G : B ⟶ (fibre p (nerveEquiv.symm y) : SSet.{u + 1})} (h : Carries p f a (SSet.const b ≫ G))
    (l : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj A) (a.app _ l).1 ⟶
      HomotopyCategory.mk (G.app _ b).1, (indexFunctor p).IsStronglyCocartesian f φ := by
  have e : (SSet.const b ≫ G).app _ l = G.app _ b := by
    rw [SSet.const_comp, InfinityCat.const_app_vertex]
  exact (congrArg (fun c : (fibre p (nerveEquiv.symm y) : SSet.{u + 1}) _⦋0⦌ =>
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj A) (a.app _ l).1 ⟶ HomotopyCategory.mk c.1,
      (indexFunctor p).IsStronglyCocartesian f φ) e).mp (h.exists_isStronglyCocartesian l)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **The object of an exterior product of representations** is a join of the values of a functor of
one label given by representations. -/
theorem isValueJoin_of_exteriorClass (hη : IsClassifyingStack k H η)
    {R : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor (representationFamily.proj X BG))}
    (hR : ∀ V : FDComod.{u, u} k H, ∃ v : (representationFamily X BG) _⦋0⦌,
      R.toFunctor.obj V = HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) {n : ℕ}
    {U : Fin (n + 1) → FDComod.{u, u} k H} {c : Fin (n + 1) → SheafClasses BG}
    (hc : ∀ i, IsRepresentationClass η (degreeZero (U i)) (c i))
    {J : (QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hJ : sheafClass J = ∏ i, pullbackClass (ObjectProperty.homMk (powerEval BG (n + 1) i)) (c i)) :
    R.IsValueJoin U (joinSteps n (Equiv.refl _)) (HomotopyCategory.mk
      ((fromSpreadSheaves X BG n).app _
        ((underlyingPullback (spreadValues X BG n)).app _ J)).1) := by
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  choose M hM using fun i => (exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG ⟨0⟩)
    (c i)) : ∃ M : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌, _)
  obtain ⟨w, hw⟩ := exists_heckeColours (X := X) (W := BG) (K := Δ[0]) (Y := steps (n + 1))
    (J := fun _ => Labels.{u} 0) (fun _ _ _ => trivial) (fun _ => rfl)
    (fun _ => Equiv.ulift.symm) fun i => SSet.const (M i)
  let P := underlyingPullback (spreadValues X BG n)
  have hj : Carries (representationFamily.proj X BG) (joinSteps n (Equiv.refl _)) w
      (SSet.const (P.app _ J) ≫ fromSpreadSheaves X BG n) := by
    refine hw (φ := fun i _ => (⟨i⟩ : Labels.{u} n)) (fun i h j => rfl) (i₀ := id) strictMono_id
      (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) ?_
    simp only [SSet.const_comp]
    refine isTensorOfSheaves_of_prod ((pullbackClass_sheafClass _ _).symm.trans ?_)
    rw [hJ, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Eq.trans ?_ ((congrArg _ (hM i).symm).trans (pullbackClass_sheafClass _ _))
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Tori.spreadDiagonal_entryValue]
    exact congrArg (pullbackClass · (c i))
      (ObjectProperty.hom_ext _ (LanglandsTheory.powerLift_powerEval _ i))
  have hi : ∀ i, Carries (representationFamily.proj X BG) (positionMap (steps (n + 1)) i) w
      (SSet.const (M i) ≫ fromSpreadSheaves X BG 0) := fun i => by
    refine hw (φ := fun _ => id) (fun a h j => ?_) (i₀ := fun _ : Fin 1 => i)
      (Subsingleton.strictMono _) (fun a => ?_) ?_
    · exact Subsingleton.elim (α := ULift (Fin 1)) _ _
    · exact ⟨fun h => ⟨0, (eq_of_positionIndex h).symm⟩, fun ⟨_, h⟩ => h ▸ positionIndex_self _ _⟩
    · simp only [SSet.const_comp, spreadDiagonal_id, underlyingPullback_id]
      exact isTensorOfSheaves_one (areNaturallyEquivalent_refl _)
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  let T : ((truncation 2).obj (representationFamily X BG)).HomotopyCategory :=
    HomotopyCategory.mk (w.app _ l).1
  obtain ⟨φ, hφ⟩ : ∃ φ : T ⟶ HomotopyCategory.mk ((fromSpreadSheaves X BG n).app _ (P.app _ J)).1,
    (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (joinSteps n (Equiv.refl _)) φ := exists_arrow_of_carries hj l
  refine ⟨T, φ, ⟨IsHomLift.domain_eq _ (joinSteps n (Equiv.refl _)) φ, fun i => ?_⟩, hφ⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : T ⟶ HomotopyCategory.mk ((fromSpreadSheaves X BG 0).app _ (M i)).1,
    (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (positionMap (steps (n + 1)) i) ψ := exists_arrow_of_carries (hi i) l
  obtain ⟨v, hv, hv'⟩ := hR (U i)
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη
    (isGivenByRepresentation_ofComodule (hc i) (hM i)) hv'
  replace he : (indexFunctor (representationFamily.proj X BG)).IsHomLift
    (𝟙 (FactorisationOperad.single ((steps.{u + 1} (n + 1)).colour i))) e.hom := he
  rw [hv]
  exact ⟨ψ ≫ e.hom, isStronglyCocartesian_comp hψ (.of_isIso _ _ _) (Category.comp_id _).symm⟩

/-- **The object of a representation of a power** of a reductive group is a retract of a join of the
values of a functor of one label given by representations. -/
theorem exists_isValueJoin_retract [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    {R : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor (representationFamily.proj X BG))}
    (hR : ∀ V : FDComod.{u, u} k H, ∃ v : (representationFamily X BG) _⦋0⦌,
      R.toFunctor.obj V = HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) {n : ℕ}
    {V : PowerRepresentation k H (n + 1)}
    {F : (fibre (representationFamily.proj X BG) (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)) : (nerve _) _⦋0⦌) : SSet.{u + 1}) _⦋0⦌}
    (hF : IsGivenByRepresentation X η n V F.1) :
    ∃ (U : Fin (n + 1) → FDComod.{u, u} k H)
      (J : (fibre (representationFamily.proj X BG) (ComposableArrows.mk₀
        (FactorisationOperad.single (heckeColour.{u} n)) : (nerve _) _⦋0⦌) : SSet.{u + 1}) _⦋0⦌),
      R.IsValueJoin U (joinSteps n (Equiv.refl _)) (HomotopyCategory.mk J.1) ∧
        Nonempty (Retract (hoObj F) (hoObj J)) := by
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  obtain ⟨-, E, hE, -⟩ := id hF
  obtain ⟨U, c, J, hc, hJ, ⟨r⟩⟩ := exists_retract_exteriorClass hH hη hE
  let P := underlyingPullback (spreadValues X BG n)
  refine ⟨U, (fromSpreadSheaves X BG n).app _ (P.app _ J), isValueJoin_of_exteriorClass hη hR hc hJ,
    ?_⟩
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη hF
    (isGivenByRepresentation_fromSpreadSheaves hE (pullbackClass_sheafClass _ _).symm)
  obtain ⟨i⟩ := (isFibreModel_fibreHo (p := representationFamily.proj X BG) (oneColour n true)
    ).nonempty_iso (x := hoObj F) (y := hoObj ((fromSpreadSheaves X BG n).app _ (P.app _ E))) e he
  exact ⟨(Retract.ofIso i).trans ((r.map (hoFunctor.map P).toFunctor).map
    (hoFunctor.map (fromSpreadSheaves X BG n)).toFunctor)⟩

end MainEquivalence
