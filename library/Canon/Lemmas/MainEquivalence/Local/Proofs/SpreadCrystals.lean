import Canon.Lemmas.MainEquivalence.Local.Proofs.BaseCrystals
import Canon.Lemmas.MainEquivalence.Local.Proofs.JoinedUnits
import Canon.Lemmas.MainEquivalence.Local.Proofs.TrivialClasses
import Canon.Lemmas.SatakeTheory.Tori.Mates.PairMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions
import Canon.Lemmas.SatakeTheory.Unique.KeptValues

/-!
# Crystals on tuples of points as representations over several labels

A crystal on the tuples of points of a curve, pulled back to the spread prestack, is a
representation over a colour with several labels.  A Satake functor takes it to a sheaf on the local
Hecke spaces whose crystal at the trivial chains is the given one: the representation is the join of
the crystal over a base colour and the trivial representation.

## Main results

* `SatakeTheory.MainEquivalence.sheafClass_trivialCrystal_tensorBase`: joins with a base colour.
* `SatakeTheory.MainEquivalence.sheafClass_trivialCrystal_spread`: the crystal at the trivial chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsTheory Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsSpectral (isCoCartesianFibration_representationFamily)
open LanglandsStatement.FactorisationOperation (heckeInputs)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) {Y Z : FactorisationOperad.{u + 1}}

include hS

/-- The image of a representation has its tuple of colours. -/
theorem twistedIndex_app
    (v : (fibre (representationFamily.proj X BG) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) :
    (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})) (S.app _ v.1)) = Y := by
  have h := (Functor.congr_obj (mapHomotopyCategory_comp_indexFunctor
    (automorphicFamily.proj k H X) S) (hoObj v.1)).trans
      (congrArg (fun p => (indexFunctor p).obj (hoObj v.1)) hS.choose)
  exact h.trans ((congrArg nerveEquiv (app_fibre_vertex v)).trans (Equiv.apply_symm_apply _ _))

/-- The images of carried representations are joined by cocartesian arrows. -/
theorem exists_arrow_app [InnerFibration (automorphicFamily.proj k H X)]
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {f : Y ⟶ Z} {K : SSet.{u + 1}}
    {a : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {b : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm Z) : SSet.{u + 1})}
    (h : Carries (representationFamily.proj X BG) f a b) (v : K _⦋0⦌) :
    ∃ θ : HomotopyCategory.mk (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1}))
        (S.app _ (a.app _ v).1) ⟶ HomotopyCategory.mk (S.app _ (b.app _ v).1),
      (twistedIndex k H X).IsStronglyCocartesian f θ := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨β, hβ⟩ := Carries.exists_arrow h v
  exact ⟨_, keepsAt_of_preservesValuesAndColimits hr hA hS f _ β hβ⟩

end Values

/-- A tuple over a Hecke colour, as a tuple over the base colour with the same labels. -/
def toBaseTuples {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    colourTuples X (FactorisationColour.whole.{u + 1} n true) ⟶
      colourTuples X (FactorisationColour.whole.{u + 1} n false) where
  app _ := ↾fun x => ⟨x.1, x.2⟩
  naturality _ _ _ := rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Joins with a base colour multiply the crystals at the trivial chains.** -/
theorem sheafClass_trivialCrystal_tensorBase (hS : PreservesValuesAndColimits
      (representationFamily.proj X BG) (automorphicFamily.proj k H X) S) {n : ℕ} {K : SSet.{u + 1}}
    {d : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm (baseBesideHecke n)) :
      SSet.{u + 1})}
    {a : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm (baseColour n)) :
      SSet.{u + 1})}
    {b c : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm (wholeObj n)) :
      SSet.{u + 1})}
    (h₁ : Carries (representationFamily.proj X BG) (keepBase n) d a)
    (h₂ : Carries (representationFamily.proj X BG) (keepHecke n) d b)
    (h₃ : Carries (representationFamily.proj X BG) (tensorBase n) d c) (v : K _⦋0⦌)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (baseColour n)) :
        SSet.{u + 1}) _⦋0⦌} (hx : (S.app _ (a.app _ v).1).1 = x.1)
    {y z : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (wholeObj.{u} n)) :
        SSet.{u + 1}) _⦋0⦌} (hy : (S.app _ (b.app _ v).1).1 = y.1)
    (hz : (S.app _ (c.app _ v).1).1 = z.1) :
    sheafClass ((trivialCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _ z) =
      pullbackClass (deRhamMap (ofFunctorMap (toBaseTuples X n)))
        (sheafClass ((trivialCrystal hL hH (baseColour n) (0 : Fin 1)).app _ x)) *
          sheafClass ((trivialCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _ y) := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves (X := X) hH)
      (isPushforwardClosed_isHalfTwisted hH)
  obtain ⟨θ₁, hθ₁⟩ := exists_arrow_app hS hA h₁ v
  obtain ⟨θ₂, hθ₂⟩ := exists_arrow_app hS hA h₂ v
  obtain ⟨θ₃, hθ₃⟩ := exists_arrow_app hS hA h₃ v
  have hs {Z : FactorisationOperad.{u + 1}} (f : baseBesideHecke.{u + 1} n ⟶ Z) (c) :
      (heckeInputs (⟨_, Z, f, c⟩ : FactorisationOperation.{u + 1})).Subsingleton := by
    have key (a : Fin 2) (ha : ((baseBesideHecke.{u + 1} n).colour a).isHecke = true) : a = 1 := by
      match a with
      | 0 => exact nomatch (show false = true from ha)
      | 1 => rfl
    exact fun a ha b hb => (key a ha.1).trans (key b hb.1).symm
  have e₁ := trivialClass_eq_prod hL hH hA (f := keepBase n) (c := (0 : Fin 1)) (n := 1)
    (input := fun _ => (0 : Fin 2)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (Subsingleton.strictMono _) (Fin.forall_fin_two.2 ⟨iff_of_true rfl ⟨0, rfl⟩,
      iff_of_false (fun h => nomatch h) fun ⟨_, h⟩ => nomatch h⟩)
    (isBijectivePart_toOutputIdentity (hs _ _)) hθ₁ (twistedIndex_app hS (d.app _ v))
    (twistedIndex_app hS (a.app _ v))
  have e₂ := trivialClass_eq_prod hL hH hA (f := keepHecke n) (c := (0 : Fin 1)) (n := 1)
    (input := fun _ => (1 : Fin 2)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (Subsingleton.strictMono _) (Fin.forall_fin_two.2
      ⟨iff_of_false (fun h => nomatch h) (fun ⟨_, h⟩ => nomatch h), iff_of_true rfl ⟨0, rfl⟩⟩)
    (isBijectivePart_toOutputIdentity (hs _ _)) hθ₂ (twistedIndex_app hS (d.app _ v))
    (twistedIndex_app hS (b.app _ v))
  have e₃ := trivialClass_eq_prod hL hH hA (f := tensorBase n) (c := (0 : Fin 1)) (n := 2)
    (input := (id : Fin 2 → Fin 2)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) strictMono_id
    (fun a => iff_of_true rfl ⟨a, rfl⟩) (isBijectivePart_toOutputIdentity (hs _ _)) hθ₃
    (twistedIndex_app hS (d.app _ v)) (twistedIndex_app hS (c.app _ v))
  rw [Fin.prod_univ_one] at e₁ e₂
  rw [Fin.prod_univ_two] at e₃
  rw [sheafClass_trivialCrystal hL hH hz (twistedIndex_app hS _),
    sheafClass_trivialCrystal hL hH hx (twistedIndex_app hS _),
    sheafClass_trivialCrystal hL hH hy (twistedIndex_app hS _)]
  refine e₃.trans (congrArg₂ (· * ·) (congrArg _ ?_) ?_)
  · exact (e₁.trans (pullbackClass_based_id _)).symm
  · exact (pullbackClass_based_id _).trans (e₂.trans (pullbackClass_based_id _)).symm

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} {η : classifyingPoints k A ⟶ BG.obj}

/-- **Crystals on tuples of points at the trivial chains**: a Satake functor takes the pullback of a
crystal to the spread prestack to a sheaf that is this crystal at the trivial chains. -/
theorem sheafClass_trivialCrystal_spread (hS : IsSatakeMap P Pd η S) {n : ℕ}
    (M : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (wholeObj.{u} n)) :
        SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (S.app _ ((fromSpreadSheaves X BG n).app _
      ((underlyingPullback (spreadProj X BG (Labels.{u} n))).app _ M)).1).1) :
    sheafClass ((trivialCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _ x) =
      pullbackClass (deRhamMap (ofColourTuples X n) ≫ stackTuples X (Labels.{u} n))
        (sheafClass M) := by
  let N := (underlyingPullback (spreadProj X BG (Labels.{u} n))).app _ M
  let O := structureSheaf (spreadPrestack X BG (Labels.{u} n))
  have hN : IsTensorOfSheaves ![SSet.const M ≫ underlyingPullback (spreadProj X BG (Labels.{u} n)),
      SSet.const O] (SSet.const N : (Δ[0] : SSet.{u + 1}) ⟶ _) := by
    rw [SSet.const_comp]
    exact Tori.isTensorOfSheaves_const (by rw [sheafClass_structureSheaf, mul_one])
  obtain ⟨d, h₁, h₂, h₃⟩ := exists_baseBesideHecke hN
  let Φ (Y : FactorisationOperad.{u + 1}) := fibreMap (S ≫ (automorphicFamily k H X).ι)
    ((Category.assoc _ _ _).trans hS.1.choose) (nerveEquiv.symm Y)
  have hv := fun {T : SSet.{u + 1}} (t : T _⦋0⦌) =>
    InfinityCat.const_app_vertex t (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌)
  refine (sheafClass_trivialCrystal_tensorBase hL hH hS.1 h₁ h₂ h₃ (stdSimplex.obj₀Equiv.symm 0)
    (x := (Φ _).app _ ((crystalColour X BG n).app _ M))
    (congrArg (fun m => (S.app _ ((crystalColour X BG n).app _ m).1).1) (hv M))
    (y := (Φ _).app _ ((fromSpreadSheaves X BG n).app _ O))
    (congrArg (fun m => (S.app _ ((fromSpreadSheaves X BG n).app _ m).1).1) (hv O))
    ((congrArg (fun m => (S.app _ ((fromSpreadSheaves X BG n).app _ m).1).1) (hv N)).trans
      hx.symm)).trans ?_
  have hO := isChainUnit_unitRepresentations_whole (hL := hL) (hH := hH) hS
    (x := (Φ _).app _ ((fromSpreadSheaves X BG n).app _ O))
    (congrArg (fun m => (S.app _ m).1) fromSpreadSheaves_structureSheaf)
  have hO' : sheafClass ((trivialCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _
      ((Φ _).app _ ((fromSpreadSheaves X BG n).app _ O))) = 1 :=
    (pullbackClass_sheafClass _ _).symm.trans hO.pullbackClass_eq
  have hM := sheafClass_trivialCrystal_crystalColour hL hH hS.2.1 M
    (x := (Φ _).app _ ((crystalColour X BG n).app _ M)) rfl
  refine (congrArg₂ (fun s t => pullbackClass _ s * t) hM hO').trans ((mul_one _).trans ?_)
  refine (pullbackClass_pullbackClass _ _ _).trans
    (congrArg (fun g => pullbackClass g (sheafClass M)) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ stackTuples X _)
    (LanglandsSpectral.deRhamMap_comp' _ _).symm)

end SatakeTheory.MainEquivalence

end
