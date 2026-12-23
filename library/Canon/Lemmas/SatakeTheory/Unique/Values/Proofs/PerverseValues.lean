import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.LanglandsStatement.SatakeValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenPerverse
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists

/-!
# Values of a Satake functor over an open of the curve

The crystal of a value of a Satake functor at a representation, on the chains of one step, is that
of a sheaf whose restriction to the Grassmannian is perverse up to shift.  So on the charted points
over an affine open of the curve it is perverse up to shift and negated by the sign of the roots.

## Main results

* `SatakeTheory.LocalHecke.nonempty_grassmannianRestriction_iso_stepCrystals`: the crystal of a
  half-twisted sheaf over one step on the Grassmannian.
* `SatakeTheory.OpenWindow.isPerverseIn_satake`: the values of a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial HopfAlgebra DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory SSet ClassicalLanglands
open DerivedGeometry.Prestack (sheafClass_eq_iff pullbackClass_sheafClass
  pullbackClass_pullbackClass)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperad (single)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.LocalHecke

namespace SatakeTheory

namespace LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]

/-- **The restriction to the Grassmannian** of a half-twisted sheaf over one step is the pullback of
its crystal. -/
theorem nonempty_grassmannianRestriction_iso_stepCrystals
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1.1 = ComposableArrows.mk₀ (single (heckeColour 0)))
    (hy : (twistedIndex k H X).obj (HomotopyCategory.mk M) = steps 1) :
    Nonempty (hoObj (grassmannianRestriction M.1 hM) ≅ (hoPullback (grassmannianChains hL 0)).obj
      ((stepCrystals hL).obj ⟨HomotopyCategory.mk M, hy⟩)) := by
  refine sheafClass_eq_iff.1 ((sheafClass_grassmannianRestriction hL M hM hy).trans ?_)
  refine (pullbackClass_pullbackClass _ _ _).symm.trans ?_
  exact (congrArg _ (sheafClass_stepCrystals hL ⟨_, hy⟩).symm).trans (pullbackClass_sheafClass _ _)

end LocalHecke

namespace OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} (hV : IsAffineOpen V)
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (automorphicFamily.proj k H X)]

include hV in
/-- **Half-twisted sheaves that are perverse on the Grassmannian** are perverse over an open. -/
theorem isPerverseIn_stepCrystals {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {hM : M.1.1 = ComposableArrows.mk₀ (single (heckeColour 0))}
    (h : IsShiftedPerverse M.1 hM)
    (hy : (twistedIndex k H X).obj (HomotopyCategory.mk M) = steps 1) :
    IsPerverseIn V hH 𝒜 F hL ((stepCrystals hL).obj ⟨HomotopyCategory.mk M, hy⟩) := by
  obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso_stepCrystals hL hM hy
  let B := (stepCrystals hL).obj ⟨HomotopyCategory.mk M, hy⟩
  have hB : (hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj B) =
      (hoPullback (chartedOpenι hH 𝒜 F V)).obj
        ((hoPullback (LocalHecke.grassmannianChains hL 0)).obj B) :=
    (CategoryTheory.Functor.congr_obj (LanglandsTheory.hoPullback_comp (openChains hL hH 𝒜 F)
      (chainsInι hL V)) B).trans (CategoryTheory.Functor.congr_obj (LanglandsTheory.hoPullback_comp
        (chartedOpenι hH 𝒜 F V) (LocalHecke.grassmannianChains hL 0)) B).symm
  let i := (hoPullback (chartedOpenι hH 𝒜 F V)).mapIso e ≪≫ eqToIso hB.symm
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := Prestack.quasicategory_qcoh (grassmannianGerbe k H X 0).deRham
  have := Prestack.quasicategory_qcoh (chartedOpen V 𝒜 F hH).deRham
  obtain ⟨h₁, h₂⟩ := (exists_isShift_isPerverse_iff (s := 1)).1
    (exists_isPerverse_chartedOpen hV hH 𝒜 F h)
  refine ⟨(negatedCrystals _).prop_of_iso i (negatedCrystals_hoPullback _
    (γ := grassmannianSign k H X 0) (fun _ => rfl) (negatedCrystals_grassmannianRestriction hL hH
      (x := ⟨M.1, (vertex_mem_fibre_iff _ _ _).2 hM⟩) hM
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 M.2))),
    h₁.of_retract (Retract.ofIso i.symm), fun K hK => ?_⟩
  exact @Equiv.subsingleton _ _ (i.homFromEquiv (Z := hoObj K)).symm (h₂ K hK)

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {P : BorelTorus k H Λ}
  {Pd : BorelTorus k A (Module.Dual ℤ Λ)} {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasSatakeValues P Pd η S)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}

include hV hR hS in
/-- **The values of a Satake functor** are perverse over an affine open of the curve. -/
theorem isPerverseIn_satake (W : FDComod.{u, u} k A) :
    IsPerverseIn V hH 𝒜 F hL
      ((stepCrystals hL).obj ((R.map hT hk hP hQ).toFiber.obj W)) := by
  obtain ⟨v, hv, hv'⟩ := hR W
  have h : (R.map hT hk hP hQ).toFunctor.obj W = HomotopyCategory.mk (S.app _ v) :=
    congrArg (mapHomotopyCategory ((truncation 2).map S)).obj hv
  have hy : (twistedIndex k H X).obj (HomotopyCategory.mk (S.app _ v)) = steps 1 :=
    (congrArg (twistedIndex k H X).obj h).symm.trans ((R.map hT hk hP hQ).obj_eq W)
  have h' : (⟨_, hy⟩ : (twistedIndex k H X).Fiber (steps 1)) =
    (R.map hT hk hP hQ).toFiber.obj W := Subtype.ext h.symm
  exact h' ▸ isPerverseIn_stepCrystals hV (hS.2.2.1 0 _ v hv' (nerveEquiv.injective hy)) hy

end OpenWindow

end SatakeTheory

end
