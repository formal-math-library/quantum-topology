import Canon.Lemmas.SatakeTheory.Existence.GeneratorCriterion
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist

/-!
# Half-twisted values from generators

A map to the sheaves on the local Hecke spaces that keeps transports has half-twisted values as soon
as its values on a generating class of objects with one label are half-twisted.

## Main results

* `SatakeTheory.isHalfTwisted_of_generators`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat ClassicalLanglands LanglandsStatement
  SSet LanglandsSpectral LanglandsTheory DerivedGeometry
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : SSet.{u + 1}} {p : L ⟶ nerve FactorisationOperad.{u + 1}}
  (hp : IsCoCartesianFibration p) {Φ : L ⟶ localHeckeSheaves k H X}
  (hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) = p)
  (hk : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z), KeepsTransports p (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Φ f)
  {𝒱 : ObjectProperty ((truncation 2).obj L).HomotopyCategory}
  (hv : ∀ v : L _⦋0⦌, 𝒱 (HomotopyCategory.mk v) → IsHalfTwisted (Φ.app _ v))

include hH hp hΦ hk hv

/-- **The value on an object over a tuple whose steps have one label each** is half-twisted when
those on its steps are. -/
theorem isHalfTwisted_of_hasStepsIn {U : FactorisationOperad.{u + 1}} (hU : HasSingleSteps U)
    {x : L _⦋0⦌} (hxU : (indexFunctor p).obj (HomotopyCategory.mk x) = U)
    (hx : HasStepsIn (indexFunctor p) 𝒱 U (HomotopyCategory.mk x)) :
    IsHalfTwisted (Φ.app _ x) := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := hp.1
  have := quasicategory_of_innerFibration p
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let P := indexFunctor p
  let M := mapHomotopyCategory ((truncation 2).map Φ)
  have hM : M ⋙ indexFunctor q = P :=
    (mapHomotopyCategory_comp_indexFunctor q Φ).trans (congrArg indexFunctor hΦ)
  have hl := hasLifts_indexFunctor hp
  refine isHalfTwisted_of_strata hH ((Functor.congr_obj hM (HomotopyCategory.mk x)).trans hxU)
    fun {W f} hf => ?_
  obtain ⟨c, hc⟩ := hf.isSeparateAt
  obtain ⟨a, ha, hau⟩ := hf.existsUnique c
  obtain ⟨y, φ, hφ⟩ := hl f hxU
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  refine ⟨_, M.map φ, (hk f).keepsAt hp hΦ (HomotopyCategory.mk x) φ hφ, ?_⟩
  rcases hWc : (W.colour c).isHecke with _ | _
  · exact isHalfTwisted_of_isHecke_eq_false hH ((Functor.congr_obj hM (HomotopyCategory.mk y)).trans
      (IsHomLift.codomain_eq P f φ)) fun r => hc.1 r ▸ hWc
  have ha' : IsSingleStep U a :=
    ⟨(hf.isHecke_eq a c ha).symm.trans hWc, hU a ((hf.isHecke_eq a c ha).symm.trans hWc)⟩
  obtain ⟨t, rfl, -, -⟩ := exists_stepsAt_comp (g := ⟨fun _ : Fin 1 => a, fun _ _ _ =>
    Subsingleton.elim _ _⟩) (fun _ => ha') f fun b d hb => ⟨0, (hau b (hc.1 d ▸ hb)).symm⟩
  obtain ⟨v, ψ, hψ⟩ := hl (stepAt a ha') hxU
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
  let χ := Functor.IsStronglyCocartesian.map P (stepAt a ha') ψ (g := t) rfl φ
  have h : ψ ≫ χ = φ := Functor.IsStronglyCocartesian.fac P (stepAt a ha') ψ rfl φ
  have hψχ : P.IsStronglyCocartesian (stepAt a ha' ≫ t) (ψ ≫ χ) := h ▸ hφ
  have hχ : P.IsStronglyCocartesian t χ :=
    Functor.IsStronglyCocartesian.of_comp (p := P) (f := stepAt a ha') (φ := ψ)
  exact isHalfTwisted_of_isStronglyCocartesian hH (hv v (hx a ha' ψ hψ)) (M.map χ)
    (hφ := (hk t).keepsAt hp hΦ (HomotopyCategory.mk v) χ hχ)

/-- **Half-twisted values from generators.** -/
theorem isHalfTwisted_of_generators
    (hr : ∀ Y : FactorisationOperad.{u + 1}, IsSeparate Y → ∀ y, (indexFunctor p).obj y = Y →
      IsRetractOfSteps (indexFunctor p) 𝒱 Y y) (x : L _⦋0⦌) : IsHalfTwisted (Φ.app _ x) := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := hp.1
  have := quasicategory_of_innerFibration p
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let P := indexFunctor p
  let M := mapHomotopyCategory ((truncation 2).map Φ)
  have hM : M ⋙ indexFunctor q = P :=
    (mapHomotopyCategory_comp_indexFunctor q Φ).trans (congrArg indexFunctor hΦ)
  refine isHalfTwisted_of_strata hH (Functor.congr_obj hM (HomotopyCategory.mk x))
    fun {W f} hf => ?_
  obtain ⟨c, hc⟩ := hf.isSeparateAt
  obtain ⟨y, φ, hφ⟩ := hasLifts_indexFunctor hp f rfl
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  refine ⟨_, M.map φ, (hk f).keepsAt hp hΦ (HomotopyCategory.mk x) φ hφ, ?_⟩
  obtain ⟨U, w, a, b, χ, i, r, hU, -, -, ha, hχ, hi, hr, hir⟩ :=
    hr W (fun d => hc.1 d ▸ hc.2) _ (IsHomLift.codomain_eq P f φ)
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  have hi₁ : (M ⋙ indexFunctor q).IsHomLift (𝟙 W) i := hM ▸ hi
  have hr₁ : (M ⋙ indexFunctor q).IsHomLift (𝟙 W) r := hM ▸ hr
  refine isHalfTwisted_of_retract hH (M.map i) (M.map r) ?_
    (hi := isHomLift_map_of_comp M (indexFunctor q) (𝟙 W) i)
    (hr := isHomLift_map_of_comp M (indexFunctor q) (𝟙 W) r)
    (isHalfTwisted_of_isStronglyCocartesian hH (isHalfTwisted_of_hasStepsIn hH hp hΦ hk hv hU
      (IsHomLift.domain_eq P w χ) ha) (M.map χ)
        (hφ := (hk w).keepsAt hp hΦ (HomotopyCategory.mk a) χ hχ))
  exact (M.map_comp i r).symm.trans ((congrArg M.map hir).trans (M.map_id _))

end SatakeTheory
