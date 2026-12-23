import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TorsorDescent

/-!
# Maps of crystals on the points of a torsor

Let points of a prestack have sections of a torsor smooth locally, and let `Y` be a prestack with
the same crystals as the points with a section.  A map from a crystal to another one is a map of
their pullbacks to `Y`, if the second lies there in a class that is closed under coproducts and
loops, and the first has no maps to the loops of this class.

## Main results

* `SatakeTheory.hasChartBound_of_isColimit`, `SatakeTheory.HasChartBound.of_isSuspension`: such classes.
* `SatakeTheory.bijective_hoPullback_comp_elementsProj`: maps of crystals.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack
open LanglandsTheory (dmodPullback_comp_eq)

noncomputable section

namespace SatakeTheory

section

variable {C D : SSet.{u + 1}} (hC : IsStableCategory C) (hD : IsStableCategory D) {R : C ⟶ D}
  (hR : InfinityCat.IsEquivalence R) {Q : Set (D _⦋0⦌)}

include hC hD hR

/-- The left orthogonal of the preimage of a class under an equivalence. -/
theorem mem_leftOrthogonal_preimage {x : C _⦋0⦌} (h : R.app _ x ∈ leftOrthogonal D Q) :
    x ∈ leftOrthogonal C (R.app _ ⁻¹' Q) := fun y hy y' hyy => by
  have := hC.quasicategory
  have := hD.quasicategory
  have := isEquivalence_hoFunctor_map hR
  have hs : Subsingleton (hoObj (R.app _ x) ⟶ hoObj (R.app _ y')) :=
    h _ hy _ (hR.isSuspension_app hyy)
  exact (hoFunctor.map R).toFunctor.map_injective.subsingleton
    (β := hoObj (R.app _ x) ⟶ hoObj (R.app _ y'))

/-- The preimage under an equivalence of a class that is closed under coproducts is closed. -/
theorem mem_preimage_of_isColimit
    (hQ : ∀ (J : Type u) (N : J → D _⦋0⦌) (N' : D _⦋0⦌), (∀ j, N j ∈ Q) →
      (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N', Nonempty (IsColimit (Cofan.mk (hoObj N') c))) → N' ∈ Q)
    {J : Type u} {N : J → C _⦋0⦌} {N' : C _⦋0⦌} (hN : ∀ j, N j ∈ R.app _ ⁻¹' Q)
    {c : ∀ j, hoObj (N j) ⟶ hoObj N'} (hc : IsColimit (Cofan.mk (hoObj N') c)) :
    N' ∈ R.app _ ⁻¹' Q := by
  have := hC.quasicategory
  have := hD.quasicategory
  have := isEquivalence_hoFunctor_map hR
  exact hQ J (fun j => R.app _ (N j)) _ hN ⟨fun j => (hoFunctor.map R).toFunctor.map (c j),
    ⟨isColimitCofanMkObjOfIsColimit (hoFunctor.map R).toFunctor _ _ hc⟩⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {s : ℤ}

/-- Bounds at charts pass to coproducts. -/
theorem hasChartBound_of_isColimit [IsAlgClosed k] {J : Type u}
    {N : J → (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {N' : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ j, HasChartBound P s (N j)) {c : ∀ j, hoObj (N j) ⟶ hoObj N'}
    (hc : Limits.IsColimit (Limits.Cofan.mk (hoObj N') c)) :
    HasChartBound P s N' := fun d z hz n hn =>
  valueVanishes_of_isColimit_cofan (P := P) (B := fun j => hoObj (N j))
    (c := Cofan.mk (hoObj N') c) hc fun j => hN j d z hz n hn

/-- Bounds at charts pass to loops. -/
theorem HasChartBound.of_isSuspension [IsAlgClosed k] {N N' : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : HasChartBound P s N) (h : InfinityCat.IsSuspension _ N' N) : HasChartBound P s N' := by
  rw [← sub_add_cancel s 1, hasChartBound_iff_of_isSuspension h] at hN
  exact fun d z hz n hn => hN d z hz n (by lia)

end

/-- **Maps of crystals descend along a torsor**, seen on a prestack with the same crystals as the
points with a section. -/
theorem bijective_hoPullback_comp_elementsProj {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)
    (hF : ∀ x : P.obj, IsReduced (P.p.obj x) → ∀ p : PrimeSpectrum (P.p.obj x),
      ∃ (y : P.obj) (m : x ⟶ y), Nonempty (F.obj y) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom))
    (B : CommAlgCat.{u} k) (hB : ContractsToSmooth k B) [ConnectedSpace (PrimeSpectrum B)]
    (act : ∀ b : P.obj, F.obj b → (B ⟶ P.p.obj b) → F.obj b)
    (hact : ∀ b s, Function.Bijective (act b s))
    (hnat : ∀ {b c : P.obj} (m : b ⟶ c) (s : F.obj b) (γ : B ⟶ P.p.obj b),
      F.map m (act b s γ) = act c (F.map m s) (γ ≫ P.p.map m))
    {Y : ClassicalPrestack k} {r : Y.toBasedCategory ⥤ᵇ (elementsPrestack P F).toBasedCategory}
    (hr : InfinityCat.IsEquivalence (dmodPullback r))
    {𝒩 : Set ((QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
          Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (r.comp (elementsProj P F))).app _ M ∈ leftOrthogonal _ 𝒩)
    (hN : (dmodPullback (r.comp (elementsProj P F))).app _ N ∈ 𝒩) :
    Function.Bijective ((hoPullback (r.comp (elementsProj P F))).map :
      (hoObj M ⟶ hoObj N) → _) := by
  have hp := dmodPullback_comp_eq r (elementsProj P F)
  rw [hp] at hM hN
  have hC := isStableCategory_qcoh (elementsPrestack P F).deRham
  have hD := isStableCategory_qcoh Y.deRham
  have := hC.quasicategory
  have := hD.quasicategory
  have h := bijective_hoPullback_of_torsor F hF B hB act hact hnat
    (𝒩 := (dmodPullback r).app _ ⁻¹' 𝒩)
    (fun J N N' hN ⟨c, ⟨hc⟩⟩ => mem_preimage_of_isColimit hC hD hr hsum hN hc)
    (fun N N' hN h => hloop _ _ hN (hr.isSuspension_app h)) (M := M) (N := N)
    (mem_leftOrthogonal_preimage hC hD hr hM) hN
  have := isEquivalence_hoFunctor_map hr
  exact bijective_map_of_eq_comp (LanglandsTheory.hoPullback_comp r (elementsProj P F)).symm h

end SatakeTheory
