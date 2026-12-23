import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FrobeniusZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.PairingEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkDuality

/-!
# The eigenvalues on the stalks of a sheaf of maps

Let `D` be a sheaf of rank one. Near a point where a sheaf `W` is constant over the support of `D`,
the eigenvalues of Frobenius on the stalks of the sheaf of the maps from `W` to `D` are the
quotients of that on `D` by eigenvalues on `W`.

## Main results

* `WebsterWilliamson.isKilledBy_localMapsSheaf`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (V : WeilSystem S F R)

/-- The powers of the Frobenius map on the stalks of a Weil sheaf are bijective. -/
theorem isIso_stalkFrobeniusPow :
    ∀ (n : ℕ) (P : (lisseEtaleTopology S F).Point), IsIso (stalkFrobeniusPow V n P)
  | 0, P => inferInstanceAs (IsIso (𝟙 (V.obj.a ⋙ P.sheafFiber)))
  | n + 1, P => @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalkFrobeniusPow n (frobeniusPoint P))
    (isIso_stalkFrobenius V P)

/-- The Frobenius operator on the stalks at a point with a Frobenius structure is bijective. -/
theorem isIso_systemStalk_str {P : (lisseEtaleTopology S F).Point} {n : ℕ}
    (f : frobeniusPoint^[n] P ≅ P) : IsIso ((systemStalk f).obj V).str := by
  have h₁ : IsIso (f.hom.sheafFiber (A := ModuleCat.{0} R)) :=
    ⟨f.inv.sheafFiber, by
      rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, f.inv_hom_id,
        GrothendieckTopology.Point.Hom.sheafFiber_id], by
      rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, f.hom_inv_id,
        GrothendieckTopology.Point.Hom.sheafFiber_id]⟩
  have h₂ : IsIso (Functor.whiskerLeft V.obj.a (f.hom.sheafFiber (A := ModuleCat.{0} R))) :=
    inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (isIso_stalkFrobeniusPow V n P)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] {K : Type} [Field K]
  [Algebra O K] [FaithfulSMul O K] [Module.Flat O K] {ℓ : ℕ} (hℓ : (ℓ : O) ≠ 0) {u : Oˣ}
  {P : GeometricPoint S F} {W D : Charts.WeilSheaf S F O} {p : LisseEtale S F}
  {Z U : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hU : IsOpen U)
  (hW : ∀ i, IsConstantOver (Z ∩ U) (levelSheaf W i)) (hD : VanishesOutside Z D)
  {f : P.scheme ⟶ p} (hf : IsEtale f) (hP : Weil.spectrumMap f P.prime ∈ Z ∩ U)
  {n : ℕ} {φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint}
  (ε : (systemStalk φ).obj ((toSystem S F O).obj D) ≅ ⟨adicQuotients ℓ O, (scalarAut _ u).hom⟩)
  (hW' : IsNearlyAdic (ℓ : O) (levelSystem W ⋙ P.toPoint.sheafFiber))

include hℓ hZ hU hW hD hf hP ε hW'

/-- Near a point where the sheaf `W` is constant over the support of a sheaf `D` of rank one, the
eigenvalues on the stalks of the sheaf of the maps from `W` to `D` are the quotients of the one on
`D` by eigenvalues on `W`. -/
theorem isKilledBy_localMapsSheaf {B : Set K} (hB : HasEigenvaluesIn B ((chartStalk K φ).obj W)) :
    IsKilledBy {α | ∃ β ∈ B, β * α = algebraMap O K u}
      ((chartStalk K φ).obj ((localMapsSheaf D).obj (op W))) := by
  have hπ := isMapsPairing_localMapsValue W D
  have := isIso_systemStalk_str ((toSystem S F O).obj W) φ
  let e := (Endofunctor.Algebra.forget _).mapIso ε
  have he (i : ℕᵒᵖ) (z) (hz : e.hom.app i z = 0) : z = 0 :=
    (congr(($(e.hom_inv_id)).app i z)).symm.trans ((congrArg (e.inv.app i) hz).trans (map_zero _))
  exact isKilledBy_of_pairings hℓ (A := (systemStalk φ).obj ((toSystem S F O).obj W))
    (B := (systemStalk φ).obj ((toSystem S F O).obj ((localMapsSheaf D).obj (op W)))) hW' _
    (hπ.isSystemPairing hZ hU hW hD hf hP ε).str_str (fun n y hy ↦ hπ.eq_zero hZ hU hW hD hf hP y
      fun i h x ↦ he _ _ (hy i h x)) hB

end WebsterWilliamson
