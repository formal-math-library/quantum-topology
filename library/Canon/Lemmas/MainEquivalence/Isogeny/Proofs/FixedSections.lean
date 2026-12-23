import Canon.Lemmas.MainEquivalence.Comparison.Proofs.IsogenyDatum
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralPoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FixedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenousFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedCentrePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReductionSheaves

/-!
# Sections that central points fix

Let `G₁ → G₂` be an isogeny, and let a point of the centre of `G₂` be trivial at the type of a local
system.  It lifts to the centre of `G₁`, which acts by powers of the type on what lives at the local
system that is induced for `G₁`.  So it fixes the images of all sections of the sheaf of the local
system.

## Main results

* `SatakeTheory.MainEquivalence.centreAction_app_comp_map`: central points fix sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.BunPicard DerivedGeometry.Prestack HopfAlgebra
  _root_.MainEquivalence SatakeTheory.CoarseFunctor
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **Central points at which the type is trivial** fix the sections at a local system of `G₂`, if
for the cover `G₁` each character of the centre that lives at a local system is a power of its
type. -/
theorem centreAction_app_comp_map (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f) {φd : Hd₁ →ₐc[k] Hd₂}
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom) [Finite (CentrePoints P₁)]
    (hZ₁ : SchemeTorsor.IsCentralPoint (centreMap P₁))
    (hlive : ∀ (D₁ : LanglandsDatum X P₁ Pd₁)
      {g₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        D₁.LS.obj}, IsLocalSystemDictionary D₁.η g₁ → ∀ {J : Type u} [Finite J]
      {C : CellDatum k Hd₁ J (Module.Dual ℤ Λ₁) (Module.Dual ℤ Λ₁ →+ ℤ)} {b : C.P.Base},
      IsCellDatumOf Pd₁.toBorelTorus C b →
      ∀ {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))}, IsClosedPoint A →
      ∀ {x : Λ₁}, HasType b A x → ∀ {χ : CentrePoints P₁ →* kˣ},
        ¬ D₁.IsKilledAt g₁ (D₁.projector hZ₁ χ) A → ∃ n : ℤ, χ = centreCharacter P₁ x ^ n)
    (D₂ : LanglandsDatum X P₂ Pd₂)
    {g₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₂.LS.obj} (hg₂ : IsLocalSystemDictionary D₂.η g₂)
    (hZ₂ : SchemeTorsor.IsCentralPoint (centreMap P₂)) {J : Type u} [Finite J]
    {C : CellDatum k Hd₂ J (Module.Dual ℤ Λ₂) (Module.Dual ℤ Λ₂ →+ ℤ)} {b : C.P.Base}
    (hC : IsCellDatumOf Pd₂.toBorelTorus C b)
    {A : LocalSystemPoint X ((Spec (.of Hd₂)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    {x : Λ₂} (hx : HasType b A x) {z : CentrePoints P₂} (hz : centreCharacter P₂ x z = 1)
    {N : D₂.Sheaves} (hN : IsPointSheaf D₂.LS (localSystemPoint g₂ A).pt N) (v : D₂.unit ⟶ N) :
    (D₂.centreAction hZ₂ z).app D₂.vacuum ≫ D₂.e.map v = D₂.e.map v := by
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_centrePoints_lift h₁ h z
  obtain ⟨D₁, r, hθ, hr, hS⟩ := exists_langlandsDatum_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₂
  obtain ⟨e, u, hu⟩ :=
    exists_isUniversalArrowTo_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr hS
  obtain ⟨a, rfl⟩ : ∃ a : Reduction φd X, a.small = A :=
    let ⟨Q, c, w, hw⟩ := exists_inducedBundle φd A.toBunPoint.torsor A.connection
    ⟨⟨⟨⟨A.toBunPoint.algebra, Q⟩, c⟩, A.toBunPoint.torsor, A.connection, w, hw⟩, rfl⟩
  obtain ⟨g₁, hg₁⟩ := exists_isLocalSystemDictionary (X := X) hd₁ D₁.isClassifyingStack
  obtain ⟨N₁, hN₁⟩ := exists_isPointSheaf hd₁ D₁ (f := g₁) a.bundle
  obtain ⟨t, ht⟩ := exists_forall_bijective_of_reduction hd₁ D₁.isClassifyingStack hr hg₁ hg₂ hA hN
    hN₁
  obtain ⟨J₁, _, C₁, b₁, hC₁⟩ := exists_isCellDatumOf hd₁ Pd₁.toBorelTorus
  obtain ⟨G, adj, ⟨j⟩⟩ := hN₁
  have hfix (c : D₁.unit ⟶ N₁) :
      (D₁.centreAction hZ₁ z₁).app D₁.vacuum ≫ D₁.e.map c = D₁.e.map c := by
    have h₀ := D₁.centreAction_app_comp_eq_self hZ₁ (f := g₁) (A := a.bundle) (z := z₁)
      (fun χ hχ => ?_) ⟨G, adj, _, ⟨j⟩⟩ 0 (LanglandsDatum.ofSection c)
    · rwa [← Category.assoc, cancel_mono] at h₀
    · obtain ⟨n, rfl⟩ := hlive D₁ hg₁ hC₁ hA (hx.of_small hd₁ hd₂ hd hC₁ hC) hχ
      rw [MonoidHom.zpow_apply, hz₁', hz, one_zpow]
  obtain ⟨c, hc⟩ := (ht D₁.unit).2 (eqToHom (hoPull_obj_unitObject _) ≫ v)
  have h₀ := app_comp_map_eq_of_isUniversalArrowTo u (hu D₁.unit) (β₂ := D₂.centreAction hZ₂ z)
    (map_centralAction_app_pullHalfTwisted hZ₁ hZ₂ _ _ e hz₁) (hfix c) t
  dsimp only at hc
  rw [hc, D₂.e.map_comp] at h₀
  refine (cancel_epi (D₂.e.map (eqToHom (hoPull_obj_unitObject (localSystemsMap X r))))).1 ?_
  refine .trans ?_ h₀
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ D₂.e.map v) ((D₂.centreAction hZ₂ z).naturality _)

end SatakeTheory.MainEquivalence

end
