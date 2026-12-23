import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FixedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyComparison

/-!
# Values at inverse images along an isogeny

Let `G₁ ⟶ G₂` be an isogeny with kernel `F`, and `q` the map from the local systems of the dual of
`G₂` to those of the dual of `G₁`.  If `F` fixes the values of `G₁` at a sheaf `N` in degree `0`,
and there are any, there are values of `G₂` at `q^* N`.

## Main results

* `SatakeTheory.MainEquivalence.nontrivial_value`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral Limits HopfAlgebra _root_.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsTheory.BunPicard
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

/-- **There is a value at an inverse image** in degree `0`, if the kernel of the isogeny fixes the
values at the sheaf. -/
theorem nontrivial_value (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
    (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂) {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
    (h : IsIsogeny P₁ P₂ φ f) {φd : Hd₁ →ₐc[k] Hd₂}
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X))
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f)) {N : D₁.Sheaves}
    (hN : D₁.fixedValues hj N 0 = ⊤) [Nontrivial (D₁.Value N 0)] :
    Nontrivial (D₂.Value ((hoPull (localSystemsMap X r)).obj N) 0) := by
  have := h.finite_quotient
  have := finite_points (k := k) (Λ₁ ⧸ f.range)
  obtain ⟨e, v, t, hv, ht, -⟩ :=
    exists_isogenyComparison h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr hS hj
  obtain ⟨a, ha⟩ := exists_ne (0 : D₁.Value N 0)
  let s : (D₁.e.obj N)⟦(0 : ℤ)⟧ ≅ D₁.e.obj N := (shiftFunctorZero D₁.Crystals ℤ).app _
  have hs (z) := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s.hom) ((hN ▸ Submodule.mem_top : a ∈ D₁.fixedValues hj N 0) z))
  have h₀ : (a ≫ s.hom) ≫ v.app N ≠ 0 := fun h₀ => ha ((cancel_mono s.hom).1 (by
    rw [← comp_centreAverage_eq (k := k) _ hs, ← ht, ← Category.assoc, h₀, zero_comp, zero_comp]))
  obtain ⟨b, hb⟩ := (hv D₁.unit _).2 ((a ≫ s.hom) ≫ v.app N)
  refine ⟨D₂.e.map (eqToHom (hoPull_obj_unitObject _).symm) ≫ b ≫
    (shiftFunctorZero D₂.Crystals ℤ).inv.app _, 0, fun h' => h₀ (hb.symm.trans ?_)⟩
  have hb₀ : b = 0 := (cancel_epi (D₂.e.map (eqToHom (hoPull_obj_unitObject _).symm))).1
    ((cancel_mono ((shiftFunctorZero D₂.Crystals ℤ).inv.app _)).1 ((Category.assoc _ _ _).trans
      (h'.trans (by rw [comp_zero, zero_comp]))))
  rw [hb₀]
  exact (congrArg (v.app _ ≫ ·)
    ((pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).map_zero _ _)).trans comp_zero

end SatakeTheory.MainEquivalence
