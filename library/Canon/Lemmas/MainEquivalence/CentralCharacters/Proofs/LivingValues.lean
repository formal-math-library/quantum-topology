import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.PairedCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ValueLines
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves

/-!
# Values on which the centre acts by a character

A character of the centre lives at a local system if the centre acts by it on a value there that is
not zero.  If the left adjoint of the Langlands functor is fully faithful, then the centre acts by
one character on all values there.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.not_isKilledAt_of_value`
* `SatakeTheory.MainEquivalence.LanglandsDatum.centreAction_comp_of_isIso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral HopfAlgebra
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Centre

variable {k C F : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]

/-- A group acts by a character on the maps that the projector of the character fixes. -/
theorem app_comp_eq_smul_of_centreAverage [CommGroup F] [Finite F] {ρ : F →* CatCenter C}
    {χ : F →* kˣ} {M N : C} {a : M ⟶ N} (h : (centreAverage k (twistAction ρ χ)).app M ≫ a = a)
    (z : F) : (ρ z).app M ≫ a = (χ z : k) • a := by
  rw [← h, ← Category.assoc, app_comp_centreAverage, Linear.smul_comp]

/-- Products act on a map by the product, if the factors act by scalars. -/
theorem app_mul_comp_eq_smul [Monoid F] {ρ : F →* CatCenter C} {M N : C} {a : M ⟶ N} {z w : F}
    {c d : k} (hz : (ρ z).app M ≫ a = c • a) (hw : (ρ w).app M ≫ a = d • a) :
    (ρ (z * w)).app M ≫ a = (c * d) • a := by
  rw [map_mul, CatCenter.mul_app, Category.assoc, hw, Linear.comp_smul, hz, smul_smul, mul_comm]

variable [Group F] [Finite F]

/-- Linear functors that respect an action of a finite group respect its projectors. -/
theorem map_centreAverage_app {C' : Type*} [Category* C'] [Preadditive C'] [Linear k C']
    {κ : C ⥤ C'} [κ.Additive] [κ.Linear k] {ρ : F →* CatCenter C} {σ : F →* CatCenter C'}
    (h : ∀ z M, κ.map ((ρ z).app M) = (σ z).app (κ.obj M)) (χ : F →* kˣ) (M : C) :
    κ.map ((centreAverage k (twistAction ρ χ)).app M) =
      (centreAverage k (twistAction σ χ)).app (κ.obj M) := by
  have := Fintype.ofFinite F
  simp only [centreAverage, finsum_eq_sum_of_fintype, CatCenter.mul_app]
  rw [show (∑ z, twistAction ρ χ z).app M = ∑ z, (twistAction ρ χ z).app M from
    NatTrans.app_sum _ _ _, show (∑ z, twistAction σ χ z).app (κ.obj M) =
      ∑ z, (twistAction σ χ z).app (κ.obj M) from NatTrans.app_sum _ _ _]
  simp [twistAction_app, h, Functor.map_smul]

end Centre

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H Λ Hd : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd) [Finite (CentrePoints P)]
  (hZ : SchemeTorsor.IsCentralPoint (centreMap P)) {χ : CentrePoints P →* kˣ}

namespace LanglandsDatum

/-- The centre acts on the part of a value for a character by the character. -/
theorem centreAction_comp_projector {N : D.Sheaves} {i : ℤ} (a : D.Value N i) (z : CentrePoints P) :
    (D.centreAction hZ z).app D.vacuum ≫ D.projector hZ χ ≫ a =
      (χ z : k) • (D.projector hZ χ ≫ a) := by
  refine app_comp_eq_smul_of_centreAverage ?_ z
  rw [← Category.assoc]
  exact congrArg (· ≫ a) (D.projector_comp_self hZ χ)

variable [Algebra.FiniteType k Hd]
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {N : D.Sheaves}
  (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)

include hN

/-- A character lives at a local system if the centre acts on a value there by it. -/
theorem not_isKilledAt_of_value {i : ℤ} {a : D.Value N i} (ha : a ≠ 0)
    (h : ∀ z, (D.centreAction hZ z).app D.vacuum ≫ a = (χ z : k) • a) :
    ¬ D.IsKilledAt f (D.projector hZ χ) A := by
  obtain ⟨G, adj, j⟩ := hN
  refine fun h₀ => ha (Eq.trans ?_ (h₀ N ⟨G, adj, _, j⟩ i a))
  exact ((centreAverage k (twistAction (D.centreAction hZ) χ)).naturality a).symm.trans
    (comp_centreAverage_eq _ fun z => by
      rw [twistAction_app, Linear.smul_comp, h, smul_smul]
      simp) |>.symm

/-- **The centre acts on all values** at a local system by the character that lives there, if the
left adjoint is fully faithful. -/
theorem centreAction_comp_of_isIso [ConnectedSpace (PrimeSpectrum H)]
    [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H) (hGd : IsReductive k Hd)
    [IsIso D.adj.unit] (hA : IsClosedPoint A) (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A)
    {i : ℤ} (a : D.Value N i) (z : CentrePoints P) :
    (D.centreAction hZ z).app D.vacuum ≫ a = (χ z : k) • a := by
  obtain ⟨v, hv, hb, h₀⟩ := exists_ofSection_ne_zero hG hGd D
    ((localSystemPoint f A).over ▸ isStronglyInitial_ofAlgebraFunctor hA) hN
  obtain ⟨j, b, hb'⟩ := D.exists_comp_ne_zero hGd (D.projector_comp_self hZ χ) hχ hN
  obtain rfl : j = 0 := by_contra fun hj => hb' (h₀ j hj _)
  obtain ⟨r, hr⟩ := hb (D.projector hZ χ ≫ b)
  have hr' : r ≠ 0 := fun h => hb' (by rw [hr, h, zero_smul])
  by_cases hi : i = 0
  · subst hi
    obtain ⟨s, rfl⟩ := hb a
    have h := D.centreAction_comp_projector hZ (χ := χ) b z
    rw [hr, Linear.comp_smul, smul_comm] at h
    rw [Linear.comp_smul, smul_right_injective _ hr' h, smul_comm]
  · rw [h₀ i hi a, Limits.comp_zero, smul_zero]

end LanglandsDatum

end Values

end SatakeTheory.MainEquivalence

end
