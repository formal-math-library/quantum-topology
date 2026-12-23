import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ExteriorPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ConstantValues
import Canon.Lemmas.MainEquivalence.Kunneth.PointValues

/-!
# Values at local systems with two components

Let the values at exterior products of sheaves be the products of the values for two groups.  Then
the values at a local system contain the products of the values at its components.

## Main results

* `SatakeTheory.MainEquivalence.exists_values_of_valueProducts`: the products are independent, and
  they are the values that come from the two factors.
* `SatakeTheory.MainEquivalence.exists_values_of_line`: if the values at one component form a line,
  those at the other lie in the values at the local system.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor
open InfinityCat (IsStronglyInitial IsEquivalence IsCoCartesianFamily)
open _root_.MainEquivalence (ValueProducts exteriorFunctor exists_exteriorFunctor_iso
  nonempty_exteriorFunctor_unit_iso nonempty_exteriorFunctor_iso_unit)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Λ Hd H₁ Λ₁ Hd₁ H₂ Λ₂ Hd₂ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd]
  [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [CommRing Hd₁] [HopfAlgebra k Hd₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {P₂ : Pinning k H₂ Λ₂}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} {q₁ : D.LS ⟶ D₁.LS}
  {q₂ : D.LS ⟶ D₂.LS}
  (V : ValueProducts k D₂.vacuum D₁.vacuum D.vacuum D₂.e D₁.e D.e
    (exteriorFunctor hm (hoPull q₂) (hoPull q₁)))
  (hLS : IsPerfectArtinStack D₂.LS) (hq : IsEquivalence (underlyingPullback (prod.lift q₂ q₁)))
  {y : D.LS.points _⦋0⦌} (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves}
  (hN : IsPointSheaf D.LS y N) {N₁ : D₁.Sheaves}
  (hN₁ : IsPointSheaf D₁.LS ((Hom.points q₁).app _ y) N₁) {N₂ : D₂.Sheaves}
  (hN₂ : IsPointSheaf D₂.LS ((Hom.points q₂).app _ y) N₂)

include V hLS hq hy hN hN₁ hN₂

/-- **Products of values at the components of a point.** -/
theorem exists_values_of_valueProducts :
    ∃ τ : ∀ i j m, i + j = m → D₁.Value N₁ i →ₗ[k] D₂.Value N₂ j →ₗ[k] D.Value N m,
      (∀ m, Function.Injective (DirectSum.toModule k {p : ℤ × ℤ // p.1 + p.2 = m} (D.Value N m)
        fun p => TensorProduct.lift (τ p.1.1 p.1.2 m p.2))) ∧
      (∀ m a v, LanglandsDatum.ComesFrom q₁
        (τ m 0 m (add_zero m) a (LanglandsDatum.ofSection v))) ∧
      ∀ m x, LanglandsDatum.ComesFrom q₂ x →
        x ∈ Submodule.span k {y | ∃ i j h, ∃ a ∈ D₁.constants N₁ i, ∃ b, y = τ i j m h a b} := by
  obtain ⟨u, -, v₁, hv₁⟩ := exists_exteriorFunctor_iso hm hLS hq hy hN hN₂ hN₁
  refine ⟨V.productAt u, V.injective_productAt u, fun m a v => ?_, fun m x hx => ?_⟩
  · obtain ⟨c⟩ := nonempty_exteriorFunctor_unit_iso hm q₂ q₁ N₁
    have ha : a = a ≫ (D₁.e.map (𝟙 N₁))⟦m⟧' := by simp
    exact ⟨N₁, V.exists_productAt_eq u c (add_zero m) ha
      ((shiftFunctorZero D₂.Crystals ℤ).inv.naturality (D₂.e.map v))⟩
  · obtain ⟨W, x', t, rfl⟩ := hx
    obtain ⟨c⟩ := nonempty_exteriorFunctor_iso_unit hm q₂ q₁ W
    obtain ⟨g, hg⟩ := hv₁ (c.hom ≫ t)
    refine Submodule.span_mono ?_ (V.mem_span_productAt u c hg x')
    rintro _ ⟨i, j, h, a, b, rfl⟩
    exact ⟨i, j, h, _, Submodule.subset_span ⟨a, v₁, rfl⟩, _, rfl⟩

/-- **A second factor whose values form a line** does not change the values at a point. -/
theorem exists_values_of_line {v : D₂.unit ⟶ N₂} (hv : LanglandsDatum.ofSection v ≠ 0)
    (hb : ∀ b : D₂.Value N₂ 0, ∃ r : k, b = r • LanglandsDatum.ofSection v)
    (h₀ : ∀ j : ℤ, j ≠ 0 → ∀ b : D₂.Value N₂ j, b = 0) :
    ∃ φ : ∀ m, D₁.Value N₁ m →ₗ[k] D.Value N m, (∀ m, Function.Injective (φ m)) ∧
      ∀ {Y : Prestack k} (q' : D₁.LS ⟶ Y) m a, LanglandsDatum.ComesFrom q' a ↔
        LanglandsDatum.ComesFrom (q₁ ≫ q') (φ m a) := by
  obtain ⟨u, ⟨v₂, hv₂⟩, -⟩ := exists_exteriorFunctor_iso hm hLS hq hy hN hN₂ hN₁
  refine ⟨fun m => (V.productAt u m 0 m (add_zero m)).flip (LanglandsDatum.ofSection v),
    V.injective_productAt_left u hv, fun {Y} q' m a => ⟨?_, ?_⟩⟩
  · rintro ⟨W, a', t, rfl⟩
    obtain ⟨c⟩ := nonempty_exteriorFunctor_unit_iso hm q₂ q₁ ((hoPull q').obj W)
    exact ⟨W, V.exists_productAt_eq u (c ≪≫ eqToIso (Functor.congr_obj (hoPull_comp rfl) W))
      (add_zero m) rfl ((shiftFunctorZero D₂.Crystals ℤ).inv.naturality (D₂.e.map v))⟩
  · rintro ⟨W, x, t, hx⟩
    obtain ⟨c⟩ := nonempty_exteriorFunctor_unit_iso hm q₂ q₁ ((hoPull q').obj W)
    let c' := c ≪≫ eqToIso (Functor.congr_obj (hoPull_comp rfl) W)
    obtain ⟨g, hg⟩ := hv₂ (c'.hom ≫ t)
    obtain ⟨a', ha'⟩ := V.exists_eq_of_productAt u c' hv hb h₀ hg hx
    exact ⟨W, a', g, ha'⟩

end SatakeTheory.MainEquivalence

end
