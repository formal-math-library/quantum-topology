import Canon.Lemmas.Supplements.WebsterWilliamson.FlatNormalised
import Canon.Lemmas.Supplements.WebsterWilliamson.FlatQuotients
import Canon.Lemmas.Supplements.WebsterWilliamson.OpenSupport

/-!
# Flat systems and flat stalks

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. A system of
modules over the rings `O / ℓ ^ m` consists of flat modules, if and only if the stalks of its `m`-th
member are flat modules over `O / ℓ ^ m`.

## Main definition

* `Supplements.ModuleSystem.stalk V m P`: the stalk of the `m`-th member at a geometric point.

## Main results

* `WebsterWilliamson.valuationRing_integerRing`: the ring of integers is a valuation ring.
* `Supplements.ModuleSystem.isFlat_iff_flat_stalk`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack FurtherNotions.WebsterWilliamson

noncomputable section

/-- The ring of integers of an algebraic extension of the field of `ℓ`-adic numbers is a valuation
ring. -/
theorem WebsterWilliamson.valuationRing_integerRing {ℓ : ℕ} [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) : ValuationRing (IntegerRing E) := by
  refine ValuationRing.iff_dvd_total.2 ⟨fun x y ↦ ?_⟩
  let x' : integralClosure ℤ_[ℓ] E := x
  let y' : integralClosure ℤ_[ℓ] E := y
  let K : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) := .adjoin _ {x'.1.1, y'.1.1}
  have hK : K ≤ E := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (rfl | rfl)
    exacts [x'.1.2, y'.1.2])
  have : FiniteDimensional ℚ_[ℓ] K :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  let φ : IntegerRing K →+* IntegerRing E :=
    (((IntermediateField.inclusion hK).restrictScalars ℤ_[ℓ]).mapIntegralClosure :
      integralClosure ℤ_[ℓ] K →ₐ[ℤ_[ℓ]] integralClosure ℤ_[ℓ] E).toRingHom
  have h (z : integralClosure ℤ_[ℓ] E) (hz : z.1.1 ∈ K) : ∃ z₀, φ z₀ = z := by
    have h₁ : IsIntegral ℤ_[ℓ] (⟨z.1.1, hz⟩ : K) :=
      (isIntegral_algHom_iff ((IntermediateField.inclusion hK).restrictScalars ℤ_[ℓ])
        (IntermediateField.inclusion hK).injective).1 z.2
    exact ⟨(⟨_, h₁⟩ : integralClosure ℤ_[ℓ] K), rfl⟩
  obtain ⟨x₀, hx⟩ := h x' (IntermediateField.subset_adjoin _ _ (.inl rfl))
  obtain ⟨y₀, hy⟩ := h y' (IntermediateField.subset_adjoin _ _ (.inr rfl))
  have hx : φ x₀ = x := hx
  have hy : φ y₀ = y := hy
  rw [← hx, ← hy]
  exact (ValuationRing.dvd_total x₀ y₀).imp (map_dvd φ) (map_dvd φ)

namespace Supplements.ModuleSystem

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The multiplication by a scalar on the stalks of a sheaf. -/
theorem sheafFiber_map_smul_id {R : Type} [CommRing R] (P : (lisseEtaleTopology S F).Point)
    (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) (c : R)
    (x : (P.sheafFiber.obj K : ModuleCat.{0} R)) : P.sheafFiber.map (c • 𝟙 K) x = c • x := by
  obtain ⟨p, y, s, rfl⟩ := P.toPresheafFiber_jointly_surjective (P := K.obj) x
  exact (P.toPresheafFiber_naturality_apply (c • 𝟙 K : K ⟶ K).hom p y s).trans
    (map_smul (P.toPresheafFiber p y K.obj).hom c _)

/-- The stalk of the `m`-th member of a system of modules at a geometric point. -/
def stalk (V : Adic.ModuleSystem S F E) (m : ℕ) (P : GeometricPoint S F) :
    ModuleCat.{0} (IntegerRing E) :=
  P.toPoint.sheafFiber.obj ((member S F E m).obj V)

variable (V : Adic.ModuleSystem S F E) (m : ℕ) (P : GeometricPoint S F)

theorem isTorsionBySet_stalk :
    Module.IsTorsionBySet (IntegerRing E) (stalk V m P) (Ideal.span {(ℓ : IntegerRing E) ^ m}) := by
  rw [Module.isTorsionBySet_span_singleton_iff]
  intro x
  have h : (ℓ : IntegerRing E) ^ m • 𝟙 ((member S F E m).obj V) = 0 :=
    (Towers.natCast_pow_smul_id _ _ _).trans (V.property m)
  refine (sheafFiber_map_smul_id P.toPoint _ _ x).symm.trans ?_
  rw [h, Functor.map_zero]
  rfl

/-- The stalk of the `m`-th member is a module over `O / ℓ ^ m`. -/
instance : Module (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E) ^ m}) (stalk V m P) :=
  (isTorsionBySet_stalk V m P).module

instance : IsScalarTower (IntegerRing E) (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E) ^ m})
    (stalk V m P) :=
  (isTorsionBySet_stalk V m P).isScalarTower

variable {V} in
/-- A system of modules consists of flat modules, if and only if for every `m` the stalks of its
`m`-th member are flat modules over `O / ℓ ^ m`. -/
theorem isFlat_iff_flat_stalk : IsFlat V ↔ ∀ (m : ℕ) (P : GeometricPoint S F),
    Module.Flat (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E) ^ m}) (stalk V m P) := by
  have := valuationRing_integerRing E
  have hℓ (m : ℕ) : (ℓ : IntegerRing E) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  simp only [flat_quotient_iff (hℓ _)]
  refine ⟨fun h m P a b hab x hx ↦ ?_, fun h m a b hab ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h m a b hab
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hw.map P.toPoint.sheafFiber) x
      ((sheafFiber_map_smul_id P.toPoint _ a x).trans hx)
    exact ⟨y, (sheafFiber_map_smul_id P.toPoint _ b y).symm.trans hy⟩
  · have w : (b • 𝟙 ((member S F E m).obj V)) ≫ (a • 𝟙 _) = 0 := by
      rw [Linear.comp_smul, Category.comp_id, smul_smul, hab, Towers.natCast_pow_smul_id]
      exact V.property m
    refine ⟨w, WebsterWilliamson.exact_of_sheafFiber fun P ↦
      (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := h m P a b hab x ((sheafFiber_map_smul_id P.toPoint _ a x).symm.trans hx)
    exact ⟨y, (sheafFiber_map_smul_id P.toPoint _ b y).trans hy⟩

end Supplements.ModuleSystem
