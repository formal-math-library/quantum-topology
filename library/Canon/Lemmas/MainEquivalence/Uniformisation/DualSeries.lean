import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.Lemmas.MainEquivalence.Uniformisation.ConstantChart
import Canon.Lemmas.MainEquivalence.Uniformisation.TangentLoop

/-!
# Series over the dual numbers

Series with coefficients in the dual numbers are dual numbers of series.

## Main results

* `ClassicalLanglands.exists_dualHom`
* `ClassicalLanglands.pointsMap_tangentLoop`
* `ClassicalLanglands.comp_expansionWith`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LaurentSeries TensorProduct
open TrivSqZeroExt hiding inlAlgHom
open IsUniformizerAt (expansionWith)
open scoped PowerSeries LaurentSeries

namespace ClassicalLanglands

/-- Algebras with the elements `b + b' e` for unique `b`, `b'` map to the dual numbers. -/
theorem exists_dualHom {k B D S : Type*} [CommRing k] [CommRing B] [Algebra k B] [CommRing D]
    [Algebra k D] [CommRing S] [Algebra k S] {σ : B →ₐ[k] D} {e : D} (he : e * e = 0)
    (h : Function.Bijective fun z : B × B ↦ σ z.1 + σ z.2 * e) (f : B →ₐ[k] S) :
    ∃ Θ : D →ₐ[k] DualNumber S, ∀ b b', Θ (σ b + σ b' * e) = inl (f b) + inr (f b') := by
  let Ψ : DualNumber B →ₐ[k] D := DualNumber.lift ⟨(σ, e), he, fun _ ↦ .all _ _⟩
  have hΨ : Function.Bijective Ψ := h
  refine ⟨(HopfAlgebra.dualNumberMap f).comp (AlgEquiv.ofBijective Ψ hΨ).symm.toAlgHom,
    fun b b' ↦ ?_⟩
  have hb : Ψ (inl b + inr b') = σ b + σ b' * e := by simp [Ψ, DualNumber.lift_apply_apply]
  rw [← hb]
  refine (congrArg (HopfAlgebra.dualNumberMap f) ((AlgEquiv.ofBijective Ψ hΨ).symm_apply_apply
    (inl b + inr b'))).trans ?_
  simp [HopfAlgebra.dualNumberMap_apply]

variable {k : Type u} [Field k] {A : CommAlgCat.{u} k}

/-- Laurent series with coefficients in the dual numbers. -/
theorem bijective_dualLaurent : Function.Bijective fun z : A⸨X⸩ × A⸨X⸩ ↦
    mapCoeffAlgHom (toDualNumbers A).hom z.1 +
      mapCoeffAlgHom (toDualNumbers A).hom z.2 * HahnSeries.C DualNumber.eps := by
  have h (z : A⸨X⸩ × A⸨X⸩) (n : ℤ) : (mapCoeffAlgHom (toDualNumbers A).hom z.1 +
      mapCoeffAlgHom (toDualNumbers A).hom z.2 * HahnSeries.C DualNumber.eps).coeff n =
        inl (z.1.coeff n) + inr (z.2.coeff n) := by
    have h₁ : (mapCoeffAlgHom (toDualNumbers A).hom z.1).coeff n = inl (z.1.coeff n) := rfl
    have h₂ : (mapCoeffAlgHom (toDualNumbers A).hom z.2).coeff n = inl (z.2.coeff n) := rfl
    rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_add, HahnSeries.coeff_smul, h₁, h₂]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  refine ⟨fun z w hzw ↦ ?_, fun x ↦ ?_⟩
  · have hn (n : ℤ) := (h z n).symm.trans ((congrArg (HahnSeries.coeff · n) hzw).trans (h w n))
    refine Prod.ext (HahnSeries.ext (funext fun n ↦ ?_)) (HahnSeries.ext (funext fun n ↦ ?_))
    · simpa using congrArg TrivSqZeroExt.fst (hn n)
    · simpa using congrArg TrivSqZeroExt.snd (hn n)
  · refine ⟨(x.map (fstHom k A A), x.map (sndHom A A)), HahnSeries.ext (funext fun n ↦ ?_)⟩
    exact (h _ n).trans (inl_fst_add_inr_snd_eq (x.coeff n))

/-- Power series with coefficients in the dual numbers. -/
theorem bijective_dualPower : Function.Bijective fun z : A⟦X⟧ × A⟦X⟧ ↦
    PowerSeries.mapAlgHom (toDualNumbers A).hom z.1 +
      PowerSeries.mapAlgHom (toDualNumbers A).hom z.2 * PowerSeries.C DualNumber.eps := by
  have h (z : A⟦X⟧ × A⟦X⟧) (n : ℕ) : PowerSeries.coeff n (PowerSeries.mapAlgHom
      (toDualNumbers A).hom z.1 + PowerSeries.mapAlgHom (toDualNumbers A).hom z.2 *
        PowerSeries.C DualNumber.eps) =
          (inl (PowerSeries.coeff n z.1) + inr (PowerSeries.coeff n z.2) : DualNumber A) := by
    have h₁ : PowerSeries.coeff n (PowerSeries.mapAlgHom (toDualNumbers A).hom z.1) =
      inl (PowerSeries.coeff n z.1) := rfl
    have h₂ : PowerSeries.coeff n (PowerSeries.mapAlgHom (toDualNumbers A).hom z.2) =
      inl (PowerSeries.coeff n z.2) := rfl
    rw [map_add, PowerSeries.coeff_mul_C, h₁, h₂]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  refine ⟨fun z w hzw ↦ ?_, fun x ↦ ?_⟩
  · have hn (n : ℕ) := (h z n).symm.trans ((congrArg (PowerSeries.coeff n) hzw).trans (h w n))
    refine Prod.ext (PowerSeries.ext fun n ↦ ?_) (PowerSeries.ext fun n ↦ ?_)
    · simpa using congrArg TrivSqZeroExt.fst (hn n)
    · simpa using congrArg TrivSqZeroExt.snd (hn n)
  · refine ⟨(.mk fun n ↦ (PowerSeries.coeff n x).fst, .mk fun n ↦ (PowerSeries.coeff n x).snd),
      PowerSeries.ext fun n ↦ (h _ n).trans ?_⟩
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact inl_fst_add_inr_snd_eq (PowerSeries.coeff n x)

variable {S : Type*} [CommRing S] [Algebra k S] {f : A⸨X⸩ →ₐ[k] S}
  {Θ : (DualNumber A)⸨X⸩ →ₐ[k] DualNumber S}
  (hΘ : ∀ b b', Θ (mapCoeffAlgHom (toDualNumbers A).hom b +
    mapCoeffAlgHom (toDualNumbers A).hom b' * HahnSeries.C DualNumber.eps) = inl (f b) + inr (f b'))
  {Θ' : (DualNumber A)⟦X⟧ →ₐ[k] DualNumber (A⟦X⟧)}
  (hΘ' : ∀ b b', Θ' (PowerSeries.mapAlgHom (toDualNumbers A).hom b +
    PowerSeries.mapAlgHom (toDualNumbers A).hom b' * PowerSeries.C DualNumber.eps) = inl b + inr b')

include hΘ in
/-- The map is constant on the series without infinitesimal part. -/
theorem comp_mapCoeffAlgHom : Θ.comp (mapCoeffAlgHom (toDualNumbers A).hom) =
    (inlAlgHom k S).comp f :=
  AlgHom.ext fun b ↦ by simpa using hΘ b 0

include hΘ in
/-- The loop `1 + ε u` gives the tangent vector `u`. -/
theorem pointsMap_tangentLoop {H : Type u} [CommRing H] [HopfAlgebra k H]
    (u : tangentSpace k H A⸨X⸩) :
    pointsMap k H Θ (tangentLoop u) = tangentPoint (tangentBaseChange f u) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
  have h := hΘ (algebraMap k _ (Coalgebra.counit (R := k) x)) (u.1 x)
  rw [AlgHom.commutes, AlgHom.commutes] at h
  rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply, tangentLoop, toAlgHom_firstOrderPoint]
  exact h

include hΘ hΘ' in
/-- The maps agree on power series. -/
theorem comp_ofPowerSeriesAlgHom : Θ.comp (ofPowerSeriesAlgHom k (DualNumber A)) =
    (HopfAlgebra.dualNumberMap (f.comp (ofPowerSeriesAlgHom k A))).comp Θ' := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨⟨b, b'⟩, rfl⟩ := (bijective_dualPower (A := A)).2 x
  have h (b : A⟦X⟧) : ofPowerSeriesAlgHom k (DualNumber A) (PowerSeries.mapAlgHom
      (toDualNumbers A).hom b) = mapCoeffAlgHom (toDualNumbers A).hom (ofPowerSeriesAlgHom k A b) :=
    (DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k (toDualNumbers A)) b).symm
  have h' : ofPowerSeriesAlgHom k (DualNumber A) (PowerSeries.C DualNumber.eps) =
    HahnSeries.C DualNumber.eps := HahnSeries.ofPowerSeries_C _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hΘ', HopfAlgebra.dualNumberMap_apply, map_add, map_mul,
    h, h, h', hΘ]
  simp

include hΘ' in
/-- The value at `ε = 0`. -/
theorem fst_dualPower (x : (DualNumber A)⟦X⟧) :
    (Θ' x).fst = PowerSeries.mapAlgHom (ofDualNumbers A).hom x := by
  obtain ⟨⟨b, b'⟩, rfl⟩ := (bijective_dualPower (A := A)).2 x
  rw [hΘ', map_add, map_mul]
  refine PowerSeries.ext fun n ↦ ?_
  have h (b : A⟦X⟧) : PowerSeries.mapAlgHom (ofDualNumbers A).hom
      (PowerSeries.mapAlgHom (toDualNumbers A).hom b) = b :=
    PowerSeries.ext fun n ↦ rfl
  rw [h, h]
  simp [PowerSeries.mapAlgHom_apply]

/-- The coefficients of the expansion over an algebra. -/
theorem coeff_expansionWith {B R : Type u} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (ε : B →ₐ[k] k⟦X⟧) (r : R) (b : B) (n : ℕ) :
    PowerSeries.coeff n (expansionWith ε R (r ⊗ₜ b)) = PowerSeries.coeff n (ε b) • r := by
  have h : IsScalarTower.toAlgHom k R R⟦X⟧ r = PowerSeries.C r := rfl
  rw [expansionWith, Algebra.TensorProduct.lift_tmul, h, PowerSeries.coeff_C_mul, AlgHom.comp_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, Algebra.smul_def, mul_comm]
  rfl

/-- Expansions are natural in the coefficients. -/
theorem mapAlgHom_expansionWith {B R R' : Type u} [CommRing B] [Algebra k B] [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] (ε : B →ₐ[k] k⟦X⟧) (g : R →ₐ[k] R') (b : R ⊗[k] B) :
    PowerSeries.mapAlgHom g (expansionWith ε R b) =
      expansionWith ε R' (Algebra.TensorProduct.map g (AlgHom.id k B) b) := by
  refine DFunLike.congr_fun (f := (PowerSeries.mapAlgHom g).comp (expansionWith ε R))
    (g := (expansionWith ε R').comp (Algebra.TensorProduct.map g (AlgHom.id k B)))
    (Algebra.TensorProduct.ext' fun r b ↦ PowerSeries.ext fun n ↦ ?_) b
  refine (congrArg g (coeff_expansionWith ε r b n)).trans ((map_smul g _ r).trans ?_)
  exact (coeff_expansionWith ε (g r) b n).symm

include hΘ' in
/-- Expansions over the dual numbers are constant along the curve. -/
theorem comp_expansionWith {B : Type u} [CommRing B] [Algebra k B] (ε : B →ₐ[k] k⟦X⟧) :
    Θ'.comp (expansionWith ε (DualNumber A)) = dualChartHom (expansionWith ε A) := by
  refine Algebra.TensorProduct.ext' fun d b ↦ ?_
  rw [dualChartHom_tmul, ← hΘ', AlgHom.comp_apply]
  refine congrArg Θ' (PowerSeries.ext fun n ↦ ?_)
  have h (r : A) : PowerSeries.coeff n (PowerSeries.mapAlgHom (toDualNumbers A).hom
      (expansionWith ε A (r ⊗ₜ b))) = (inl (PowerSeries.coeff n (ε b) • r) : DualNumber A) :=
    congrArg inl (coeff_expansionWith ε r b n)
  rw [coeff_expansionWith, map_add, PowerSeries.coeff_mul_C, h, h]
  exact TrivSqZeroExt.ext (by simp) (by simp)

end ClassicalLanglands
