/-
Functions on a chart times a disc, as series over an extension of the field.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Canon.Lemmas.SatakeTheory.PointFibre.ConstantDisc

/-!
# Series expansions over a chart

For a point `β` of a chart with values in a field `L`, functions on the product of the chart with a
disc, a punctured disc or a point become power series, Laurent series and elements of `L`.  A
derivation of the chart that extends to `L` acts on their coefficients.

## Main definitions

* `MainEquivalence.powerDerivation`, `MainEquivalence.laurentDerivation`: a derivation acts on the
  coefficients of a series.
* `MainEquivalence.seriesHom`, `MainEquivalence.loopHom`, `MainEquivalence.specialHom`: the
  expansions.

## Main results

* `MainEquivalence.seriesHom_baseDerivation`, `MainEquivalence.loopHom_baseDerivation`,
  `MainEquivalence.specialHom_baseDerivation`: they are compatible with derivations.
* `MainEquivalence.dvd_of_centre_seriesHom_eq_zero`: functions that vanish at the centre.
-/

noncomputable section

universe u

open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open LaurentSeries (mapCoeffAlgHom ofPowerSeriesAlgHom)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries LaurentSeries TensorProduct

namespace MainEquivalence

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

section Derivations

variable (D : Derivation k L L)

/-- A derivation acts on power series coefficientwise. -/
def powerDerivation : Derivation k L⟦X⟧ L⟦X⟧ :=
  .mk' { toFun := fun f => .mk fun n => D (f.coeff n)
         map_add' := fun f g => by ext; simp
         map_smul' := fun c f => by ext; simp } fun f g => by
    ext n
    have h : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g.coeff p.2 * D (f.coeff p.1) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g.coeff p.1 * D (f.coeff p.2) :=
      Finset.Nat.sum_antidiagonal_swap (f := fun p => g.coeff p.1 * D (f.coeff p.2))
    simp [PowerSeries.coeff_mul, Finset.sum_add_distrib, h]

@[simp]
theorem coeff_powerDerivation (f : L⟦X⟧) (n : ℕ) :
    (powerDerivation D f).coeff n = D (f.coeff n) :=
  PowerSeries.coeff_mk n fun n => D (f.coeff n)

theorem powerDerivation_X : powerDerivation D PowerSeries.X = 0 := by
  ext n
  rw [coeff_powerDerivation, PowerSeries.coeff_X]
  split_ifs <;> simp

theorem centre_powerDerivation (f : L⟦X⟧) :
    (centre L : L⟦X⟧ →ₐ[k] L) (powerDerivation D f) = D ((centre L : L⟦X⟧ →ₐ[k] L) f) := by
  have h := coeff_powerDerivation D f 0
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h

/-- A derivation acts on Laurent series coefficientwise. -/
def laurentDerivation : @Derivation k L⸨X⸩ L⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  letI : Module k L⸨X⸩ := Algebra.toModule
  .mk' { toFun := fun f => f.map D
         map_add' := fun f g => by ext; simp
         map_smul' := fun c f => by
          ext n
          have h (g : L⸨X⸩) : (algebraMap k L⸨X⸩ c * g).coeff n = c • g.coeff n := by
            have h1 : algebraMap k L⸨X⸩ c = HahnSeries.C (algebraMap k L c) := by
              rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
                HahnSeries.ofPowerSeries_C]
            rw [h1, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, Algebra.smul_def]
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, HahnSeries.map_coeff, h, h,
            HahnSeries.map_coeff, D.map_smul] } fun f g => by
    ext n
    change D ((f * g).coeff n) = (f * g.map D + g * f.map D).coeff n
    rw [mul_comm g, HahnSeries.coeff_add, HahnSeries.coeff_mul,
      HahnSeries.coeff_mul_right' g.isPWO_support (fun x hx h => hx (by simp [h])),
      HahnSeries.coeff_mul_left' f.isPWO_support (fun x hx h => hx (by simp [h])), map_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]

theorem coeff_laurentDerivation (f : L⸨X⸩) (n : ℤ) :
    (laurentDerivation D f).coeff n = D (f.coeff n) :=
  rfl

theorem laurentDerivation_ofPowerSeries (f : L⟦X⟧) :
    laurentDerivation D (ofPowerSeriesAlgHom k L f) =
      ofPowerSeriesAlgHom k L (powerDerivation D f) := by
  ext n
  rw [coeff_laurentDerivation]
  change D ((HahnSeries.ofPowerSeries ℤ L f).coeff n) =
    (HahnSeries.ofPowerSeries ℤ L (powerDerivation D f)).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

end Derivations

variable {R R' B A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing B]
  [Algebra k B] [CommRing A] [Algebra k A] (β : A →ₐ[k] L)

/-- Functions on a chart times a disc, as power series. -/
def seriesHom (e : R →ₐ[k] k⟦X⟧) : R ⊗[k] A →ₐ[k] L⟦X⟧ :=
  Algebra.TensorProduct.productMap ((PowerSeries.mapAlgHom (Algebra.ofId k L)).comp e)
    ((IsScalarTower.toAlgHom k L L⟦X⟧).comp β)

theorem seriesHom_tmul (e : R →ₐ[k] k⟦X⟧) (r : R) (a : A) :
    seriesHom β e (r ⊗ₜ a) = (e r).map (algebraMap k L) * PowerSeries.C (β a) := by
  simp [seriesHom, PowerSeries.mapAlgHom_apply]

/-- Functions on a chart times a punctured disc, as Laurent series. -/
def loopHom (e : R →ₐ[k] k⸨X⸩) : R ⊗[k] A →ₐ[k] L⸨X⸩ :=
  Algebra.TensorProduct.productMap ((mapCoeffAlgHom (Algebra.ofId k L)).comp e)
    (((ofPowerSeriesAlgHom k L).comp (IsScalarTower.toAlgHom k L L⟦X⟧)).comp β)

/-- Functions on a chart times an algebra with a rational point, at a point of the chart. -/
def specialHom (ε : B →ₐ[k] k) : B ⊗[k] A →ₐ[k] L :=
  Algebra.TensorProduct.productMap ((Algebra.ofId k L).comp ε) β

theorem specialHom_tmul (ε : B →ₐ[k] k) (b : B) (a : A) :
    specialHom β ε (b ⊗ₜ a) = ε b • β a := by
  simp [specialHom, Algebra.smul_def, Algebra.ofId_apply]

/-- The expansions over the disc and the punctured disc agree. -/
theorem loopHom_map {e : R →ₐ[k] k⟦X⟧} {e' : R' →ₐ[k] k⸨X⸩} {μ : R →ₐ[k] R'}
    (hμ : ∀ r, e' (μ r) = algebraMap k⟦X⟧ k⸨X⸩ (e r)) (s : R ⊗[k] A) :
    loopHom β e' (Algebra.TensorProduct.map μ (AlgHom.id k A) s) =
      ofPowerSeriesAlgHom k L (seriesHom β e s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul, loopHom, seriesHom,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      map_mul]
    refine congrArg₂ (· * ·) ?_ rfl
    rw [AlgHom.comp_apply, hμ]
    exact DFunLike.congr_fun (AlgebraicGeometry.ofPowerSeriesAlgHom_mapAlgHom k
      (CommAlgCat.ofHom (Algebra.ofId k L))) _

/-- The expansions of functions on a chart and a smaller one agree. -/
theorem seriesHom_comp {A' : Type u} [CommRing A'] [Algebra k A'] (e : R →ₐ[k] k⟦X⟧)
    {i : A' →ₐ[k] A} {r : R ⊗[k] A' →ₐ[k] R ⊗[k] A} (hr : ∀ s a, r (s ⊗ₜ a) = s ⊗ₜ i a)
    (s : R ⊗[k] A') : seriesHom β e (r s) = seriesHom (β.comp i) e s := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a => rw [hr, seriesHom_tmul, seriesHom_tmul, AlgHom.comp_apply]

/-- The expansions over the punctured disc of functions on a chart and a smaller one agree. -/
theorem loopHom_comp {A' : Type u} [CommRing A'] [Algebra k A'] (e : R →ₐ[k] k⸨X⸩)
    {i : A' →ₐ[k] A} {r : R ⊗[k] A' →ₐ[k] R ⊗[k] A} (hr : ∀ s a, r (s ⊗ₜ a) = s ⊗ₜ i a)
    (s : R ⊗[k] A') : loopHom β e (r s) = loopHom (β.comp i) e s := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    rw [hr, loopHom, loopHom, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul]
    rfl

section Centre

variable (k L) in
theorem surjective_centre : Function.Surjective (centre L : L⟦X⟧ →ₐ[k] L) :=
  fun x => ⟨PowerSeries.C x, by simp [centre]⟩

variable (k L) in
theorem ker_centre : RingHom.ker (centre L : L⟦X⟧ →ₐ[k] L) = Ideal.span {PowerSeries.X} := by
  ext f
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  rfl

/-- The centre is the only rational point of a disc. -/
theorem eq_centre (f : k⟦X⟧ →ₐ[k] k) : f = centre k := by
  have h : f PowerSeries.X = 0 := by
    by_contra h
    have h1 : IsUnit (PowerSeries.X - PowerSeries.C (f PowerSeries.X) : k⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa using h
    refine (h1.map f).ne_zero ?_
    rw [map_sub, sub_eq_zero]
    exact (f.commutes _).symm
  refine AlgHom.ext fun g => ?_
  obtain ⟨g', hg'⟩ := PowerSeries.X_dvd_iff.2
    (show PowerSeries.constantCoeff (g - PowerSeries.C (PowerSeries.constantCoeff g)) = 0 by simp)
  have h2 : f (g - PowerSeries.C (PowerSeries.constantCoeff g)) = 0 := by
    rw [hg', map_mul, h, zero_mul]
  rw [map_sub, sub_eq_zero] at h2
  exact h2.trans (f.commutes _)

/-- The value at the centre of the disc is the value at the special point. -/
theorem specialHom_map (e : R ≃ₐ[k] k⟦X⟧) (ε : B →ₐ[k] k) (p : R →ₐ[k] B) (s : R ⊗[k] A) :
    specialHom β ε (Algebra.TensorProduct.map p (AlgHom.id k A) s) =
      (centre L : L⟦X⟧ →ₐ[k] L) (seriesHom β e s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    have h : ε (p r) = (centre k : k⟦X⟧ →ₐ[k] k) (e r) := by
      rw [← eq_centre ((ε.comp p).comp (e.symm : k⟦X⟧ →ₐ[k] R))]
      simp
    have h1 := PowerSeries.coeff_map (algebraMap k L) 0 (e r)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [Algebra.TensorProduct.map_tmul, specialHom_tmul, h, seriesHom_tmul, map_mul,
      Algebra.smul_def]
    exact congrArg₂ (· * ·) h1.symm (PowerSeries.constantCoeff_C _).symm

variable {β}

/-- Functions are determined by their values at a point of the chart that is injective on
functions. -/
theorem injective_specialHom (hβ : Function.Injective β) {ε : B →ₐ[k] k}
    (hε : Function.Injective ε) : Function.Injective (specialHom β ε) := by
  have h : specialHom β ε = β.comp ((Algebra.TensorProduct.lid k A).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k A))) :=
    Algebra.TensorProduct.ext' fun b a => by rw [specialHom_tmul]; simp
  rw [h]
  exact hβ.comp ((Algebra.TensorProduct.lid k A).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := A) ε.toLinearMap hε))

/-- A function on a chart times a disc that vanishes at the centre is a multiple of the
coordinate. -/
theorem dvd_of_centre_seriesHom_eq_zero (hβ : Function.Injective β) (e : R ≃ₐ[k] k⟦X⟧)
    {s : R ⊗[k] A} (hs : (centre L : L⟦X⟧ →ₐ[k] L) (seriesHom β e s) = 0) :
    e.symm PowerSeries.X ⊗ₜ[k] (1 : A) ∣ s := by
  rw [← specialHom_map β e (AlgHom.id k k) ((centre k).comp (e : R →ₐ[k] k⟦X⟧)),
    map_eq_zero_iff _ (injective_specialHom hβ (ε := AlgHom.id k k) fun _ _ h => h)] at hs
  have h2 := Algebra.TensorProduct.rTensor_ker (R := k) (C := A)
    (f := (centre k : k⟦X⟧ →ₐ[k] k).comp (e : R →ₐ[k] k⟦X⟧))
    ((surjective_centre k k).comp e.surjective)
  have h3 : s ∈ RingHom.ker (Algebra.TensorProduct.map
      ((centre k : k⟦X⟧ →ₐ[k] k).comp (e : R →ₐ[k] k⟦X⟧)) (AlgHom.id k A)) := hs
  rw [h2] at h3
  have h4 : RingHom.ker ((centre k : k⟦X⟧ →ₐ[k] k).comp (e : R →ₐ[k] k⟦X⟧)) =
      Ideal.span {e.symm PowerSeries.X} := by
    ext r
    rw [Ideal.mem_span_singleton]
    have h5 : r ∈ RingHom.ker ((centre k : k⟦X⟧ →ₐ[k] k).comp (e : R →ₐ[k] k⟦X⟧)) ↔
        e r ∈ RingHom.ker (centre k : k⟦X⟧ →ₐ[k] k) := Iff.rfl
    rw [h5, ker_centre, Ideal.mem_span_singleton, ← map_dvd_iff e, AlgEquiv.apply_symm_apply]
  rw [h4, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h3
  exact h3

end Centre

section Variable

variable (e : R ≃ₐ[k] k⟦X⟧) (e' : R' ≃ₐ[k] k⸨X⸩) {μ : R →ₐ[k] R'}
  (hμ : ∀ r, e' (μ r) = algebraMap k⟦X⟧ k⸨X⸩ (e r))

include hμ in
/-- The coordinate is a unit over the punctured disc. -/
theorem isUnit_map_variable :
    IsUnit (Algebra.TensorProduct.map μ (AlgHom.id k A) (e.symm PowerSeries.X ⊗ₜ[k] (1 : A))) := by
  have h : IsUnit (μ (e.symm PowerSeries.X)) := by
    rw [← isUnit_map_iff e', hμ, e.apply_symm_apply]
    exact IsLocalization.map_units (M := Submonoid.powers (PowerSeries.X : k⟦X⟧)) k⸨X⸩
      ⟨_, Submonoid.mem_powers _⟩
  exact h.map (Algebra.TensorProduct.includeLeft (S := k) (B := A))

include hμ in
/-- Functions over the punctured disc have powers of the coordinate as denominators. -/
theorem exists_variable_mul_eq (s' : R' ⊗[k] A) :
    ∃ t ∈ Submonoid.powers (e.symm PowerSeries.X ⊗ₜ[k] (1 : A)), ∃ s,
      Algebra.TensorProduct.map μ (AlgHom.id k A) t * s' =
        Algebra.TensorProduct.map μ (AlgHom.id k A) s := by
  induction s' using TensorProduct.induction_on with
  | zero => exact ⟨1, Submonoid.one_mem _, 0, by rw [mul_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨t, ht, a, hx⟩ := hx
    obtain ⟨t', ht', b, hy⟩ := hy
    refine ⟨t * t', Submonoid.mul_mem _ ht ht', t' * a + t * b, ?_⟩
    simp only [map_add, map_mul, ← hx, ← hy]
    ring
  | tmul r a =>
    obtain ⟨⟨f, _, N, rfl⟩, h⟩ := IsLocalization.surj
      (Submonoid.powers (PowerSeries.X : k⟦X⟧)) (e' r)
    refine ⟨_, ⟨N, rfl⟩, e.symm f ⊗ₜ a, ?_⟩
    change Algebra.TensorProduct.map μ (AlgHom.id k A)
      ((e.symm PowerSeries.X ⊗ₜ[k] (1 : A)) ^ N) * _ = _
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    refine congrArg (· ⊗ₜ[k] a) (e'.injective ?_)
    rw [map_mul, hμ, map_pow, e.apply_symm_apply, hμ, e.apply_symm_apply, mul_comm]
    exact h

end Variable

variable {β} {D : Derivation k A A} {D₁ : Derivation k L L} (hD : ∀ a, D₁ (β a) = β (D a))

include hD

theorem seriesHom_baseDerivation (e : R →ₐ[k] k⟦X⟧) (s : R ⊗[k] A) :
    powerDerivation D₁ (seriesHom β e s) = seriesHom β e (baseDerivation R D s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    rw [baseDerivation_tmul, seriesHom_tmul, seriesHom_tmul]
    ext n
    rw [coeff_powerDerivation, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_map, D₁.leibniz, D₁.map_algebraMap, smul_zero, add_zero, hD, smul_eq_mul]

theorem loopHom_baseDerivation (e : R →ₐ[k] k⸨X⸩) (s : R ⊗[k] A) :
    laurentDerivation D₁ (loopHom β e s) = loopHom β e (baseDerivation R D s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    rw [baseDerivation_tmul, loopHom, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul]
    have h1 (a : A) : ((ofPowerSeriesAlgHom k L).comp (IsScalarTower.toAlgHom k L L⟦X⟧)).comp β a =
      HahnSeries.C (β a) := HahnSeries.ofPowerSeries_C _
    ext n
    rw [coeff_laurentDerivation, h1, h1, mul_comm, HahnSeries.C_mul_eq_smul, mul_comm,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, D₁.leibniz]
    have h2 : D₁ (((mapCoeffAlgHom (Algebra.ofId k L)).comp e r).coeff n) = 0 :=
      D₁.map_algebraMap _
    rw [h2, smul_zero, zero_add, hD, smul_eq_mul, mul_comm]

theorem specialHom_baseDerivation (ε : B →ₐ[k] k) (s : B ⊗[k] A) :
    D₁ (specialHom β ε s) = specialHom β ε (baseDerivation B D s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => rw [baseDerivation_tmul, specialHom_tmul, specialHom_tmul, D₁.map_smul, hD]

end MainEquivalence

end
