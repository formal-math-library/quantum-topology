import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Square roots of forms on lines after smooth maps

In characteristic zero a form on the tensor square of an invertible module with values in an algebra
is, near a prime where it does not vanish, the square of a linear form after a smooth map of
algebras.  Finitely many forms become squares after one smooth map.

## Main results

* `SatakeTheory.exists_smooth_root`, `SatakeTheory.exists_smooth_roots`
-/

noncomputable section

universe u v

open CategoryTheory LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory

/-- Two semilinear forms on an invertible module may exchange their arguments. -/
theorem form_mul_swap {R W M : Type u} [CommRing R] [CommRing W] {σ : R →+* W} [AddCommGroup M]
    [Module R M] [Module.Invertible R M] (φ ψ : M →ₛₗ[σ] W) (x y : M) :
    φ x * ψ y = φ y * ψ x :=
  congrArg (fun t => TensorProduct.lid W W (TensorProduct.map φ ψ t))
    (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y))

variable {k R : Type u} [Field k] [CharZero k] [CommRing R]

/-- A form on the square of an invertible module is a square near a prime where it does not
vanish, after a smooth map. -/
theorem exists_smooth_root {M : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    {W : CommAlgCat.{u} k} {σ : R →+* W} (q : M ⊗[R] M →ₛₗ[σ] W)
    (hq : Ideal.span (Set.range q) = ⊤) (p : PrimeSpectrum W) :
    ∃ (S : CommAlgCat.{u} k) (f : W ⟶ S), f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧
      ∃ r : M →ₛₗ[f.hom.toRingHom.comp σ] S, ∀ x y, r x * r y = f.hom (q (x ⊗ₜ y)) := by
  have hs (a b c d : M) : q (a ⊗ₜ b) * q (c ⊗ₜ d) = q (a ⊗ₜ c) * q (b ⊗ₜ d) :=
    form_mul_swap (q.comp (TensorProduct.mk R M M a))
      (q.comp ((TensorProduct.mk R M M).flip d)) b c
  obtain ⟨x₀, hx₀⟩ : ∃ x, q (x ⊗ₜ x) ∉ p.asIdeal := by
    by_contra! h
    refine p.isPrime.ne_top (top_unique (hq.ge.trans (Ideal.span_le.2 ?_)))
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul x y =>
      refine p.isPrime.mem_of_pow_mem 2 ?_
      rw [sq, hs]
      exact Ideal.mul_mem_right _ _ (h x)
  let u := q (x₀ ⊗ₜ x₀)
  let T : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away u)
  let g : W ⟶ T := CommAlgCat.ofHom (IsScalarTower.toAlgHom k W (Localization.Away u))
  have hu : IsUnit (g.hom u) := IsLocalization.Away.algebraMap_isUnit u
  obtain ⟨S, f, hf, hsurj, t, ht⟩ := exists_etale_sqrt (IsUnit.mk0 (2 : k) two_ne_zero) T hu
  have hg : g.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (inferInstance : Algebra.Smooth W (Localization.Away u))
  obtain ⟨p₁, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap W (Localization.Away u))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ u]
    exact hx₀
  obtain ⟨p₂, rfl⟩ := hsurj p₁
  obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left (ht ▸ hu.map f.hom)
  refine ⟨S, g ≫ f, hg.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hf).2, ⟨p₂, rfl⟩,
    { toFun := fun x => (↑v⁻¹ : S) * (g ≫ f).hom (q (x ⊗ₜ x₀))
      map_add' := fun x y => by rw [TensorProduct.add_tmul, map_add, map_add, mul_add]
      map_smul' := fun c x => by
        rw [← TensorProduct.smul_tmul', map_smulₛₗ, smul_eq_mul, map_mul, mul_left_comm]
        rfl }, fun x y => ?_⟩
  change (↑v⁻¹ : S) * (g ≫ f).hom (q (x ⊗ₜ x₀)) * (↑v⁻¹ * (g ≫ f).hom (q (y ⊗ₜ x₀))) = _
  have e : (g ≫ f).hom (q (x₀ ⊗ₜ x₀)) = v * v := by rw [hv, ht]; rfl
  rw [mul_mul_mul_comm, ← map_mul, hs, map_mul, e]
  linear_combination ((g ≫ f).hom (q (x ⊗ₜ y)) * (↑v⁻¹ * v + 1)) * v.inv_mul

/-- **Finitely many forms on squares of invertible modules are squares** near a prime where none
vanishes, after a smooth map. -/
theorem exists_smooth_roots {ι : Type v} [Finite ι] {M : ι → Type u} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, Module.Invertible R (M i)] {W : CommAlgCat.{u} k} {σ : R →+* W}
    (q : ∀ i, M i ⊗[R] M i →ₛₗ[σ] W) (hq : ∀ i, Ideal.span (Set.range (q i)) = ⊤)
    (p : PrimeSpectrum W) :
    ∃ (S : CommAlgCat.{u} k) (f : W ⟶ S), f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧
      ∀ i, ∃ r : M i →ₛₗ[f.hom.toRingHom.comp σ] S, ∀ x y, r x * r y = f.hom (q i (x ⊗ₜ y)) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ (S : CommAlgCat.{u} k) (f : W ⟶ S), f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧ ∀ i ∈ s,
        ∃ r : M i →ₛₗ[f.hom.toRingHom.comp σ] S, ∀ x y, r x * r y = f.hom (q i (x ⊗ₜ y)) by
    obtain ⟨S, f, hf, hp, h⟩ := key Finset.univ
    exact ⟨S, f, hf, hp, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨W, 𝟙 W, RingHom.Smooth.id W, ⟨p, rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨S, f, hf, ⟨p, rfl⟩, h⟩ := ih
    have : RingHomCompTriple σ f.hom.toRingHom (f.hom.toRingHom.comp σ) := ⟨rfl⟩
    obtain ⟨T, g, hg, ⟨p, rfl⟩, r, hr⟩ := exists_smooth_root (W := S)
      (σ := f.hom.toRingHom.comp σ) (f.hom.toRingHom.toSemilinearMap.comp (q a)) (by
        rw [← Ideal.map_top f.hom.toRingHom, ← hq a, Ideal.map_span, ← Set.range_comp]
        rfl) p
    refine ⟨T, f ≫ g, hf.comp hg, ⟨p, rfl⟩, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨r, hr⟩
    · obtain ⟨r, hr⟩ := h i hi
      have : RingHomCompTriple (f.hom.toRingHom.comp σ) g.hom.toRingHom
        ((f ≫ g).hom.toRingHom.comp σ) := ⟨rfl⟩
      exact ⟨g.hom.toRingHom.toSemilinearMap.comp r, fun x y =>
        (map_mul g.hom _ _).symm.trans (congrArg g.hom (hr x y))⟩

end SatakeTheory
