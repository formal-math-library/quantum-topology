import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuations of functions on a constant family

Let `A` be a domain over an algebraically closed field. Over a valuation ring it gives a constant
family of schemes. The functions on the family that are defined at the generic point of the special
fibre are a valuation ring with the same values, whose residue field consists of the rational
functions on this fibre.

## Main result

* `exists_gaussValuationSubring`
-/

open IsLocalRing Module TensorProduct

universe u

variable {k A V K F : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing V] [IsDomain V]
  [ValuationRing V] [Algebra k V] [Field K] [Algebra V K] [IsFractionRing V K] [Algebra k K]
  [IsScalarTower k V K]

/-- A function on the generic fibre has a multiple that is not zero on the special fibre. -/
private theorem exists_eq_smul_map {x : K ⊗[k] A} (hx : x ≠ 0) : ∃ (r : K) (y : V ⊗[k] A), r ≠ 0 ∧
    x = r • Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k A) y ∧
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V (ResidueField V)) (AlgHom.id k A) y ≠
        0 := by
  let b := Free.chooseBasis k A
  let c := (b.baseChange K).repr x
  have hc : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hx ((LinearEquiv.map_eq_zero_iff _).1 h)
  obtain ⟨i, hi, hmax⟩ := c.support.exists_max_image (fun i => ValuationRing.valuation V K (c i)) hc
  have hi0 := Finsupp.mem_support_iff.1 hi
  have h1 (j) : ∃ d : V, j ∈ c.support → algebraMap V K d = c j / c i := by
    by_cases hj : j ∈ c.support
    · obtain ⟨d, hd⟩ := (ValuationRing.mem_integer_iff V K (c j / c i)).1 (by
        rw [Valuation.mem_integer_iff, map_div₀]
        exact div_le_one_of_le₀ (hmax j hj) zero_le)
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose d hd using h1
  refine ⟨c i, ∑ j ∈ c.support, d j ⊗ₜ b j, hi0, ?_, fun h => ?_⟩
  · conv_lhs => rw [← (b.baseChange K).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.TensorProduct.map_tmul, Basis.baseChange_apply, smul_tmul', smul_tmul']
    simp only [IsScalarTower.coe_toAlgHom', hd j hj, smul_eq_mul, mul_one, mul_div_cancel₀ _ hi0]
    rfl
  · have h2 := congrArg (fun x => (b.baseChange (ResidueField V)).repr x i) h
    have h3 : d i = 1 := IsFractionRing.injective V K (by rw [hd i hi, div_self hi0, map_one])
    simp [Finsupp.single_apply, h3, hi0] at h2

/-- **Functions at the generic point of the special fibre** of a constant family are a valuation
ring. -/
theorem exists_gaussValuationSubring [IsAlgClosed k] [IsDomain A] [Field F] [Algebra K F]
    {ψ : K ⊗[k] A →ₐ[K] F} (hψ : Function.Injective ψ) (hψ' : ∀ z, ∃ a b, z = ψ a / ψ b) :
    ∃ 𝒱 : ValuationSubring F,
      (∀ x, ψ x ∈ 𝒱 ↔ x ∈ LinearMap.range
        ((IsScalarTower.toAlgHom k V K).toLinearMap.rTensor A)) ∧
      (∀ z : F, z ≠ 0 → ∃ r : K, 𝒱.valuation (algebraMap K F r * z) = 1) ∧
      ∃ (F' : Type u) (_ : Field F') (_ : Algebra (ResidueField V) F') (ρ : 𝒱 →+* F')
        (ψ' : ResidueField V ⊗[k] A →ₐ[ResidueField V] F'),
        Function.Surjective ρ ∧ Function.Injective ψ' ∧ (∀ z, ∃ a b, z = ψ' a / ψ' b) ∧
          ∀ (y : V ⊗[k] A) (z : 𝒱),
            (z : F) = ψ ((IsScalarTower.toAlgHom k V K).toLinearMap.rTensor A y) →
              ρ z = ψ' ((IsScalarTower.toAlgHom k V (ResidueField V)).toLinearMap.rTensor A y) := by
  let ι : V ⊗[k] A →ₐ[k] K ⊗[k] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k A)
  let π : V ⊗[k] A →ₐ[k] ResidueField V ⊗[k] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V (ResidueField V)) (AlgHom.id k A)
  have := LanglandsSatake.isDomain_tensorProduct (k := k) (ResidueField V) A
  have hι : Function.Injective ι := Flat.rTensor_preserves_injective_linearMap (M := A)
    (IsScalarTower.toAlgHom k V K).toLinearMap (IsFractionRing.injective V K)
  have hπ : Function.Surjective π := LinearMap.rTensor_surjective A
    (g := (IsScalarTower.toAlgHom k V (ResidueField V)).toLinearMap) residue_surjective
  let f : V ⊗[k] A →+* F := ψ.toRingHom.comp ι.toRingHom
  let g : V ⊗[k] A →+* FractionRing (ResidueField V ⊗[k] A) := (algebraMap _ _).comp π.toRingHom
  have hf : Function.Injective f := hψ.comp hι
  have hg (y : V ⊗[k] A) : g y = 0 ↔ π y = 0 :=
    map_eq_zero_iff _ (IsFractionRing.injective (ResidueField V ⊗[k] A) _)
  have hP : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hgP (y : (RingHom.ker g).primeCompl) : IsUnit (g y) := IsUnit.mk0 _ y.2
  have hfP (y : (RingHom.ker g).primeCompl) : IsUnit (f y) := IsUnit.mk0 _ fun h => y.2 (by
    rw [(map_eq_zero_iff f hf).1 h]
    exact map_zero g)
  let φ : Localization.AtPrime (RingHom.ker g) →+* F := IsLocalization.lift hfP
  let γ : Localization.AtPrime (RingHom.ker g) →+* FractionRing (ResidueField V ⊗[k] A) :=
    IsLocalization.lift hgP
  have hφ (y) : φ (algebraMap _ _ y) = f y := IsLocalization.lift_eq hfP y
  have hγ (y) : γ (algebraMap _ _ y) = g y := IsLocalization.lift_eq hgP y
  have hφ0 : Function.Injective φ := (IsLocalization.lift_injective_iff hfP).2 fun x y =>
    ⟨fun h => by rw [← hφ x, h, hφ], fun h => congrArg _ (hf h)⟩
  have hV (t : V) : ∃ x, φ x = algebraMap K F (algebraMap V K t) ∧ (residue V t = 0 → γ x = 0) := by
    refine ⟨algebraMap _ _ (t ⊗ₜ[k] (1 : A)), (hφ _).trans (ψ.commutes (algebraMap V K t)),
      fun h => (hγ _).trans ((hg _).2 ?_)⟩
    exact (congrArg (· ⊗ₜ[k] (1 : A)) h).trans (zero_tmul _ _)
  have hψι (r : K) (y : V ⊗[k] A) : ψ (r • ι y) = algebraMap K F r * φ (algebraMap _ _ y) := by
    rw [map_smul, Algebra.smul_def, hφ]
    rfl
  -- each function is a number times a unit
  have hunit (z : F) (hz : z ≠ 0) : ∃ (r : K) (u : (Localization.AtPrime (RingHom.ker g))ˣ),
      r ≠ 0 ∧ z = algebraMap K F r * φ u := by
    obtain ⟨a, b, rfl⟩ := hψ' z
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 hz
    obtain ⟨r, y, hr, hy, hy0⟩ := exists_eq_smul_map (V := V) fun h : a = 0 => ha (by simp [h])
    obtain ⟨s, w, hs, hw, hw0⟩ := exists_eq_smul_map (V := V) fun h : b = 0 => hb (by simp [h])
    have h1 (y) (h : π y ≠ 0) : IsUnit (algebraMap _ (Localization.AtPrime (RingHom.ker g)) y) :=
      IsLocalization.map_units _ (⟨y, fun h' => h ((hg y).1 h')⟩ : (RingHom.ker g).primeCompl)
    refine ⟨r / s, (h1 y hy0).unit / (h1 w hw0).unit, div_ne_zero hr hs, ?_⟩
    rw [hy, hw, hψι, hψι, map_div₀, div_eq_mul_inv (IsUnit.unit _), Units.val_mul, map_mul,
      map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec, ← div_eq_mul_inv, div_mul_div_comm]
  obtain ⟨𝒱, h𝒱⟩ : ∃ 𝒱 : ValuationSubring F, ∀ z, z ∈ 𝒱 ↔ ∃ x, φ x = z := by
    refine ⟨{ φ.range with mem_or_inv_mem' := fun z => ?_ }, fun z => .rfl⟩
    by_cases hz : z = 0
    · exact .inl ⟨0, by rw [hz, map_zero]⟩
    obtain ⟨r, u, -, rfl⟩ := hunit z hz
    rcases ValuationRing.isInteger_or_isInteger V r with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
      obtain ⟨x, hx, -⟩ := hV t
    · exact .inl ⟨x * u, by rw [map_mul, hx, ht]⟩
    · exact .inr ⟨x * ↑u⁻¹, by rw [map_mul, hx, ht, map_inv₀, map_units_inv, mul_inv]⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Localization.AtPrime (RingHom.ker g) ≃+* 𝒱, ∀ x, (Φ x : F) = φ x := by
    refine ⟨.ofBijective (φ.codRestrict 𝒱 fun x => (h𝒱 _).2 ⟨x, rfl⟩)
      ⟨fun x y h => hφ0 (congrArg Subtype.val h), fun z => ?_⟩, fun x => rfl⟩
    obtain ⟨x, hx⟩ := (h𝒱 z).1 z.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨𝒱, fun x => ⟨fun hx => ?_, ?_⟩, fun z hz => ?_, FractionRing (ResidueField V ⊗[k] A),
    inferInstance, inferInstance, γ.comp Φ.symm.toRingHom, IsScalarTower.toAlgHom _ _ _, ?_, ?_,
    fun z => ?_, fun y z hz => ?_⟩
  · by_cases hx0 : x = 0
    · exact hx0 ▸ zero_mem _
    obtain ⟨r, y, hr, rfl, hy⟩ := exists_eq_smul_map (V := V) hx0
    obtain ⟨q, hq⟩ := (h𝒱 _).1 hx
    obtain ⟨t, rfl⟩ : ∃ t, algebraMap V K t = r := by
      rcases ValuationRing.isInteger_or_isInteger V r with ht | ⟨t, ht⟩
      · exact ht
      by_cases ht0 : residue V t = 0
      · obtain ⟨x, hx, hx0⟩ := hV t
        have h1 : x * q = algebraMap _ _ y := hφ0 (by
          rw [map_mul, hx, hq, hψι, ht, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one,
            one_mul])
        have h2 := congrArg γ h1
        rw [map_mul, hx0 ht0, zero_mul, hγ] at h2
        exact (hy ((hg y).1 h2.symm)).elim
      · obtain ⟨t', ht'⟩ := ((residue_ne_zero_iff_isUnit t).1 ht0).exists_right_inv
        have h1 := congrArg (algebraMap V K) ht'
        rw [map_mul, ht, map_one] at h1
        exact ⟨t', (inv_mul_eq_one₀ hr).1 h1 |>.symm⟩
    refine ⟨t ⊗ₜ 1 * y, (map_mul ι _ _).trans ?_⟩
    rw [Algebra.smul_def]
    rfl
  · rintro ⟨y, rfl⟩
    exact (h𝒱 _).2 ⟨algebraMap _ _ y, hφ y⟩
  · obtain ⟨r, u, hr, rfl⟩ := hunit z hz
    refine ⟨r⁻¹, ?_⟩
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
    exact (congrArg 𝒱.valuation (hΦ u)).symm.trans (𝒱.valuation_unit (Units.map Φ.toMonoidHom u))
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ResidueField V ⊗[k] A) z
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    have hb' : g b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb ((hg b).1 h)
    refine ⟨Φ (IsLocalization.mk' _ a (⟨b, hb'⟩ : (RingHom.ker g).primeCompl)), ?_⟩
    refine (congrArg γ (Φ.symm_apply_apply _)).trans ((IsLocalization.lift_mk'_spec hgP a _ _).2 ?_)
    exact (mul_div_cancel₀ (g a) hb').symm
  · exact IsFractionRing.injective _ _
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ResidueField V ⊗[k] A) z
    exact ⟨a, b, rfl⟩
  · have h1 : Φ (algebraMap _ _ y) = z := Subtype.ext ((hΦ _).trans ((hφ y).trans hz.symm))
    rw [← h1]
    exact (congrArg γ (Φ.symm_apply_apply _)).trans (hγ y)
