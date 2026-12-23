import Canon.NumberTheory.Automorphic.Generic
import Canon.NumberTheory.Automorphic.Generic.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Instances.ZMod

open Polynomial IsDedekindDomain NumberField Module

namespace NT.Witnesses.NumberTheory.Automorphic.Generic

open Matrix.GeneralLinearGroup in
/-- The standard (Gelfand–Graev) Whittaker datum of `GL_2(𝔽_3)` (discrete) over `ℂ`: `N` the upper
unitriangular matrices `[[1, x], [0, 1]]`, one simple root with root subgroup
`U = {1 + tE₁₂} = N ≤ [G, G]`, and `ψ(u) = exp(2πi u₁₂ / 3)` (Mathlib's `ZMod.stdAddChar`),
nontrivial on `U`. -/
noncomputable def gl2F3 : WhittakerDatum (GL (Fin 2) (ZMod 3)) ℂ :=
  WhittakerDatum.glStandard (ZMod 3) 1 ZMod.stdAddChar
    (fun h => by
      have h1 : ZMod.stdAddChar (N := 3) 1 = ZMod.stdAddChar (N := 3) 0 := by
        rw [h, AddChar.one_apply, AddChar.map_zero_eq_one]
      exact one_ne_zero (ZMod.injective_stdAddChar h1))
    ⟨2, by decide, by decide⟩
    ⟨⊥, by rw [Subgroup.coe_bot]; exact isOpen_discrete _, fun g hg _ => by
      rw [Subgroup.mem_bot] at hg
      subst hg
      rw [superdiagSum, Fin.sum_univ_one, Units.val_one, Matrix.one_apply_ne (by decide),
        AddChar.map_zero_eq_one]⟩

/-- A primitive cube root of unity `ζ₃ ∈ ℚ̄`. -/
noncomputable def zeta3 : AlgebraicClosure ℚ :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) 3).choose

theorem zeta3_spec : IsPrimitiveRoot zeta3 3 :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) 3).choose_spec

/-- `ζ₃` as an algebraic integer. -/
noncomputable def zeta3Int : integralClosure ℤ (AlgebraicClosure ℚ) :=
  ⟨zeta3, zeta3_spec.isIntegral (by norm_num)⟩

theorem zeta3Int_pow_three : zeta3Int ^ 3 = 1 :=
  Subtype.ext (by simpa [zeta3Int] using zeta3_spec.pow_eq_one)

theorem zeta3Int_sum : 1 + zeta3Int + zeta3Int ^ 2 = 0 := by
  have hne : zeta3Int ≠ 1 := fun h =>
    zeta3_spec.ne_one (by norm_num) (by simpa [zeta3Int] using congrArg Subtype.val h)
  have h : (zeta3Int - 1) * (1 + zeta3Int + zeta3Int ^ 2) = 0 := by
    linear_combination zeta3Int_pow_three
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- Distinct cube roots of unity differ by a divisor of `3`: `3 = (1 - ζ₃)(1 - ζ₃²)`. -/
theorem zeta3Int_sub_dvd_three (a b : ℕ) (h : zeta3Int ^ a ≠ zeta3Int ^ b) :
    ∃ c, (zeta3Int ^ a - zeta3Int ^ b) * c = 3 := by
  have hmod : ∀ n, zeta3Int ^ n = zeta3Int ^ (n % 3) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, zeta3Int_pow_three, one_pow, mul_one]
  rw [hmod a, hmod b] at h ⊢
  have ha := Nat.mod_lt a (by norm_num : 3 > 0)
  have hb := Nat.mod_lt b (by norm_num : 3 > 0)
  have hs := zeta3Int_sum
  generalize a % 3 = i at *
  generalize b % 3 = j at *
  generalize zeta3Int = w at *
  interval_cases i <;> interval_cases j
  · exact absurd rfl h
  · exact ⟨1 - w ^ 2, by linear_combination (w - 2) * hs⟩
  · exact ⟨1 - w, by linear_combination (w - 2) * hs⟩
  · exact ⟨w ^ 2 - 1, by linear_combination (w - 2) * hs⟩
  · exact absurd rfl h
  · exact ⟨w ^ 2 * (1 - w ^ 2), by linear_combination (w ^ 4 - 2 * w ^ 3 + 3 * w - 3) * hs⟩
  · exact ⟨w - 1, by linear_combination (w - 2) * hs⟩
  · exact ⟨w ^ 2 * (w ^ 2 - 1), by linear_combination (w ^ 4 - 2 * w ^ 3 + 3 * w - 3) * hs⟩
  · exact absurd rfl h

/-- The mod-`3` cyclotomic character `χ : G_ℚ → (ℤ/3)ˣ`, `σ(ζ₃) = ζ₃^{χ(σ)}`. -/
noncomputable def cyc3 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (ZMod 3)ˣ :=
  zeta3_spec.autToPow ℚ

/-- `χ(σ) = q` as soon as `σ(ζ₃) = ζ₃^q`. -/
theorem cyc3_eq_of (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (q : ℕ)
    (h : σ zeta3 = zeta3 ^ q) :
    (cyc3 σ : ZMod 3) = q := by
  have hspec := zeta3_spec.autToPow_spec ℚ σ
  rw [h] at hspec
  have hfin : IsOfFinOrder zeta3 := zeta3_spec.isOfFinOrder (by norm_num)
  rw [hfin.pow_eq_pow_iff_modEq, ← zeta3_spec.eq_orderOf] at hspec
  rw [← ZMod.natCast_zmod_val (cyc3 σ : ZMod 3)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hspec

/-- At a prime `Q` of `ℤ̄` not containing `3`, an automorphism with `σ x ≡ x^q mod Q` on
algebraic integers has `χ(σ) = q`. -/
theorem cyc3_eq_of_mod (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (q : ℕ)
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (h3 : (3 : _) ∉ Q)
    (hσ : ∀ x y : integralClosure ℤ (AlgebraicClosure ℚ),
      σ x = y → y - x ^ q ∈ Q) :
    (cyc3 σ : ZMod 3) = q := by
  set a := (cyc3 σ : ZMod 3).val
  have hσζ : σ zeta3 = zeta3 ^ a :=
    (zeta3_spec.autToPow_spec ℚ σ).symm
  have hmem := hσ zeta3Int (zeta3Int ^ a) (by simpa [zeta3Int] using hσζ)
  have heq : zeta3Int ^ a = zeta3Int ^ q := by
    by_contra hne
    obtain ⟨c, hc⟩ := zeta3Int_sub_dvd_three a q hne
    exact h3 (hc ▸ Q.mul_mem_right c hmem)
  apply cyc3_eq_of σ q
  rw [hσζ]
  simpa [zeta3Int] using congrArg Subtype.val heq

/-- `(ℤ/3)ˣ ↪ GL_1(𝔽̄_3)`. -/
noncomputable def scalarGL1 : (ZMod 3)ˣ →* GL (Fin 1) (AlgebraicClosure (ZMod 3)) :=
  Units.map ((Matrix.scalar (Fin 1)).comp
    (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))).toMonoidHom

theorem three_ne_zero_ringOfIntegers : (3 : 𝓞 ℚ) ≠ 0 := fun h => by
  have := congrArg (algebraMap (𝓞 ℚ) ℚ) h
  rw [map_ofNat, map_zero] at this
  norm_num at this

/-- The places of `ℚ` above `3`. -/
noncomputable def placesAboveThree : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  (Ideal.finite_factors (I := Ideal.span {(3 : 𝓞 ℚ)})
    fun h => three_ne_zero_ringOfIntegers (Ideal.span_singleton_eq_bot.mp h)).toFinset

theorem three_notMem_of_notMem_placesAboveThree {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveThree) : (3 : 𝓞 ℚ) ∉ v.asIdeal := fun h =>
  hv (by simpa [placesAboveThree] using Ideal.dvd_span_singleton.mpr h)

/-- A prime `Q` of `ℤ̄` above a place `v ∤ 3` does not contain `3`. -/
theorem three_notMem_of_lies_over {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAboveThree)
    {Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))}
    (hQv : ∀ (a : 𝓞 ℚ) (y : integralClosure ℤ (AlgebraicClosure ℚ)),
      (y : AlgebraicClosure ℚ) = algebraMap ℚ _ a → (y ∈ Q ↔ a ∈ v.asIdeal)) :
    (3 : integralClosure ℤ (AlgebraicClosure ℚ)) ∉ Q := fun h =>
  three_notMem_of_notMem_placesAboveThree hv ((hQv 3 3 (by
    rw [show ((3 : 𝓞 ℚ) : ℚ) = 3 from map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3, map_ofNat]
    exact map_ofNat (integralClosure ℤ (AlgebraicClosure ℚ)).val 3)).mp h)

/-- The mod-`3` cyclotomic character `G_ℚ → GL_1(𝔽̄_3)`, as a homomorphism. The theorems below say
that it is continuous, unramified outside `3`, and has the Hecke polynomials of the eigenvalues
`T_v = Nv mod 3` at Frobenius elements. It is not bundled here as a `HeckeGaloisRep`. -/
noncomputable def cyc3Rep :
    Field.absoluteGaloisGroup ℚ →* GL (Fin 1) (AlgebraicClosure (ZMod 3)) :=
  scalarGL1.comp cyc3

/-- The mod-`3` cyclotomic character has open kernel. -/
theorem cyc3Rep_isOpen_ker :
    IsOpen (cyc3Rep.ker : Set (Field.absoluteGaloisGroup ℚ)) := by
    have hint : IsIntegral ℚ zeta3 := (zeta3_spec.isIntegral (by norm_num)).tower_top
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {zeta3}) :=
      IntermediateField.adjoin.finiteDimensional hint
    refine Subgroup.isOpen_mono ?_
      (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ℚ {zeta3}))
    intro (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) hσ
    have hfix : σ zeta3 = zeta3 ^ 1 := by
      rw [pow_one]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ zeta3
        (IntermediateField.mem_adjoin_simple_self ℚ zeta3)
    have h1 : cyc3 σ = 1 := Units.ext (by rw [cyc3_eq_of σ 1 hfix]; simp)
    show scalarGL1 (cyc3 σ) = 1
    rw [h1, map_one]

/-- The mod-`3` cyclotomic character is unramified outside `3`. -/
theorem cyc3Rep_unramified (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ placesAboveThree)
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (_ : Q.IsPrime)
    (hQv : ∀ (a : 𝓞 ℚ) (y : integralClosure ℤ (AlgebraicClosure ℚ)),
      (y : AlgebraicClosure ℚ) = algebraMap ℚ _ a → (y ∈ Q ↔ a ∈ v.asIdeal))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσ : ∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x = y → y - x ∈ Q) :
    cyc3Rep σ = 1 := by
    have h1 : cyc3 σ = 1 := Units.ext (by
      rw [cyc3_eq_of_mod σ 1 Q (three_notMem_of_lies_over hv hQv)
        (fun x y hxy => by rw [pow_one]; exact hσ x y hxy)]
      simp)
    show scalarGL1 (cyc3 σ) = 1
    rw [h1, map_one]

/-- `heckePolynomial 1 q T = X − T₁`. -/
theorem heckePolynomial_one {K : Type*} [CommRing K] (q : ℕ) (T : ℕ → K) :
    heckePolynomial 1 q T = X - C (T 1) := by
  simp [heckePolynomial]
  ring

/-- An arithmetic Frobenius at `v ∤ 3` has the Hecke polynomial of the eigenvalue `Nv mod 3` as its
characteristic polynomial under the mod-`3` cyclotomic character. -/
theorem cyc3Rep_charpoly_frobenius (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ placesAboveThree)
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (_ : Q.IsPrime)
    (hQv : ∀ (a : 𝓞 ℚ) (y : integralClosure ℤ (AlgebraicClosure ℚ)),
      (y : AlgebraicClosure ℚ) = algebraMap ℚ _ a → (y ∈ Q ↔ a ∈ v.asIdeal))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσ : ∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x = y →
      y - x ^ Nat.card (𝓞 ℚ ⧸ v.asIdeal) ∈ Q) :
    (cyc3Rep σ : Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 3))).charpoly =
      heckePolynomial 1 (Nat.card (𝓞 ℚ ⧸ v.asIdeal))
        (fun _ => (Nat.card (𝓞 ℚ ⧸ v.asIdeal) : AlgebraicClosure (ZMod 3))) := by
    change ((scalarGL1.comp cyc3) σ :
      Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 3))).charpoly = _
    have hc := cyc3_eq_of_mod σ _ Q (three_notMem_of_lies_over hv hQv) hσ
    rw [heckePolynomial_one, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    show X - C (((scalarGL1 (cyc3 σ) : GL (Fin 1) (AlgebraicClosure (ZMod 3))) :
      Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 3))) 0 0) = _
    simp [scalarGL1, hc, Matrix.natCast_apply]

end NT.Witnesses.NumberTheory.Automorphic.Generic
