import Canon.NumberTheory.ComplexMultiplication.EllipticCurve
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open NumberField Complex IntermediateField
open scoped PeriodPair

namespace NT.Witnesses.NumberTheory.ComplexMultiplication.EllipticCurve

/-- The Gaussian field `ℚ(i) ⊆ ℂ`. -/
abbrev gaussianField : IntermediateField ℚ ℂ := ℚ⟮I⟯

instance : FiniteDimensional ℚ gaussianField :=
  IntermediateField.adjoin.finiteDimensional isIntegral_rat_I

instance : NumberField gaussianField where

/-- `i` as an element of `ℚ(i)`. -/
def gaussianI : gaussianField := ⟨I, IntermediateField.mem_adjoin_simple_self ℚ I⟩

theorem algebraMap_gaussianI : algebraMap gaussianField ℂ gaussianI = I := rfl

theorem isIntegral_gaussianI : IsIntegral ℤ gaussianI :=
  (isIntegral_algebraMap_iff (algebraMap gaussianField ℂ).injective).1 isIntegral_int_I

/-- `𝒪_K = ℤ[i]` as a subring of `K = ℚ(i)`. -/
abbrev gaussianOrder : Subring gaussianField := (integralClosure ℤ gaussianField).toSubring

/-- A lattice with `i ∈ End(E(Λ))` has `G₆(Λ) = 0`. -/
theorem G_six_eq_zero (L : PeriodPair) (hI : I ∈ L.lattice.multiplierRing) : L.G 6 = 0 := by
  have hnI : -I ∈ L.lattice.multiplierRing := L.lattice.multiplierRing.neg_mem hI
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨I * l, hI _ l.2⟩
      invFun := fun l => ⟨-I * l, hnI _ l.2⟩
      left_inv := fun l => Subtype.ext (by
        change -I * (I * l) = l; rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul])
      right_inv := fun l => Subtype.ext (by
        change I * (-I * l) = l; rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) }
  have key : L.G 6 = -L.G 6 := by
    calc L.G 6 = ∑' l : L.lattice, (((e l : ℂ)) ^ 6)⁻¹ :=
          (e.tsum_eq (fun l : L.lattice => ((l : ℂ) ^ 6)⁻¹)).symm
      _ = ∑' l : L.lattice, -((l : ℂ) ^ 6)⁻¹ := by
          congr 1; funext l; change ((I * l) ^ 6)⁻¹ = _
          rw [mul_pow, show I ^ 6 = -1 by
            rw [show 6 = 2 * 3 from rfl, pow_mul, I_sq]; norm_num]
          rw [neg_one_mul, inv_neg]
      _ = -L.G 6 := tsum_neg
  linear_combination key / 2

theorem g₃_eq_zero (L : PeriodPair) (hI : I ∈ L.lattice.multiplierRing) : L.g₃ = 0 := by
  rw [PeriodPair.g₃, G_six_eq_zero L hI, mul_zero]

/-- `E(Λ)^σ ≅ E(Λ)` over `ℂ` when `g₃(Λ) = 0`, for every ring endomorphism `σ` of `ℂ`. -/
theorem exists_variableChange (L : PeriodPair) (hg : L.g₃ = 0) (σ : ℂ →+* ℂ) :
    ∃ C : WeierstrassCurve.VariableChange ℂ,
      C • L.weierstrassCurve.map σ = L.weierstrassCurve := by
  by_cases h2 : L.g₂ = 0
  · refine ⟨1, ?_⟩
    rw [one_smul]
    ext <;> simp [PeriodPair.weierstrassCurve, h2, hg]
  · have hσ : σ L.g₂ ≠ 0 := (map_ne_zero σ).2 h2
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (σ L.g₂ / L.g₂) (by norm_num : 0 < 4)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact div_ne_zero hσ h2 (by simpa using hz.symm)
    refine ⟨⟨Units.mk0 z hz0, 0, 0, 0⟩, ?_⟩
    ext <;> simp only [PeriodPair.weierstrassCurve, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, hg, map_zero, map_neg, map_div₀,
      map_ofNat, Units.val_inv_eq_inv_val, Units.val_mk0]
    all_goals first
      | (rw [inv_pow, hz]; field_simp; ring)
      | ring

/-- `M · Λ = Λ` for a `ℤ`-submodule `M ∋ 1` of `ℂ` acting on `Λ`. -/
theorem mul_lattice_eq (M Λ : Submodule ℤ ℂ) (h1 : (1 : ℂ) ∈ M)
    (hM : ∀ m ∈ M, m ∈ Λ.multiplierRing) : M * Λ = Λ :=
  le_antisymm (Submodule.mul_le.2 fun m hm n hn => hM m hm n hn)
    fun n hn => by simpa using Submodule.mul_mem_mul h1 hn

theorem mem_complexLattice_one {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    {S : Submonoid A} (e : F →+* ℂ) (x : ℂ) :
    x ∈ FractionalIdeal.complexLattice e (1 : FractionalIdeal S F) ↔
      ∃ a : A, e (algebraMap A F a) = x := by
  simp [FractionalIdeal.complexLattice, Submodule.mem_one]

/-- On the `2`-torsion of `E(Λ)`, `g₃(Λ) = 0`, every `σ` acts as `(x, y) ↦ (u²x, u³y)`, an
isomorphism `E(Λ) ≅ E(Λ)^σ` (`σ(g₂) = u⁴g₂`). -/
theorem exists_torsion_scale (L : PeriodPair) (hg : L.g₃ = 0) (σ : ℂ →+* ℂ) :
    ∃ u : ℂˣ, σ L.g₂ = (u : ℂ) ^ 4 * L.g₂ ∧ ∀ z : ℂ, 2 * z ∈ L.lattice → z ∉ L.lattice →
      σ (℘[L] z) = (u : ℂ) ^ 2 * ℘[L] z ∧ σ (℘'[L] z) = (u : ℂ) ^ 3 * ℘'[L] z := by
  have hd : ∀ z : ℂ, 2 * z ∈ L.lattice → ℘'[L] z = 0 := fun z hz => by
    have h := L.derivWeierstrassP_sub_coe z ⟨2 * z, hz⟩
    rw [show z - 2 * z = -z by ring, L.derivWeierstrassP_neg] at h
    linear_combination -h / 2
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (L.g₂ / 4) two_pos
  have hp : ∀ z : ℂ, 2 * z ∈ L.lattice → z ∉ L.lattice →
      ℘[L] z = 0 ∨ ℘[L] z = e ∨ ℘[L] z = -e := fun z hz hz' => by
    have h := L.derivWeierstrassP_sq z hz'
    rw [hd z hz, hg] at h
    have h' : ℘[L] z * ((℘[L] z - e) * (℘[L] z + e)) = 0 := by
      linear_combination -h / 4 - ℘[L] z * he
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inr (Or.inl (sub_eq_zero.1 h0))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h0))
  by_cases he0 : e = 0
  · have h2 : L.g₂ = 0 := by
      rw [he0] at he
      linear_combination -4 * he
    refine ⟨1, by rw [h2, map_zero, mul_zero], fun z hz hz' => ?_⟩
    rcases hp z hz hz' with h | h | h <;> simp [h, he0, hd z hz]
  · have hσ : σ e ≠ 0 := (map_ne_zero σ).2 he0
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (σ e / e) two_pos
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact div_ne_zero hσ he0 (by simpa using hw.symm)
    refine ⟨Units.mk0 w hw0, ?_, fun z hz hz' => ⟨?_, by simp [hd z hz]⟩⟩
    · have h2 : L.g₂ = 4 * e ^ 2 := by linear_combination -4 * he
      rw [Units.val_mk0, show w ^ 4 = (w ^ 2) ^ 2 by ring, hw, h2, map_mul, map_pow, map_ofNat]
      field_simp
    rw [Units.val_mk0, hw]
    rcases hp z hz hz' with h | h | h <;> rw [h]
    · simp
    · field_simp
    · rw [map_neg]; field_simp

theorem I_mem_map_gaussianOrder : I ∈ gaussianOrder.map (algebraMap gaussianField ℂ) :=
  ⟨gaussianI, isIntegral_gaussianI, rfl⟩

/-- The homomorphism `φ : Aut(ℂ/K) → Cl(R)` of Milne §12 for `K = ℚ(i)`, `R = 𝒪_K = ℤ[i]`:
`Cl(ℤ[i]) = 1`, and every `E(Λ)` with CM by `ℤ[i]` (`g₃(Λ) = 0`) has `E(Λ)^σ ≅ E(𝒪_K⁻¹Λ) = E(Λ)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 128.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 20 (2023), Theorem 20.14; Cohen and Stevenhagen,
Computational class field theory, arXiv:0802.3843. -/
def gaussianClassGroupGaloisHom : ClassGroupGaloisHom gaussianField gaussianOrder where
  toMonoidHom := 1
  conj_iso σ L hL := by
    refine ⟨1, map_one _, L, ?_, ?_⟩
    · rw [inv_one, Units.val_one]
      refine (mul_lattice_eq _ _ ((mem_complexLattice_one _ _).2 ⟨1, by simp⟩) ?_).symm
      intro m hm
      obtain ⟨r, rfl⟩ := (mem_complexLattice_one _ _).1 hm
      rw [hL.1, IsFractionRing.lift_algebraMap]
      exact ⟨r, r.2, rfl⟩
    · exact exists_variableChange L (g₃_eq_zero L (hL.1 ▸ I_mem_map_gaussianOrder)) _

theorem nonempty_gaussianClassGroupGaloisHom :
    Nonempty (ClassGroupGaloisHom gaussianField gaussianOrder) :=
  ⟨gaussianClassGroupGaloisHom⟩

/-- The homomorphism `Aut(ℂ/K) → Cl(m)` of Milne §12 for `K = ℚ(i)`, `m = 2`: `Cl((2)) = 1`, and for
every `E(Λ)` with CM by `ℤ[i]`, `𝔞 = 𝒪_K`, `(x, y) ↦ (u²x, u³y)` is an isomorphism `E(Λ) ≅ E(Λ)^σ`
(`u⁴ = σ(g₂)/g₂`, `g₃ = 0`) which is `σ` on the `2`-torsion.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 130.
See more: Ghate, Complex Multiplication (Winter School on Elliptic Curves, HRI, 2000), §8 (Ray class
fields of K). -/
def gaussianRayClassTorsionHom : RayClassTorsionHom gaussianField 2 where
  toMonoidHom := 1
  torsion_eq σ L hL := by
    have hI : I ∈ L.lattice.multiplierRing := by
      rw [hL.1]
      exact Subring.mem_inf.2 ⟨isIntegral_int_I, gaussianI, rfl⟩
    have hg := g₃_eq_zero L hI
    obtain ⟨u, hu2, hu⟩ := exists_torsion_scale L hg σ.toRingEquiv.toRingHom
    refine ⟨1, by simp, L, ?_, u, hu2, (by rw [hg, map_zero, mul_zero]),
      fun z hz hz' => ⟨hz', ?_⟩⟩
    · rw [OneMemClass.coe_one, inv_one, Units.val_one]
      refine (mul_lattice_eq _ _ ((mem_complexLattice_one _ _).2 ⟨1, by simp⟩) ?_).symm
      intro m hm
      obtain ⟨a, rfl⟩ := (mem_complexLattice_one _ _).1 hm
      rw [hL.1]
      exact Subring.mem_inf.2 ⟨(a.isIntegral_coe).algebraMap, _, rfl⟩
    · exact hu z (by simpa using hz) hz'

theorem nonempty_gaussianRayClassTorsionHom : Nonempty (RayClassTorsionHom gaussianField 2) :=
  ⟨gaussianRayClassTorsionHom⟩

section MultiplicativeGroup

open CategoryTheory AlgebraicGeometry MonObj

/-- `ℚ[T, T⁻¹] = ℚ[ℤ]`, the Hopf algebra of `𝔾_m` over `ℚ`. -/
abbrev gmRatAlgebra : Type := AddMonoidAlgebra ℚ ℤ

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `Spec ℚ`, a commutative group object. -/
abbrev gmRat : Over (Spec (.of ℚ)) := (Spec (.of gmRatAlgebra)).asOver (Spec (.of ℚ))

/-- `T ↦ Tⁿ`, the bialgebra map of `ℚ[ℤ]` induced by `m ↦ n * m`. -/
def gmRatPowBialgHom (n : ℤ) : gmRatAlgebra →ₐc[ℚ] gmRatAlgebra :=
  AddMonoidAlgebra.mapDomainBialgHom ℚ (n • AddMonoidHom.id ℤ)

theorem gmRatPowBialgHom_single (n m : ℤ) (c : ℚ) :
    gmRatPowBialgHom n (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single (n * m) c := by
  rw [gmRatPowBialgHom, AddMonoidAlgebra.mapDomainBialgHom_single]
  simp

/-- `x ↦ xⁿ : 𝔾_m → 𝔾_m` over `ℚ`. -/
def gmRatPow (n : ℤ) : gmRat ⟶ gmRat :=
  Spec.mapMulEquiv (R := ℚ) (S := gmRatAlgebra) (T := gmRatAlgebra)
    (WithConv.toConv (gmRatPowBialgHom n : gmRatAlgebra →ₐ[ℚ] gmRatAlgebra))

theorem gmRatPow_eq (n : ℤ) :
    gmRatPow n = ((bialgSpec (.of ℚ)).map (CommBialgCat.ofHom (gmRatPowBialgHom n)).op).hom :=
  rfl

instance (n : ℤ) : IsMonHom (gmRatPow n) := by
  change IsMonHom ((bialgSpec (.of ℚ)).map (CommBialgCat.ofHom (gmRatPowBialgHom n)).op).hom
  infer_instance

theorem gmRatPowBialgHom_add (r s : ℤ) :
    gmRatPowBialgHom (r + s) = WithConv.ofConv
      (WithConv.toConv (gmRatPowBialgHom r) * WithConv.toConv (gmRatPowBialgHom s)) := by
  rw [gmRatPowBialgHom, add_smul, AddMonoidAlgebra.mapDomainBialgHom_add]
  rfl

theorem gmRatPowBialgHom_mul (r s : ℤ) :
    gmRatPowBialgHom (r * s) = (gmRatPowBialgHom s).comp (gmRatPowBialgHom r) := by
  rw [gmRatPowBialgHom, gmRatPowBialgHom, gmRatPowBialgHom,
    ← AddMonoidAlgebra.mapDomainBialgHom_comp]
  congr 1
  ext
  simp [mul_comm]

theorem gmRatPowBialgHom_one : gmRatPowBialgHom 1 = BialgHom.id ℚ gmRatAlgebra := by
  rw [gmRatPowBialgHom, one_smul, AddMonoidAlgebra.mapDomainBialgHom_id]

theorem gmRatPowBialgHom_injective {m n : ℤ}
    (h : (gmRatPowBialgHom m : gmRatAlgebra →ₐ[ℚ] gmRatAlgebra) = gmRatPowBialgHom n) :
    m = n := by
  have := congrArg (fun f : gmRatAlgebra →ₐ[ℚ] gmRatAlgebra => f (AddMonoidAlgebra.single 1 1)) h
  simp only [BialgHom.coe_toAlgHom, gmRatPowBialgHom_single] at this
  simpa using AddMonoidAlgebra.single_left_injective (R := ℚ) (M := ℤ) one_ne_zero
    (a₁ := m * 1) (a₂ := n * 1) this

/-- Every homomorphism `𝔾_m → 𝔾_m` over `ℚ` is `x ↦ xⁿ`. -/
theorem exists_gmRatPow_eq (α : gmRat ⟶ gmRat) [IsMonHom α] : ∃ n, gmRatPow n = α := by
  let M := (bialgSpec (.of ℚ)).obj (Opposite.op (CommBialgCat.of ℚ gmRatAlgebra))
  let β : M ⟶ M := Mon.Hom.mk (hom := α) (isMonHom_hom := ‹IsMonHom α›)
  obtain ⟨g, hg⟩ : ∃ g, (bialgSpec (.of ℚ)).map g = β :=
    ⟨bialgSpec.fullyFaithful.preimage β, bialgSpec.fullyFaithful.map_preimage β⟩
  let f : ℤ →+ ℤ := AddMonoidAlgebra.mapDomainOfBialgHom g.unop.hom
  refine ⟨f 1, ?_⟩
  have hf : gmRatPowBialgHom (f 1) = g.unop.hom := by
    rw [← AddMonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom g.unop.hom, gmRatPowBialgHom]
    congr 1
    ext; simp [f]
  have := congrArg Mon.Hom.hom hg
  change _ = α at this
  rw [← this, gmRatPow, hf]
  rfl

/-- `End(𝔾_m) = ℤ` over `ℚ`: `i(n) = (x ↦ xⁿ)` is a ring isomorphism `ℤ ≅ End(𝔾_m)`. A genuine,
non-degenerate instance of `ComplexMultiplication` as declared (`R` any commutative ring, `E` any
commutative group over `k`); NOT the source's CM elliptic curve (no group law on a Weierstrass
scheme in Mathlib); `R = ℤ` corresponds to the source's case of no CM. -/
def gmRatComplexMultiplication : ComplexMultiplication ℤ gmRat where
  toFun := gmRatPow
  isMonHom _ := inferInstance
  map_add r s := by
    rw [gmRatPow, gmRatPow, gmRatPow, ← map_mul, gmRatPowBialgHom_add]
    rfl
  map_mul r s := by
    have h := (bialgSpec (.of ℚ)).map_comp (CommBialgCat.ofHom (gmRatPowBialgHom s)).op
      (CommBialgCat.ofHom (gmRatPowBialgHom r)).op
    rw [← op_comp, ← CommBialgCat.ofHom_comp, ← gmRatPowBialgHom_mul] at h
    exact congrArg Mon.Hom.hom h
  map_one := by
    rw [gmRatPow_eq, gmRatPowBialgHom_one, CommBialgCat.ofHom_id, op_id]
    exact congrArg Mon.Hom.hom ((bialgSpec (.of ℚ)).map_id _)
  injective r s h := by
    apply gmRatPowBialgHom_injective
    have := congrArg (Spec.mapMulEquiv (R := ℚ) (S := gmRatAlgebra) (T := gmRatAlgebra)).symm h
    simpa [gmRatPow] using this
  surjective α _ := exists_gmRatPow_eq α

theorem nonempty_gmRatComplexMultiplication : Nonempty (ComplexMultiplication ℤ gmRat) :=
  ⟨gmRatComplexMultiplication⟩

end MultiplicativeGroup

end NT.Witnesses.NumberTheory.ComplexMultiplication.EllipticCurve
