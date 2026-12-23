import Canon.Other.Proofs.Lemmas.QuantumGroup.CartanBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.QuantumGroup.NormalisedForm
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The braidings of weight representations exist

For a root datum of finite type and a `ℚ`-algebra domain in which `q` is no root of unity and the
sums `1 + q + ⋯ + q^n` are units, the weight representations are braided by the R-matrix with any
admissible Cartan part: in particular at `q = exp (ℏ / 2)` for complex `ℏ` outside `πiℚ` and at
the formal exponentials.

## Main results

* `Canon.WeightRepresentation.exists_braidedCategory_of_isUnit_geom`
* `Canon.WeightRepresentation.exists_braidedCategory_regularVar`
* `Canon.WeightRepresentation.exists_braidedCategory_exp`
* `Canon.WeightRepresentation.exists_braidedCategory_formalExp_weightForm`
* `Canon.WeightRepresentation.exists_braidedCategory_expPairing`
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.WeightRepresentation

open QuantumGroup

universe u v w

section General

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} {κ : X → X → Sˣ}
  (hκ : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν) (hsymm : ∀ μ ν, κ μ ν = κ ν μ)

include hκ hsymm

/-- Without simple roots every symmetric bicharacter braids the weight representations. -/
theorem exists_braidedCategory_of_isEmpty [IsEmpty I] :
    ∃ b : BraidedCategory (WeightRepresentation R q),
      ∀ V W, IsRMatrixBraiding κ (b.braiding V W).hom := by
  have hr : ∀ μ ν ν', κ μ (ν + ν') = κ μ ν * κ μ ν' := fun μ ν ν' => by
    rw [hsymm, hκ, hsymm ν, hsymm ν']
  let P : ObjectProperty (WeightRepresentation R q) := ⊤
  have : P.IsMonoidal :=
    { toContainsUnit := ⟨trivial⟩
      toTensorLE := ⟨fun _ _ _ _ => trivial⟩ }
  let b := cartanBraided P κ hκ hr
  have hmap : ∀ V W : WeightRepresentation R q, IsSeriesMap κ (fun a => Finsupp.single a 1)
      (cartanIso κ V W).hom := fun V W μ ν v hv w hw => by
    refine ⟨{[]}, fun a ha => absurd (Finset.mem_singleton.2 (Subsingleton.elim a [])) ha, ?_⟩
    change cartanSwap κ V W (v ⊗ₜ w) = _
    rw [cartanSwap_tmul κ V W hv hw]
    simp [monomialE, monomialF]
  suffices h : ∃ b : BraidedCategory (WeightRepresentation R q),
      ∀ V W, IsSeriesMap κ (fun a => Finsupp.single a 1) (b.braiding V W).hom by
    obtain ⟨b, hb⟩ := h
    refine ⟨b, fun V W => ⟨hκ, hsymm, isEmptyElim, ⟨fun a => Finsupp.single a 1, rfl,
      fun a c hc => ?_, ⟨b, hb⟩, isEmptyElim⟩, fun θ hθ => ?_⟩⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]
    obtain ⟨b', hb'⟩ := hθ.2.2.1
    rw [show (b.braiding V W).hom = (b'.braiding V W).hom from
      WeightRepresentation.hom_ext (V.ext_tensor W fun μ ν x hx y hy =>
        ((hb V W).apply_singular rfl hx isEmptyElim hy).trans
          ((hb' V W).apply_singular hθ.1 hx isEmptyElim hy).symm)]
    exact hb' V W
  exact ⟨{
    braiding := cartanIso κ
    braiding_naturality_right := fun U V W f => congrArg (·.hom)
      (b.braiding_naturality_right ⟨U, trivial⟩ (Y := ⟨V, trivial⟩) (Z := ⟨W, trivial⟩)
        (ObjectProperty.homMk f))
    braiding_naturality_left := fun {V W} f U => congrArg (·.hom)
      (b.braiding_naturality_left (X := ⟨V, trivial⟩) (Y := ⟨W, trivial⟩)
        (ObjectProperty.homMk f) ⟨U, trivial⟩)
    hexagon_forward := fun U V W => congrArg (·.hom)
      (b.hexagon_forward ⟨U, trivial⟩ ⟨V, trivial⟩ ⟨W, trivial⟩)
    hexagon_reverse := fun U V W => congrArg (·.hom)
      (b.hexagon_reverse ⟨U, trivial⟩ ⟨V, trivial⟩ ⟨W, trivial⟩) },
    hmap⟩

variable [IsDomain S] [Algebra ℚ S] (hroot : ∀ i μ, κ (R.root i) μ = KValue R q i μ)

include hroot

/-- In finite type the weight representations over a domain are braided by the R-matrix when the
parameter is no root of unity and the sums `1 + q + ⋯ + q^n` are units. -/
theorem exists_braidedCategory_of_isUnit_geom (hD : D.IsFiniteType)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hgeom : ∀ n : ℕ, IsUnit (∑ j ∈ Finset.range (n + 1), (q : S) ^ j)) :
    ∃ b : BraidedCategory (WeightRepresentation R q),
      ∀ V W, IsRMatrixBraiding κ (b.braiding V W).hom := by
  obtain ⟨θ, hθ⟩ := exists_isCanonicalSeries hD q hgeom
  exact exists_braidedCategory hD hq hκ hsymm (HighestVector.rootHom_injective hD) hθ hroot

end General

section Formal

variable {k : Type*} [Field k] [CharZero k]

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

/-- Weight representations over `k⟦ℏ⟧` at an exponential are braided by the exponentials of a
symmetric bilinear form that is `c d i` times the coroot of `i` on the root of `i`. -/
theorem exists_braidedCategory_formalExp (hD : D.IsFiniteType) {c : k} (hc : IsEmpty I ∨ c ≠ 0)
    (B : X → X → k) (hadd : ∀ μ μ' ν, B (μ + μ') ν = B μ ν + B μ' ν)
    (hsymm : ∀ μ ν, B μ ν = B ν μ)
    (hroot : ∀ i μ, B (R.root i) μ = ((D.d i * R.coroot i μ : ℤ) : k) * c) :
    ∃ b : BraidedCategory (WeightRepresentation R (formalExp c)),
      ∀ V W, IsRMatrixBraiding (fun μ ν => formalExp (B μ ν)) (b.braiding V W).hom := by
  have hκ : ∀ μ μ' ν, formalExp (B (μ + μ') ν) = formalExp (B μ ν) * formalExp (B μ' ν) :=
    fun μ μ' ν => by rw [hadd, formalExp_add]
  have hsymm' : ∀ μ ν, formalExp (B μ ν) = formalExp (B ν μ) := fun μ ν => by rw [hsymm]
  rcases hc with hI | hc
  · exact exists_braidedCategory_of_isEmpty hκ hsymm'
  · refine exists_braidedCategory_of_isUnit_geom hκ hsymm' (fun i μ => ?_) hD
      (formalExp_pow_ne_one hc) (isUnit_geom_formalExp c)
    rw [hroot, formalExp_intCast_mul, KValue, ← zpow_natCast, ← zpow_mul]

end Formal

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- Over the ring of regular parameters, at a power `v ^ M` of the variable for which `M` times
the form is integral, the weight representations are braided with Cartan part `v ^ (M (μ, ν))`. -/
theorem exists_braidedCategory_regularVar (hD : D.IsFiniteType) (hd : Finset.univ.gcd D.d = 1)
    {M : ℕ} (hM : 0 < M) (e : (I → ℤ) → (I → ℤ) → ℤ)
    (he : ∀ μ ν, (e μ ν : ℚ) = M * D.weightForm μ ν) :
    ∃ b : BraidedCategory (WeightRepresentation D.weightLattice (regularVar ^ M)),
      ∀ W W', IsRMatrixBraiding (fun μ ν => regularVar ^ e μ ν) (b.braiding W W').hom := by
  refine exists_braidedCategory_of_isUnit_geom (fun μ μ' ν => ?_) (fun μ ν => ?_) (fun i μ => ?_)
    hD (fun n hn h => regularVar_pow_ne_one (M * n) (Nat.mul_pos hM hn) (by rwa [pow_mul]))
    (isUnit_geom_pow isUnit_geom_regularVar hM)
  · have h : (e (μ + μ') ν : ℚ) = e μ ν + e μ' ν := by
      rw [he, he, he, CartanDatum.weightForm_add_left, mul_add]
    rw [show e (μ + μ') ν = e μ ν + e μ' ν by exact_mod_cast h, zpow_add]
  · have h : (e μ ν : ℚ) = e ν μ := by
      rw [he, he, CartanDatum.weightForm_comm]
    rw [show e μ ν = e ν μ by exact_mod_cast h]
  · have h : (e (D.weightLattice.root i) μ : ℚ) = (((M * D.d i : ℕ) : ℤ) * μ i : ℤ) := by
      rw [he, CartanDatum.weightForm_comm, hD.weightForm_root, CartanDatum.symmetriserGcd, hd]
      push_cast
      ring
    rw [show e (D.weightLattice.root i) μ = ((M * D.d i : ℕ) : ℤ) * μ i by exact_mod_cast h,
      KValue, ← pow_mul, zpow_mul, zpow_natCast]
    rfl

/-- At `q = exp (ℏ / 2)`, for `ℏ` outside `πiℚ`, the weight representations are braided with
Cartan part `exp (ℏ (μ, ν) / 2)`. -/
theorem exists_braidedCategory_exp (hD : D.IsFiniteType) (hd : Finset.univ.gcd D.d = 1) {ℏ : ℂ}
    (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) :
    ∃ b : BraidedCategory (WeightRepresentation D.weightLattice
        (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _))),
      ∀ W W', IsRMatrixBraiding (fun μ ν => Units.mk0
        (Complex.exp (ℏ / 2 * D.weightForm μ ν)) (Complex.exp_ne_zero _))
          (b.braiding W W').hom := by
  refine exists_braidedCategory_of_isUnit_geom (fun μ μ' ν => Units.ext ?_)
    (fun μ ν => Units.ext ?_) (fun i μ => Units.ext ?_) hD (exp_half_pow_ne_one hℏ)
    (isUnit_geom_of_pow_ne_one (Or.inr (exp_half_pow_ne_one hℏ)))
  · simp [CartanDatum.weightForm_add_left, mul_add, Complex.exp_add]
  · simp [CartanDatum.weightForm_comm]
  · rw [CartanDatum.weightForm_comm, hD.weightForm_root]
    simp only [KValue, CartanDatum.symmetriserGcd, hd, Units.val_mk0, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    simp [CartanDatum.weightLattice]
    ring

/-- At `q = exp (ℏ / 2)` for formal `ℏ` the weight representations are braided with Cartan part
`exp (ℏ (μ, ν) / 2)`. -/
theorem exists_braidedCategory_formalExp_weightForm (hD : D.IsFiniteType)
    (hd : Finset.univ.gcd D.d = 1) :
    ∃ b : BraidedCategory (WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ))),
      ∀ W W', IsRMatrixBraiding (fun μ ν => formalExp ((D.weightForm μ ν : ℂ) / 2))
        (b.braiding W W').hom := by
  refine exists_braidedCategory_formalExp hD (Or.inr (by norm_num)) _
    (fun μ μ' ν => by rw [CartanDatum.weightForm_add_left, Rat.cast_add, add_div])
    (fun μ ν => by rw [CartanDatum.weightForm_comm]) fun i μ => ?_
  rw [CartanDatum.weightForm_comm, hD.weightForm_root, CartanDatum.symmetriserGcd, hd]
  simp [CartanDatum.weightLattice, div_eq_mul_inv]

omit [Fintype I] in
/-- For a reductive root datum with a normalised form `B` the weight representations at
`q = exp (ℏ / L)` are braided with Cartan part `exp (ℏ B)`. -/
theorem exists_braidedCategory_expPairing {X : Type} [AddCommGroup X] (R : RootDatum D X)
    (hD : D.IsFiniteType) (L : ℕ) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℂ) (hB : R.IsNormalisedForm L B) :
    ∃ b : BraidedCategory (WeightRepresentation R (formalExp ((L : ℂ)⁻¹))),
      ∀ V W, IsRMatrixBraiding (expPairing B) (b.braiding V W).hom := by
  obtain ⟨hsymm, -, hle, -, hroot⟩ := hB
  have hL : IsEmpty I ∨ (L : ℂ)⁻¹ ≠ 0 := by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · exact Or.inl hI
    · exact Or.inr (inv_ne_zero (Nat.cast_ne_zero.2 ((D.d_pos i).trans_le (hle i)).ne'))
  refine exists_braidedCategory_formalExp hD hL (fun μ ν => B μ ν) (fun μ μ' ν => by simp)
    hsymm fun i μ => ?_
  have h : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((D.d_pos i).trans_le (hle i)).ne'
  rw [eq_mul_inv_iff_mul_eq₀ h, mul_comm, hroot]
  push_cast
  ring

end Canon.WeightRepresentation

end
