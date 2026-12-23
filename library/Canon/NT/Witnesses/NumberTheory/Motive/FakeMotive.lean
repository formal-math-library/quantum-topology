import Canon.NumberTheory.Motive.FakeMotive
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Finiteness.Prod

open IsDedekindDomain WittVector TensorProduct
open scoped Isocrystal

noncomputable section

namespace NT.Witnesses.NumberTheory.Motive.FakeMotive

/-- The prime `(2)` of `ℤ`. -/
def primeTwo : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by simp⟩

/-- `V_f^p` of a rank-two fake motive at `p = 2` (e.g. `H₁` of an elliptic curve):
`(𝔸_f^p)²`, with `ℚ_ℓ ⊗_{𝔸_f^p} (𝔸_f^p)² ≅ ℚ_ℓ²` for every `ℓ ≠ 2`. -/
def primeToAdelicModuleRankTwo :
    FakeMotive.PrimeToAdelicModule primeTwo
      (PrimeToFiniteAdeleRing ℤ ℚ primeTwo × PrimeToFiniteAdeleRing ℤ ℚ primeTwo)
      (fun v => v.1.adicCompletion ℚ × v.1.adicCompletion ℚ) where
  free := by
    have := Module.Free.self (PrimeToFiniteAdeleRing ℤ ℚ primeTwo)
    exact Module.Free.prod _ _ _
  finite := by
    have := Module.Finite.self (PrimeToFiniteAdeleRing ℤ ℚ primeTwo)
    exact Module.Finite.prod
  baseChange v :=
    letI := (RestrictedProduct.evalRingHom _ v :
      PrimeToFiniteAdeleRing ℤ ℚ primeTwo →+* v.1.adicCompletion ℚ).toAlgebra
    (TensorProduct.prodRight _ _ _ _ _).trans
      ((AlgebraTensorModule.rid _ _ _).prodCongr (AlgebraTensorModule.rid _ _ _))

section Ordinary

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

/-- The carrier `K₀ ⊕ K₀` of the isocrystal of slopes `0, 1`. -/
def OrdinaryIsocrystal : Type _ := K(p, k) × K(p, k)

instance : AddCommGroup (OrdinaryIsocrystal p k) :=
  inferInstanceAs (AddCommGroup (K(p, k) × K(p, k)))

/-- `F = diag(σ, pσ)` on `K₀ ⊕ K₀`. -/
def ordinaryFrob : (K(p, k) × K(p, k)) ≃ᶠˡ[p, k] (K(p, k) × K(p, k)) where
  toFun x := (φ(p, k) x.1, (p : K(p, k)) * φ(p, k) x.2)
  invFun y := ((FractionRing.frobenius p k).symm y.1,
    (FractionRing.frobenius p k).symm ((p : K(p, k))⁻¹ * y.2))
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' c x := by ext <;> simp [mul_left_comm]
  left_inv x := by
    ext
    · exact (FractionRing.frobenius p k).symm_apply_apply x.1
    · simp [FractionRing.frobeniusRingHom, inv_mul_cancel_left₀ (FractionRing.p_nonzero p k)]
  right_inv y := by
    ext
    · exact (FractionRing.frobenius p k).apply_symm_apply y.1
    · simp [FractionRing.frobeniusRingHom, mul_inv_cancel_left₀ (FractionRing.p_nonzero p k)]

instance : Isocrystal p k (OrdinaryIsocrystal p k) where
  toModule := inferInstanceAs (Module K(p, k) (K(p, k) × K(p, k)))
  frob := ordinaryFrob p k

end Ordinary

/-- The standard lattice `S²` of `R²`, spanned by `(1, 0)` and `(0, 1)`. -/
theorem mem_span_pair_iff {R : Type*} [CommRing R] (S : Subsemiring R) (x : R × R) :
    x ∈ Submodule.span S {((1 : R), (0 : R)), ((0 : R), (1 : R))} ↔ x.1 ∈ S ∧ x.2 ∈ S := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [Subsemiring.smul_def]
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩, by ext <;> simp [Subsemiring.smul_def]⟩

/-- The lattice `S²` spans `R²`. -/
theorem span_span_pair {R : Type*} [CommRing R] (S : Subsemiring R) :
    Submodule.span R (Submodule.span S {((1 : R), (0 : R)), ((0 : R), (1 : R))} :
      Set (R × R)) = ⊤ := by
  rw [Submodule.span_span_of_tower, eq_top_iff]
  rintro x -
  rw [Submodule.mem_span_pair]
  exact ⟨x.1, x.2, by ext <;> simp⟩

/-- The lattice `S²` is finitely generated. -/
theorem fg_span_pair {R : Type*} [CommRing R] (S : Subsemiring R) :
    (Submodule.span S {((1 : R), (0 : R)), ((0 : R), (1 : R))}).FG :=
  Submodule.fg_span (Set.toFinite _)

section WittLattice

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

omit [IsDomain k] in
/-- `σ` preserves `W(k) ⊆ K₀`. -/
theorem frobenius_mem_range {z : K(p, k)} (hz : z ∈ (algebraMap (WittVector p k) K(p, k)).range) :
    FractionRing.frobenius p k z ∈ (algebraMap (WittVector p k) K(p, k)).range := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨frobeniusEquiv p k w,
    (IsFractionRing.ringEquivOfRingEquiv_algebraMap (frobeniusEquiv p k) w).symm⟩

omit [IsDomain k] in
/-- `σ⁻¹` preserves `W(k) ⊆ K₀`. -/
theorem frobenius_symm_mem_range {z : K(p, k)}
    (hz : z ∈ (algebraMap (WittVector p k) K(p, k)).range) :
    (FractionRing.frobenius p k).symm z ∈ (algebraMap (WittVector p k) K(p, k)).range := by
  obtain ⟨w, rfl⟩ := hz
  refine ⟨(frobeniusEquiv p k).symm w, ?_⟩
  rw [RingEquiv.eq_symm_apply]
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (frobeniusEquiv p k) _).trans
    (by rw [RingEquiv.apply_symm_apply])

omit [IsDomain k] [CharP k p] [PerfectRing k p] in
/-- `p ∈ W(k) ⊆ K₀`. -/
theorem natCast_mem_range :
    (p : K(p, k)) ∈ (algebraMap (WittVector p k) K(p, k)).range :=
  ⟨p, map_natCast _ p⟩

end WittLattice

/-- `k = 𝔽̄₂`. -/
abbrev kTwo : Type := AlgebraicClosure (ZMod 2)

/-- The integral structure on the realisations of `ℚ₂/ℤ₂ × μ_{2^∞}` (the `2`-divisible group of
an ordinary elliptic curve over `𝔽̄₂`), `P = (2)`: the `Ẑ^p`-lattice `Λ = (Ẑ^p)² ⊆ (𝔸_f^p)²`
(so `Λ_ℓ = ℤ_ℓ² ⊆ ℚ_ℓ²` for `ℓ ≠ 2`), and the Dieudonné lattice `M = W(k)² ⊆ D = K₀ ⊕ K₀`,
`F = diag(σ, 2σ)`, `V = 2F⁻¹ = diag(2σ⁻¹, σ⁻¹)`. -/
def integralStructureOrdinary :
    FakeMotive.IntegralStructure 2 kTwo primeTwo
      (PrimeToFiniteAdeleRing ℤ ℚ primeTwo × PrimeToFiniteAdeleRing ℤ ℚ primeTwo)
      (fun v => v.1.adicCompletion ℚ × v.1.adicCompletion ℚ) primeToAdelicModuleRankTwo
      (OrdinaryIsocrystal 2 kTwo) where
  asIdeal_eq := by simp [primeTwo]
  tate := Submodule.span _ {(1, 0), (0, 1)}
  fg_tate := fg_span_pair _
  span_tate := span_span_pair _
  dieudonne := Submodule.span _ {((1 : K(2, kTwo)), (0 : K(2, kTwo))), (0, 1)}
  fg_dieudonne := fg_span_pair _
  span_dieudonne := span_span_pair _
  frobenius_mem x hx := by
    have hx' := (mem_span_pair_iff _ (x : K(2, kTwo) × K(2, kTwo))).1 hx
    exact (mem_span_pair_iff _ (φ(2, kTwo) x.1,
      ((2 : ℕ) : K(2, kTwo)) * φ(2, kTwo) x.2)).2 ⟨frobenius_mem_range 2 _ hx'.1,
      Subsemiring.mul_mem _ (natCast_mem_range 2 _) (frobenius_mem_range 2 _ hx'.2)⟩
  p_smul_symm_mem x hx := by
    have hx' := (mem_span_pair_iff _ (x : K(2, kTwo) × K(2, kTwo))).1 hx
    refine (mem_span_pair_iff _
      (((2 : ℕ) : K(2, kTwo)) * (FractionRing.frobenius 2 kTwo).symm x.1,
        ((2 : ℕ) : K(2, kTwo)) * (FractionRing.frobenius 2 kTwo).symm
          (((2 : ℕ) : K(2, kTwo))⁻¹ * x.2))).2 ⟨?_, ?_⟩
    · exact Subsemiring.mul_mem _ (natCast_mem_range 2 _) (frobenius_symm_mem_range 2 _ hx'.1)
    · change _ * _ ∈ _
      rw [map_mul, map_inv₀, map_natCast, mul_inv_cancel_left₀ (FractionRing.p_nonzero 2 _)]
      exact frobenius_symm_mem_range 2 _ hx'.2

end NT.Witnesses.NumberTheory.Motive.FakeMotive
