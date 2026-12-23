import Canon.NumberTheory.ArithmeticDuality.Topology.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerBasis

noncomputable section

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.Topology.Basic

open Polynomial LaurentSeries

universe u

variable (p : ℕ) [Fact p.Prime]

/-- `t` is not a `p`-th power in `𝔽_p((t))` (its valuation `1` is not divisible by `p`). -/
theorem pow_ne_single_one (b : (ZMod p)⸨X⸩) : b ^ p ≠ HahnSeries.single 1 1 := by
  intro h
  have hp := (Fact.out : p.Prime)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at h
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.1 h.symm)
  have h1 := congrArg HahnSeries.order h
  rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at h1
  have h2 : (p : ℤ) ∣ 1 := ⟨b.order, h1.symm⟩
  have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast h3)

/-- The polynomial `Y^p - t` over `𝔽_p((t))`. -/
def frobRootPoly : ((ZMod p)⸨X⸩)[X] := X ^ p - C (HahnSeries.single 1 1)

/-- `Y^p - t` is irreducible over `𝔽_p((t))`. -/
instance : Fact (Irreducible (frobRootPoly p)) :=
  ⟨X_pow_sub_C_irreducible_of_prime Fact.out (pow_ne_single_one p)⟩

/-- `𝔽_p((t))(t^{1/p}) / 𝔽_p((t))` is finite. -/
instance : FiniteDimensional (ZMod p)⸨X⸩ (AdjoinRoot (frobRootPoly p)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (frobRootPoly p)).ne_zero).finite

/-- `𝔽_p((t))(t^{1/p}) / 𝔽_p((t))` has degree `p`: the extension is nontrivial. -/
theorem finrank_frobRoot : Module.finrank (ZMod p)⸨X⸩ (AdjoinRoot (frobRootPoly p)) = p := by
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible (frobRootPoly p)).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, frobRootPoly, natDegree_X_pow_sub_C]

/-- Milne's Čech system of `Ȟ¹(L/K, μ_p)` for the local field `K = 𝔽_p((t))` of
characteristic `p` and its purely inseparable extension `L = K(t^{1/p})` of degree `p`
(milne-adt, §III.6, the Čech complex (6.0.1)). It is built from the extension `L/K` by
`cechSystemOfExtension`:
`μ_p = Spec K[ℤ/p]`, `Z¹(L/K, μ_p) ⊂ μ_p(L ⊗_K L)`, `B¹ = d(μ_p(L))`, `Z¹ → Z¹/B¹` the quotient.
`Ȟ¹(L/K, μ_p)` contains the nonzero class of `t` (`K^×/K^{×p}`). -/
def cechSystemMuPFrobRoot : TopologicalCechSystem (ZMod p)⸨X⸩
    (AddMonoidAlgebra (ZMod p)⸨X⸩ (ZMod p)) (fun _ : Unit => AdjoinRoot (frobRootPoly p)) 1
    (cechCohomology (ZMod p)⸨X⸩ (AddMonoidAlgebra (ZMod p)⸨X⸩ (ZMod p))
      (AdjoinRoot (frobRootPoly p)) 1) :=
  cechSystemOfExtension _ _ _ 1

end NT.Witnesses.NumberTheory.ArithmeticDuality.Topology.Basic
