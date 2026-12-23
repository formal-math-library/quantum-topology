import Canon.Lemmas.TensorCat.CentralSeries
import Canon.Lemmas.TensorCat.PrimePowerChain

/-!
# The upper central series of a fusion category of prime power dimension

* `TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_prime_pow`: a fusion category of dimension
  `p ^ n` over an algebraically closed field of characteristic zero is nilpotent
  (Etingof–Gelaki–Nikshych–Ostrik, Corollary 9.14.3).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]

/-- **Fusion categories of prime power dimension are nilpotent.** A fusion category of
Frobenius–Perron dimension `p ^ n` over an algebraically closed field of characteristic zero has
an upper central series reaching the trivial subcategory. -/
theorem isUpperCentralNilpotent_of_FPdimCat_eq_prime_pow [CharZero k] {p n : ℕ} (hp : p.Prime)
    (h : FPdimCat k C = (p : ℝ) ^ n) : IsUpperCentralNilpotent C := by
  obtain ⟨Q, hQ0, hQ, hstep, hlast⟩ :=
    exists_descending_thickMonoidal_of_FPdimCat_eq_prime_pow k hp h
  exact (isUpperCentralNilpotent_iff_exists_isCentralSeries k).2
    ⟨Q, n, fun _ => hQ0 ▸ trivial, hQ, hstep, hlast⟩

end TensorCat
