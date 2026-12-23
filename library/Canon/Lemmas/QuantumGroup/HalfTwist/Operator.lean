/-
The half-twist of a finite-dimensional module of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.HalfTwist.Extremal
import Canon.QuantumInvariant.WeightForm

/-!
# The half-twist of a module of a quantum group

Let `q = t ^ (2 D)`, where `D` is the determinant of the Cartan matrix. On the modules of the
quantum group that are sums of weight spaces this file has the diagonal operator `J`, which
multiplies the vectors of weight `x` by `q ^ ((x, x) / 2 + (x, ρ))`, and the operator `J T_w` for
a word `w`, where `T_w` is the product of Lusztig's operators `T''_{i,1}` along `w`.

## Main definitions

* `QuantumGroup.HalfTwist.exponent C x`: the integer `D ((x, x) + 2 (x, ρ))`.
* `QuantumGroup.HalfTwist.diagonal C t M`: the operator `J` of the module `M`.
* `QuantumGroup.HalfTwist.operator C t M w`: the operator `J T_w` of the module `M`.
-/

namespace QuantumGroup.HalfTwist

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (t : kˣ) (M : Type*) [AddCommGroup M] [Module k M]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]

/-- The integer `D ((x, x) + 2 (x, ρ))`. With `q = t ^ (2 D)`, the power of `t` with this exponent
is `q ^ ((x, x) / 2 + (x, ρ))`. -/
def exponent (x : I → ℤ) : ℤ :=
  C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho

/-- The diagonal operator `J` of a module that is the sum of its weight spaces. It multiplies the
vectors of weight `x` by `q ^ ((x, x) / 2 + (x, ρ))`, where `q = t ^ (2 D)`. -/
noncomputable def diagonal : Module.End k M :=
  Uq.weightwise ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M fun μ =>
    ((t ^ exponent C fun i => μ (Finsupp.single i 1) / C.d i : kˣ) : k) • LinearMap.id

/-- The operator `J T_w` of a module, where `T_w` is the product of Lusztig's operators `T''_{i,1}`
along the word `w`. For a reduced word of the longest element of the Weyl group it is the
half-twist. -/
noncomputable def operator (w : List I) : Module.End k M :=
  diagonal C t M *
    (w.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod

variable {C t M} (hq : ∀ n : ℕ, n ≠ 0 → ((t ^ 2) ^ C.index) ^ n ≠ 1)
  (hM : ⨆ μ, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M μ = ⊤)

include hq hM

/-- The value of `J` at the vectors of weight `x`. -/
theorem diagonal_apply {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x)) :
    diagonal C t M v = ((t ^ exponent C x : kˣ) : k) • v := by
  have hx : (fun i => C.weight x (Finsupp.single i 1) / C.d i) = x := funext fun i => by
    rw [CartanDatum.weight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')]
  rw [diagonal, Uq.weightwise_apply_of_mem (iSupIndep_weightSpace hq) hM _ hv, hx]
  rfl

/-- The value of `J T_w` at the vectors `v` of weight `x`: the vector `T_w v` has the weight
`w x`. -/
theorem operator_apply [FiniteDimensional k M] (hC : C.IsFiniteType) (w : List I) {x : I → ℤ}
    {v : M} (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x)) :
    operator C t M w v = ((t ^ exponent C (C.weightWord w x) : kˣ) : k) •
      (w.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod v :=
  diagonal_apply hq hM (Uq.prod_lusztigT_mem_weightSpace hC hq hM w hv)

end QuantumGroup.HalfTwist
