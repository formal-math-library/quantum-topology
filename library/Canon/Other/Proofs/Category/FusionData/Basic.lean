import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators

/-!
# F- and R-symbols of multiplicity-free anyon models

An anyon model may be presented without categories, by a finite set of labels, fusion rules and
scalars that describe associativity (F-symbols) and exchange (R-symbols) in chosen orthonormal
bases of the one-dimensional splitting spaces. The basic data are the labels, the fusion rules
and the F-symbols, subject to the pentagon and triangle equations; a braiding is given on them
by R-symbols that obey the hexagon equations.

## Main definitions

* `Canon.MultiplicityFreeAnyonData.SatisfiesPentagon`: the pentagon equation of a family of
  F-symbols.
* `Canon.MultiplicityFreeAnyonData`: labels, fusion rules and unitary F-symbols obeying the
  pentagon and triangle equations.
* `Canon.MultiplicityFreeAnyonData.IsBraiding`: R-symbols of modulus one obeying both hexagon
  equations.
* `Canon.MultiplicityFreeAnyonData.quantumDim`, `Canon.MultiplicityFreeAnyonData.topologicalSpin`.
-/

noncomputable section

namespace Canon

open scoped ComplexConjugate

/-- The pentagon equation for associativity coefficients `F a b c u f e` on a finite set of
sectors: the two sequences of F-moves from the splittings of `u` of shape `((xy)z)w` to those of
shape `x(y(zw))` agree. Here `p`, `q` label the internal lines of the first shape and `t`, `s`
those of the last; the coefficients are meant to vanish on forbidden channels, so that the sums
run over the permitted ones.

-/
def MultiplicityFreeAnyonData.SatisfiesPentagon {L : Type*} [Fintype L]
    (F : L → L → L → L → L → L → ℂ) : Prop :=
  ∀ x y z w u p q t s,
    F x y t u s p * F p z w u t q = ∑ r, F y z w s t r * F x r w u s q * F x y z q r p

/-- The associativity data of a unitary anyon model in the setting of Kitaev's vortex models,
where every splitting space has dimension zero or one, so that the structural parameters are
numbers: a finite set `L` of superselection sectors with a vacuum `unit`, antiparticles `dual`,
the set `fusion a b` of possible outcomes of fusing `a` with `b`, and, in unit basis vectors of
the one-dimensional splitting spaces, the associativity coefficients `F`, which satisfy the
pentagon and triangle equations and the duality axiom that the vacuum entry for a sector, its
antiparticle and the sector is not zero. The number `F a b c u f e` is the entry (row `f`, column
`e`) of the unitary matrix from the splittings of `u` in which `a`, `b` form an intermediate `e`
to those in which `b`, `c` form an intermediate `f`. Models with a fusion multiplicity above one
are outside this setting. Fusion is commutative as soon as a braiding exists.


-/
structure MultiplicityFreeAnyonData (L : Type*) [Fintype L] [DecidableEq L] where
  /-- The vacuum sector. -/
  unit : L
  /-- The antiparticle of a sector. -/
  dual : L → L
  /-- The sectors that occur in the fusion of two sectors. -/
  fusion : L → L → Finset L
  unit_fusion : ∀ a, fusion unit a = {a}
  fusion_unit : ∀ a, fusion a unit = {a}
  unit_mem_fusion_iff : ∀ a b, unit ∈ fusion a b ↔ b = dual a
  /-- The associativity coefficients, in the order `a b c u f e`. -/
  F : L → L → L → L → L → L → ℂ
  F_eq_zero : ∀ a b c u f e,
    ¬(e ∈ fusion a b ∧ u ∈ fusion e c ∧ f ∈ fusion b c ∧ u ∈ fusion a f) → F a b c u f e = 0
  F_unit : ∀ a c u, u ∈ fusion a c → F a unit c u c a = 1
  F_isometry : ∀ a b c u e e', e ∈ fusion a b → u ∈ fusion e c →
    ∑ f, conj (F a b c u f e') * F a b c u f e = if e' = e then 1 else 0
  F_coisometry : ∀ a b c u f f', f ∈ fusion b c → u ∈ fusion a f →
    ∑ e, F a b c u f e * conj (F a b c u f' e) = if f = f' then 1 else 0
  F_dual_ne_zero : ∀ a, F a (dual a) a a unit unit ≠ 0
  pentagon : MultiplicityFreeAnyonData.SatisfiesPentagon F

namespace MultiplicityFreeAnyonData

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A braiding of anyon data, given by exchange coefficients: `R a b c` is the phase of the
counterclockwise exchange taking the splitting of `c` into `a, b` to that into `b, a`. It has
modulus one, and the two hexagon equations hold: exchanging `x` with `y` and then with `z` agrees
with exchanging `x` with the fusion product of `y` and `z`, for counterclockwise exchanges (first
equation) and for clockwise ones (second equation, where `R a b c` is replaced by the inverse of
`R b a c`).


-/
def IsBraiding (D : MultiplicityFreeAnyonData L) (R : L → L → L → ℂ) : Prop :=
  (∀ a b c, c ∉ D.fusion a b → R a b c = 0) ∧
  (∀ a b c, c ∈ D.fusion a b → ‖R a b c‖ = 1) ∧
  (∀ x y z u p q,
    R x z q * D.F y x z u q p * R x y p
      = ∑ r, D.F y z x u q r * R x r u * D.F x y z u r p) ∧
  ∀ x y z u p q,
    (R z x q)⁻¹ * D.F y x z u q p * (R y x p)⁻¹
      = ∑ r, D.F y z x u q r * (R r x u)⁻¹ * D.F x y z u r p

/-- The quantum dimension of a sector: the reciprocal of the absolute value of the vacuum entry
of the F-matrix of the triple formed by the sector, its antiparticle and the sector.

-/
def quantumDim (D : MultiplicityFreeAnyonData L) (a : L) : ℝ :=
  ‖D.F a (D.dual a) a a D.unit D.unit‖⁻¹

/-- The topological spin of a sector `a` for exchange coefficients `R`: the sum of the exchange
phases of two copies of `a` over their fusion outcomes `c`, each weighted by the quantum
dimension of `c`, divided by the quantum dimension of `a`.


-/
def topologicalSpin (D : MultiplicityFreeAnyonData L) (R : L → L → L → ℂ) (a : L) : ℂ :=
  (D.quantumDim a : ℂ)⁻¹ * ∑ c ∈ D.fusion a a, (D.quantumDim c : ℂ) * R a a c

end MultiplicityFreeAnyonData

end Canon
