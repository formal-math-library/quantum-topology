/-
The data of an iterated residue at fixed points, one for each node.
-/
import Canon.Lemmas.Cluster.ResidueRank.Jets
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.RationalSeries

/-!
# The data of an iterated residue

At each node of a bipartite graph a rational series and a point; the exchange degree moves the
point of a source to that of a target along an edge. The variables of a node are expanded at its
point, below exponents that make the residue of a word one coefficient.

## Main definitions

* `QuantumAffine.ResidueData`: the data.
* `QuantumAffine.ResidueData.localize`: expansion at the points.
* `QuantumAffine.ResidueData.poleWeight`, `QuantumAffine.ResidueData.exchange`: the factors of
  one removal.
-/

noncomputable section

open Cluster.ResidueRank

namespace QuantumAffine

variable (K : Type*) [Field K] (ι : Type*)

/-- Rational series and points at the nodes of a bipartite graph. -/
structure ResidueData where
  /-- The targets. -/
  targets : Finset ι
  /-- The edges, from sources to targets. -/
  edges : Finset (ι × ι)
  /-- The exchange degrees. -/
  degree : ι → ι → K
  /-- The exchange degree within a node. -/
  ratio : K
  /-- The points. -/
  point : ι → K
  /-- The series at infinity. -/
  series : ι → PowerSeries K
  /-- The values at zero. -/
  zeroMode : ι → K
  /-- The factors of one removal. -/
  scalar : ι → K
  /-- The multiplicities of the zero at the point. -/
  zeroOrder : ι → ℕ
  /-- The multiplicities of the pole at the point. -/
  poleOrder : ι → ℕ
  /-- The numerators without the point. -/
  num : ι → Polynomial K
  /-- The denominators without the point. -/
  den : ι → Polynomial K
  edge_source : ∀ e ∈ edges, e.1 ∉ targets
  edge_target : ∀ e ∈ edges, e.2 ∈ targets
  point_ne_zero : ∀ k, point k ≠ 0
  ratio_ne_zero : ratio ≠ 0
  ratio_ne_one : ratio ≠ 1
  degree_self : ∀ k, degree k k = ratio
  degree_edge : ∀ i j, (i, j) ∈ edges → degree j i * point i = point j
  degree_edge_ne : ∀ i j, (i, j) ∈ edges → degree j i * point j ≠ point i
  degree_eq_one : ∀ k l, k ≠ l → (l, k) ∉ edges → (k ∈ targets ∨ l ∉ targets) → degree k l = 1
  scalar_ne_zero : ∀ k, scalar k ≠ 0
  poleOrder_pos : ∀ k, 0 < poleOrder k
  num_eval : ∀ k, (num k).eval (point k) ≠ 0
  den_eval : ∀ k, (den k).eval (point k) ≠ 0
  den_monic : ∀ k, (den k).Monic
  rational : ∀ k, IsRationalSeries (series k) (zeroMode k)
    ((Polynomial.X - Polynomial.C (point k)) ^ zeroOrder k * num k)
    ((Polynomial.X - Polynomial.C (point k)) ^ poleOrder k * den k)

namespace ResidueData

variable {K ι} (S : ResidueData K ι)

/-- The two ends of an edge differ. -/
theorem edge_ne {i j : ι} (h : (i, j) ∈ S.edges) : i ≠ j :=
  fun e => S.edge_source _ h (e ▸ S.edge_target _ h)

variable [Fintype ι] [DecidableEq ι] (β : ι → ℕ)

/-- The variables of the sources of the edges into a node. -/
def incoming (k : ι) : Finset (Var β) :=
  Finset.univ.filter fun v => (v.1, k) ∈ S.edges

/-- The exponent below which the variables of a node are expanded. -/
def nodeExponent (k : ι) : ℕ :=
  S.poleOrder k + ∑ e ∈ S.edges with e.2 = k, β e.1 * S.poleOrder e.1

/-- The exponents of the variables. -/
def exponent (v : Var β) : ℕ :=
  S.nodeExponent β v.1

omit [Fintype ι] in
/-- The exponents are positive. -/
theorem exponent_pos (v : Var β) : 0 < S.exponent β v :=
  Nat.add_pos_left (S.poleOrder_pos v.1) _

omit [Fintype ι] in
/-- A source is expanded below the order of its pole. -/
theorem nodeExponent_of_notMem {k : ι} (hk : k ∉ S.targets) :
    S.nodeExponent β k = S.poleOrder k := by
  rw [nodeExponent, Finset.sum_eq_zero fun e he => ?_, add_zero]
  obtain ⟨hmem, hek⟩ := Finset.mem_filter.1 he
  exact absurd (hek ▸ S.edge_target e hmem) hk

/-- A source of an edge is expanded below the order of its pole. -/
theorem exponent_of_mem_incoming {k : ι} {v : Var β} (hv : v ∈ S.incoming β k) :
    S.exponent β v = S.poleOrder v.1 :=
  S.nodeExponent_of_notMem β (S.edge_source _ (Finset.mem_filter.1 hv).2)

/-- A multiplicity that covers all poles. -/
def bound : ℕ :=
  ∑ k, S.poleOrder k + ∑ v, S.exponent β v

/-- The degree of the part of the denominator at the point. -/
def localDegree (k : ι) : ℕ :=
  S.poleOrder k + (S.incoming β k).card

/-- The factor of one removal at a node. -/
def removalScalar (k : ι) : K :=
  (S.point k ^ (S.localDegree β k - 1))⁻¹

/-- Expansion at the points, on polynomials. -/
def shift : MvPolynomial (Var β) K →ₐ[K] MvPolynomial (Var β) K :=
  MvPolynomial.aeval fun v => MvPolynomial.C (S.point v.1) * (1 + MvPolynomial.X v)

/-- Expansion at the points. -/
def localize : MvPolynomial (Var β) K →ₐ[K] Jet K (S.exponent β) :=
  (jetMk _).comp (S.shift β)

/-- A variable at its point. -/
def localVar (v : Var β) : Jet K (S.exponent β) :=
  algebraMap K _ (S.point v.1) * (1 + jetVar _ v)

omit [Fintype ι] in
/-- Expansion sends a variable to `localVar`. -/
@[simp]
theorem localize_X (v : Var β) : S.localize β (MvPolynomial.X v) = S.localVar β v := by
  simp [localize, shift, localVar, jetVar, ← MvPolynomial.algebraMap_eq]

omit [Fintype ι] in
/-- An expanded polynomial that does not vanish at the points is a unit. -/
theorem isUnit_localize {p : MvPolynomial (Var β) K}
    (hp : p.eval (fun v => S.point v.1) ≠ 0) : IsUnit (S.localize β p) := by
  refine isUnit_jetMk ?_
  have h : (MvPolynomial.constantCoeff.comp (S.shift β).toRingHom :
      MvPolynomial (Var β) K →+* K) = MvPolynomial.eval fun v => S.point v.1 := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun v => ?_ <;> simp [shift]
  rwa [← DFunLike.congr_fun h p] at hp

omit [Fintype ι] in
/-- A polynomial in one variable is expanded. -/
theorem localize_aeval (v : Var β) (p : Polynomial K) :
    S.localize β (Polynomial.aeval (MvPolynomial.X v) p) = Polynomial.aeval (S.localVar β v) p := by
  rw [← Polynomial.aeval_algHom_apply, localize_X]

omit [Fintype ι] in
/-- A polynomial in one variable that does not vanish at its point is a unit. -/
theorem isUnit_aeval_localVar {v : Var β} {p : Polynomial K} (hp : p.eval (S.point v.1) ≠ 0) :
    IsUnit (Polynomial.aeval (S.localVar β v) p) := by
  rw [← localize_aeval]
  refine S.isUnit_localize β ?_
  rwa [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]

omit [Fintype ι] in
/-- A variable is a unit at its point. -/
theorem isUnit_localVar (v : Var β) : IsUnit (S.localVar β v) := by
  simpa using S.isUnit_aeval_localVar β (v := v) (p := Polynomial.X)
    (by simpa using S.point_ne_zero v.1)

omit [Fintype ι] in
/-- The linear factor of two variables of a node is a unit. -/
theorem isUnit_localVar_sub {a b : Var β} (h : b.1 = a.1) :
    IsUnit (S.localVar β a - algebraMap K _ S.ratio * S.localVar β b) := by
  rw [← localize_X, ← localize_X, ← (S.localize β).commutes, ← map_mul, ← map_sub]
  refine S.isUnit_localize β ?_
  simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, h]
  rw [show S.point a.1 - S.ratio * S.point a.1 = (1 - S.ratio) * S.point a.1 by ring]
  exact mul_ne_zero (sub_ne_zero.2 S.ratio_ne_one.symm) (S.point_ne_zero _)

/-- The factor of an edge in the numerator is a unit. -/
theorem isUnit_edgeFactor {a v : Var β} (hv : v ∈ S.incoming β a.1) :
    IsUnit (algebraMap K _ (S.degree a.1 v.1) * S.localVar β a - S.localVar β v) := by
  rw [← localize_X, ← localize_X, ← (S.localize β).commutes, ← map_mul, ← map_sub]
  refine S.isUnit_localize β ?_
  simpa only [MvPolynomial.algebraMap_eq, map_sub, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_ne_zero] using
    S.degree_edge_ne _ _ (Finset.mem_filter.1 hv).2

/-- The unit of one removal. -/
def removalUnit (a : Var β) : Jet K (S.exponent β) :=
  algebraMap K _ (S.point a.1 ^ S.zeroOrder a.1) * Polynomial.aeval (S.localVar β a) (S.num a.1) *
    (∏ v ∈ S.incoming β a.1,
      (algebraMap K _ (S.degree a.1 v.1) * S.localVar β a - S.localVar β v)) *
    Ring.inverse (S.localVar β a * Polynomial.aeval (S.localVar β a) (S.den a.1))

/-- The factor of one removal is a unit. -/
theorem isUnit_removalUnit (a : Var β) : IsUnit (S.removalUnit β a) := by
  refine (((IsUnit.map _ (pow_ne_zero _ (S.point_ne_zero _)).isUnit).mul
    (S.isUnit_aeval_localVar β (S.num_eval _))).mul ?_).mul ?_
  · exact IsUnit.prod_iff.2 fun v hv => S.isUnit_edgeFactor β hv
  · exact ((S.isUnit_localVar β a).mul (S.isUnit_aeval_localVar β (S.den_eval _))).ringInverse

/-- The geometric sums of the edges into the node of a variable. -/
def edgeSums (a : Var β) : Jet K (S.exponent β) :=
  ∏ v ∈ S.incoming β a.1, ∑ n ∈ Finset.range (S.poleOrder v.1),
    jetVar _ v ^ n * jetVar _ a ^ (S.poleOrder v.1 - 1 - n)

/-- The weight of one removal. -/
def poleWeight (a : Var β) : Jet K (S.exponent β) :=
  jetVar _ a ^ S.zeroOrder a.1 * S.removalUnit β a * S.edgeSums β a

/-- The numerator of the exchange factor. -/
def exchangeTop (a b : Var β) : Jet K (S.exponent β) :=
  algebraMap K _ S.ratio * S.localVar β a - S.localVar β b

/-- The exchange factor of two variables of a node, the first removed before the second. -/
def exchange (a b : Var β) : Jet K (S.exponent β) :=
  S.exchangeTop β a b * Ring.inverse (S.localVar β a - algebraMap K _ S.ratio * S.localVar β b)

end ResidueData

end QuantumAffine

end
