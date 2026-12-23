/-
Local currents across cuts of a system with conserved integer charges.
-/
import Canon.Lemmas.LatticeDynamics.BallSmearing
import Canon.Lemmas.LatticeDynamics.ChargedNet
import Canon.Lemmas.Quantum.HallConductance.Cuts

/-!
# Currents across cuts

For local terms conserving integer charges, the current across a cut is the sum over the terms of
their commutators with the charge of the positive side; it lives near the two boundaries.  The
averaged evolution of each commutator by the terms in a ball is strictly local.

* `LatticeDynamics.HallSystem`: local terms on a charged net.
* `LatticeDynamics.HallSystem.cutCurrent`, `localCurrent`, `currentSum`: the currents.
* `LatticeDynamics.HallSystem.generator`: a charge less local currents.
* `LatticeDynamics.fluxUnitary`: the exponential `exp (2 π i X)`.
-/

open Finset MeasureTheory

namespace LatticeDynamics

variable {V A : Type*} [CStarAlgebra A]

/-- The unitary `exp (2 π i X)`. -/
noncomputable def fluxUnitary (X : A) : A := expPropagator X (-(2 * Real.pi))

/-- The flux unitary of a self-adjoint element is unitary. -/
theorem fluxUnitary_mem_unitary {X : A} (hX : IsSelfAdjoint X) : fluxUnitary X ∈ unitary A :=
  expPropagator_mem_unitary hX _

/-- The flux unitary is an exponential. -/
theorem fluxUnitary_eq_exp (X : A) :
    fluxUnitary X = NormedSpace.exp ((2 * Real.pi * Complex.I) • X) := by
  rw [fluxUnitary, expPropagator, ← neg_smul]
  congr 2
  push_cast
  ring

/-- Conjugation by a flux unitary is the evolution by time `-2 π`. -/
theorem star_fluxUnitary_mul_mul {X : A} (hX : IsSelfAdjoint X) (a : A) :
    star (fluxUnitary X) * a * fluxUnitary X = heisenberg X (-(2 * Real.pi)) a :=
  (heisenberg_eq_conj hX _ _).symm

/-- Flux unitaries of commuting elements multiply. -/
theorem fluxUnitary_add {X Y : A} (h : Commute X Y) :
    fluxUnitary (X + Y) = fluxUnitary X * fluxUnitary Y := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  simp only [fluxUnitary_eq_exp, smul_add]
  exact NormedSpace.exp_add_of_commute ((h.smul_left _).smul_right _)

/-- The flux unitary of a local element is local. -/
theorem IsCommutingNet.fluxUnitary_mem {P : Finset V → StarSubalgebra ℂ A} (hP : IsCommutingNet P)
    {S : Finset V} {X : A} (hX : X ∈ P S) : fluxUnitary X ∈ P S := by
  rw [fluxUnitary_eq_exp]
  exact hP.exp_mem (SMulMemClass.smul_mem _ hX)

/-- The commutator of two local elements is supported in the union. -/
theorem IsCommutingNet.commutator_mem [DecidableEq V] {P : Finset V → StarSubalgebra ℂ A}
    (hP : IsCommutingNet P) {S T : Finset V} {a b : A} (ha : a ∈ P S) (hb : b ∈ P T) :
    a * b - b * a ∈ P (S ∪ T) :=
  sub_mem (mul_mem (hP.mono subset_union_left ha) (hP.mono subset_union_right hb))
    (mul_mem (hP.mono subset_union_right hb) (hP.mono subset_union_left ha))

/-- Local terms with a range on a charged net. -/
structure HallSystem (V A ι : Type*) [DecidableEq V] [CStarAlgebra A] where
  /-- The geometry of the sites. -/
  G : SiteGeometry V
  /-- The local algebras. -/
  P : Finset V → StarSubalgebra ℂ A
  /-- The charges of the sites. -/
  q : V → A
  /-- The supports of the terms. -/
  S : ι → Finset V
  /-- The centres of the terms. -/
  anchor : ι → V
  /-- The terms. -/
  h : ι → A
  /-- The range. -/
  range : ℕ
  charged : IsChargedNet P q
  subset_ball : ∀ i, S i ⊆ G.ball (anchor i) range
  term_mem : ∀ i, h i ∈ P (S i)
  isSelfAdjoint_term : ∀ i, IsSelfAdjoint (h i)

namespace HallSystem

variable [DecidableEq V] {ι : Type*} (d : HallSystem V A ι)

/-- The charge of a set of sites. -/
noncomputable def chargeOn (T : Finset V) : A := ∑ x ∈ T, d.q x

/-- The charge of a set is supported in it. -/
theorem chargeOn_mem {T T' : Finset V} (h : T ⊆ T') : d.chargeOn T ∈ d.P T' :=
  d.charged.mono h (d.charged.sum_mem T)

/-- Charges are self-adjoint. -/
theorem isSelfAdjoint_chargeOn (T : Finset V) : IsSelfAdjoint (d.chargeOn T) :=
  isSelfAdjoint_sum T fun x _ => d.charged.isSelfAdjoint_charge x

/-- A charge commutes with an element supported inside or outside its set. -/
theorem commute_chargeOn {S T : Finset V} {a : A} (ha : a ∈ d.P S)
    (hT : S ⊆ T ∨ Disjoint S T) : Commute (d.chargeOn T) a :=
  d.charged.commute_sum ha hT

/-- The charges of two sets commute. -/
theorem commute_chargeOn_chargeOn (T T' : Finset V) : Commute (d.chargeOn T) (d.chargeOn T') := by
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ?_
  rcases eq_or_ne x y with rfl | h
  · exact Commute.refl _
  · exact d.charged.commute (by simpa using h) _ (d.charged.charge_mem x) _ (d.charged.charge_mem y)

/-- The commutator of a charge with a local element has the same support. -/
theorem commutator_chargeOn_mem {S T : Finset V} {a : A} (ha : a ∈ d.P S) :
    d.chargeOn T * a - a * d.chargeOn T ∈ d.P S := by
  have h : d.chargeOn T = d.chargeOn (T ∩ S) + d.chargeOn (T \ S) :=
    (sum_inter_add_sum_sdiff T S d.q).symm
  have hc : Commute (d.chargeOn (T \ S)) a := d.commute_chargeOn ha (.inr disjoint_sdiff)
  have hm := d.chargeOn_mem (T := T ∩ S) inter_subset_right
  rw [h, add_mul, mul_add, hc.eq, add_sub_add_right_eq_sub]
  exact sub_mem (mul_mem hm ha) (mul_mem ha hm)

/-- The flux unitary of a charge is the identity. -/
theorem fluxUnitary_chargeOn (T : Finset V) : fluxUnitary (d.chargeOn T) = 1 := by
  classical
  induction T using Finset.induction with
  | empty => simp [chargeOn, fluxUnitary_eq_exp]
  | insert x T hx ih =>
    have hc : Commute (d.q x) (d.chargeOn T) := by
      simpa [chargeOn] using d.commute_chargeOn_chargeOn {x} T
    have hone : fluxUnitary (d.q x) = 1 := by rw [fluxUnitary_eq_exp, d.charged.exp_charge]
    simp only [chargeOn] at hc ih ⊢
    rw [sum_insert hx, fluxUnitary_add hc, ih, hone, one_mul]

/-- Adding a commuting charge does not change a flux unitary. -/
theorem fluxUnitary_add_chargeOn {X : A} {T : Finset V} (h : Commute X (d.chargeOn T)) :
    fluxUnitary (X + d.chargeOn T) = fluxUnitary X := by
  rw [fluxUnitary_add h, d.fluxUnitary_chargeOn, mul_one]

variable [Fintype V]

/-- The commutator of a term with the charge of the positive side of a cut. -/
noncomputable def cutCurrent (u : V → ℤ) (i : ι) : A :=
  Complex.I • (d.h i * d.chargeOn (posCut u) - d.chargeOn (posCut u) * d.h i)

/-- The current of a term is supported where the term is. -/
theorem cutCurrent_mem (u : V → ℤ) (i : ι) : d.cutCurrent u i ∈ d.P (d.S i) := by
  rw [cutCurrent, ← neg_sub, smul_neg]
  exact neg_mem (SMulMemClass.smul_mem _ (d.commutator_chargeOn_mem (d.term_mem i)))

/-- The currents are self-adjoint. -/
theorem isSelfAdjoint_cutCurrent (u : V → ℤ) (i : ι) : IsSelfAdjoint (d.cutCurrent u i) := by
  rw [isSelfAdjoint_iff, cutCurrent, star_smul, star_sub, star_mul, star_mul,
    (d.isSelfAdjoint_term i).star_eq, (d.isSelfAdjoint_chargeOn _).star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- The current of a term away from both boundaries vanishes. -/
theorem cutCurrent_eq_zero {L : ℕ} {u : V → ℤ} (hu : IsCut d.G L u) {i : ι}
    (hn : d.anchor i ∉ nearCut u (3 * d.range)) (hf : d.anchor i ∉ farCut L u (3 * d.range)) :
    d.cutCurrent u i = 0 := by
  have hc : Commute (d.chargeOn (posCut u)) (d.h i) := by
    refine d.commute_chargeOn (d.term_mem i) ?_
    rcases hu.ball_dichotomy hn hf with h | h
    · exact .inl ((d.subset_ball i).trans h)
    · exact .inr (h.mono_left (d.subset_ball i))
  rw [cutCurrent, hc.eq, sub_self, smul_zero]

variable [Fintype ι]

/-- The Hamiltonian. -/
noncomputable def hamiltonian : A := ∑ i, d.h i

omit [Fintype V] in
/-- The Hamiltonian is self-adjoint. -/
theorem isSelfAdjoint_hamiltonian : IsSelfAdjoint d.hamiltonian :=
  isSelfAdjoint_sum _ fun i _ => d.isSelfAdjoint_term i

/-- The commutator of the Hamiltonian with the charge of a positive side is the sum of the
currents. -/
theorem sum_cutCurrent (u : V → ℤ) : ∑ i, d.cutCurrent u i =
    Complex.I • (d.hamiltonian * d.chargeOn (posCut u) - d.chargeOn (posCut u) * d.hamiltonian) := by
  simp only [cutCurrent, hamiltonian, ← smul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum]

/-- The averaged evolution of a current by the terms of a ball. -/
noncomputable def localCurrent (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (i : ι) : A :=
  ballSmearing d.G W d.S d.h (d.anchor i) r (d.cutCurrent u i)

omit [Fintype V] in
/-- The commutator of the Hamiltonian with a local element is supported in a set containing its
support and the balls of the centres of the terms that meet it. -/
theorem commutator_hamiltonian_mem {T T' : Finset V} {b : A} (hb : b ∈ d.P T) (hT : T ⊆ T')
    (h : ∀ a, ¬ Disjoint (d.G.ball a d.range) T → d.G.ball a d.range ⊆ T') :
    d.hamiltonian * b - b * d.hamiltonian ∈ d.P T' := by
  rw [hamiltonian, sum_mul, mul_sum, ← sum_sub_distrib]
  refine _root_.sum_mem fun i _ => ?_
  by_cases hi : Disjoint (d.G.ball (d.anchor i) d.range) T
  · rw [(d.charged.commute (hi.mono_left (d.subset_ball i)) _ (d.term_mem i) _ hb).eq, sub_self]
    exact zero_mem _
  · exact d.charged.mono (union_subset ((d.subset_ball i).trans (h _ hi)) hT)
      (d.charged.commutator_mem (d.term_mem i) hb)

/-- The local currents are self-adjoint. -/
theorem isSelfAdjoint_localCurrent (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (i : ι) :
    IsSelfAdjoint (d.localCurrent W r u i) :=
  isSelfAdjoint_smearedEvolution W (isSelfAdjoint_sum _ fun j _ => d.isSelfAdjoint_term j)
    (d.isSelfAdjoint_cutCurrent u i)

/-- The sum of the local currents centred in a set. -/
noncomputable def currentSum (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (Z : Finset V) : A :=
  ∑ i ∈ univ.filter (fun i => d.anchor i ∈ Z), d.localCurrent W r u i

/-- A charge less the local currents centred in a set. -/
noncomputable def generator (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (T Z : Finset V) : A :=
  d.chargeOn T - d.currentSum W r u Z

/-- Sums of local currents are self-adjoint. -/
theorem isSelfAdjoint_currentSum (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (Z : Finset V) :
    IsSelfAdjoint (d.currentSum W r u Z) :=
  isSelfAdjoint_sum _ fun i _ => d.isSelfAdjoint_localCurrent W r u i

/-- Generators are self-adjoint. -/
theorem isSelfAdjoint_generator (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (T Z : Finset V) :
    IsSelfAdjoint (d.generator W r u T Z) :=
  (d.isSelfAdjoint_chargeOn T).sub (d.isSelfAdjoint_currentSum W r u Z)

/-- A generator splits along subsets. -/
theorem generator_sdiff (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) {T T' Z Z' : Finset V} (hT : T' ⊆ T)
    (hZ : Z' ⊆ Z) :
    d.generator W r u T' Z' + d.generator W r u (T \ T') (Z \ Z') = d.generator W r u T Z := by
  classical
  have h1 : d.chargeOn (T \ T') + d.chargeOn T' = d.chargeOn T := sum_sdiff hT
  have h2 : d.currentSum W r u (Z \ Z') + d.currentSum W r u Z' = d.currentSum W r u Z := by
    rw [currentSum, currentSum, currentSum, ← sum_union]
    · congr 1; ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (·.1) fun h => hZ h, fun h =>
        (em (d.anchor i ∈ Z')).elim Or.inr fun h' => .inl ⟨h, h'⟩⟩
    · rw [disjoint_filter]
      exact fun i _ hi => (Finset.mem_sdiff.1 hi).2
  simp only [generator]
  rw [← h1, ← h2]
  abel

/-- Sums of local currents over disjoint sets add. -/
theorem currentSum_union (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) {Z Z' : Finset V} (h : Disjoint Z Z') :
    d.currentSum W r u (Z ∪ Z') = d.currentSum W r u Z + d.currentSum W r u Z' := by
  classical
  rw [currentSum, currentSum, currentSum, ← sum_union]
  · congr 1; ext i; simp
  · rw [disjoint_filter]
    exact fun i _ hi => disjoint_left.1 h hi

/-- Generators over disjoint sets add. -/
theorem generator_union (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) {T T' Z Z' : Finset V}
    (hT : Disjoint T T') (hZ : Disjoint Z Z') :
    d.generator W r u (T ∪ T') (Z ∪ Z') =
      d.generator W r u T Z + d.generator W r u T' Z' := by
  simp only [generator, chargeOn, sum_union hT, d.currentSum_union W r u hZ]
  abel

/-- A sum of local currents splits along a subset. -/
theorem currentSum_sdiff (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) {Z Z' : Finset V} (h : Z' ⊆ Z) :
    d.currentSum W r u (Z \ Z') + d.currentSum W r u Z' = d.currentSum W r u Z := by
  rw [← d.currentSum_union W r u sdiff_disjoint, sdiff_union_of_subset h]

variable {W : ℝ → ℝ} (hW : Integrable W) {L r : ℕ} (hr : d.range ≤ r) {u : V → ℤ}
  (hu : IsCut d.G L u)

include hW in
include hr in
/-- A local current is supported in its ball. -/
theorem localCurrent_mem (i : ι) : d.localCurrent W r u i ∈ d.P (d.G.ball (d.anchor i) r) :=
  ballSmearing_mem d.G d.charged.toIsCommutingNet hW d.term_mem d.isSelfAdjoint_term
    (d.charged.mono ((d.subset_ball i).trans (d.G.ball_mono _ hr)) (d.cutCurrent_mem u i))

include hu in
/-- A local current away from both boundaries vanishes. -/
theorem localCurrent_eq_zero {i : ι} (hn : d.anchor i ∉ nearCut u (3 * d.range))
    (hf : d.anchor i ∉ farCut L u (3 * d.range)) : d.localCurrent W r u i = 0 := by
  simp [localCurrent, ballSmearing, smearedEvolution, heisenberg, d.cutCurrent_eq_zero hu hn hf]

include hW hr hu

/-- A sum of local currents is supported in a set containing the balls of its centres near the
boundaries. -/
theorem currentSum_mem {Z T : Finset V}
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) → d.G.ball a r ⊆ T) :
    d.currentSum W r u Z ∈ d.P T := by
  refine _root_.sum_mem fun i hi => ?_
  by_cases hb : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · exact d.charged.mono (h _ (Finset.mem_filter.1 hi).2 hb) (d.localCurrent_mem hW hr i)
  · simp only [mem_union, not_or] at hb
    rw [d.localCurrent_eq_zero hu hb.1 hb.2]
    exact zero_mem _

/-- A sum of local currents commutes with what every ball of its centres near the boundaries
avoids. -/
theorem commute_currentSum {Z T : Finset V} {b : A} (hb : b ∈ d.P T)
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) →
      Disjoint (d.G.ball a r) T) : Commute (d.currentSum W r u Z) b := by
  refine Commute.sum_left _ _ _ fun i hi => ?_
  by_cases hn : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · exact d.charged.commute (h _ (Finset.mem_filter.1 hi).2 hn) _ (d.localCurrent_mem hW hr i) b hb
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2]
    exact Commute.zero_left b

/-- A sum of local currents commutes with a charge whose set contains or avoids every ball of its
centres near the boundaries. -/
theorem commute_chargeOn_currentSum {Z T : Finset V}
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) →
      d.G.ball a r ⊆ T ∨ Disjoint (d.G.ball a r) T) :
    Commute (d.chargeOn T) (d.currentSum W r u Z) := by
  refine Commute.sum_right _ _ _ fun i hi => ?_
  by_cases hn : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · exact d.commute_chargeOn (d.localCurrent_mem hW hr i) (h _ (Finset.mem_filter.1 hi).2 hn)
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2]
    exact Commute.zero_right _

/-- The commutator of a sum of local currents with a local element is supported in a set containing
its support and the balls of the centres near the boundaries that meet it. -/
theorem commutator_currentSum_mem {Z T T' : Finset V} {b : A} (hb : b ∈ d.P T) (hT : T ⊆ T')
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) →
      ¬ Disjoint (d.G.ball a r) T → d.G.ball a r ⊆ T') :
    d.currentSum W r u Z * b - b * d.currentSum W r u Z ∈ d.P T' := by
  rw [currentSum, sum_mul, mul_sum, ← sum_sub_distrib]
  refine _root_.sum_mem fun i hi => ?_
  by_cases hn : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · by_cases hd : Disjoint (d.G.ball (d.anchor i) r) T
    · rw [(d.charged.commute hd _ (d.localCurrent_mem hW hr i) _ hb).eq, sub_self]
      exact zero_mem _
    · exact d.charged.mono (union_subset (h _ (Finset.mem_filter.1 hi).2 hn hd) hT)
        (d.charged.commutator_mem (d.localCurrent_mem hW hr i) hb)
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2, zero_mul, mul_zero, sub_self]
    exact zero_mem _

/-- The commutator of a charge with a sum of local currents is supported in a set containing the
balls of the centres near the boundaries that straddle the set of the charge. -/
theorem commutator_chargeOn_currentSum_mem {Z T T' : Finset V}
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) →
      (d.G.ball a r ⊆ T ∨ Disjoint (d.G.ball a r) T) ∨ d.G.ball a r ⊆ T') :
    d.chargeOn T * d.currentSum W r u Z - d.currentSum W r u Z * d.chargeOn T ∈ d.P T' := by
  rw [currentSum, mul_sum, sum_mul, ← sum_sub_distrib]
  refine _root_.sum_mem fun i hi => ?_
  by_cases hn : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · rcases h _ (Finset.mem_filter.1 hi).2 hn with hd | hd
    · rw [(d.commute_chargeOn (d.localCurrent_mem hW hr i) hd).eq, sub_self]
      exact zero_mem _
    · exact d.charged.mono hd (d.commutator_chargeOn_mem (d.localCurrent_mem hW hr i))
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2, zero_mul, mul_zero, sub_self]
    exact zero_mem _

end HallSystem

end LatticeDynamics
