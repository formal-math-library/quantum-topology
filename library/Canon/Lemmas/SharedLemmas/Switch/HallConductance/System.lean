/-
Local terms of a finite lattice system that conserve the on-site charges, and their currents.
-/
import Canon.Lemmas.LatticeDynamics.BallSmearing
import Canon.Lemmas.Quantum.CommutingProjector.Charge
import Canon.Lemmas.Quantum.HallConductance.Cuts
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Quantum.Lattice.KuboHall

/-!
# Currents across cuts, by the boundary current

On a finite set of sites with on-site charges, a term that conserves the charge has a current
through the boundary of every region, `Quantum.Lattice.boundaryCurrent`.  Lattice fermions have the
on-site charges and the algebra of a quantum lattice system but other local algebras, so a term is
an operator of all the sites, and its support is read in a second net of local algebras, whose
elements are fixed by the action of the charges.

* `SharedLemmas.ChargedTerms`: such terms.
* `SharedLemmas.ChargedTerms.boundaryCurrent_part`: the current through the boundary of a half.
* `SharedLemmas.ChargedTerms.localCurrent`, `currentSum`: averaged currents.
* `SharedLemmas.ChargedTerms.generator`: a charge less local currents.
* `SharedLemmas.fluxUnitary`: the exponential `exp (2 π i X)`.
-/

open Finset MeasureTheory LatticeDynamics Quantum.Lattice

namespace SharedLemmas

section Flux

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
theorem fluxUnitary_mem {P : Finset V → StarSubalgebra ℂ A} (hP : IsCommutingNet P)
    {S : Finset V} {X : A} (hX : X ∈ P S) : fluxUnitary X ∈ P S := by
  rw [fluxUnitary_eq_exp]
  exact hP.exp_mem (SMulMemClass.smul_mem _ hX)

/-- The commutator of two local elements is supported in the union. -/
theorem commutator_mem [DecidableEq V] {P : Finset V → StarSubalgebra ℂ A}
    (hP : IsCommutingNet P) {S T : Finset V} {a b : A} (ha : a ∈ P S) (hb : b ∈ P T) :
    a * b - b * a ∈ P (S ∪ T) :=
  sub_mem (mul_mem (hP.mono subset_union_left ha) (hP.mono subset_union_right hb))
    (mul_mem (hP.mono subset_union_right hb) (hP.mono subset_union_left ha))

/-- An element that every rotation by a charge fixes commutes with the charge. -/
theorem commute_of_exp_conj {q a : A} (h : ∀ φ : ℝ, NormedSpace.exp ((Complex.I * φ) • q) * a *
    NormedSpace.exp (-((Complex.I * φ) • q)) = a) (hq : IsSelfAdjoint q) : Commute q a := by
  have h1 := hasDerivAt_heisenberg hq (hasDerivAt_const 0 a)
  have h2 : HasDerivAt (fun r => heisenberg q r a) (0 : A) 0 :=
    (hasDerivAt_const 0 a).congr_of_eventuallyEq (.of_forall fun r => h r)
  have h3 := h1.unique h2
  rw [heisenberg_zero_time, add_zero, smul_eq_zero_iff_right Complex.I_ne_zero] at h3
  exact sub_eq_zero.1 h3

end Flux

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → ℕ} {A : Type*} [CStarAlgebra A]
  {emb : ∀ X : Finset V, VolumeOp D X →⋆ₐ[ℂ] A}

/-- Local terms of bounded range that conserve the on-site charges `ν` of a finite lattice system.
The terms are operators of all the sites. -/
structure ChargedTerms (hι : IsQuasiLocalAlgebra D emb) (ν : ∀ x, VolumeOp D {x})
    (κ : Type*) where
  /-- The geometry of the sites. -/
  G : SiteGeometry V
  /-- The action of the charges. -/
  action : ℝ → (A ≃⋆ₐ[ℂ] A)
  isChargeAction : IsChargeAction hι ν action
  /-- The algebras of the conserving elements at sets of sites. -/
  P : Finset V → StarSubalgebra ℂ A
  isCommutingNet : IsCommutingNet P
  action_apply : ∀ S, ∀ a ∈ P S, ∀ φ, action φ a = a
  charge_mem : ∀ x, emb {x} (ν x) ∈ P {x}
  /-- The supports of the terms. -/
  S : κ → Finset V
  /-- The centres of the terms. -/
  anchor : κ → V
  /-- The terms. -/
  term : κ → VolumeOp D univ
  /-- The range. -/
  range : ℕ
  subset_ball : ∀ i, S i ⊆ G.ball (anchor i) range
  term_mem : ∀ i, emb univ (term i) ∈ P (S i)
  isSelfAdjoint_term : ∀ i, IsSelfAdjoint (term i)

namespace ChargedTerms

variable {hι : IsQuasiLocalAlgebra D emb} {ν : ∀ x, VolumeOp D {x}} {κ : Type*}
  (d : ChargedTerms hι ν κ)

/-- The element of a term. -/
noncomputable def op (i : κ) : A := emb univ (d.term i)

/-- A term as an interaction with one term, at the set of all the sites. -/
noncomputable def part (i : κ) : ∀ X : Finset V, VolumeOp D X := Pi.single univ (d.term i)

/-- The elements of the terms are self-adjoint. -/
theorem isSelfAdjoint_op (i : κ) : IsSelfAdjoint (d.op i) := (d.isSelfAdjoint_term i).map (emb univ)

/-- The element of a term is supported where the term is. -/
theorem op_mem (i : κ) : d.op i ∈ d.P (d.S i) := d.term_mem i

/-- The charge of a set is supported in it. -/
theorem regionCharge_mem {T T' : Finset V} (h : T ⊆ T') : regionCharge hι ν T ∈ d.P T' :=
  _root_.sum_mem fun x hx => d.isCommutingNet.mono (singleton_subset_iff.2 (h hx)) (d.charge_mem x)

include d in
/-- Charges are self-adjoint. -/
theorem isSelfAdjoint_regionCharge (T : Finset V) : IsSelfAdjoint (regionCharge hι ν T) :=
  isSelfAdjoint_sum T fun x _ => (d.isChargeAction.isSelfAdjoint x).map (emb {x})

/-- On finitely many sites the operators of all the sites are the whole algebra. -/
theorem surjective_emb (hι : IsQuasiLocalAlgebra D emb) : Function.Surjective (emb univ) := by
  intro a
  have h : (⋃ X, Set.range (emb X)) ⊆ (localRange emb univ : Set A) :=
    Set.iUnion_subset fun X => by
      rintro _ ⟨b, rfl⟩
      exact hι.monotone_localRange (subset_univ X) (apply_mem_localRange X b)
  exact ((hι.isLocalNet_localRange.isClosed univ).closure_subset_iff.2 h) (hι.dense a)

/-- Local elements conserve the total charge. -/
theorem commute_regionCharge_univ {S : Finset V} {a : A} (ha : a ∈ d.P S) :
    Commute (regionCharge hι ν univ) a := by
  obtain ⟨b, rfl⟩ := surjective_emb hι a
  exact commute_of_exp_conj (fun φ => (d.isChargeAction.apply_local φ univ b).symm.trans
    (d.action_apply S _ ha φ)) (d.isSelfAdjoint_regionCharge univ)

/-- A charge commutes with an element supported inside or outside its set. -/
theorem commute_regionCharge {S T : Finset V} {a : A} (ha : a ∈ d.P S)
    (hT : S ⊆ T ∨ Disjoint S T) : Commute (regionCharge hι ν T) a := by
  rcases hT with hT | hT
  · have h : regionCharge hι ν (univ \ T) + regionCharge hι ν T = regionCharge hι ν univ :=
      sum_sdiff (subset_univ T)
    rw [← add_sub_cancel_left (regionCharge hι ν (univ \ T)) (regionCharge hι ν T), h]
    exact (d.commute_regionCharge_univ ha).sub_left (d.isCommutingNet.commute
      (disjoint_sdiff.mono_left hT) a ha _ (d.regionCharge_mem subset_rfl)).symm
  · exact (d.isCommutingNet.commute hT a ha _ (d.regionCharge_mem subset_rfl)).symm

omit [Fintype V] in
/-- The charges of two sets commute. -/
theorem commute_regionCharge_regionCharge (T T' : Finset V) :
    Commute (regionCharge hι ν T) (regionCharge hι ν T') := by
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ?_
  rcases eq_or_ne x y with rfl | h
  · exact Commute.refl _
  · exact hι.commute_apply (by simpa using h) _ _

/-- The commutator of a charge with a local element has the same support. -/
theorem commutator_regionCharge_mem {S T : Finset V} {a : A} (ha : a ∈ d.P S) :
    regionCharge hι ν T * a - a * regionCharge hι ν T ∈ d.P S := by
  have h : regionCharge hι ν T = regionCharge hι ν (T ∩ S) + regionCharge hι ν (T \ S) :=
    (sum_inter_add_sum_sdiff T S _).symm
  have hc : Commute (regionCharge hι ν (T \ S)) a := d.commute_regionCharge ha (.inr disjoint_sdiff)
  have hm := d.regionCharge_mem (T := T ∩ S) inter_subset_right
  rw [h, add_mul, mul_add, hc.eq, add_sub_add_right_eq_sub]
  exact sub_mem (mul_mem hm ha) (mul_mem ha hm)

include d in
/-- The flux unitary of a charge is the identity. -/
theorem fluxUnitary_regionCharge (T : Finset V) : fluxUnitary (regionCharge hι ν T) = 1 := by
  induction T using Finset.induction with
  | empty => simp [regionCharge, fluxUnitary_eq_exp]
  | insert x T hx ih =>
    have hc : Commute (emb {x} (ν x)) (regionCharge hι ν T) := by
      simpa [regionCharge] using commute_regionCharge_regionCharge (hι := hι) (ν := ν) {x} T
    have hone : fluxUnitary (emb {x} (ν x)) = 1 := by
      rw [fluxUnitary_eq_exp, ← CommutingProjector.exp_two_pi_eq_one
        ((d.isChargeAction.isSelfAdjoint x).map (emb {x})) fun z hz =>
          d.isChargeAction.spectrum_int x z (AlgHom.spectrum_apply_subset (emb {x}) (ν x) hz)]
      congr 2
      push_cast
      ring
    rw [regionCharge, sum_insert hx]
    exact (fluxUnitary_add hc).trans (by rw [ih, hone, one_mul])

include d in
/-- Adding a commuting charge does not change a flux unitary. -/
theorem fluxUnitary_add_regionCharge {X : A} {T : Finset V}
    (h : Commute X (regionCharge hι ν T)) :
    fluxUnitary (X + regionCharge hι ν T) = fluxUnitary X := by
  rw [fluxUnitary_add h, d.fluxUnitary_regionCharge, mul_one]

/-- The current of a term through the boundary of the positive side of a cut is its commutator with
the charge of that side. -/
theorem boundaryCurrent_part (u : V → ℤ) (i : κ) :
    boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ = Complex.I •
      (d.op i * regionCharge hι ν (posCut u) - regionCharge hι ν (posCut u) * d.op i) := by
  have h : ∀ inst : DecidablePred fun x => x ∈ {x | 0 ≤ u x},
      @Finset.filter V (fun x => x ∈ {x | 0 ≤ u x}) inst univ = posCut u := fun inst => by
    ext x
    simp [posCut]
  rw [boundaryCurrent, h, part, Pi.single_eq_same, op]

/-- The current of a term is supported where the term is. -/
theorem boundaryCurrent_mem (u : V → ℤ) (i : κ) :
    boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ ∈ d.P (d.S i) := by
  rw [boundaryCurrent_part, ← neg_sub, smul_neg]
  exact neg_mem (SMulMemClass.smul_mem _ (d.commutator_regionCharge_mem (d.op_mem i)))

/-- The currents are self-adjoint. -/
theorem isSelfAdjoint_boundaryCurrent (u : V → ℤ) (i : κ) :
    IsSelfAdjoint (boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ) := by
  rw [isSelfAdjoint_iff, boundaryCurrent_part, star_smul, star_sub, star_mul, star_mul,
    (d.isSelfAdjoint_op i).star_eq, (d.isSelfAdjoint_regionCharge _).star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- The current of a term away from both boundaries vanishes. -/
theorem boundaryCurrent_eq_zero {L : ℕ} {u : V → ℤ} (hu : IsCut d.G L u) {i : κ}
    (hn : d.anchor i ∉ nearCut u (3 * d.range)) (hf : d.anchor i ∉ farCut L u (3 * d.range)) :
    boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ = 0 := by
  have hc : Commute (regionCharge hι ν (posCut u)) (d.op i) := by
    refine d.commute_regionCharge (d.op_mem i) ?_
    rcases hu.ball_dichotomy hn hf with h | h
    · exact .inl ((d.subset_ball i).trans h)
    · exact .inr (h.mono_left (d.subset_ball i))
  rw [boundaryCurrent_part, hc.eq, sub_self, smul_zero]

variable [Fintype κ]

/-- The interaction of all the terms. -/
noncomputable def interaction : ∀ X : Finset V, VolumeOp D X := ∑ i, d.part i

/-- The Hamiltonian is the sum of the terms. -/
theorem emb_volumeHamiltonian :
    emb univ (volumeHamiltonian d.interaction univ) = ∑ i, d.op i := by
  rw [interaction, volumeHamiltonian, map_sum, sum_eq_single ⟨univ, mem_powerset_self _⟩]
  · rw [hι.apply_includeOp, Finset.sum_apply, map_sum]
    exact sum_congr rfl fun i _ => by rw [part, Pi.single_eq_same, op]
  · intro X _ hX
    rw [hι.apply_includeOp, Finset.sum_apply, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [part, Pi.single_eq_of_ne fun h => hX (Subtype.ext h), map_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The Hamiltonian is self-adjoint. -/
theorem isSelfAdjoint_volumeHamiltonian :
    IsSelfAdjoint (emb univ (volumeHamiltonian d.interaction univ)) := by
  rw [d.emb_volumeHamiltonian]
  exact isSelfAdjoint_sum _ fun i _ => d.isSelfAdjoint_op i

/-- The commutator of the Hamiltonian with the charge of a positive side is the sum of the
currents. -/
theorem sum_boundaryCurrent (u : V → ℤ) :
    ∑ i, boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ = Complex.I •
      (emb univ (volumeHamiltonian d.interaction univ) * regionCharge hι ν (posCut u) -
        regionCharge hι ν (posCut u) * emb univ (volumeHamiltonian d.interaction univ)) := by
  simp only [boundaryCurrent_part, emb_volumeHamiltonian, ← smul_sum, sum_sub_distrib, ← sum_mul,
    ← mul_sum]

/-- The averaged evolution of a current by the terms of a ball. -/
noncomputable def localCurrent (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (i : κ) : A :=
  ballSmearing d.G W d.S d.op (d.anchor i) r (boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ)

/-- The commutator of the Hamiltonian with a local element is supported in a set containing its
support and the balls of the centres of the terms that meet it. -/
theorem commutator_hamiltonian_mem {T T' : Finset V} {b : A} (hb : b ∈ d.P T) (hT : T ⊆ T')
    (h : ∀ a, ¬ Disjoint (d.G.ball a d.range) T → d.G.ball a d.range ⊆ T') :
    emb univ (volumeHamiltonian d.interaction univ) * b -
      b * emb univ (volumeHamiltonian d.interaction univ) ∈ d.P T' := by
  rw [emb_volumeHamiltonian, sum_mul, mul_sum, ← sum_sub_distrib]
  refine _root_.sum_mem fun i _ => ?_
  by_cases hi : Disjoint (d.G.ball (d.anchor i) d.range) T
  · rw [(d.isCommutingNet.commute (hi.mono_left (d.subset_ball i)) _ (d.op_mem i) _ hb).eq,
      sub_self]
    exact zero_mem _
  · exact d.isCommutingNet.mono (union_subset ((d.subset_ball i).trans (h _ hi)) hT)
      (commutator_mem d.isCommutingNet (d.op_mem i) hb)

/-- The local currents are self-adjoint. -/
theorem isSelfAdjoint_localCurrent (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (i : κ) :
    IsSelfAdjoint (d.localCurrent W r u i) :=
  isSelfAdjoint_smearedEvolution W (isSelfAdjoint_sum _ fun j _ => d.isSelfAdjoint_op j)
    (d.isSelfAdjoint_boundaryCurrent u i)

/-- The sum of the local currents centred in a set. -/
noncomputable def currentSum (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (Z : Finset V) : A :=
  ∑ i ∈ univ.filter (fun i => d.anchor i ∈ Z), d.localCurrent W r u i

/-- A charge less the local currents centred in a set. -/
noncomputable def generator (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (T Z : Finset V) : A :=
  regionCharge hι ν T - d.currentSum W r u Z

/-- Sums of local currents are self-adjoint. -/
theorem isSelfAdjoint_currentSum (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (Z : Finset V) :
    IsSelfAdjoint (d.currentSum W r u Z) :=
  isSelfAdjoint_sum _ fun i _ => d.isSelfAdjoint_localCurrent W r u i

/-- Generators are self-adjoint. -/
theorem isSelfAdjoint_generator (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) (T Z : Finset V) :
    IsSelfAdjoint (d.generator W r u T Z) :=
  (d.isSelfAdjoint_regionCharge T).sub (d.isSelfAdjoint_currentSum W r u Z)

/-- A generator splits along subsets. -/
theorem generator_sdiff (W : ℝ → ℝ) (r : ℕ) (u : V → ℤ) {T T' Z Z' : Finset V} (hT : T' ⊆ T)
    (hZ : Z' ⊆ Z) :
    d.generator W r u T' Z' + d.generator W r u (T \ T') (Z \ Z') = d.generator W r u T Z := by
  classical
  have h1 : regionCharge hι ν (T \ T') + regionCharge hι ν T' = regionCharge hι ν T := sum_sdiff hT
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
  simp only [generator, regionCharge, sum_union hT, d.currentSum_union W r u hZ]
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
theorem localCurrent_mem (i : κ) : d.localCurrent W r u i ∈ d.P (d.G.ball (d.anchor i) r) :=
  ballSmearing_mem d.G d.isCommutingNet hW d.op_mem d.isSelfAdjoint_op
    (d.isCommutingNet.mono ((d.subset_ball i).trans (d.G.ball_mono _ hr))
      (d.boundaryCurrent_mem u i))

include hu in
/-- A local current away from both boundaries vanishes. -/
theorem localCurrent_eq_zero {i : κ} (hn : d.anchor i ∉ nearCut u (3 * d.range))
    (hf : d.anchor i ∉ farCut L u (3 * d.range)) : d.localCurrent W r u i = 0 := by
  simp [localCurrent, ballSmearing, smearedEvolution, heisenberg,
    d.boundaryCurrent_eq_zero hu hn hf]

include hW hr hu

/-- A sum of local currents is supported in a set containing the balls of its centres near the
boundaries. -/
theorem currentSum_mem {Z T : Finset V}
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) → d.G.ball a r ⊆ T) :
    d.currentSum W r u Z ∈ d.P T := by
  refine _root_.sum_mem fun i hi => ?_
  by_cases hb : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · exact d.isCommutingNet.mono (h _ (Finset.mem_filter.1 hi).2 hb) (d.localCurrent_mem hW hr i)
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
  · exact d.isCommutingNet.commute (h _ (Finset.mem_filter.1 hi).2 hn) _
      (d.localCurrent_mem hW hr i) b hb
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2]
    exact Commute.zero_left b

/-- A sum of local currents commutes with a charge whose set contains or avoids every ball of its
centres near the boundaries. -/
theorem commute_regionCharge_currentSum {Z T : Finset V}
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) →
      d.G.ball a r ⊆ T ∨ Disjoint (d.G.ball a r) T) :
    Commute (regionCharge hι ν T) (d.currentSum W r u Z) := by
  refine Commute.sum_right _ _ _ fun i hi => ?_
  by_cases hn : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · exact d.commute_regionCharge (d.localCurrent_mem hW hr i) (h _ (Finset.mem_filter.1 hi).2 hn)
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
    · rw [(d.isCommutingNet.commute hd _ (d.localCurrent_mem hW hr i) _ hb).eq, sub_self]
      exact zero_mem _
    · exact d.isCommutingNet.mono (union_subset (h _ (Finset.mem_filter.1 hi).2 hn hd) hT)
        (commutator_mem d.isCommutingNet (d.localCurrent_mem hW hr i) hb)
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2, zero_mul, mul_zero, sub_self]
    exact zero_mem _

/-- The commutator of a charge with a sum of local currents is supported in a set containing the
balls of the centres near the boundaries that straddle the set of the charge. -/
theorem commutator_regionCharge_currentSum_mem {Z T T' : Finset V}
    (h : ∀ a ∈ Z, a ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range) →
      (d.G.ball a r ⊆ T ∨ Disjoint (d.G.ball a r) T) ∨ d.G.ball a r ⊆ T') :
    regionCharge hι ν T * d.currentSum W r u Z - d.currentSum W r u Z * regionCharge hι ν T ∈
      d.P T' := by
  rw [currentSum, mul_sum, sum_mul, ← sum_sub_distrib]
  refine _root_.sum_mem fun i hi => ?_
  by_cases hn : d.anchor i ∈ nearCut u (3 * d.range) ∪ farCut L u (3 * d.range)
  · rcases h _ (Finset.mem_filter.1 hi).2 hn with hd | hd
    · rw [(d.commute_regionCharge (d.localCurrent_mem hW hr i) hd).eq, sub_self]
      exact zero_mem _
    · exact d.isCommutingNet.mono hd (d.commutator_regionCharge_mem (d.localCurrent_mem hW hr i))
  · simp only [mem_union, not_or] at hn
    rw [d.localCurrent_eq_zero hu hn.1 hn.2, zero_mul, mul_zero, sub_self]
    exact zero_mem _

end ChargedTerms

end SharedLemmas
