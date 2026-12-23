/-
The loop parts of the pairing of an exponential over the rings.
-/
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogLoops
import Canon.Lemmas.SkeinStructure.LoopExpansion.Pairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairingMatchings
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairingMatchings.Product

/-!
# The loop parts of a paired exponential

The excess of a diagram over the rings and the distinguished colour is its number of vertices
less its number of legs at that colour.  It adds under products, and pairing the rings keeps it,
so a part with `ℓ` loops only sees the excess `2 ℓ - 2`.  Hence in the pairing of `exp (S + Y + Z)`,
where `S` has excess at least `0`, `Y` at least `1` and `Z` at least `2 ℓ - 1`, only `exp S` times
the first `2 ℓ - 1` powers of `Y` are left, and a series at the distinguished colour only adds
its own loop parts.

## Main definitions

* `SkeinStructure.LoopExpansion.excessPart k m v`: the diagrams of excess at least `v`.
* `SkeinStructure.LoopExpansion.pairedLoop ℓ a N d`: the loop part of the pairing in a degree.

## Main results

* `SkeinStructure.LoopExpansion.pairedLoop_exp`: the finitely many terms that are left.
* `SkeinStructure.LoopExpansion.loopComponent_ringPairing_union`: the distinguished colour.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.GaussianParts

/-- The rings and the distinguished colour as plain colours. -/
instance fact_ringKinds_asterisk {m : ℕ} :
    Fact (∀ s, ringKinds m SiteKind.asterisk SiteKind.asterisk s = SiteKind.interval ∨
      ringKinds m SiteKind.asterisk SiteKind.asterisk s = SiteKind.asterisk) :=
  ⟨fun s => by cases s <;> exact Or.inr rfl⟩

section excess

variable (k : Type*) [CommRing k] (m : ℕ)

/-- Two diagrams with plain colours commute. -/
theorem ringKinds_mul_comm
    (x y : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) : x * y = y * x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, mul_zero]
  | hadd a b ha hb => rw [add_mul, mul_add, ha, hb]
  | hsmul r a ha => rw [smul_mul_assoc, mul_smul_comm, ha]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [zero_mul, mul_zero]
    | hadd a b ha hb => rw [add_mul, mul_add, ha, hb]
    | hsmul r a ha => rw [smul_mul_assoc, mul_smul_comm, ha]
    | hof E =>
      rw [of_mul_of, of_mul_of]
      refine (TangleSpace.of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L,
        Diagram.sum_comm D.graph E.graph, fun t => SameLegs.congr rfl
          (legs_sumComm (D.legs t) (E.legs t))
          (SameLegs.append_comm (c := ringKinds m SiteKind.asterisk SiteKind.asterisk t)
            (by cases t <;> exact fun e => by cases e) _ _)⟩).symm

/-- The combinations of diagrams with at least `v` more vertices than legs at the distinguished
colour. -/
def excessPart (v : ℕ) :
    Submodule k (TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :=
  Submodule.span k {x | ∃ D : TangleDiagram (Option (Fin m)),
    D.numLegs none + v ≤ Fintype.card D.V ∧
      x = of k (ringKinds m SiteKind.asterisk SiteKind.asterisk) D}

variable {k m}

/-- Less excess is weaker. -/
theorem excessPart_anti {v w : ℕ} (h : v ≤ w) : excessPart k m w ≤ excessPart k m v :=
  Submodule.span_mono fun _ ⟨D, hD, hx⟩ => ⟨D, by omega, hx⟩

/-- The excess adds under products. -/
theorem mul_mem_excessPart {v w : ℕ}
    {x y : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)}
    (hx : x ∈ excessPart k m v) (hy : y ∈ excessPart k m w) :
    x * y ∈ excessPart k m (v + w) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | mem y hy =>
      obtain ⟨E, hE, rfl⟩ := hy
      refine Submodule.subset_span ⟨D.stack E, ?_, of_mul_of ..⟩
      rw [numLegs_stack]
      change _ ≤ Fintype.card (D.V ⊕ E.V)
      rw [Fintype.card_sum]
      omega

/-- The empty diagram has excess zero. -/
theorem one_mem_excessPart :
    (1 : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) ∈ excessPart k m 0 :=
  Submodule.subset_span ⟨TangleDiagram.empty _, by simp [TangleDiagram.numLegs,
    TangleDiagram.empty], stack_one_def ..⟩

variable (k m) in
/-- The series all of whose terms have excess at least `v`. -/
def excessSeries (v : ℕ) : Submodule k
    (GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))) where
  carrier := {x | ∀ e, GradedCompletion.component _ e x ∈ excessPart k m v}
  add_mem' hx hy e := by rw [map_add]; exact add_mem (hx e) (hy e)
  zero_mem' e := by rw [map_zero]; exact zero_mem _
  smul_mem' r x hx e := by rw [map_smul]; exact Submodule.smul_mem _ r (hx e)

/-- Less excess is weaker. -/
theorem excessSeries_anti {v w : ℕ} (h : v ≤ w) : excessSeries k m w ≤ excessSeries k m v :=
  fun _ hx e => excessPart_anti h (hx e)

/-- The excess of series adds under products. -/
theorem mul_mem_excessSeries {v w : ℕ}
    {x y : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hx : x ∈ excessSeries k m v) (hy : y ∈ excessSeries k m w) :
    x * y ∈ excessSeries k m (v + w) := fun e => by
  rw [GradedCompletion.component_mul]
  exact Submodule.sum_mem _ fun p _ => mul_mem_excessPart (hx p.1) (hy p.2)

/-- The excess of a power. -/
theorem pow_mem_excessSeries {v : ℕ}
    {x : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hx : x ∈ excessSeries k m v) (n : ℕ) : x ^ n ∈ excessSeries k m (n * v) := by
  induction n with
  | zero =>
    intro e
    rw [zero_mul, pow_zero, GradedCompletion.component_one]
    split_ifs
    · exact one_mem_excessPart
    · exact zero_mem _
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_excessSeries ih hx

/-- Powers of two series that differ by excess `v` differ by excess `v`. -/
theorem pow_sub_pow_mem_excessSeries {v : ℕ}
    {x y : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hx : x ∈ excessSeries k m 0) (hy : y ∈ excessSeries k m 0)
    (h : x - y ∈ excessSeries k m v) (n : ℕ) : x ^ n - y ^ n ∈ excessSeries k m v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact zero_mem _
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [e]
    refine add_mem ?_ ?_
    · have h1 := mul_mem_excessSeries (pow_mem_excessSeries hx n) h
      rwa [mul_zero, zero_add] at h1
    · have h2 := mul_mem_excessSeries ih hy
      rwa [add_zero] at h2

variable [Algebra ℚ k]

/-- The exponential of a series of excess zero. -/
theorem exp_mem_excessSeries
    {x : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hx : x ∈ excessSeries k m 0) : GradedCompletion.exp x ∈ excessSeries k m 0 := fun e => by
  rw [GradedCompletion.component_exp]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _
    (excessPart_anti (Nat.zero_le _) (pow_mem_excessSeries hx n e))

/-- The exponential of a series of excess one, up to excess `v`. -/
theorem exp_sub_sum_mem_excessSeries {v : ℕ}
    {y z : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hy0 : GradedCompletion.component _ 0 y = 0) (hy : y ∈ excessSeries k m 1)
    (hz : z ∈ excessSeries k m v) :
    GradedCompletion.exp (y + z) - ∑ j ∈ Finset.range v,
      algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • y ^ j ∈ excessSeries k m v := fun e => by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [Finset.range_zero, Finset.sum_empty, sub_zero]
    exact exp_mem_excessSeries
      (add_mem (excessSeries_anti (Nat.zero_le _) hy) hz) e
  have hyz : y + z ∈ excessSeries k m 1 := add_mem hy (excessSeries_anti hv hz)
  have hzero : ∀ n, e < n → GradedCompletion.component _ e (y ^ n) = 0 := fun n hn =>
    GradedCompletion.coeff_pow_eq_zero_of_lt
      (GradedCompletion.constantCoeff_coe_of_component_zero hy0) hn
  have hdiff : ∀ n, GradedCompletion.component _ e ((y + z) ^ n) -
      GradedCompletion.component _ e (y ^ n) ∈ excessPart k m v := fun n => by
    rw [← map_sub]
    exact pow_sub_pow_mem_excessSeries (excessSeries_anti (Nat.zero_le _) hyz)
      (excessSeries_anti (Nat.zero_le _) hy) (by rwa [add_sub_cancel_left]) n e
  rw [map_sub, GradedCompletion.component_exp, map_sum]
  simp only [map_smul]
  have hy' : ∑ j ∈ Finset.range v,
      algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • GradedCompletion.component _ e (y ^ j) =
      ∑ j ∈ Finset.range (e + 1), if j < v then
        algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • GradedCompletion.component _ e (y ^ j) else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
      fun j hj hj' => ?_).symm
    rw [hzero j, smul_zero]
    by_contra hle
    exact hj' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.1 hj⟩)
  rw [hy', ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun n _ => ?_
  split_ifs with hn
  · rw [← smul_sub]
    exact Submodule.smul_mem _ _ (hdiff n)
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ (excessPart_anti ?_ (pow_mem_excessSeries hyz n e))
    omega

end excess

section pairing

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- Pairing the rings keeps the excess, so a loop part sees one excess only. -/
theorem loopComponent_pairRings_eq_zero {ℓ v : ℕ} (hv : 2 * ℓ < v + 2) (n : Fin m → ℕ)
    {x : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)}
    (hx : x ∈ excessPart k m v) :
    loopComponent k ℓ (pairRings SiteKind.asterisk (Or.inl rfl) n x) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    by_cases h : ∀ i, D.numLegs (some i) = 2 * n i
    swap
    · rw [pairRings_of_eq_zero n D h, map_zero]
    rw [pairRings_of_eq_sum n D h, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro p hp
    obtain ⟨hfix, -⟩ := (Finset.mem_filter.1 hp).2
    by_cases hP : D.graph.GlueProper p.1
    swap
    · rw [contract_zero_eq_zero _ p.2 hP, map_zero, map_zero, map_zero]
    rw [contract_zero_of_glueProper _ p.2 hP, openClass_cls, openValue]
    split_ifs
    · rw [colouredOpenAlgebra.toOpenLinear_of, loopComponent_of, if_neg]
      intro hdeg
      have hcard : Fintype.card {x // p.1 x = x} = D.numLegs none := by
        rw [Fintype.card_subtype, numLegs_eq_card_site]
        exact congrArg Finset.card (Finset.filter_congr fun x _ => hfix x)
      have h2 : Fintype.card D.V + 2 = Fintype.card {x // p.1 x = x} + 2 * ℓ := hdeg.2
      omega
    · rw [map_zero, map_zero]

/-- The pairing with `n` struts lowers the degree by their number, and sees nothing below it. -/
theorem pairRings_mem_degreePart (n : Fin m → ℕ) {q : ℕ}
    {x : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)}
    (hx : x ∈ degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk) q) :
    pairRings SiteKind.asterisk (Or.inl rfl) n x ∈
        degreePart k (fun _ : Unit => SiteKind.asterisk) (q - ∑ i, n i) ∧
      (q < ∑ i, n i → pairRings SiteKind.asterisk (Or.inl rfl) n x = 0) := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨by rw [map_zero]; exact zero_mem _, fun _ => map_zero _⟩
  | add a b _ _ ha hb =>
    exact ⟨by rw [map_add]; exact add_mem ha.1 hb.1,
      fun h => by rw [map_add, ha.2 h, hb.2 h, add_zero]⟩
  | smul r a _ ha =>
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ r ha.1,
      fun h => by rw [map_smul, ha.2 h, smul_zero]⟩
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    by_cases h : ∀ i, D.numLegs (some i) = 2 * n i
    swap
    · rw [pairRings_of_eq_zero n D h]
      exact ⟨zero_mem _, fun _ => rfl⟩
    have hlegs : Fintype.card D.L = D.numLegs none + 2 * ∑ i, n i := by
      rw [Finset.mul_sum, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := D.site) (t := Finset.univ)
          (fun x _ => Finset.mem_univ _), Fintype.sum_option, numLegs_eq_card_site]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by
        rw [← numLegs_eq_card_site, h i])
    refine ⟨?_, fun hlt => ?_⟩
    · rw [pairRings_of_eq_sum n D h]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p hp => ?_)
      obtain ⟨hfix, -⟩ := (Finset.mem_filter.1 hp).2
      by_cases hP : D.graph.GlueProper p.1
      swap
      · rw [contract_zero_eq_zero _ p.2 hP, map_zero, map_zero]
        exact zero_mem _
      rw [contract_zero_of_glueProper _ p.2 hP, openClass_cls, openValue]
      split_ifs
      · rw [colouredOpenAlgebra.toOpenLinear_of]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        change (Fintype.card D.V + Fintype.card {x // p.1 x = x}) / 2 = _
        rw [Fintype.card_subtype, show (Finset.univ.filter fun x => p.1 x = x) =
          Finset.univ.filter fun x => D.site x = none from
            Finset.filter_congr fun x _ => hfix x, ← numLegs_eq_card_site, ← hD,
          TangleDiagram.degree, hlegs]
        omega
      · rw [map_zero]
        exact zero_mem _
    · rw [TangleDiagram.degree] at hD
      omega

variable (a : Fin m → k) (N : ℕ)

/-- The term of degree `d` of the pairing has that degree. -/
theorem ringPairing_mem_degreePart (d : ℕ)
    (F : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))) :
    ringPairing SiteKind.asterisk (Or.inl rfl) a N d
        (fun e => GradedCompletion.component _ e F) ∈
      degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  rw [ringPairing_apply]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
  have h := (pairRings_mem_degreePart (k := k) n
    (GradedCompletion.component_mem (d + ∑ i, n i) F)).1
  rwa [Nat.add_sub_cancel] at h

/-- The loop part of the pairing of a series in a degree. -/
def pairedLoop (ℓ : ℕ) (d : ℕ) :
    GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) →ₗ[k]
      OpenSpace k :=
  loopComponent k ℓ ∘ₗ ringPairing SiteKind.asterisk (Or.inl rfl) a N d ∘ₗ
    LinearMap.pi fun e => GradedCompletion.component _ e

/-- The value of the loop part of the pairing. -/
theorem pairedLoop_apply (ℓ d : ℕ)
    (F : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))) :
    pairedLoop a N ℓ d F = loopComponent k ℓ
      (ringPairing SiteKind.asterisk (Or.inl rfl) a N d fun e =>
          GradedCompletion.component _ e F) :=
  rfl

/-- Series of too large excess have no such loop part. -/
theorem pairedLoop_eq_zero {ℓ v : ℕ} (hv : 2 * ℓ < v + 2) (d : ℕ)
    {F : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hF : F ∈ excessSeries k m v) : pairedLoop a N ℓ d F = 0 := by
  rw [pairedLoop_apply, ringPairing_apply, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [map_smul, loopComponent_pairRings_eq_zero hv n (hF _), smul_zero]

/-- **The terms of a paired exponential that have `ℓ` loops.** -/
theorem pairedLoop_exp {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {S Y Z : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hS0 : GradedCompletion.component _ 0 S = 0) (hS : S ∈ excessSeries k m 0)
    (hY0 : GradedCompletion.component _ 0 Y = 0) (hY : Y ∈ excessSeries k m 1)
    (hZ0 : GradedCompletion.component _ 0 Z = 0) (hZ : Z ∈ excessSeries k m (2 * ℓ - 1)) (d : ℕ) :
    pairedLoop a N ℓ d (GradedCompletion.exp (S + Y + Z)) =
      ∑ j ∈ Finset.range (2 * ℓ - 1), algebraMap ℚ k ((j.factorial : ℚ)⁻¹) •
        pairedLoop a N ℓ d (GradedCompletion.exp S * Y ^ j) := by
  have hcomm : Commute S (Y + Z) := by
    refine GradedCompletion.ext fun e => ?_
    rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ => ringKinds_mul_comm k m _ _
  rw [add_assoc, GradedCompletion.exp_add hS0 (by rw [map_add, hY0, hZ0, add_zero]) hcomm,
    ← sub_add_cancel (GradedCompletion.exp (Y + Z))
      (∑ j ∈ Finset.range (2 * ℓ - 1), algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • Y ^ j),
    mul_add, map_add, pairedLoop_eq_zero a N (v := 2 * ℓ - 1) (by omega) d, zero_add,
    Finset.mul_sum, map_sum]
  · simp only [mul_smul_comm, map_smul]
  · have h := mul_mem_excessSeries (exp_mem_excessSeries hS)
      (exp_sub_sum_mem_excessSeries hY0 hY hZ)
    rwa [zero_add] at h

/-- The pairing of a series beside one at the distinguished colour. -/
theorem ringPairing_union (C : ℕ → OpenSpace k) (d : ℕ)
    (F : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))) :
    ringPairing SiteKind.asterisk (Or.inl rfl) a N d (fun e => ∑ p ∈ Finset.antidiagonal e,
        TangleSpace.union k (ringKinds m SiteKind.asterisk SiteKind.asterisk) none (Or.inl rfl)
          (C p.1) (GradedCompletion.component _ p.2 F)) =
      ∑ p ∈ Finset.antidiagonal d, C p.1 * ringPairing SiteKind.asterisk (Or.inl rfl) a N p.2
        fun e => GradedCompletion.component _ e F := by
  simp only [ringPairing_apply, Finset.mul_sum, map_sum, pairRings_union, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun n _ => ?_
  set s := ∑ i, n i
  refine ((Finset.sum_subset_zero_on_sdiff
    (s₁ := (Finset.antidiagonal d).map ((Function.Embedding.refl ℕ).prodMap (addRightEmbedding s)))
    ?_ ?_ fun p _ => rfl).symm).trans ((Finset.sum_map ..).trans
      (Finset.sum_congr rfl fun p _ => (Algebra.mul_smul_comm _ _ _).symm))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    have := Finset.mem_antidiagonal.1 hq
    simp only [Finset.mem_antidiagonal, Function.Embedding.coe_prodMap, Prod.map,
      Function.Embedding.refl_apply, addRightEmbedding_apply]
    omega
  · intro p hp
    obtain ⟨hp, hp'⟩ := Finset.mem_sdiff.1 hp
    have hd := Finset.mem_antidiagonal.1 hp
    rw [(pairRings_mem_degreePart (k := k) n (GradedCompletion.component_mem p.2 F)).2, mul_zero,
      smul_zero]
    by_contra hle
    refine hp' (Finset.mem_map.2 ⟨(p.1, p.2 - s), Finset.mem_antidiagonal.2 (by omega), ?_⟩)
    simp only [Function.Embedding.coe_prodMap, Prod.map, Function.Embedding.refl_apply,
      addRightEmbedding_apply]
    exact Prod.ext rfl (by simp only; omega)

/-- **Beside a series at the distinguished colour only its own loop parts are added.** -/
theorem loopComponent_ringPairing_union (ℓ : ℕ) {d : ℕ} (hd : 0 < d)
    (C : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hC : GradedCompletion.component _ 0 C = 1)
    (F : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk)))
    (hF : ringPairing SiteKind.asterisk (Or.inl rfl) a N 0
      (fun e => GradedCompletion.component _ e F) = 1) :
    loopComponent k ℓ (ringPairing SiteKind.asterisk (Or.inl rfl) a N d
      fun e => ∑ p ∈ Finset.antidiagonal e,
        TangleSpace.union k (ringKinds m SiteKind.asterisk SiteKind.asterisk) none (Or.inl rfl)
          (GradedCompletion.component _ p.1 C) (GradedCompletion.component _ p.2 F)) =
      loopComponent k ℓ (GradedCompletion.component _ d C) + pairedLoop a N ℓ d F := by
  rw [show ringPairing SiteKind.asterisk (Or.inl rfl) a N d _ = _ from
      ringPairing_union a N (fun p => GradedCompletion.component _ p C) d F, map_sum,
    Finset.sum_eq_add_of_mem (d, 0) (0, d) (by simp) (by simp) (by simp; omega) fun p hp hne => ?_]
  · rw [hF, hC, mul_one, one_mul, pairedLoop_apply]
  · have hs := Finset.mem_antidiagonal.1 hp
    refine loopComponent_mul_eq_zero k (Nat.pos_of_ne_zero fun h1 => hne.2 ?_)
      (Nat.pos_of_ne_zero fun h2 => hne.1 ?_) ℓ (GradedCompletion.component_mem _ _)
      (ringPairing_mem_degreePart a N _ F)
    · exact Prod.ext h1 (by omega)
    · exact Prod.ext (by omega) h2

end pairing

end SkeinStructure.LoopExpansion

end
