import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology

/-!
# Hochschild cohomology of the exterior algebra on one generator of degree one

Over the integers there are no relations for the scalars.  For the exterior algebra on one generator
`ε` of degree one a map from the canonical resolution to the periodic resolution with the maps
`ε ⊗ 1 ∓ 1 ⊗ ε` gives a class of infinite order in `HH^{p,p}` for every `p`.
-/

universe v

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedHochschildCohomology

open Algebra Algebra.GradedHochschildHomology Algebra.GradedHochschildCohomology GradedModule
  FoundationalLemmas.HochschildKoszul

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A] {𝒜 : ℤ → σA}

/-- Over the integers there are no relations for the scalars. -/
theorem scalarRelations_int (G : Generators A) : scalarRelations (trivialGrading ℤ) G = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨s, i, r, hr, rfl⟩
  by_cases hi : i = 0
  · subst hi
    rw [zero_mul, Int.negOnePow_zero, one_smul, MulOpposite.op_smul, MulOpposite.op_one,
      _root_.TensorProduct.smul_tmul, sub_self, Finsupp.single_zero]
  · rw [(mem_trivialGrading_of_ne hi).1 hr]
    simp

section Periodic

variable (ε : A) (d : A →+ ℤ)

/-- The element `ε ⊗ 1 - (-1)^p 1 ⊗ ε`, which gives the map from step `p + 1` to step `p` of the
periodic resolution. -/
def periodic (p : ℕ) : A ⊗[ℤ] Aᵐᵒᵖ :=
  ε ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) - (-1 : ℤ) ^ p • (1 : A) ⊗ₜ[ℤ] MulOpposite.op ε

/-- The map `a ⊗ b ↦ d(a) (1 ⊗ b)`, a contraction of the periodic resolution. -/
def contraction : A ⊗[ℤ] Aᵐᵒᵖ →+ A ⊗[ℤ] Aᵐᵒᵖ :=
  (_root_.TensorProduct.lift (LinearMap.mk₂ ℤ (fun a (b : Aᵐᵒᵖ) => d a • (1 : A) ⊗ₜ[ℤ] b)
    (fun a a' b => by rw [map_add, add_smul]) (fun n a b => by rw [map_zsmul, smul_assoc])
    (fun a b b' => by rw [_root_.TensorProduct.tmul_add, smul_add])
    (fun n a b => by rw [_root_.TensorProduct.tmul_smul, smul_comm]))).toAddMonoidHom

/-- The contraction of a tensor. -/
theorem contraction_tmul (a : A) (b : Aᵐᵒᵖ) :
    contraction d (a ⊗ₜ[ℤ] b) = d a • (1 : A) ⊗ₜ[ℤ] b :=
  rfl

variable {ε d} (hd : ∀ a, a = d (a * ε) • (1 : A) + d a • ε)

include hd

/-- The contraction in positive degrees. -/
theorem contraction_mul_periodic_add (p : ℕ) (z : A ⊗[ℤ] Aᵐᵒᵖ) :
    contraction d z * periodic ε (p + 1) + contraction d (z * periodic ε p) = z := by
  induction z using _root_.TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, zero_mul, map_zero, add_zero]
  | tmul a b =>
    conv_rhs => rw [hd a]
    rw [contraction_tmul, periodic, periodic, mul_sub, mul_sub, map_sub, mul_smul_comm,
      mul_smul_comm, map_zsmul, smul_mul_assoc, smul_mul_assoc]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, contraction_tmul,
      _root_.TensorProduct.add_tmul, ← _root_.TensorProduct.smul_tmul']
    module
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    rw [map_add, add_mul, add_mul, map_add]
    abel

/-- The contraction in degree zero. -/
theorem contraction_mul_periodic_zero (z : A ⊗[ℤ] Aᵐᵒᵖ) :
    contraction d z * periodic ε 0 + (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A z (1 : A)) = z := by
  induction z using _root_.TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, act_zero, MulOpposite.op_zero, _root_.TensorProduct.tmul_zero,
      add_zero]
  | tmul a b =>
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    have h : a • MulOpposite.op b • (1 : A) = d (a * ε) • b + d a • (ε * b) := by
      conv_lhs => rw [hd a]
      simp [add_mul, mul_assoc]
    rw [act_tmul, h, contraction_tmul, periodic, pow_zero, one_smul, mul_sub, smul_mul_assoc,
      smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    conv_rhs => rw [hd a]
    simp only [one_mul, mul_one, MulOpposite.op_add, MulOpposite.op_smul, MulOpposite.op_mul,
      _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_smul,
      ← _root_.TensorProduct.smul_tmul']
    module
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    rw [map_add, add_mul, act_add, MulOpposite.op_add, _root_.TensorProduct.tmul_add]
    abel

omit hd

variable (𝒜 d) in
/-- The map from the canonical resolution to the periodic one, on the generators. -/
def toPeriodic : (p : ℕ) → (generators 𝒜 (trivialGrading ℤ) p).carrier → A ⊗[ℤ] Aᵐᵒᵖ
  | 0, s => (s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)
  | p + 1, t => contraction d (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic p) t.2.1)

omit [AddSubgroupClass σA A] in
include hd in
/-- The map to the periodic resolution is a map of complexes. -/
theorem toPeriodic_mul_periodic (p : ℕ) (t : (generators 𝒜 (trivialGrading ℤ) (p + 1)).carrier) :
    toPeriodic 𝒜 d (p + 1) t * periodic ε p =
      Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d p) t.2.1 := by
  induction p with
  | zero =>
    have h := contraction_mul_periodic_zero hd (toEnveloping (trivialGrading ℤ) 𝒜 t.2.1)
    rw [mem_kernel_zero_iff.1 t.2.2.2, MulOpposite.op_zero, _root_.TensorProduct.tmul_zero,
      add_zero] at h
    exact h
  | succ p ih =>
    have h (x : (generators 𝒜 (trivialGrading ℤ) (p + 1)).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
        Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d (p + 1)) x * periodic ε p =
          Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d p)
            (boundary (trivialGrading ℤ) 𝒜 p x) := by
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, zero_mul]
      | add x y hx hy => rw [map_add, map_add, map_add, add_mul, hx, hy]
      | single s e =>
        rw [Finsupp.linearCombination_single, boundary_single, map_smul, ← ih, smul_eq_mul,
          smul_eq_mul, mul_assoc]
    have h' := contraction_mul_periodic_add hd p
      (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d (p + 1)) t.2.1)
    have h0 := mem_kernel_succ_iff.1 t.2.2.2
    rw [scalarRelations_int, Submodule.mem_bot] at h0
    rw [h, h0, map_zero, map_zero, add_zero] at h'
    exact h'

variable [GradedRing 𝒜] (hd1 : ∀ i ≠ 1, ∀ a ∈ 𝒜 i, d a = 0)

include hd1 in
/-- The contraction lowers the degree by one. -/
theorem contraction_mem {i : ℤ} {z : A ⊗[ℤ] Aᵐᵒᵖ} (hz : z ∈ envelopingDegree 𝒜 i) :
    contraction d z ∈ envelopingDegree 𝒜 (i - 1) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨j, l, rfl, a, ha, b, hb, rfl⟩ := hz
    rw [contraction_tmul]
    by_cases hj : j = 1
    · exact zsmul_mem (tmul_mem_envelopingDegree (by rw [hj]; ring) SetLike.GradedOne.one_mem hb) _
    · rw [hd1 j hj a ha, zero_smul]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

include hd1 in
/-- The map to the periodic resolution lowers the degree by the homological degree: there step `p`
has its generator in degree `p`. -/
theorem toPeriodic_mem (p : ℕ) (s : (generators 𝒜 (trivialGrading ℤ) p).carrier) :
    toPeriodic 𝒜 d p s ∈ envelopingDegree 𝒜 ((generators 𝒜 (trivialGrading ℤ) p).deg s - p) := by
  induction p with
  | zero =>
    exact tmul_mem_envelopingDegree ((add_zero s.1).trans (sub_zero s.1).symm) s.2.2
      SetLike.GradedOne.one_mem
  | succ p ih =>
    have h {i : ℤ} {x : (generators 𝒜 (trivialGrading ℤ) p).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
        (hx : x ∈ freeDegree 𝒜 (generators 𝒜 (trivialGrading ℤ) p) i) :
        Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d p) x ∈
          envelopingDegree 𝒜 (i - p) := by
      induction hx using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨s, j, rfl, e, he, rfl⟩ := hz
        rw [Finsupp.linearCombination_single, add_sub_assoc]
        exact mul_mem_envelopingDegree he (ih s)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | neg x _ hx => rw [map_neg]; exact neg_mem hx
    have h' := contraction_mem hd1 (h s.2.2.1)
    rwa [sub_sub, ← Nat.cast_succ] at h'

variable (𝒜 d) in
/-- The cochain that takes the value one on the generator of the periodic resolution. -/
def periodicCochain (p : ℕ) (s : (generators 𝒜 (trivialGrading ℤ) p).carrier) : A :=
  act A (leftSign 𝒜 p (toPeriodic 𝒜 d p s)) (1 : A)

include hd hd1 in
/-- The cochain with value one is a cocycle, in internal degree `p`: the sign of carrying it past
the odd generator makes up for the sign in the periodic resolution. -/
theorem periodicCochain_mem_cocycles [SetLike.GradedSMul 𝒜 𝒜] [SetLike.GradedSMul (opGrading 𝒜) 𝒜]
    (hε : ε ∈ 𝒜 1) (p : ℕ) :
    periodicCochain 𝒜 d p ∈ cocycles (trivialGrading ℤ) 𝒜 𝒜 p p := by
  have h (x : (generators 𝒜 (trivialGrading ℤ) p).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
      extend 𝒜 p (periodicCochain 𝒜 d p) x = act A (leftSign 𝒜 p
        (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d p) x)) (1 : A) := by
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, act_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, act_add, hx, hy]
    | single s e =>
      rw [extend_single, Finsupp.linearCombination_single, smul_eq_mul, leftSign_mul, act_mul]
      rfl
  refine ⟨fun s => ?_, funext fun t => ?_⟩
  · have h := act_mem (ℳ := 𝒜) (leftSign_mem (q := p) (toPeriodic_mem hd1 p s))
      SetLike.GradedOne.one_mem
    rwa [add_zero] at h
  · refine (h t.2.1).trans ?_
    rw [← toPeriodic_mul_periodic hd p t, leftSign_mul, act_mul, periodic, map_sub, act_sub,
      map_zsmul, act_zsmul, act_leftSign_tmul hε, act_leftSign_one_tmul, mul_one, one_smul,
      op_smul_eq_mul, one_mul, smul_eq_mul, mul_one, Int.negOnePow_def, zpow_natCast,
      Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, sub_self, map_zero]
    rfl

omit [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- The maps of the periodic resolution have degree one. -/
theorem periodic_mem [AddSubgroupClass σA A] [SetLike.GradedOne 𝒜] (hε : ε ∈ 𝒜 1) (p : ℕ) :
    periodic ε p ∈ envelopingDegree 𝒜 1 :=
  sub_mem (tmul_mem_envelopingDegree (add_zero 1) hε (SetLike.one_mem_graded 𝒜))
    (zsmul_mem (tmul_mem_envelopingDegree (zero_add 1) (SetLike.one_mem_graded 𝒜) hε) _)

/-- The periodic resolution is a complex. -/
theorem periodic_succ_mul_periodic (hε : ε * ε = 0) (p : ℕ) :
    periodic ε (p + 1) * periodic ε p = 0 := by
  rw [periodic, periodic, sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← MulOpposite.op_mul, hε,
    MulOpposite.op_zero, _root_.TensorProduct.zero_tmul, _root_.TensorProduct.tmul_zero, smul_zero,
    pow_succ]
  module

variable (𝒜) in
/-- A generator of step `p` of degree `p` on which `ε ⊗ 1 - (-1)^p 1 ⊗ ε` is in the kernel gives a
generator of the next step. -/
def nextGen (hε : ε ∈ 𝒜 1) {p : ℕ} {k : (generators 𝒜 (trivialGrading ℤ) p).carrier}
    (hk : (generators 𝒜 (trivialGrading ℤ) p).deg k = p)
    (hk0 : Finsupp.single k (periodic ε p) ∈ (generators 𝒜 (trivialGrading ℤ) p).kernel) :
    (generators 𝒜 (trivialGrading ℤ) (p + 1)).carrier :=
  ⟨(p + 1 : ℕ), Finsupp.single k (periodic ε p),
    single_mem_freeDegree (by rw [hk]; push_cast; ring) (periodic_mem hε p), hk0⟩

/-- If a generator goes to the generator of the periodic resolution, so does the next one. -/
theorem toPeriodic_nextGen (hε : ε ∈ 𝒜 1) (h1 : d 1 = 0) (hε1 : d ε = 1) {p : ℕ}
    {k : (generators 𝒜 (trivialGrading ℤ) p).carrier}
    (hk : (generators 𝒜 (trivialGrading ℤ) p).deg k = p)
    (hk0 : Finsupp.single k (periodic ε p) ∈ (generators 𝒜 (trivialGrading ℤ) p).kernel)
    (hk1 : toPeriodic 𝒜 d p k = 1) : toPeriodic 𝒜 d (p + 1) (nextGen 𝒜 hε hk hk0) = 1 := by
  show contraction d (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (toPeriodic 𝒜 d p)
    (Finsupp.single k (periodic ε p))) = 1
  rw [Finsupp.linearCombination_single, hk1, smul_eq_mul, mul_one, periodic, map_sub, map_zsmul,
    contraction_tmul, contraction_tmul, h1, hε1, zero_smul, smul_zero, sub_zero, one_smul,
    Algebra.TensorProduct.one_def]

/-- In every step there is a generator that goes to the generator of the periodic resolution. -/
theorem exists_toPeriodic_eq_one (hε : ε ∈ 𝒜 1) (hε0 : ε * ε = 0) (h1 : d 1 = 0) (hε1 : d ε = 1)
    (p : ℕ) : ∃ k : (generators 𝒜 (trivialGrading ℤ) p).carrier,
      (generators 𝒜 (trivialGrading ℤ) p).deg k = p ∧ toPeriodic 𝒜 d p k = 1 ∧
        Finsupp.single k (periodic ε p) ∈ (generators 𝒜 (trivialGrading ℤ) p).kernel := by
  induction p with
  | zero =>
    refine ⟨unitGen (trivialGrading ℤ) 𝒜, rfl, rfl, ?_⟩
    rw [mem_kernel_zero_iff, toEnveloping_single,
      show (((unitGen (trivialGrading ℤ) 𝒜).2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) = 1 from rfl, mul_one,
      periodic, act_sub, act_zsmul, act_tmul, act_tmul]
    simp
  | succ p ih =>
    obtain ⟨k, hk, hk1, hk0⟩ := ih
    refine ⟨nextGen 𝒜 hε hk hk0, rfl, toPeriodic_nextGen hε h1 hε1 hk hk0 hk1, ?_⟩
    rw [mem_kernel_succ_iff, boundary_single]
    show periodic ε (p + 1) • Finsupp.single k (periodic ε p) ∈ _
    rw [Finsupp.smul_single, smul_eq_mul, periodic_succ_mul_periodic hε0, Finsupp.single_zero]
    exact zero_mem _

include hd1 in
/-- For every `p` the cocycle with value one has infinite order modulo coboundaries, if `A` has no
torsion at the unit and nothing in degree minus one. -/
theorem zsmul_periodicCochain_notMem (hε : ε ∈ 𝒜 1) (hε0 : ε * ε = 0) (hε1 : d ε = 1)
    (hneg : ∀ a ∈ 𝒜 (-1), a = 0) {c : ℤ} (hc : c • (1 : A) ≠ 0) (p : ℕ) :
    c • periodicCochain 𝒜 d p ∉ coboundaries (trivialGrading ℤ) 𝒜 𝒜 p p := by
  have h1 : d 1 = 0 := hd1 0 zero_ne_one 1 SetLike.GradedOne.one_mem
  have hv {p : ℕ} {k : (generators 𝒜 (trivialGrading ℤ) p).carrier} (hk : toPeriodic 𝒜 d p k = 1) :
      periodicCochain 𝒜 d p k = 1 := by
    rw [periodicCochain, hk, leftSign_one, act_one]
  cases p with
  | zero =>
    obtain ⟨k, -, hk, -⟩ := exists_toPeriodic_eq_one hε hε0 h1 hε1 0
    intro h
    have h' := congrFun (AddSubgroup.mem_bot.1 h) k
    rw [Pi.smul_apply, hv hk] at h'
    exact hc h'
  | succ p =>
    obtain ⟨k, hk, hk1, hk0⟩ := exists_toPeriodic_eq_one hε hε0 h1 hε1 p
    rintro ⟨φ, hφ, h⟩
    have h' : extend 𝒜 (p + 1 : ℕ) φ (Finsupp.single k (periodic ε p)) =
        c • periodicCochain 𝒜 d (p + 1) (nextGen 𝒜 hε hk hk0) :=
      congrFun h (nextGen 𝒜 hε hk hk0)
    have h0 : φ k = 0 := hneg _ (by
      have h := hφ k
      rwa [hk, Nat.cast_succ, sub_add_cancel_left] at h)
    rw [extend_single, h0, map_zero, hv (toPeriodic_nextGen hε h1 hε1 hk hk0 hk1)] at h'
    exact hc h'.symm

end Periodic

end ComplementaryLemmas.GradedHochschildCohomology
