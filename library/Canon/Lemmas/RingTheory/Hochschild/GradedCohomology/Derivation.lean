import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology

/-!
# Hochschild cohomology of a graded algebra in degree one

A derivation `D` with Koszul signs, `D(a b) = D(a) b + (-1)^{q |a|} a D(b)`, that lowers the degree
by `q` and is zero on the scalars, gives a cocycle of degree one.  It is a coboundary exactly when
`D` is the commutator with an element of degree `-q`, and every cocycle is one of these up to a
coboundary.
-/

universe u v

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedHochschildCohomology

open Algebra Algebra.GradedHochschildHomology Algebra.GradedHochschildCohomology
  FoundationalLemmas.HochschildKoszul

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA}
  {ℳ : ℤ → σM} {q : ℤ}

variable (R 𝒜 ℳ q) in
/-- The derivations that lower the degree by `q`, with Koszul signs: the additive maps with
`D(a b) = D(a) b + (-1)^{q |a|} a D(b)` that are zero on the scalars. -/
def gradedDerivations : AddSubgroup (A →+ M) where
  carrier := {D | (∀ i, ∀ a ∈ 𝒜 i, D a ∈ ℳ (i - q)) ∧
    (∀ i, ∀ a ∈ 𝒜 i, ∀ b, D (a * b) = MulOpposite.op b • D a + Int.negOnePow (q * i) • a • D b) ∧
      ∀ r : R, D (r • 1) = 0}
  zero_mem' := ⟨fun i a _ => zero_mem _, fun i a _ b => by simp, fun r => rfl⟩
  add_mem' hD hE := ⟨fun i a ha => add_mem (hD.1 i a ha) (hE.1 i a ha), fun i a ha b => by
    simp only [AddMonoidHom.add_apply, hD.2.1 i a ha b, hE.2.1 i a ha b, smul_add]
    abel, fun r => by simp [hD.2.2 r, hE.2.2 r]⟩
  neg_mem' hD := ⟨fun i a ha => neg_mem (hD.1 i a ha), fun i a ha b => by
    simp only [AddMonoidHom.neg_apply, hD.2.1 i a ha b, smul_neg, neg_add], fun r => by
      simp [hD.2.2 r]⟩

/-- The map `a ⊗ b ↦ D(a) b` on `A ⊗ Aᵐᵒᵖ`. -/
def derivEval (D : A →+ M) : A ⊗[ℤ] Aᵐᵒᵖ →+ M :=
  (_root_.TensorProduct.lift (LinearMap.mk₂ ℤ (fun a (b : Aᵐᵒᵖ) => b • D a)
    (fun a a' b => by rw [map_add, smul_add]) (fun n a b => by rw [map_zsmul, smul_comm])
    (fun a b b' => add_smul b b' _) (fun n a b => by rw [smul_assoc]))).toAddMonoidHom

omit [SMulCommClass A Aᵐᵒᵖ M] [Module A M] in
/-- The value on a tensor. -/
theorem derivEval_tmul (D : A →+ M) (a : A) (b : Aᵐᵒᵖ) : derivEval D (a ⊗ₜ[ℤ] b) = b • D a :=
  rfl

variable [GradedRing 𝒜]

/-- The map `a ⊗ b ↦ D(a) b` is linear up to the Koszul sign where the product is zero. -/
theorem derivEval_mul {D : A →+ M} (hD : D ∈ gradedDerivations R 𝒜 ℳ q) (e z : A ⊗[ℤ] Aᵐᵒᵖ)
    (hz : act A z (1 : A) = 0) :
    derivEval D (e * z) = act M (leftSign 𝒜 q e) (derivEval D z) := by
  have h {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) (b : Aᵐᵒᵖ) (z : A ⊗[ℤ] Aᵐᵒᵖ) :
      derivEval D (a ⊗ₜ[ℤ] b * z) = b • MulOpposite.op (act A z (1 : A)) • D a +
        Int.negOnePow (q * i) • a • b • derivEval D z := by
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      obtain ⟨d, rfl⟩ := MulOpposite.op_surjective d
      have h : c • MulOpposite.op d • (1 : A) = c * d := by simp
      rw [Algebra.TensorProduct.tmul_mul_tmul, derivEval_tmul, derivEval_tmul, act_tmul, h,
        hD.2.1 i a ha, smul_add, MulOpposite.op_mul, mul_smul, mul_smul (MulOpposite.op d),
        smul_comm (b * MulOpposite.op d), ← smul_comm a, mul_smul]
    | add x y hx hy =>
      rw [mul_add, map_add, hx, hy, act_add, MulOpposite.op_add, add_smul, map_add, smul_add,
        smul_add, smul_add, smul_add]
      abel
  induction e using enveloping_induction 𝒜 with
  | zero => rw [zero_mul, map_zero, map_zero, act_zero]
  | tmul i a ha b =>
    rw [h ha, hz, MulOpposite.op_zero, zero_smul, smul_zero, zero_add, act_leftSign_tmul ha]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, act_add]

omit [SMulCommClass A Aᵐᵒᵖ M] [GradedRing 𝒜] in
/-- A derivation that lowers the degree by `q` gives a map on `A ⊗ Aᵐᵒᵖ` that does so. -/
theorem derivEval_mem [SetLike.GradedSMul (opGrading 𝒜) ℳ] {D : A →+ M}
    (hD : D ∈ gradedDerivations R 𝒜 ℳ q) {i : ℤ} {z : A ⊗[ℤ] Aᵐᵒᵖ}
    (hz : z ∈ envelopingDegree 𝒜 i) : derivEval D z ∈ ℳ (i - q) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨j, l, rfl, a, ha, b, hb, rfl⟩ := hz
    have h := SetLike.GradedSMul.smul_mem (A := opGrading 𝒜) (i := l) (ai := MulOpposite.op b) hb
      (hD.1 j a ha)
    rwa [derivEval_tmul, add_comm j l, add_sub_assoc]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The map from step zero of the resolution to `A ⊗ Aᵐᵒᵖ` keeps the degree. -/
theorem toEnveloping_mem {i : ℤ} {x : (generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
    (hx : x ∈ freeDegree 𝒜 (generators 𝒜 𝓡 0) i) :
    toEnveloping 𝓡 𝒜 x ∈ envelopingDegree 𝒜 i := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, j, rfl, e, he, rfl⟩ := hz
    rw [toEnveloping_single]
    exact mul_mem_envelopingDegree he
      (tmul_mem_envelopingDegree (add_zero s.1) s.2.2 SetLike.GradedOne.one_mem)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The relations for the scalars in step zero go to elements of `A ⊗ Aᵐᵒᵖ` with product zero, on
which a derivation vanishes. -/
theorem derivEval_toEnveloping_eq_zero [IsScalarTower R A A] [SetLike.GradedSMul 𝓡 𝒜]
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    {D : A →+ M} (hD : D ∈ gradedDerivations R 𝒜 ℳ q)
    {x : (generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
    (hx : x ∈ scalarRelations 𝓡 (generators 𝒜 𝓡 0)) :
    derivEval D (toEnveloping 𝓡 𝒜 x) = 0 ∧ act A (toEnveloping 𝓡 𝒜 x) (1 : A) = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, i, r, hr, rfl⟩ := hz
    have e : ((r • (1 : A)) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) -
        Int.negOnePow (i * (generators 𝒜 𝓡 0).deg s) • (1 : A) ⊗ₜ[ℤ] MulOpposite.op (r • (1 : A))) *
          (s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) = (r • (s.2 : A)) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) -
            (Int.negOnePow (i * s.1) : ℤ) • (s.2 : A) ⊗ₜ[ℤ] MulOpposite.op (r • (1 : A)) := by
      rw [sub_mul, Units.smul_def, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, one_mul, one_mul, mul_one]
      rfl
    rw [toEnveloping_single, e, act_sub, act_zsmul, act_tmul, act_tmul, map_sub, map_zsmul,
      derivEval_tmul, derivEval_tmul, one_smul, one_smul]
    constructor
    · have h := hD.2.1 i _ (smul_one_mem hr) s.2
      rw [smul_mul_assoc, one_mul, hD.2.2, smul_zero, zero_add, hM hr (hD.1 s.1 _ s.2.2), smul_smul,
        ← Int.negOnePow_add] at h
      rw [h, sub_eq_zero, Units.smul_def]
      congr 3
      ring
    · have h : (s.2 : A) * (r • (1 : A)) = Int.negOnePow (i * s.1) • (r • (s.2 : A)) := hA hr s.2.2
      rw [op_smul_eq_mul, one_mul, smul_eq_mul, smul_eq_mul, mul_one, h, ← Units.smul_def,
        smul_smul, Int.units_mul_self, one_smul, sub_self]
  | zero => rw [map_zero, map_zero, act_zero]; exact ⟨rfl, rfl⟩
  | add x y _ _ hx hy =>
    rw [map_add, map_add, act_add, hx.1, hx.2, hy.1, hy.2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  | smul e x _ hx =>
    rw [map_smul, smul_eq_mul, derivEval_mul hD _ _ hx.2, hx.1, act_mul, hx.2, map_zero, map_zero]
    exact ⟨rfl, rfl⟩

variable (𝓡 𝒜) in
/-- The cochain of degree one of a derivation. -/
def derivCochain (D : A →+ M) (t : (generators 𝒜 𝓡 1).carrier) : M :=
  derivEval D (toEnveloping 𝓡 𝒜 t.2.1)

omit [SMulCommClass A Aᵐᵒᵖ M] [GradedRing 𝒜] [AddSubgroupClass σA A] [Module A M] in
/-- The cochain of a sum of derivations. -/
theorem derivCochain_add (D E : A →+ M) :
    derivCochain 𝓡 𝒜 (D + E) = derivCochain 𝓡 𝒜 D + derivCochain 𝓡 𝒜 E := by
  have h (z : A ⊗[ℤ] Aᵐᵒᵖ) : derivEval (D + E) z = derivEval D z + derivEval E z := by
    induction z using _root_.TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, add_zero]
    | tmul a b =>
      rw [derivEval_tmul, derivEval_tmul, derivEval_tmul, AddMonoidHom.add_apply, smul_add]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      abel
  exact funext fun t => h _

/-- The cochain of a derivation is a cocycle. -/
theorem derivCochain_mem_cocycles [IsScalarTower R A A] [SetLike.GradedSMul 𝓡 𝒜]
    [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    {D : A →+ M} (hD : D ∈ gradedDerivations R 𝒜 ℳ q) :
    derivCochain 𝓡 𝒜 D ∈ cocycles 𝓡 𝒜 ℳ 1 q := by
  refine ⟨fun t => derivEval_mem hD (toEnveloping_mem t.2.2.1), funext fun t => ?_⟩
  have h (w : (generators 𝒜 𝓡 1).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) : extend 𝒜 q (derivCochain 𝓡 𝒜 D) w =
      derivEval D (toEnveloping 𝓡 𝒜 (boundary 𝓡 𝒜 0 w)) := by
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single t e =>
      rw [extend_single, boundary_single, map_smul, smul_eq_mul,
        derivEval_mul hD _ _ (mem_kernel_zero_iff.1 t.2.2.2)]
      rfl
  exact (h t.2.1).trans (derivEval_toEnveloping_eq_zero hA hM hD (mem_kernel_succ_iff.1 t.2.2.2)).1

omit [GradedRing 𝒜] [AddSubgroupClass σA A] in
/-- The commutator `1 ⊗ a - a ⊗ 1` of an element of degree `i` has degree `i`. -/
theorem commutator_mem [SetLike.GradedOne 𝒜] {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) :
    (1 : A) ⊗ₜ[ℤ] MulOpposite.op a - a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) ∈ envelopingDegree 𝒜 i :=
  sub_mem (tmul_mem_envelopingDegree (zero_add i) (SetLike.one_mem_graded 𝒜) ha)
    (tmul_mem_envelopingDegree (add_zero i) ha (SetLike.one_mem_graded 𝒜))

variable (𝓡) in
/-- The generator of step one at the commutator `1 ⊗ a - a ⊗ 1`. -/
def commutatorGen {i : ℤ} (a : 𝒜 i) : (generators 𝒜 𝓡 1).carrier :=
  ⟨i, Finsupp.single (unitGen 𝓡 𝒜)
      ((1 : A) ⊗ₜ[ℤ] MulOpposite.op (a : A) - (a : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)),
    single_mem_freeDegree (add_zero i) (commutator_mem a.2), by
    rw [mem_kernel_zero_iff, toEnveloping_single,
      show (((unitGen 𝓡 𝒜).2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) = 1 from rfl, mul_one, act_sub, act_tmul,
      act_tmul]
    simp⟩

/-- The map of the resolution on a multiple of a commutator. -/
theorem boundary_commutatorGen {i : ℤ} (a : 𝒜 i) (e : A ⊗[ℤ] Aᵐᵒᵖ) :
    boundary 𝓡 𝒜 0 (Finsupp.single (commutatorGen 𝓡 a) e) = Finsupp.single (unitGen 𝓡 𝒜)
      (e * ((1 : A) ⊗ₜ[ℤ] MulOpposite.op (a : A) - (a : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ))) := by
  rw [boundary_single]
  exact Finsupp.smul_single _ _ _

/-- The cochain of a derivation is a coboundary exactly when the derivation is the commutator
`a ↦ m a - (-1)^{q |a|} a m` with an element `m` of degree `-q`. -/
theorem derivCochain_mem_coboundaries_iff [SetLike.GradedSMul 𝒜 ℳ] {D : A →+ M}
    (hD : D ∈ gradedDerivations R 𝒜 ℳ q) : derivCochain 𝓡 𝒜 D ∈ coboundaries 𝓡 𝒜 ℳ 1 q ↔
      ∃ m ∈ ℳ (-q), ∀ i, ∀ a ∈ 𝒜 i,
        D a = MulOpposite.op a • m - Int.negOnePow (q * i) • a • m := by
  constructor
  · rintro ⟨φ, hφ, he⟩
    refine ⟨-φ (unitGen 𝓡 𝒜), neg_mem (zero_sub q ▸ hφ (unitGen 𝓡 𝒜)), fun i a ha => ?_⟩
    have h : extend 𝒜 q φ (Finsupp.single (unitGen 𝓡 𝒜)
        ((1 : A) ⊗ₜ[ℤ] MulOpposite.op a - a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ))) =
          derivEval D (toEnveloping 𝓡 𝒜 (Finsupp.single (unitGen 𝓡 𝒜)
            ((1 : A) ⊗ₜ[ℤ] MulOpposite.op a - a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)))) :=
      congrFun he (commutatorGen 𝓡 ⟨a, ha⟩)
    have h1 : D 1 = 0 := by simpa using hD.2.2 1
    rw [extend_single, map_sub, act_sub, act_leftSign_one_tmul, act_leftSign_tmul ha,
      toEnveloping_single, show (((unitGen 𝓡 𝒜).2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) = 1 from rfl, mul_one,
      map_sub, derivEval_tmul, derivEval_tmul, h1, one_smul, one_smul, smul_zero, zero_sub] at h
    rw [← neg_eq_iff_eq_neg.2 h]
    simp only [smul_neg]
    abel
  · rintro ⟨m, hm, hin⟩
    let φ : (generators 𝒜 𝓡 0).carrier → M := fun s =>
      -(Int.negOnePow (q * (generators 𝒜 𝓡 0).deg s) • (s.2 : A) • m)
    have h (x : (generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) : derivEval D (toEnveloping 𝓡 𝒜 x) =
        extend 𝒜 q φ x + MulOpposite.op (act A (toEnveloping 𝓡 𝒜 x) (1 : A)) • m := by
      induction x using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, map_zero, map_zero, act_zero, MulOpposite.op_zero, zero_smul, add_zero]
      | add x y hx hy =>
        rw [map_add, map_add, map_add, hx, hy, act_add, MulOpposite.op_add, add_smul]
        abel
      | single s e =>
        rw [extend_single, toEnveloping_single]
        induction e using enveloping_induction 𝒜 with
        | zero =>
          rw [map_zero, act_zero, zero_mul, map_zero, act_zero, MulOpposite.op_zero, zero_smul,
            add_zero]
        | tmul i a ha b =>
          obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
          have h : (a * (s.2 : A)) • (MulOpposite.op b * 1) • (1 : A) = a * s.2 * b := by simp
          rw [act_leftSign_tmul ha, Algebra.TensorProduct.tmul_mul_tmul, derivEval_tmul, act_tmul,
            h, hin _ _ (SetLike.GradedMul.mul_mem ha s.2.2), mul_one, smul_sub,
            MulOpposite.op_mul _ b, mul_smul (MulOpposite.op b), sub_eq_neg_add]
          congr 1
          show _ = Int.negOnePow (q * i) • a • MulOpposite.op b •
            -(Int.negOnePow (q * s.1) • (s.2 : A) • m)
          rw [smul_neg, smul_neg, smul_neg, neg_inj,
            smul_comm (MulOpposite.op b) (Int.negOnePow (q * s.1)),
            smul_comm a (Int.negOnePow (q * s.1)), smul_smul (Int.negOnePow _),
            ← Int.negOnePow_add, ← mul_add, smul_comm a (MulOpposite.op b), ← mul_smul a,
            smul_comm (MulOpposite.op b)]
        | add x y hx hy =>
          rw [add_mul, map_add, hx, hy, map_add, act_add, act_add, MulOpposite.op_add, add_smul]
          abel
    refine ⟨φ, fun s => ?_, funext fun t => ?_⟩
    · have h := SetLike.GradedSMul.smul_mem (A := 𝒜) s.2.2 hm
      refine neg_mem ?_
      rw [Units.smul_def]
      exact zsmul_mem h _
    · have h' := h t.2.1
      rw [mem_kernel_zero_iff.1 t.2.2.2, MulOpposite.op_zero, zero_smul, add_zero] at h'
      exact h'.symm

section Converse

variable {ψ : (generators 𝒜 𝓡 1).carrier → M}

/-- The value of a cocycle at a commutator, from a combination of others. -/
theorem cocycle_commutatorGen (hψ : ψ ∈ cocycles 𝓡 𝒜 ℳ 1 q) {i : ℤ} (a : 𝒜 i)
    {w : (generators 𝒜 𝓡 1).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
    (hw : w ∈ freeDegree 𝒜 (generators 𝒜 𝓡 1) i)
    (h : boundary 𝓡 𝒜 0 w = Finsupp.single (unitGen 𝓡 𝒜)
      ((1 : A) ⊗ₜ[ℤ] MulOpposite.op (a : A) - (a : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ))) :
    ψ (commutatorGen 𝓡 a) = extend 𝒜 q ψ w := by
  refine cocycle_apply_eq_extend hψ (commutatorGen 𝓡 a) hw ?_
  rw [h]
  show Finsupp.single _ _ - Finsupp.single _ _ ∈ _
  rw [sub_self]
  exact zero_mem _

/-- The value of a cocycle at a commutator is additive. -/
theorem cocycle_commutatorGen_add (hψ : ψ ∈ cocycles 𝓡 𝒜 ℳ 1 q) {i : ℤ} (a b : 𝒜 i) :
    ψ (commutatorGen 𝓡 (a + b)) = ψ (commutatorGen 𝓡 a) + ψ (commutatorGen 𝓡 b) := by
  rw [cocycle_commutatorGen hψ (a + b)
    (w := Finsupp.single (commutatorGen 𝓡 a) 1 + Finsupp.single (commutatorGen 𝓡 b) 1)
    (add_mem (single_mem_freeDegree (zero_add i) (one_mem_envelopingDegree 𝒜))
      (single_mem_freeDegree (zero_add i) (one_mem_envelopingDegree 𝒜)))]
  · rw [map_add, extend_single, extend_single, leftSign_one, map_one]
    rfl
  · rw [map_add, boundary_commutatorGen, boundary_commutatorGen, one_mul, one_mul,
      ← Finsupp.single_add]
    congr 1
    rw [AddMemClass.coe_add, MulOpposite.op_add, _root_.TensorProduct.tmul_add,
      _root_.TensorProduct.add_tmul]
    abel

/-- The value of a cocycle at the commutator of a product. -/
theorem cocycle_commutatorGen_mul (hψ : ψ ∈ cocycles 𝓡 𝒜 ℳ 1 q) {i j : ℤ} (a : 𝒜 i) (b : 𝒜 j) :
    ψ (commutatorGen 𝓡 (⟨a * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ : 𝒜 (i + j))) =
      MulOpposite.op (b : A) • ψ (commutatorGen 𝓡 a) +
        Int.negOnePow (q * i) • (a : A) • ψ (commutatorGen 𝓡 b) := by
  refine (cocycle_commutatorGen hψ _
    (w := Finsupp.single (commutatorGen 𝓡 a) ((1 : A) ⊗ₜ[ℤ] MulOpposite.op (b : A)) +
      Finsupp.single (commutatorGen 𝓡 b) ((a : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)))
    (add_mem (single_mem_freeDegree (add_comm j i)
        (tmul_mem_envelopingDegree (zero_add j) SetLike.GradedOne.one_mem b.2))
      (single_mem_freeDegree rfl
        (tmul_mem_envelopingDegree (add_zero i) a.2 SetLike.GradedOne.one_mem))) ?_).trans ?_
  · rw [map_add, boundary_commutatorGen, boundary_commutatorGen, ← Finsupp.single_add]
    congr 1
    simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, MulOpposite.op_mul]
    abel
  · rw [map_add, extend_single, extend_single, act_leftSign_one_tmul, act_leftSign_tmul a.2,
      one_smul]

variable [AddSubgroupClass σR R] [GradedRing 𝓡] [SetLike.GradedSMul 𝓡 𝒜]

/-- Every cocycle of degree one is the cochain of a derivation up to a coboundary. -/
theorem exists_sub_derivCochain_mem_coboundaries (hψ : ψ ∈ cocycles 𝓡 𝒜 ℳ 1 q) :
    ∃ D ∈ gradedDerivations R 𝒜 ℳ q, ψ - derivCochain 𝓡 𝒜 D ∈ coboundaries 𝓡 𝒜 ℳ 1 q := by
  let D : A →+ M := (DirectSum.toAddMonoid fun i => AddMonoidHom.mk'
    (fun a : 𝒜 i => -ψ (commutatorGen 𝓡 a)) fun a b => by
      rw [cocycle_commutatorGen_add hψ, neg_add]).comp
        (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
  have hDa {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) : D a = -ψ (commutatorGen 𝓡 (⟨a, ha⟩ : 𝒜 i)) := by
    show DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 a) = _
    rw [DirectSum.decompose_of_mem 𝒜 ha, DirectSum.toAddMonoid_of]
    rfl
  have hD : D ∈ gradedDerivations R 𝒜 ℳ q := by
    refine ⟨fun i a ha => ?_, fun i a ha b => ?_, fun r => ?_⟩
    · rw [hDa ha]
      exact neg_mem (hψ.1 (commutatorGen 𝓡 (⟨a, ha⟩ : 𝒜 i)))
    · induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous j b =>
        rw [hDa ha, hDa b.2, hDa (SetLike.GradedMul.mul_mem ha b.2)]
        rw [show (⟨a * b, SetLike.GradedMul.mul_mem ha b.2⟩ : 𝒜 (i + j)) =
          ⟨(⟨a, ha⟩ : 𝒜 i) * (b : A), SetLike.GradedMul.mul_mem ha b.2⟩ from rfl,
          cocycle_commutatorGen_mul hψ]
        simp only [smul_neg, neg_add]
      | add b c hb hc =>
        rw [mul_add, map_add, map_add, hb, hc, MulOpposite.op_add, add_smul, smul_add, smul_add]
        abel
    · induction r using DirectSum.Decomposition.inductionOn 𝓡 with
      | zero => rw [zero_smul, map_zero]
      | @homogeneous i r =>
        rw [hDa (smul_one_mem r.2), neg_eq_zero]
        refine (cocycle_apply_eq_extend hψ (commutatorGen 𝓡 _) (w := 0) (zero_mem _) ?_).trans
          (map_zero _)
        rw [map_zero, sub_zero, ← neg_mem_iff]
        refine Submodule.subset_span ⟨unitGen 𝓡 𝒜, i, r, r.2, ?_⟩
        rw [show i * (generators 𝒜 𝓡 0).deg (unitGen 𝓡 𝒜) = 0 from mul_zero i, Int.negOnePow_zero,
          one_smul, ← neg_sub, Finsupp.single_neg]
        rfl
      | add r s hr hs => rw [add_smul, map_add, hr, hs, add_zero]
  have hz {i : ℤ} {z : A ⊗[ℤ] Aᵐᵒᵖ} (hz : z ∈ envelopingDegree 𝒜 i) :
      ∃ w ∈ freeDegree 𝒜 (generators 𝒜 𝓡 1) i,
        boundary 𝓡 𝒜 0 w = Finsupp.single (unitGen 𝓡 𝒜)
          (z - (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A z (1 : A))) ∧
        extend 𝒜 q ψ w = derivEval D z := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨j, l, rfl, a, ha, b, hb, rfl⟩ := hz
      refine ⟨-Finsupp.single (commutatorGen 𝓡 (⟨a, ha⟩ : 𝒜 j)) ((1 : A) ⊗ₜ[ℤ] MulOpposite.op b),
        neg_mem (single_mem_freeDegree (add_comm l j)
          (tmul_mem_envelopingDegree (zero_add l) SetLike.GradedOne.one_mem hb)), ?_, ?_⟩
      · rw [map_neg, boundary_commutatorGen, ← Finsupp.single_neg]
        congr 1
        have h : a • MulOpposite.op b • (1 : A) = a * b := by simp
        rw [act_tmul, h, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one, MulOpposite.op_mul]
        abel
      · rw [map_neg, extend_single, act_leftSign_one_tmul, derivEval_tmul, hDa ha, smul_neg]
    | zero => exact ⟨0, zero_mem _, by simp, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨w, hw, hw', hw''⟩ := hx
      obtain ⟨v, hv, hv', hv''⟩ := hy
      refine ⟨w + v, add_mem hw hv, ?_, by rw [map_add, map_add, hw'', hv'']⟩
      rw [map_add, hw', hv', ← Finsupp.single_add, act_add, MulOpposite.op_add,
        _root_.TensorProduct.tmul_add]
      congr 1
      abel
    | neg x _ hx =>
      obtain ⟨w, hw, hw', hw''⟩ := hx
      refine ⟨-w, neg_mem hw, ?_, by rw [map_neg, map_neg, hw'']⟩
      rw [map_neg, hw', ← Finsupp.single_neg, act_neg, MulOpposite.op_neg,
        _root_.TensorProduct.tmul_neg]
      congr 1
      abel
  let f (s : (generators 𝒜 𝓡 0).carrier) : (generators 𝒜 𝓡 1).carrier :=
    ⟨(generators 𝒜 𝓡 0).deg s,
      Finsupp.single s 1 - Finsupp.single (unitGen 𝓡 𝒜) ((s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)),
      sub_mem (single_mem_freeDegree (zero_add _) (one_mem_envelopingDegree 𝒜))
        (single_mem_freeDegree (add_zero s.1)
          (tmul_mem_envelopingDegree (add_zero s.1) s.2.2 SetLike.GradedOne.one_mem)), by
      rw [mem_kernel_zero_iff, map_sub, toEnveloping_single, toEnveloping_single, one_mul,
        show (((unitGen 𝓡 𝒜).2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) = 1 from rfl, mul_one, sub_self, act_zero]⟩
  refine ⟨D, hD, ψ ∘ f, fun s => hψ.1 (f s), funext fun t => ?_⟩
  obtain ⟨w, hw, hw', hw''⟩ := hz (toEnveloping_mem t.2.2.1)
  have hf (x : (generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) : boundary 𝓡 𝒜 0 (Finsupp.mapDomain f x) =
      x - Finsupp.single (unitGen 𝓡 𝒜) (toEnveloping 𝓡 𝒜 x) := by
    induction x using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero, Finsupp.single_zero, sub_zero]
    | add x y hx hy =>
      rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy, Finsupp.single_add]
      abel
    | single s e =>
      rw [Finsupp.mapDomain_single, boundary_single, toEnveloping_single]
      refine (smul_sub e _ _).trans ?_
      rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
  have h := cocycle_apply_eq_extend hψ t (w := Finsupp.mapDomain f t.2.1 + w)
    (add_mem (mapDomain_mem_freeDegree (f := f) (fun _ => rfl) t.2.2.1) hw) (by
      rw [map_add, hf, hw', mem_kernel_zero_iff.1 t.2.2.2, MulOpposite.op_zero,
        _root_.TensorProduct.tmul_zero, sub_zero, sub_add_cancel, sub_self]
      exact zero_mem _)
  rw [map_add, extend_mapDomain, hw''] at h
  exact (sub_eq_of_eq_add h).symm

end Converse

end ComplementaryLemmas.GradedHochschildCohomology
