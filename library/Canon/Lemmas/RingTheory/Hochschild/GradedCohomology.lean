import Canon.Lemmas.FoundationalLemmas.HochschildKoszul
import Canon.RingTheory.Hochschild.GradedCohomology

/-!
# The resolution behind the Hochschild cohomology of a graded algebra

The canonical resolution of a graded algebra `A` by free graded bimodules, with Koszul signs: the
action of `A ⊗ Aᵐᵒᵖ` on a bimodule, the extension of a cochain to the free module, the coboundary,
and the kernel in step zero.  A cocycle of positive degree is linear up to the Koszul sign on the
homogeneous elements of the kernel.
-/

universe u v

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedHochschildCohomology

open Algebra Algebra.GradedHochschildHomology Algebra.GradedHochschildCohomology
  FoundationalLemmas.HochschildKoszul

section Degrees

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A] {𝒜 : ℤ → σA}

omit [AddSubgroupClass σA A] in
/-- A tensor of homogeneous elements is homogeneous in `A ⊗ Aᵐᵒᵖ`. -/
theorem tmul_mem_envelopingDegree {i j l : ℤ} (h : j + l = i) {a b : A} (ha : a ∈ 𝒜 j)
    (hb : b ∈ 𝒜 l) : a ⊗ₜ[ℤ] MulOpposite.op b ∈ envelopingDegree 𝒜 i :=
  AddSubgroup.subset_closure ⟨j, l, h, a, ha, b, hb, rfl⟩

omit [AddSubgroupClass σA A] in
/-- The degrees of the factors add up in a product of elements of `A ⊗ Aᵐᵒᵖ`. -/
theorem mul_mem_envelopingDegree [SetLike.GradedMul 𝒜] {i j : ℤ} {e e' : A ⊗[ℤ] Aᵐᵒᵖ}
    (he : e ∈ envelopingDegree 𝒜 i) (he' : e' ∈ envelopingDegree 𝒜 j) :
    e * e' ∈ envelopingDegree 𝒜 (i + j) := by
  have h : envelopingDegree 𝒜 i ≤
      (envelopingDegree 𝒜 (i + j)).comap (AddMonoidHom.mulRight e') := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨j₁, j₂, rfl, a, ha, b, hb, rfl⟩
    have h' : envelopingDegree 𝒜 j ≤ (envelopingDegree 𝒜 (j₁ + j₂ + j)).comap
        (AddMonoidHom.mulLeft (a ⊗ₜ[ℤ] MulOpposite.op b)) := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨l₁, l₂, rfl, a', ha', b', hb', rfl⟩
      refine AddSubgroup.mem_comap.2 ?_
      rw [AddMonoidHom.coe_mulLeft, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
      exact tmul_mem_envelopingDegree (by ring) (SetLike.GradedMul.mul_mem ha ha')
        (SetLike.GradedMul.mul_mem hb' hb)
    exact h' he'
  exact h he

omit [AddSubgroupClass σA A] in
/-- A homogeneous multiple of a generator is homogeneous in the free module. -/
theorem single_mem_freeDegree {G : Generators A} {i j : ℤ} {s : G.carrier}
    (h : j + G.deg s = i) {e : A ⊗[ℤ] Aᵐᵒᵖ} (he : e ∈ envelopingDegree 𝒜 j) :
    Finsupp.single s e ∈ freeDegree 𝒜 G i :=
  AddSubgroup.subset_closure ⟨s, j, h, e, he, rfl⟩

end Degrees

section Signs

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A] {𝒜 : ℤ → σA}
  [DirectSum.Decomposition 𝒜] {i q : ℤ}

/-- The sign on a tensor whose left factor has degree `i` is `(-1)^{q i}`. -/
theorem leftSign_tmul {a : A} (ha : a ∈ 𝒜 i) (b : Aᵐᵒᵖ) :
    leftSign 𝒜 q (a ⊗ₜ[ℤ] b) = Int.negOnePow (q * i) • a ⊗ₜ[ℤ] b := by
  have h : leftSign 𝒜 q (a ⊗ₜ[ℤ] b) =
      (evenPart 𝒜 a + Int.negOnePow q • oddPart 𝒜 a) ⊗ₜ[ℤ] b := rfl
  rw [h, evenPart_of_mem 𝒜 ha, oddPart_of_mem 𝒜 ha]
  by_cases hi : Even i
  · rw [if_pos hi, if_pos hi, smul_zero, add_zero, Int.negOnePow_even _ (hi.mul_left q), one_smul]
  · rw [if_neg hi, if_neg hi, zero_add]
    rcases Int.even_or_odd q with hq | hq
    · rw [Int.negOnePow_even _ hq, Int.negOnePow_even _ (hq.mul_right i), one_smul, one_smul]
    · rw [Int.negOnePow_odd _ hq, Int.negOnePow_odd _ (hq.mul (Int.not_even_iff_odd.1 hi))]
      simp [Units.smul_def, TensorProduct.neg_tmul]

end Signs

section SignsRing

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A] {𝒜 : ℤ → σA}
  [GradedRing 𝒜] {i q : ℤ}

/-- A property of the elements of `A ⊗ Aᵐᵒᵖ` that is closed under sums holds for all of them if it
holds for the tensors with a homogeneous left factor. -/
theorem enveloping_induction (𝒜 : ℤ → σA) [GradedRing 𝒜] {motive : A ⊗[ℤ] Aᵐᵒᵖ → Prop}
    (zero : motive 0) (tmul : ∀ i, ∀ a ∈ 𝒜 i, ∀ b, motive (a ⊗ₜ[ℤ] b))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (e : A ⊗[ℤ] Aᵐᵒᵖ) : motive e := by
  induction e using _root_.TensorProduct.induction_on with
  | zero => exact zero
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rwa [_root_.TensorProduct.zero_tmul]
    | homogeneous x => exact tmul _ x x.2 b
    | add x y hx hy =>
      rw [_root_.TensorProduct.add_tmul]
      exact add _ _ hx hy
  | add x y hx hy => exact add x y hx hy

/-- The sign of a product is the product of the signs. -/
theorem leftSign_mul (e e' : A ⊗[ℤ] Aᵐᵒᵖ) :
    leftSign 𝒜 q (e * e') = leftSign 𝒜 q e * leftSign 𝒜 q e' := by
  induction e using enveloping_induction 𝒜 with
  | zero => simp
  | tmul i a ha b =>
    induction e' using enveloping_induction 𝒜 with
    | zero => simp
    | tmul j a' ha' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, leftSign_tmul ha, leftSign_tmul ha',
        leftSign_tmul (SetLike.GradedMul.mul_mem ha ha'), mul_add, Int.negOnePow_add,
        Units.smul_def, Units.smul_def, Units.smul_def, smul_mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul, Units.val_mul]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- The sign of one is trivial. -/
theorem leftSign_one : leftSign 𝒜 q (1 : A ⊗[ℤ] Aᵐᵒᵖ) = 1 := by
  rw [Algebra.TensorProduct.one_def, leftSign_tmul (i := 0) SetLike.GradedOne.one_mem, mul_zero,
    Int.negOnePow_zero, one_smul]

/-- The sign keeps the degree. -/
theorem leftSign_mem {e : A ⊗[ℤ] Aᵐᵒᵖ} (he : e ∈ envelopingDegree 𝒜 i) :
    leftSign 𝒜 q e ∈ envelopingDegree 𝒜 i := by
  induction he using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨j, l, h, a, ha, b, hb, rfl⟩ := hz
    rw [leftSign_tmul ha, Units.smul_def]
    exact zsmul_mem (tmul_mem_envelopingDegree h ha hb) _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

end SignsRing

section Action

variable {A M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M] {𝒜 : ℤ → σA} {ℳ : ℤ → σM}

variable (M) in
/-- The action of `A ⊗ Aᵐᵒᵖ` on a bimodule. -/
def act : A ⊗[ℤ] Aᵐᵒᵖ →+* AddMonoid.End M :=
  letI : Module (A ⊗[ℤ] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  Module.toAddMonoidEnd (A ⊗[ℤ] Aᵐᵒᵖ) M

/-- The tensor `a ⊗ b` acts by `m ↦ a m b`. -/
theorem act_tmul (a : A) (b : Aᵐᵒᵖ) (m : M) : act M (a ⊗ₜ[ℤ] b) m = a • b • m :=
  TensorProduct.Algebra.smul_def a b m

/-- Zero acts by zero. -/
theorem act_zero (m : M) : act M (0 : A ⊗[ℤ] Aᵐᵒᵖ) m = 0 := by
  rw [map_zero]
  rfl

/-- A sum acts by the sum. -/
theorem act_add (e e' : A ⊗[ℤ] Aᵐᵒᵖ) (m : M) : act M (e + e') m = act M e m + act M e' m := by
  rw [map_add]
  rfl

/-- A negative acts by the negative. -/
theorem act_neg (e : A ⊗[ℤ] Aᵐᵒᵖ) (m : M) : act M (-e) m = -act M e m := by
  rw [map_neg]
  rfl

/-- A difference acts by the difference. -/
theorem act_sub (e e' : A ⊗[ℤ] Aᵐᵒᵖ) (m : M) : act M (e - e') m = act M e m - act M e' m := by
  rw [map_sub]
  rfl

/-- A multiple acts by the multiple. -/
theorem act_zsmul (n : ℤ) (e : A ⊗[ℤ] Aᵐᵒᵖ) (m : M) : act M (n • e) m = n • act M e m := by
  rw [map_zsmul]
  rfl

/-- One acts by the identity. -/
theorem act_one (m : M) : act M (1 : A ⊗[ℤ] Aᵐᵒᵖ) m = m := by
  rw [map_one]
  rfl

/-- A product acts by the composite. -/
theorem act_mul (e e' : A ⊗[ℤ] Aᵐᵒᵖ) (m : M) : act M (e * e') m = act M e (act M e' m) := by
  rw [map_mul]
  rfl

/-- The ring `A ⊗ Aᵐᵒᵖ` respects the degrees of a graded bimodule. -/
theorem act_mem [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ] {j l : ℤ}
    {e : A ⊗[ℤ] Aᵐᵒᵖ} (he : e ∈ envelopingDegree 𝒜 j) {m : M} (hm : m ∈ ℳ l) :
    act M e m ∈ ℳ (j + l) := by
  induction he using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨j₁, j₂, rfl, a, ha, b, hb, rfl⟩ := hz
    rw [act_tmul, add_assoc]
    exact SetLike.GradedSMul.smul_mem ha
      (SetLike.GradedSMul.smul_mem (A := opGrading 𝒜) (i := j₂) (ai := MulOpposite.op b) hb hm)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

variable [GradedRing 𝒜] {q : ℤ} {G : Generators A}

/-- With the sign, `a ⊗ b` acts by `m ↦ (-1)^{q |a|} a m b`. -/
theorem act_leftSign_tmul {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) (b : Aᵐᵒᵖ) (m : M) :
    act M (leftSign 𝒜 q (a ⊗ₜ[ℤ] b)) m = Int.negOnePow (q * i) • a • b • m := by
  rw [leftSign_tmul ha, Units.smul_def, Units.smul_def, map_zsmul, ← act_tmul]
  rfl

/-- With the sign, `1 ⊗ b` acts by `m ↦ m b`. -/
theorem act_leftSign_one_tmul (b : Aᵐᵒᵖ) (m : M) :
    act M (leftSign 𝒜 q ((1 : A) ⊗ₜ[ℤ] b)) m = b • m := by
  rw [act_leftSign_tmul (i := 0) SetLike.GradedOne.one_mem, mul_zero, Int.negOnePow_zero, one_smul,
    one_smul]

/-- The value of an extended cochain at a multiple of a generator. -/
theorem extend_single (φ : G.carrier → M) (s : G.carrier) (e : A ⊗[ℤ] Aᵐᵒᵖ) :
    extend 𝒜 q φ (Finsupp.single s e) = act M (leftSign 𝒜 q e) (φ s) := by
  let : Module (A ⊗[ℤ] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  show Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) φ
    (Finsupp.mapRange (leftSign 𝒜 q) (map_zero _) (Finsupp.single s e)) = _
  rw [Finsupp.mapRange_single, Finsupp.linearCombination_single]
  rfl

/-- An extended cochain is linear up to the Koszul sign. -/
theorem extend_smul (φ : G.carrier → M) (e : A ⊗[ℤ] Aᵐᵒᵖ) (x : G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
    extend 𝒜 q φ (e • x) = act M (leftSign 𝒜 q e) (extend 𝒜 q φ x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, map_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, map_add]
  | single s e' =>
    rw [Finsupp.smul_single, extend_single, extend_single, smul_eq_mul, leftSign_mul, map_mul]
    rfl

/-- An extended cochain of internal degree `q` lowers the degree by `q`. -/
theorem extend_mem [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    {φ : G.carrier → M} (hφ : ∀ s, φ s ∈ ℳ (G.deg s - q)) {i : ℤ}
    {x : G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ} (hx : x ∈ freeDegree 𝒜 G i) :
    extend 𝒜 q φ x ∈ ℳ (i - q) := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, j, rfl, e, he, rfl⟩ := hz
    rw [extend_single, add_sub_assoc]
    exact act_mem (leftSign_mem he) (hφ s)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

end Action

section Scalars

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA}
  [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜] {ℳ : ℤ → σM} {q : ℤ} {G : Generators A}

omit [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- The image in `A` of a scalar of degree `i` has degree `i`. -/
theorem smul_one_mem [SetLike.GradedOne 𝒜] {i : ℤ} {r : R} (hr : r ∈ 𝓡 i) :
    r • (1 : A) ∈ 𝒜 i := by
  have h := SetLike.GradedSMul.smul_mem hr (SetLike.one_mem_graded 𝒜)
  rwa [vadd_eq_add, add_zero] at h

omit [AddSubgroupClass σM M] in
/-- An extended cochain vanishes on the relations between the scalars and the generators. -/
theorem extend_eq_zero
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    {φ : G.carrier → M} (hφ : ∀ s, φ s ∈ ℳ (G.deg s - q)) {x : G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
    (hx : x ∈ scalarRelations 𝓡 G) : extend 𝒜 q φ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, i, r, hr, rfl⟩ := hz
    rw [extend_single, Units.smul_def, map_sub, map_zsmul, act_sub, act_zsmul,
      act_leftSign_tmul (smul_one_mem hr), act_leftSign_one_tmul, one_smul, hM hr (hφ s), smul_smul,
      ← Int.negOnePow_add, ← Units.smul_def, sub_eq_zero]
    congr 2
    ring
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul e x _ hx => rw [extend_smul, hx, map_zero]

variable (𝓡 𝒜) in
/-- The map of the resolution from step `p + 1` to step `p`. -/
def boundary (p : ℕ) : ((generators 𝒜 𝓡 (p + 1)).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) →ₗ[A ⊗[ℤ] Aᵐᵒᵖ]
    ((generators 𝒜 𝓡 p).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :=
  Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) fun s => s.2.1

omit [SetLike.GradedSMul 𝓡 𝒜] [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- The map of the resolution on a multiple of a generator. -/
theorem boundary_single {p : ℕ} (s : (generators 𝒜 𝓡 (p + 1)).carrier) (e : A ⊗[ℤ] Aᵐᵒᵖ) :
    boundary 𝓡 𝒜 p (Finsupp.single s e) = e • s.2.1 :=
  Finsupp.linearCombination_single _ _ _

omit [SetLike.GradedSMul 𝓡 𝒜] [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- An element is in the kernel if its image is zero up to the relations for the scalars. -/
theorem mem_kernel_succ_iff {p : ℕ} {x : (generators 𝒜 𝓡 (p + 1)).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ} :
    x ∈ (generators 𝒜 𝓡 (p + 1)).kernel ↔
      boundary 𝓡 𝒜 p x ∈ scalarRelations 𝓡 (generators 𝒜 𝓡 p) :=
  Iff.rfl

variable [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ] {p : ℕ}
  {φ : (generators 𝒜 𝓡 p).carrier → M}

omit [SetLike.GradedSMul 𝓡 𝒜] in
/-- The coboundary keeps the internal degree. -/
theorem coboundaryHom_mem_cochains (hφ : φ ∈ cochains 𝓡 𝒜 ℳ p q) :
    coboundaryHom 𝓡 𝒜 p q φ ∈ cochains 𝓡 𝒜 ℳ (p + 1) q :=
  fun s => extend_mem hφ s.2.2.1

omit [SetLike.GradedSMul 𝓡 𝒜] [AddSubgroupClass σM M] [SetLike.GradedSMul 𝒜 ℳ]
  [SetLike.GradedSMul (opGrading 𝒜) ℳ] in
/-- The extension of a coboundary is the extended cochain after the map of the resolution. -/
theorem extend_coboundaryHom (φ : (generators 𝒜 𝓡 p).carrier → M)
    (x : (generators 𝒜 𝓡 (p + 1)).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
    extend 𝒜 q (coboundaryHom 𝓡 𝒜 p q φ) x =
      extend 𝒜 q φ (boundary 𝓡 𝒜 p x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single s e =>
    rw [extend_single, boundary_single, extend_smul]
    rfl

omit [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ] [AddSubgroupClass σM M] in
/-- The composite of two coboundaries is zero. -/
theorem coboundaryHom_coboundaryHom
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hφ : ∀ s, φ s ∈ ℳ ((generators 𝒜 𝓡 p).deg s - q)) :
    coboundaryHom 𝓡 𝒜 (p + 1) q (coboundaryHom 𝓡 𝒜 p q φ) = 0 :=
  funext fun s => (extend_coboundaryHom φ s.2.1).trans (extend_eq_zero hM hφ s.2.2.2)

/-- Every coboundary is a cocycle, of the same internal degree. -/
theorem coboundaries_le_cocycles
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (p : ℕ) (q : ℤ) : coboundaries 𝓡 𝒜 ℳ p q ≤ cocycles 𝓡 𝒜 ℳ p q := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨coboundaryHom_mem_cochains hφ, coboundaryHom_coboundaryHom hM hφ⟩

omit [SetLike.GradedSMul 𝓡 𝒜] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ] in
/-- The extension of a cocycle vanishes on the homogeneous elements of the kernel. -/
theorem extend_eq_zero_of_mem_kernel (hφ : φ ∈ cocycles 𝓡 𝒜 ℳ p q) {i : ℤ}
    {x : (generators 𝒜 𝓡 p).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
    (hx : x ∈ freeDegree 𝒜 (generators 𝒜 𝓡 p) i) (hk : x ∈ (generators 𝒜 𝓡 p).kernel) :
    extend 𝒜 q φ x = 0 :=
  congrFun (AddMonoidHom.mem_ker.1 hφ.2) ⟨i, x, hx, hk⟩

/-- The unit of `A ⊗ Aᵐᵒᵖ` has degree zero. -/
theorem one_mem_envelopingDegree (𝒜 : ℤ → σA) [GradedRing 𝒜] :
    (1 : A ⊗[ℤ] Aᵐᵒᵖ) ∈ envelopingDegree 𝒜 0 := by
  rw [Algebra.TensorProduct.one_def, ← MulOpposite.op_one]
  exact tmul_mem_envelopingDegree (add_zero 0) SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem

omit [SetLike.GradedSMul 𝓡 𝒜] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ] in
/-- A cocycle of positive degree is linear up to the Koszul sign: if a homogeneous element of the
kernel is a combination of others, up to the relations for the scalars, then so is the value. -/
theorem cocycle_apply_eq_extend {ψ : (generators 𝒜 𝓡 (p + 1)).carrier → M}
    (hψ : ψ ∈ cocycles 𝓡 𝒜 ℳ (p + 1) q) (t : (generators 𝒜 𝓡 (p + 1)).carrier)
    {w : (generators 𝒜 𝓡 (p + 1)).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}
    (hw : w ∈ freeDegree 𝒜 (generators 𝒜 𝓡 (p + 1)) t.1)
    (h : t.2.1 - boundary 𝓡 𝒜 p w ∈ scalarRelations 𝓡 (generators 𝒜 𝓡 p)) :
    ψ t = extend 𝒜 q ψ w := by
  have h0 := extend_eq_zero_of_mem_kernel hψ (x := Finsupp.single t 1 - w)
    (sub_mem (single_mem_freeDegree (zero_add t.1) (one_mem_envelopingDegree 𝒜)) hw) (by
      rw [mem_kernel_succ_iff, map_sub, boundary_single, one_smul]
      exact h)
  rw [map_sub, extend_single, leftSign_one, map_one, sub_eq_zero] at h0
  exact h0

end Scalars

section Generators

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA}

section Relabel

variable {G G' : Generators A} {f : G.carrier → G'.carrier} (hf : ∀ s, G'.deg (f s) = G.deg s)
  {x : G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ}

include hf

omit [AddSubgroupClass σA A] in
/-- Sending generators to generators of the same degree keeps the degree. -/
theorem mapDomain_mem_freeDegree {i : ℤ} (hx : x ∈ freeDegree 𝒜 G i) :
    Finsupp.mapDomain f x ∈ freeDegree 𝒜 G' i := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, j, h, e, he, rfl⟩ := hz
    rw [Finsupp.mapDomain_single]
    exact single_mem_freeDegree (by rw [hf, h]) he
  | zero => rw [Finsupp.mapDomain_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Finsupp.mapDomain_add]; exact add_mem hx hy
  | neg x _ hx =>
    rw [show Finsupp.mapDomain f (-x) = -Finsupp.mapDomain f x from
      map_neg (Finsupp.mapDomain.addMonoidHom f) x]
    exact neg_mem hx

/-- Sending generators to generators of the same degree keeps the relations for the scalars. -/
theorem mapDomain_mem_scalarRelations (hx : x ∈ scalarRelations 𝓡 G) :
    Finsupp.mapDomain f x ∈ scalarRelations 𝓡 G' := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, i, r, hr, rfl⟩ := hz
    rw [Finsupp.mapDomain_single, ← hf]
    exact Submodule.subset_span ⟨f s, i, r, hr, rfl⟩
  | zero => rw [Finsupp.mapDomain_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Finsupp.mapDomain_add]; exact add_mem hx hy
  | smul e x _ hx => rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ e hx

end Relabel

variable [GradedRing 𝒜]

/-- The extension of a cochain after a map of generators. -/
theorem extend_mapDomain {q : ℤ} {G G' : Generators A} (f : G.carrier → G'.carrier)
    (ψ : G'.carrier → M) (x : G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
    extend 𝒜 q ψ (Finsupp.mapDomain f x) = extend 𝒜 q (ψ ∘ f) x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single s e => rw [Finsupp.mapDomain_single, extend_single, extend_single, Function.comp_apply]

end Generators

section StepZero

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA}

/-- A combination of elements of `A` over `A ⊗ Aᵐᵒᵖ` is the product of the two factors of a
combination in `A ⊗ Aᵐᵒᵖ`. -/
theorem linearCombination_eq_act {ι : Type*} (v : ι → A) (x : ι →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
    letI : Module (A ⊗[ℤ] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) v x = act A
      (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (fun s => v s ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) x) (1 : A) := by
  let : Module (A ⊗[ℤ] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, act_zero]
  | add x y hx hy => rw [map_add, map_add, act_add, hx, hy]
  | single s e =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul, act_mul,
      act_tmul, one_smul, smul_eq_mul, mul_one]
    rfl

variable [GradedRing 𝒜]

variable (𝓡 𝒜) in
/-- The generator of step zero at the unit. -/
def unitGen : (generators 𝒜 𝓡 0).carrier :=
  ⟨(0 : ℤ), (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0)⟩

variable (𝓡 𝒜) in
/-- The map from step zero of the resolution to `A ⊗ Aᵐᵒᵖ` that sends the generator at `a` to
`a ⊗ 1`. -/
def toEnveloping : ((generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) →ₗ[A ⊗[ℤ] Aᵐᵒᵖ] A ⊗[ℤ] Aᵐᵒᵖ :=
  Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) fun s => (s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)

omit [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- The value on a multiple of a generator. -/
theorem toEnveloping_single (s : (generators 𝒜 𝓡 0).carrier) (e : A ⊗[ℤ] Aᵐᵒᵖ) :
    toEnveloping 𝓡 𝒜 (Finsupp.single s e) = e * (s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) :=
  Finsupp.linearCombination_single _ _ _

omit [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- An element of step zero is in the kernel if its image in `A ⊗ Aᵐᵒᵖ` is killed by the
multiplication. -/
theorem mem_kernel_zero_iff {x : (generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ} :
    x ∈ (generators 𝒜 𝓡 0).kernel ↔ act A (toEnveloping 𝓡 𝒜 x) (1 : A) = 0 := by
  rw [toEnveloping, ← linearCombination_eq_act]
  rfl

end StepZero

end ComplementaryLemmas.GradedHochschildCohomology
