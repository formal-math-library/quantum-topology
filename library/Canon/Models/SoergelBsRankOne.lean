import Canon.RepresentationTheory.Soergel.GradedBimodule
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace SoergelBsRankOne

open MvPolynomial TensorProduct

/-- The polynomial ring `ℚ[x]`. -/
abbrev A : Type := MvPolynomial Unit ℚ

/-- The weight putting `x` in degree `2`. -/
abbrev wt : Unit → ℤ := fun _ => 2

/-- The grading of `ℚ[x]` with `x` in degree `2`. -/
abbrev 𝒜 : ℤ → Submodule ℚ A := weightedHomogeneousSubmodule ℚ wt

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The left action of `x` on `B_s`: `(p, q) ↦ (x² q, p)`. -/
noncomputable def leftX : Module.End A (A × A) :=
  (LinearMap.inr A A A).comp (LinearMap.fst A A A) +
    (X () ^ 2 : A) • (LinearMap.inl A A A).comp (LinearMap.snd A A A)

theorem leftX_apply (b : A × A) : leftX b = (X () ^ 2 * b.2, b.1) := by
  ext <;> simp [leftX]

/-- The left action of `ℚ[x]`, extending `x ↦ leftX`. -/
noncomputable def leftAct : A →ₐ[ℚ] Module.End A (A × A) :=
  (Polynomial.aeval leftX).comp (MvPolynomial.uniqueAlgEquiv ℚ Unit).toAlgHom

theorem leftAct_monomial (n : ℕ) (c : ℚ) :
    leftAct (monomial (Finsupp.single () n) c) = algebraMap ℚ _ c * leftX ^ n := by
  change Polynomial.aeval leftX (uniqueAlgEquiv ℚ Unit (monomial _ c)) = _
  rw [uniqueAlgEquiv_monomial, Polynomial.aeval_monomial]
  simp

theorem leftAct_X : leftAct (X ()) = leftX := by
  change leftAct (monomial (Finsupp.single () 1) 1) = leftX
  rw [leftAct_monomial]
  simp

/-- The right action of `ℚ[x]`: multiplication of both coordinates. -/
noncomputable def rightAct : Aᵐᵒᵖ →ₐ[ℚ] Module.End A (A × A) :=
  ((Algebra.ofId A (Module.End A (A × A))).restrictScalars ℚ).comp
    (AlgEquiv.toOpposite ℚ A).symm.toAlgHom

theorem rightAct_apply (y : Aᵐᵒᵖ) : rightAct y = algebraMap A _ y.unop := rfl

/-- The action of `R ⊗ Rᵐᵒᵖ` on `B_s`: `a ⊗ op c` acts as `leftAct a` after multiplication
by `c`. -/
noncomputable def act : A ⊗[ℚ] Aᵐᵒᵖ →ₐ[ℚ] Module.End A (A × A) :=
  Algebra.TensorProduct.lift leftAct rightAct fun _ y => by
    rw [rightAct_apply]
    exact Algebra.commute_algebraMap_right _ _

/-- The Bott–Samelson bimodule `B_s = R ⊗_{R^s} R (1)` in rank one. -/
noncomputable def bimod : ModuleCat.{0} (A ⊗[ℚ] Aᵐᵒᵖ) :=
  letI := Module.compHom (A × A) act.toRingHom
  ModuleCat.of _ (A × A)

theorem smul_def (t : A ⊗[ℚ] Aᵐᵒᵖ) (b : bimod) :
    t • b = (act t (show A × A from b) : A × A) := rfl

theorem act_left (r : A) : act (r ⊗ₜ (1 : Aᵐᵒᵖ)) = leftAct r := by
  rw [act, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem act_right (r : A) (b : A × A) :
    act ((1 : A) ⊗ₜ MulOpposite.op r) b = (r * b.1, r * b.2) := by
  rw [act, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

/-- The degree-`i` piece of `B_s` as a `ℚ`-submodule: `p` of degree `i + 1`, `q` of degree
`i - 1`. -/
noncomputable def piece (i : ℤ) : Submodule ℚ (A × A) := (𝒜 (i + 1)).prod (𝒜 (i - 1))

/-- The grading of `B_s`. -/
noncomputable def grading (i : ℤ) : AddSubgroup bimod := (piece i).toAddSubgroup

theorem mem_piece {i : ℤ} {b : A × A} : b ∈ piece i ↔ b.1 ∈ 𝒜 (i + 1) ∧ b.2 ∈ 𝒜 (i - 1) :=
  Iff.rfl

theorem iSup_piece : iSup piece = ⊤ := by
  have h𝒜 := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
  rw [eq_top_iff]
  rintro ⟨p, q⟩ -
  have hp : (p, (0 : A)) ∈ iSup piece := by
    have : p ∈ iSup 𝒜 := h𝒜 ▸ Submodule.mem_top
    induction this using Submodule.iSup_induction' with
    | mem i p hp =>
      refine Submodule.mem_iSup_of_mem (i - 1) (mem_piece.mpr ⟨?_, zero_mem _⟩)
      simpa using hp
    | zero => exact zero_mem _
    | add a b _ _ ha hb => simpa using add_mem ha hb
  have hq : ((0 : A), q) ∈ iSup piece := by
    have : q ∈ iSup 𝒜 := h𝒜 ▸ Submodule.mem_top
    induction this using Submodule.iSup_induction' with
    | mem i q hq =>
      refine Submodule.mem_iSup_of_mem (i + 1) (mem_piece.mpr ⟨zero_mem _, ?_⟩)
      simpa using hq
    | zero => exact zero_mem _
    | add a b _ _ ha hb => simpa using add_mem ha hb
  simpa using add_mem hp hq

theorem iSupIndep_piece : iSupIndep piece := by
  have hind := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep
  intro i
  rw [Submodule.disjoint_def]
  rintro ⟨p, q⟩ hb hb'
  have h1 : ⨆ (j) (_ : j ≠ i), piece j ≤
      (⨆ (j) (_ : j ≠ i + 1), 𝒜 j).comap (LinearMap.fst ℚ A A) := by
    refine iSup₂_le fun j hj b hb => ?_
    exact le_iSup₂ (f := fun j (_ : j ≠ i + 1) => 𝒜 j) (j + 1) (by omega) (mem_piece.mp hb).1
  have h2 : ⨆ (j) (_ : j ≠ i), piece j ≤
      (⨆ (j) (_ : j ≠ i - 1), 𝒜 j).comap (LinearMap.snd ℚ A A) := by
    refine iSup₂_le fun j hj b hb => ?_
    exact le_iSup₂ (f := fun j (_ : j ≠ i - 1) => 𝒜 j) (j - 1) (by omega) (mem_piece.mp hb).2
  have hp := (Submodule.disjoint_def.mp (hind (i + 1))) p (mem_piece.mp hb).1 (h1 hb')
  have hq := (Submodule.disjoint_def.mp (hind (i - 1))) q (mem_piece.mp hb).2 (h2 hb')
  simp [hp, hq]

theorem isInternal_piece : DirectSum.IsInternal piece :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top piece).mpr
    ⟨iSupIndep_piece, iSup_piece⟩

theorem X_sq_mem : (X () ^ 2 : A) ∈ 𝒜 4 := by
  have h := (isWeightedHomogeneous_X (R := ℚ) wt ()).pow 2
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (by convert h using 1; norm_num)

theorem leftX_pow_mem (n : ℕ) {j : ℤ} {b : A × A} (hb : b ∈ piece j) :
    (leftX ^ n) b ∈ piece (2 * n + j) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, leftX_apply]
    obtain ⟨h1, h2⟩ := mem_piece.mp ih
    refine mem_piece.mpr ⟨?_, ?_⟩
    · have := SetLike.mul_mem_graded X_sq_mem h2
      convert this using 2
      push_cast
      ring
    · convert h1 using 2
      push_cast
      ring

theorem leftAct_mem {i j : ℤ} {r : A} {b : A × A} (hr : r ∈ 𝒜 i) (hb : b ∈ piece j) :
    leftAct r b ∈ piece (i + j) := by
  rw [r.as_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : Finsupp.weight wt d = i := hr (mem_support_iff.mp hd)
  have hd' : d = Finsupp.single () (d ()) := Finsupp.unique_single d
  rw [hd'] at hw ⊢
  rw [leftAct_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
  have := Submodule.smul_mem _ (coeff (Finsupp.single () (d ())) r) (leftX_pow_mem (d ()) hb)
  convert this using 2
  rw [← hw]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index, mul_comm]

/-- The grading of `B_s` is a bimodule grading. -/
theorem isGrading : Bimodule.IsGrading 𝒜 bimod grading where
  isInternal := isInternal_piece
  left_mem {i j r m} hr hm := by
    rw [smul_def, act_left]
    exact leftAct_mem hr hm
  right_mem {i j r m} hr hm := by
    rw [smul_def, act_right]
    obtain ⟨h1, h2⟩ := mem_piece.mp hm
    refine mem_piece.mpr ⟨?_, ?_⟩
    · have := SetLike.mul_mem_graded hr h1
      convert this using 2
      ring
    · have := SetLike.mul_mem_graded hr h2
      convert this using 2
      ring

/-- The Bott–Samelson bimodule `B_s` in rank one, as a graded bimodule. -/
noncomputable def bs : GradedBimodule 𝒜 := ⟨bimod, grading, isGrading⟩

/-- The pairing `⟨(p, q), (p', q')⟩ = p q' + q p'` on pairs. -/
noncomputable def pairing : (A × A) →+ (A × A) →+ A where
  toFun b :=
    { toFun := fun b' => b.1 * b'.2 + b.2 * b'.1
      map_zero' := by simp
      map_add' := fun b' b'' => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  map_zero' := AddMonoidHom.ext fun b' => by simp
  map_add' b b' := AddMonoidHom.ext fun b'' => by
    simp only [Prod.fst_add, Prod.snd_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.add_apply]
    ring

/-- The intersection form on `B_s` in coordinates, `p q' + q p'`; `Tr` and the product of
`B_s(-1)` are not defined here, the match is `form_basis`. -/
noncomputable def form : bs.bimod →+ bs.bimod →+ A := pairing

theorem form_apply (b b' : A × A) :
    form (show bs.bimod from b) (show bs.bimod from b') = b.1 * b'.2 + b.2 * b'.1 := rfl

/-- The intersection form is graded. -/
theorem form_graded {i j : ℤ} {b b' : bs.bimod} (hb : b ∈ bs.grading i)
    (hb' : b' ∈ bs.grading j) : form b b' ∈ 𝒜 (i + j) := by
  obtain ⟨h1, h2⟩ := mem_piece.mp hb
  obtain ⟨h1', h2'⟩ := mem_piece.mp hb'
  have e1 : i + 1 + (j - 1) = i + j := by ring
  have e2 : i - 1 + (j + 1) = i + j := by ring
  exact add_mem (e1 ▸ SetLike.mul_mem_graded h1 h2') (e2 ▸ SetLike.mul_mem_graded h2 h1')

theorem pairing_apply (b b' : A × A) : pairing b b' = b.1 * b'.2 + b.2 * b'.1 := rfl

theorem pairing_leftX (b b' : A × A) : pairing (leftX b) b' = pairing b (leftX b') := by
  rw [pairing_apply, pairing_apply, leftX_apply, leftX_apply]
  ring

theorem pairing_smul_left (a : ℚ) (b b' : A × A) : pairing (a • b) b' = a • pairing b b' := by
  rw [pairing_apply, pairing_apply, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, smul_mul_assoc,
    smul_add]

theorem pairing_smul_right (a : ℚ) (b b' : A × A) : pairing b (a • b') = a • pairing b b' := by
  rw [pairing_apply, pairing_apply, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, mul_smul_comm,
    smul_add]

theorem pairing_leftX_pow (n : ℕ) (b b' : A × A) :
    pairing ((leftX ^ n) b) b' = pairing b ((leftX ^ n) b') := by
  induction n generalizing b b' with
  | zero => rfl
  | succ n ih =>
    calc pairing ((leftX ^ (n + 1)) b) b' = pairing (leftX ((leftX ^ n) b)) b' := by
          rw [pow_succ', Module.End.mul_apply]
      _ = pairing ((leftX ^ n) b) (leftX b') := pairing_leftX _ _
      _ = pairing b ((leftX ^ n) (leftX b')) := ih _ _
      _ = pairing b ((leftX ^ (n + 1)) b') := by rw [pow_succ, Module.End.mul_apply]

theorem pairing_leftAct (r : A) (b b' : A × A) :
    pairing (leftAct r b) b' = pairing b (leftAct r b') := by
  induction r using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨n, rfl⟩ : ∃ n, u = Finsupp.single () n := ⟨u (), Finsupp.unique_single u⟩
    rw [leftAct_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, pairing_smul_left,
      pairing_smul_right, pairing_leftX_pow]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
      AddMonoidHom.add_apply, hp, hq]

/-- `⟨rb, b'⟩ = ⟨b, rb'⟩` for the intersection form. -/
theorem form_left (r : A) (b b' : bs.bimod) :
    form ((r ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • b) b' = form b ((r ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • b') := by
  have h := pairing_leftAct r (show A × A from b) (show A × A from b')
  rw [← act_left] at h
  exact h

/-- `⟨br, b'⟩ = ⟨b, b'r⟩` for the intersection form. -/
theorem form_right (r : A) (b b' : bs.bimod) :
    form (((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b) b' =
      form b (((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b') := by
  have h : pairing (act ((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) (show A × A from b))
      (show A × A from b') =
      pairing (show A × A from b) (act ((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) (show A × A from b')) := by
    rw [act_right, act_right, pairing_apply, pairing_apply]
    ring
  exact h

/-- `⟨b, b'r⟩ = ⟨b, b'⟩r` for the intersection form. -/
theorem form_right_scalar (r : A) (b b' : bs.bimod) :
    form b (((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b') = form b b' * r := by
  have h : pairing (show A × A from b)
      (act ((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) (show A × A from b')) =
      pairing (show A × A from b) (show A × A from b') * r := by
    rw [act_right, pairing_apply, pairing_apply]
    ring
  exact h

theorem bs_smul (t : A ⊗[ℚ] Aᵐᵒᵖ) (b : bs.bimod) :
    t • b = (show bs.bimod from (act t (show A × A from b) : A × A)) := rfl

/-- The element `c_id = 1 ⊗ 1` of `B_s`. -/
noncomputable def cId : bs.bimod := show A × A from (1, 0)

/-- The element `c_s = ½(α_s ⊗ 1 + 1 ⊗ α_s) = x ⊗ 1 + 1 ⊗ x` of `B_s`. -/
noncomputable def cS : bs.bimod := show A × A from (X (), 1)

/-- `c_id` has degree `-1`. -/
theorem cId_mem : cId ∈ bs.grading (-1) :=
  mem_piece.mpr ⟨show (1 : A) ∈ 𝒜 (-1 + 1) from
    (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_one ℚ wt), zero_mem _⟩

/-- `c_s` has degree `1`. -/
theorem cS_mem : cS ∈ bs.grading 1 :=
  mem_piece.mpr ⟨show (X () : A) ∈ 𝒜 (1 + 1) from
    (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_X ℚ wt ()),
    show (1 : A) ∈ 𝒜 (1 - 1) from
    (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_one ℚ wt)⟩

/-- The relation `x · c_s = c_s · x`. -/
theorem X_smul_cS : ((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • cS =
   ((1 : A) ⊗ₜ[ℚ] MulOpposite.op (X () : A)) • cS := by
  rw [bs_smul, bs_smul, act_left, leftAct_X, act_right, leftX_apply]
  change ((X () ^ 2 * 1 : A), (X () : A)) = (X () * X (), X () * 1)
  ext <;> simp [pow_two]

/-- The relation `x · c_id = c_id · s(x) + ∂_s(x) · c_s` with `s(x) = -x`, `∂_s(x) = 1`. -/
theorem X_smul_cId : ((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • cId =
    ((1 : A) ⊗ₜ[ℚ] MulOpposite.op (-X () : A)) • cId + cS := by
  rw [bs_smul, bs_smul, act_left, leftAct_X, act_right, leftX_apply]
  change ((X () ^ 2 * 0 : A), (1 : A)) = (-X () * 1 + X (), -X () * 0 + 1)
  ext <;> simp

/-- The left and right actions of `x` differ on `c_id`. -/
theorem X_smul_cId_ne : ((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • cId ≠
    ((1 : A) ⊗ₜ[ℚ] MulOpposite.op (X () : A)) • cId := by
  rw [bs_smul, bs_smul, act_left, leftAct_X, act_right, leftX_apply]
  intro h
  have := congrArg Prod.snd h
  change (1 : A) = X () * 0 at this
  simp at this

/-- The Gram matrix in the basis `c_id, c_s`: `⟨c_id, c_id⟩ = 0`, `⟨c_id, c_s⟩ = 1`,
`⟨c_s, c_s⟩ = 2x = α_s`. -/
theorem form_basis : form cId cId = 0 ∧ form cId cS = 1 ∧ form cS cS = 2 * X () := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 : A) * 0 + 0 * 1 = 0
    ring
  · change (1 : A) * 1 + 0 * X () = 1
    ring
  · change (X () : A) * 1 + 1 * X () = 2 * X ()
    ring

/-- The intersection form is symmetric. -/
theorem form_symm (b b' : bs.bimod) : form b b' = form b' b := by
  change pairing b b' = pairing b' b
  change (show A × A from b).1 * _ + _ = (show A × A from b').1 * _ + _
  ring

/-- The left/right asymmetry: `⟨x c_id, c_id⟩ = 1` while `x ⟨c_id, c_id⟩ = 0`. -/
theorem form_X_smul_cId : form (((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • cId) cId = 1 ∧
    X () * form cId cId = 0 := by
  refine ⟨?_, ?_⟩
  · rw [bs_smul, act_left, leftAct_X, leftX_apply]
    change (X () ^ 2 * 0 : A) * 0 + 1 * 1 = 1
    ring
  · change X () * ((1 : A) * 0 + 0 * 1) = 0
    ring

/-- The right combination `c_id p + c_s q` is the pair `(p + x q, q)`. -/
theorem cId_mul_add_cS_mul (p q : A) :
    ((1 : A) ⊗ₜ[ℚ] MulOpposite.op p) • cId + ((1 : A) ⊗ₜ[ℚ] MulOpposite.op q) • cS =
      (show bs.bimod from (p + X () * q, q)) := by
  rw [bs_smul, bs_smul, act_right, act_right]
  change ((p * 1 + q * X (), p * 0 + q * 1) : A × A) = (p + X () * q, q)
  rw [Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-- Every `b = (b₁, b₂)` of `B_s` is `c_id (b₁ - x b₂) + c_s b₂`. -/
theorem cId_mul_add_cS_mul_self (b : bs.bimod) :
    ((1 : A) ⊗ₜ[ℚ] MulOpposite.op ((@id (A × A) b).1 - X () * (@id (A × A) b).2)) • cId +
      ((1 : A) ⊗ₜ[ℚ] MulOpposite.op (@id (A × A) b).2) • cS = b := by
  rw [cId_mul_add_cS_mul]
  change ((@id (A × A) b).1 - X () * (@id (A × A) b).2 + X () * (@id (A × A) b).2,
    (@id (A × A) b).2) = @id (A × A) b
  rw [sub_add_cancel]

/-- `c_id, c_s` is a basis of `B_s` as a right module: every `b` is `c_id p + c_s q` for exactly
one pair `(p, q)`, namely `b = c_id (b₁ - x b₂) + c_s b₂`. -/
theorem basis_right (b : bs.bimod) : ∃! pq : A × A,
    ((1 : A) ⊗ₜ[ℚ] MulOpposite.op pq.1) • cId + ((1 : A) ⊗ₜ[ℚ] MulOpposite.op pq.2) • cS = b := by
  refine ⟨((@id (A × A) b).1 - X () * (@id (A × A) b).2, (@id (A × A) b).2),
    cId_mul_add_cS_mul_self b, ?_⟩
  rintro ⟨p, q⟩ h
  rw [cId_mul_add_cS_mul] at h
  have h' : ((p + X () * q, q) : A × A) = @id (A × A) b := h
  rw [← h', Prod.mk.injEq]
  exact ⟨by ring, rfl⟩

/-- A right-linear map `f : B_s → R` is `b ↦ f(c_id) (b₁ - x b₂) + f(c_s) b₂`. -/
theorem rightLinear_apply (f : bs.bimod →+ A)
    (hf : ∀ (r : A) (b : bs.bimod), f (((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b) = f b * r)
    (b : bs.bimod) :
    f b = f cId * ((@id (A × A) b).1 - X () * (@id (A × A) b).2) +
      f cS * (@id (A × A) b).2 := by
  conv_lhs => rw [← cId_mul_add_cS_mul_self b]
  rw [map_add, hf, hf]

/-- The intersection form is non-degenerate: every right-linear map `f : B_s → R` is `⟨b, -⟩`
for exactly one `b`, so `b ↦ ⟨b, -⟩` is a bijection `B_s → D B_s`. -/
theorem form_nondegenerate (f : bs.bimod →+ A)
    (hf : ∀ (r : A) (b : bs.bimod), f (((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b) = f b * r) :
    ∃! b : bs.bimod, ∀ b', form b b' = f b' := by
  refine ⟨show bs.bimod from (f cS - X () * f cId, f cId), fun b' => ?_, fun b hb => ?_⟩
  · rw [rightLinear_apply f hf b']
    change (f cS - X () * f cId) * (@id (A × A) b').2 + f cId * (@id (A × A) b').1 = _
    ring
  · have h1 : (@id (A × A) b).1 * 0 + (@id (A × A) b).2 * 1 = f cId := hb cId
    have h2 : (@id (A × A) b).1 * 1 + (@id (A × A) b).2 * X () = f cS := hb cS
    change @id (A × A) b = (f cS - X () * f cId, f cId)
    refine Prod.ext ?_ ?_
    · change (@id (A × A) b).1 = f cS - X () * f cId
      linear_combination h2 - X () * h1
    · change (@id (A × A) b).2 = f cId
      linear_combination h1

/-- In the basis, `b ↦ (⟨b, c_id⟩, ⟨b, c_s⟩)` is a bijection `B_s → R × R`. -/
theorem form_basis_bijective :
    Function.Bijective (fun b : bs.bimod => (form b cId, form b cS)) := by
  refine ⟨fun b b' h => ?_, fun c => ⟨show bs.bimod from (c.2 - X () * c.1, c.1), ?_⟩⟩
  · have h1 : (@id (A × A) b).1 * 0 + (@id (A × A) b).2 * 1 =
        (@id (A × A) b').1 * 0 + (@id (A × A) b').2 * 1 := congrArg Prod.fst h
    have h2 : (@id (A × A) b).1 * 1 + (@id (A × A) b).2 * X () =
        (@id (A × A) b').1 * 1 + (@id (A × A) b').2 * X () := congrArg Prod.snd h
    change @id (A × A) b = @id (A × A) b'
    refine Prod.ext ?_ ?_
    · linear_combination h2 - X () * h1
    · linear_combination h1
  · change ((c.2 - X () * c.1) * 0 + c.1 * 1, (c.2 - X () * c.1) * 1 + c.1 * X ()) = c
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The half-trace competitor `⟨(p, q), (p', q')⟩ = p q'`. -/
noncomputable def halfForm : bs.bimod →+ bs.bimod →+ A :=
  AddMonoidHom.mk' (fun b : A × A => AddMonoidHom.mk' (fun b' : A × A => b.1 * b'.2)
    fun _ _ => mul_add _ _ _) fun _ _ => AddMonoidHom.ext fun _ => add_mul _ _ _

/-- The half-trace competitor fails `⟨rb, b'⟩ = ⟨b, rb'⟩` at `r = x`, `b = b' = c_id`. -/
theorem halfForm_not_left : halfForm (((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • cId) cId ≠
    halfForm cId (((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • cId) := by
  rw [bs_smul, act_left, leftAct_X, leftX_apply]
  change (X () ^ 2 * 0 : A) * 0 ≠ (1 : A) * 1
  simp

end SoergelBsRankOne
