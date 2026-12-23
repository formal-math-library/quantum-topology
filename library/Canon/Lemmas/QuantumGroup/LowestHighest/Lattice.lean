/-
The canonical pairs under the comparison with the tensor product of a lowest and a highest weight
module.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.OrthonormalAtZero
import Canon.Lemmas.QuantumGroup.LowestHighest.Comparison
import Canon.Lemmas.QuantumGroup.IdempotentedTensorCanonical
import Canon.Lemmas.FloerLinks.Webster.ClassFactorGram

/-!
# Canonical pairs at the finite levels

Let `b` and `b''` be elements of the canonical basis of Lusztig's algebra `f`.  The map from `f ⊗ f`
to the tensor product of a lowest and a highest weight module sends `b ⊗ b''` to `b ξ ⊗ b'' η`
modulo `q` times the lattice spanned by these tensors over the functions regular at `q = 0`.

## Main results

* `QuantumGroup.LowestHighest.orthonormalAtZero_canonicalBasis`,
  `QuantumGroup.LowestHighest.orthonormalAtZero_smul_vector`: the canonical bases of `f` and of an
  integrable highest weight module are orthonormal at `q = 0`.
* `QuantumGroup.LowestHighest.toSpace_tmul_sub_mem`: the leading term.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open Crystal (regularAtZero evalZero IsOrthonormalAtZero)

variable {I : Type*} (C : CartanDatum I)

section Module

open IntegrableModule.RootForm

variable (m : I → ℕ)

/-- The nonzero vectors `b v` of an integrable highest weight module, with `b` in the canonical
basis of `f`, are orthonormal at `q = 0` for the polarization. -/
theorem orthonormalAtZero_smul_vector :
    IsOrthonormalAtZero (polarization C m)
      (fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C m ≠ 0} =>
        (b : LusztigAlgebraB C) • vector C m) := by
  classical
  have hR7 := global_basis_existence_of_globalInv (loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (globalInv C)
  have hcan := LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C)
    (LusztigAlgebraB.globalInv C)
  let ι := {b : LusztigAlgebraB C //
    b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C m ≠ 0}
  let f : ι → IntegrableModule.RootForm C m := fun b => (b : LusztigAlgebraB C) • vector C m
  have hinj : Function.Injective f :=
    (linearIndependent_ratFunc_canonicalBasis_smul_vector C m).injective
  have hglob : ∀ b : ι, f b ∈ globalBasis C m ∧
      ∃ ξ, f b ∈ IntegrableModule.RootForm.weightSpace C m ξ :=
    fun b => by
      have hb : (b : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C := hcan ▸ b.2.1
      refine ⟨(smul_vector_mem_globalBasis_or_eq_zero C m (hR7.2.2.2.2.2.2 m).1 hb).resolve_right
        b.2.2, ?_⟩
      obtain ⟨ξ, hξ⟩ := LusztigAlgebraB.exists_mem_weightSpace_of_mem_globalBasis (loopOutput C)
        (LusztigAlgebraB.globalInv C) hb
      exact ⟨ξ, IntegrableModule.smul_vector_mem_weightSpace C m hξ⟩
  choose hmem deg hdeg using hglob
  have key : ∀ a b : ι, polarization C m (f a) (f b) ∈ regularAtZero ∧
      evalZero (polarization C m (f a) (f b)) = if a = b then 1 else 0 := fun a b => by
    by_cases hdd : deg a = deg b
    · obtain ⟨hreg, h1, h0⟩ := FloerLinks.Webster.polarization_mem_and_evalZero C m (ξ := deg a)
        ⟨((mem_globalBasis_iff C m).1 (hmem a)).2.1, hdeg a⟩
        ⟨((mem_globalBasis_iff C m).1 (hmem b)).2.1, hdd ▸ hdeg b⟩
        (mk_mem_crystalImage_of_mem_globalBasis (hmem a))
        (mk_mem_crystalImage_of_mem_globalBasis (hmem b))
      refine ⟨hreg, ?_⟩
      by_cases hab : a = b
      · rw [if_pos hab, h1 (by rw [hab, sub_self]; exact zero_mem _)]
      · rw [if_neg hab, h0 fun hc => hab (hinj ?_)]
        exact ((hR7.2.2.2.2.2.2 m).2.1 _
          (mk_mem_crystalImage_of_mem_globalBasis (hmem a))).unique ⟨hmem a, rfl⟩
            ⟨hmem b, ((Submodule.Quotient.eq _).2 hc).symm⟩
    · rw [polarization_eq_zero_of_mem_weightSpace C m (hdeg a) (hdeg b) hdd,
        if_neg fun h => hdd (by rw [h])]
      exact ⟨zero_mem _, Crystal.evalZero_zero⟩
  exact
    { regular := fun a b => (key a b).1
      diag := fun a => (key a a).2.trans (if_pos rfl)
      offDiag := fun a b hab => (key a b).2.trans (if_neg hab) }

end Module

open IntegrableModule IntegrableModule.RootForm LusztigAlgebraB

/-- The canonical basis of `f` is orthonormal at `q = 0` for Lusztig's form. -/
theorem orthonormalAtZero_canonicalBasis :
    IsOrthonormalAtZero (form C)
      (fun b : LusztigAlgebraB.canonicalBasis C => (b : LusztigAlgebraB C)) := by
  classical
  have h := (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2
  exact
    { regular := fun b b' => (h.mem_regularAtZero_and_evalZero b.2 b'.2).1
      diag := fun b => by rw [(h.mem_regularAtZero_and_evalZero b.2 b.2).2, if_pos rfl]
      offDiag := fun b b' hne => by
        rw [(h.mem_regularAtZero_and_evalZero b.2 b'.2).2, if_neg fun e => hne (Subtype.ext e)] }

/-- The canonical basis of `f` spans `f`. -/
theorem span_range_canonicalBasis :
    Submodule.span (RatFunc ℚ)
      (Set.range fun b : LusztigAlgebraB.canonicalBasis C => (b : LusztigAlgebraB C)) = ⊤ := by
  rw [Subtype.range_coe, eq_top_iff]
  rintro x -
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      refine Submodule.span_le_restrictScalars (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) _ ?_
      rw [(isCanonicalBasisUpToSign_canonicalBasis C).2.1]
      exact mk_word_mem_integralForm C _ w
    | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
    | hsmul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (m : I → ℕ)

/-- The vectors `b v`, with `b` in the canonical basis of `f`, span the module. -/
theorem span_range_smul_vector :
    Submodule.span (RatFunc ℚ)
      (Set.range fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C m ≠ 0} =>
        (b : LusztigAlgebraB C) • vector C m) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨P, rfl⟩ := exists_smul_vector C m x
  have hP : P ∈ Submodule.span (RatFunc ℚ)
      (Set.range fun b : LusztigAlgebraB.canonicalBasis C => (b : LusztigAlgebraB C)) := by
    rw [span_range_canonicalBasis]
    trivial
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨b, rfl⟩ := hP
    by_cases h0 : (b : LusztigAlgebraB C) • vector C m = 0
    · dsimp only
      rw [h0]
      exact zero_mem _
    · exact Submodule.subset_span ⟨⟨b, b.2, h0⟩, rfl⟩
  | zero => rw [zero_smul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ c hx

/-- The tensor products of the members of two families that span their spaces span the tensor
product. -/
theorem span_range_tmul {V W : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [AddCommGroup W]
    [Module (RatFunc ℚ) W] {J J' : Type*} {G : J → V} {G' : J' → W}
    (h : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤)
    (h' : Submodule.span (RatFunc ℚ) (Set.range G') = ⊤) :
    Submodule.span (RatFunc ℚ) (Set.range fun p : J × J' => G p.1 ⊗ₜ[RatFunc ℚ] G' p.2) = ⊤ := by
  rw [← TensorProduct.map₂_mk_top_top_eq_top, ← h, ← h', Submodule.map₂_span_span,
    Set.image2_range]
  rfl

/-- The automorphism `σ` with `σ θ_i = -q_i θ_i` multiplies the elements of weight `ν` by the
inverse of the coefficient of the quasi-R-matrix. -/
theorem scale_of_mem_weightSpace {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    scale C x = (Carrier.quasiRBarCoeff C ν)⁻¹ • x := by
  refine LusztigAlgebraB.weightSpace_induction C
    (P := fun x => scale C x = (Carrier.quasiRBarCoeff C ν)⁻¹ • x) (fun w hw => ?_) ?_ ?_ ?_ hx
  · subst hw
    clear hx
    induction w with
    | nil =>
      rw [LusztigFree.word_nil, map_one, map_one, LusztigFree.weight_nil, quasiRBarCoeff_zero,
        inv_one, one_smul]
    | cons i w ih =>
      have h1 := quasiRBarCoeff_add_single_mul C (LusztigFree.weight w) i
      have hX : -(RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 :=
        neg_ne_zero.2 (pow_ne_zero _ RatFunc.X_ne_zero)
      rw [LusztigFree.word_cons, map_mul, mk_ι, map_mul, ih, scale_theta, smul_mul_smul_comm,
        LusztigFree.weight_cons, add_comm, ← h1, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hX,
        mul_one]
  · rw [map_zero, smul_zero]
  · intro a b ha hb
    rw [map_add, ha, hb, smul_add]
  · intro c a ha
    rw [map_smul, ha, smul_comm]

/-- The inverse of the coefficient of the quasi-R-matrix vanishes at `q = 0`, except in weight `0`.
-/
theorem exists_inv_quasiRBarCoeff_eq {ν : I →₀ ℕ} (hν : ν ≠ 0) :
    ∃ a ∈ regularAtZero, (Carrier.quasiRBarCoeff C ν)⁻¹ = RatFunc.X * a := by
  have hpos : (ν.sum fun i k => k * C.d i) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hν
    rw [Finsupp.sum]
    refine (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.2 hi, ?_⟩).ne'
    exact Nat.mul_pos (Nat.pos_of_ne_zero hi) (C.d_pos i)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨((-1) ^ (ν.sum fun _ k => k))⁻¹ * RatFunc.X ^ k, mul_mem ?_
    (pow_mem Crystal.X_mem_regularAtZero _), ?_⟩
  · rw [← inv_pow, inv_neg, inv_one]
    exact pow_mem (neg_mem (one_mem _)) _
  · rw [Carrier.quasiRBarCoeff, mul_inv, inv_inv, hk, pow_succ']
    ring

/-- The only member of the canonical basis of `f` of weight `0` is `1`. -/
theorem eq_one_of_mem_weightSpace_zero {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) (h0 : b ∈ LusztigAlgebraB.weightSpace C 0) :
    b = 1 := by
  by_contra hne
  obtain ⟨c, rfl⟩ : ∃ c : RatFunc ℚ, b = c • (1 : LusztigAlgebraB C) := by
    refine LusztigAlgebraB.weightSpace_induction C
      (P := fun x => ∃ c : RatFunc ℚ, x = c • (1 : LusztigAlgebraB C)) (fun w hw => ?_) ?_ ?_ ?_ h0
    · rw [eq_nil_of_weight_eq_zero hw, LusztigFree.word_nil, map_one]
      exact ⟨1, (one_smul _ _).symm⟩
    · exact ⟨0, (zero_smul _ _).symm⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩
      exact ⟨a + a', (add_smul _ _ _).symm⟩
    · rintro a _ ⟨a', rfl⟩
      exact ⟨a * a', smul_smul _ _ _⟩
  have h := orthonormalAtZero_canonicalBasis C
  have h1 := h.regular ⟨_, hb⟩ ⟨1, one_mem_canonicalBasis C⟩
  have h2 := h.offDiag ⟨_, hb⟩ ⟨1, one_mem_canonicalBasis C⟩ fun e => hne (congrArg Subtype.val e)
  have h3 := h.diag ⟨_, hb⟩
  simp only [map_smul, LinearMap.smul_apply, form_one_one, smul_eq_mul, mul_one] at h1 h2 h3
  rw [Crystal.evalZero_mul h1 h1, h2, mul_zero] at h3
  exact zero_ne_one h3

/-- The other members of the canonical basis of `f` are orthogonal to `1`. -/
theorem form_one_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) (h1 : b ≠ 1) : form C 1 b = 0 := by
  obtain ⟨ν, hν⟩ := (canonicalBasis_subset_signedBasis C hb).1
  refine form_eq_zero_of_mem_weightSpace C (fun e => h1 ?_) (one_mem_weightSpace C) hν
  subst e
  exact eq_one_of_mem_weightSpace_zero C hb hν

/-- The invariant form of two members of the canonical basis of `f`, of which the first is not `1`,
vanishes at `q = 0`. -/
theorem exists_trivialForm_eq {b b' : LusztigAlgebraB C} (hb : b ∈ LusztigAlgebraB.canonicalBasis C)
    (hb' : b' ∈ LusztigAlgebraB.canonicalBasis C) (h1 : b ≠ 1) :
    ∃ a ∈ regularAtZero, trivialForm C b b' = RatFunc.X * a := by
  obtain ⟨ν, hν⟩ := (canonicalBasis_subset_signedBasis C hb).1
  have h0 : ν ≠ 0 := fun e => h1 (by subst e; exact eq_one_of_mem_weightSpace_zero C hb hν)
  obtain ⟨a, ha, hae⟩ := exists_inv_quasiRBarCoeff_eq C h0
  refine ⟨a * form C b b',
    mul_mem ha ((orthonormalAtZero_canonicalBasis C).regular ⟨b, hb⟩ ⟨b', hb'⟩),
    ?_⟩
  rw [trivialForm_apply, scale_of_mem_weightSpace C hν, hae, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_assoc]

/-- The lattice of `f ⊗ V(m)` spanned by the tensors `b ⊗ b' v`, with `b` and `b'` in the canonical
basis of `f` and `b ≠ 1`, over the functions regular at `q = 0`. -/
noncomputable def upperLattice : Submodule regularAtZero (Mix C m) :=
  Submodule.span regularAtZero {z | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
    ∃ b' ∈ LusztigAlgebraB.canonicalBasis C, b ≠ 1 ∧ z = b ⊗ₜ[RatFunc ℚ] (b' • vector C m)}

/-- The tensors `b ⊗ b' v`, with `b` and `b'` in the canonical basis of `f` and `b' v ≠ 0`, are
orthonormal at `q = 0`. -/
theorem orthonormalAtZero_mixForm :
    IsOrthonormalAtZero (mixForm C m)
      (fun p : LusztigAlgebraB.canonicalBasis C × {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C m ≠ 0} =>
        (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] ((p.2 : LusztigAlgebraB C) • vector C m)) := by
  rw [mixForm]
  exact (orthonormalAtZero_canonicalBasis C).tmul (orthonormalAtZero_smul_vector C m)

/-- The contraction of the first factor of `f ⊗ V(m)` with `1` kills this lattice. -/
theorem lid_map_form_one_eq_zero {z : Mix C m} (hz : z ∈ upperLattice C m) :
    TensorProduct.lid (RatFunc ℚ) (IntegrableModule.RootForm C m)
      (TensorProduct.map (form C 1) LinearMap.id z) = 0 := by
  unfold upperLattice at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b₁, hb₁, b₂, -, hne, rfl⟩ := hz
    rw [TensorProduct.map_tmul, form_one_of_mem_canonicalBasis C hb₁ hne, TensorProduct.zero_tmul,
      map_zero]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x _ hx =>
    have h6 : c • x = (c : RatFunc ℚ) • x := rfl
    rw [h6, map_smul, map_smul, hx, smul_zero]

/-- The tensors `b ⊗ b' v` span over the functions regular at `q = 0` the sum of `1 ⊗ V(m)` and the
lattice. -/
theorem exists_one_tmul_sub_mem {z : Mix C m}
    (hz : z ∈ Submodule.span regularAtZero (Set.range
      fun p : LusztigAlgebraB.canonicalBasis C × {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C m ≠ 0} =>
        (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] ((p.2 : LusztigAlgebraB C) • vector C m))) :
    ∃ v : IntegrableModule.RootForm C m,
      z - (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] v ∈ upperLattice C m := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    by_cases hp : (p.1 : LusztigAlgebraB C) = 1
    · refine ⟨(p.2 : LusztigAlgebraB C) • vector C m, ?_⟩
      dsimp only
      rw [hp, sub_self]
      exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [TensorProduct.tmul_zero, sub_zero]
      exact Submodule.subset_span ⟨_, p.1.2, _, p.2.2.1, hp, rfl⟩
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, sub_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨v + w, ?_⟩
    rw [TensorProduct.tmul_add, add_sub_add_comm]
    exact add_mem hv hw
  | smul c x _ hx =>
    obtain ⟨v, hv⟩ := hx
    refine ⟨(c : RatFunc ℚ) • v, ?_⟩
    rw [TensorProduct.tmul_smul]
    have h3 := Submodule.smul_mem _ c hv
    rwa [smul_sub] at h3

/-- The image of a member `b` of the canonical basis in `f ⊗ V(m)` is `1 ⊗ b v` up to the tensors
`b₁ ⊗ b₂ v` with `b₁ ≠ 1`, with coefficients regular at `q = 0`. -/
theorem coaction_sub_mem {b : LusztigAlgebraB C} (hb : b ∈ LusztigAlgebraB.canonicalBasis C) :
    coaction C m b - (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (b • vector C m) ∈ upperLattice C m := by
  have h0 : mixForm C m (coaction C m b) (coaction C m b) ∈ regularAtZero := by
    rw [mixForm_coaction]
    exact (orthonormalAtZero_canonicalBasis C).regular ⟨b, hb⟩ ⟨b, hb⟩
  have h1 := span_range_tmul
    (G := fun b : LusztigAlgebraB.canonicalBasis C => (b : LusztigAlgebraB C))
    (G' := fun b : {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C m ≠ 0} =>
        (b : LusztigAlgebraB C) • vector C m)
    (span_range_canonicalBasis C) (span_range_smul_vector C m)
  obtain ⟨v, hv⟩ := exists_one_tmul_sub_mem C m ((orthonormalAtZero_mixForm C m).mem_span h1 h0)
  have h7 := lid_map_form_one_eq_zero C m hv
  rw [map_sub, map_sub, lid_map_form_one_coaction, TensorProduct.map_tmul, form_one_one,
    TensorProduct.lid_tmul, one_smul, LinearMap.id_apply, sub_eq_zero] at h7
  rwa [h7]

variable (n n' : I → ℕ)

/-- The lattice of the tensor product of the lowest and the highest weight module spanned by the
tensors `b ξ ⊗ b' η`, with `b` and `b'` in the canonical basis of `f`, over the functions regular at
`q = 0`. -/
noncomputable def lattice : Submodule regularAtZero (Space C n n') :=
  Submodule.span regularAtZero {z | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
    ∃ b' ∈ LusztigAlgebraB.canonicalBasis C,
      z = (b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n')}

theorem contract_one_tmul_of_mem {x : IntegrableModule.RootForm C n} {z : Mix C n'}
    (hz : z ∈ upperLattice C n') :
    contract C n n' (((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] x) ⊗ₜ[RatFunc ℚ] z) = 0 := by
  unfold upperLattice at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b₁, hb₁, b₂, -, hne, rfl⟩ := hz
    rw [contract_tmul, trivialForm_apply, map_one (scale C),
      form_one_of_mem_canonicalBasis C hb₁ hne, zero_smul]
  | zero => rw [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, add_zero]
  | smul c x _ hx =>
    have h6 : c • x = (c : RatFunc ℚ) • x := rfl
    rw [h6, TensorProduct.tmul_smul, map_smul, hx, smul_zero]

theorem contract_tmul_one_of_mem {y : IntegrableModule.RootForm C n'} {z : Mix C n}
    (hz : z ∈ upperLattice C n) :
    contract C n n' (z ⊗ₜ[RatFunc ℚ] ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] y)) = 0 := by
  refine (TensorProduct.comm (RatFunc ℚ) _ _).injective ?_
  rw [comm_contract, contract_one_tmul_of_mem C n' n hz, map_zero]

theorem contract_mem_of_mem {z : Mix C n} (hz : z ∈ upperLattice C n) {z' : Mix C n'}
    (hz' : z' ∈ upperLattice C n') :
    contract C n n' (z ⊗ₜ[RatFunc ℚ] z') ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  unfold upperLattice at hz hz'
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := hz
    induction hz' using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨b₁', hb₁', b₂', hb₂', hne', rfl⟩ := hz'
      obtain ⟨a, ha, hae⟩ := exists_trivialForm_eq C hb₁ hb₁' hne
      rw [contract_tmul, hae, mul_smul]
      refine Submodule.smul_mem_pointwise_smul _ _ _ ?_
      exact Submodule.smul_mem _ (⟨a, ha⟩ : regularAtZero)
        (Submodule.subset_span ⟨b₂, hb₂, b₂', hb₂', rfl⟩)
    | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      have h6 : c • x = (c : RatFunc ℚ) • x := rfl
      rw [h6, TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ c hx
  | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have h6 : c • x = (c : RatFunc ℚ) • x := rfl
    rw [h6, ← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ c hx

/-- **The leading term at the finite levels**: the map from `f ⊗ f` sends `b ⊗ b'` to `b ξ ⊗ b' η`
modulo `q` times the lattice, for `b` and `b'` in the canonical basis of `f`. -/
theorem toSpace_tmul_sub_mem {b b' : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) (hb' : b' ∈ LusztigAlgebraB.canonicalBasis C) :
    toSpace C n n' (b ⊗ₜ[RatFunc ℚ] b') - (b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n') ∈
      (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  have h1 := coaction_sub_mem C n hb
  have h2 := coaction_sub_mem C n' hb'
  have e : toSpace C n n' (b ⊗ₜ[RatFunc ℚ] b') -
      (b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n') =
      contract C n n' ((coaction C n b - (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (b • vector C n))
        ⊗ₜ[RatFunc ℚ]
        (coaction C n' b' - (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (b' • vector C n'))) := by
    have h3 := contract_one_tmul_of_mem C n n' (x := b • vector C n) h2
    have h4 := contract_tmul_one_of_mem C n n' (y := b' • vector C n') h1
    rw [TensorProduct.tmul_sub, map_sub, sub_eq_zero] at h3
    rw [TensorProduct.sub_tmul, map_sub, sub_eq_zero] at h4
    have h5 : contract C n n' (((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (b • vector C n))
        ⊗ₜ[RatFunc ℚ] ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (b' • vector C n'))) =
        (b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n') := by
      rw [contract_tmul, trivialForm_apply, map_one (scale C), form_one_one, one_smul]
    rw [toSpace_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
      map_sub, map_sub, map_sub, h3, h4, h5, sub_self, sub_zero]
  rw [e]
  exact contract_mem_of_mem C n n' h1 h2

end LowestHighest

end QuantumGroup
