/-
The link invariant of an irreducible module of the restricted quantum group, at a generic
parameter, is that of the quantum group.
-/
import Canon.Lemmas.Links3.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumInvariant.EnhancedValue
import Canon.Lemmas.Tilting.Ribbon.TwistHom
import Canon.QuantumGroup.RestrictedBraiding

/-!
# The invariant of a module of the restricted quantum group at a generic parameter

Let `ρ` be a module of type 1 of the restricted quantum group at `q = s ^ D`, not a root of unity,
on a complex vector space with a finite basis.  Its braiding with itself is, after the exchange of
the two factors, the braiding of the matrix module of the quantum group; so the braid invariant of
the operator `(R, K_{2ρ}, a, 1)` of `ρ` is the invariant of the operator `(R', K_{-2ρ}, a', 1)` of
the matrix module.

## Main results

* `YangBaxter.EnhancedYangBaxterOperator.invariant_eq_of_equivalent_closures`: Turaev's theorem.
* `QuantumGroup.RestrictedUq.braiding_eq_op₂`: the matrix of the braiding.
* `QuantumGroup.RestrictedUq.invariant_mk_eq`: the invariant of a braid word.
* `QuantumGroup.RestrictedUq.invariant_mk_eq_deframe`: the agreement of the two invariants.
-/

open TensorProduct

open scoped Manifold

noncomputable section

/-- **Turaev's theorem**, for links with any number of components: braids whose closures are
equivalent oriented links have the same invariant. -/
theorem YangBaxter.EnhancedYangBaxterOperator.invariant_eq_of_equivalent_closures {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E : YangBaxter.EnhancedYangBaxterOperator V) {n n' m : ℕ} {β : Braid.BraidGroup n}
    {β' : Braid.BraidGroup n'} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosure β L) (hL' : Braid.IsClosure β' L') (h : L.Equivalent L') :
    E.invariant β = E.invariant β' := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : ∀ {l : ℕ} {γ : Braid.BraidGroup l}
        {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}, Braid.IsClosure γ L → l = 0 := by
      rintro l γ L ⟨w, L₀, -, ⟨f, hf, -⟩, -⟩
      by_contra h0
      exact (hf ⟨0, Nat.pos_of_ne_zero h0⟩).choose.elim0
    obtain rfl := h0 hL
    obtain rfl := h0 hL'
    have : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim β β']
  · exact E.invariant_eq_of_markovEquiv (x := ⟨n, β⟩) (y := ⟨n', β'⟩)
      (Braid.markovEquiv_of_equivalent_closures (hL.one_le_of_one_le hm) (hL'.one_le_of_one_le hm)
        hL hL' h)

namespace QuantumGroup.RestrictedUq

open Module QuantumInvariant QuantumInvariant.IsLinkValue YangBaxter

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V} {ι : Type}
  [Fintype ι] [DecidableEq ι] (b : Basis ι k V)

/-- In a basis, the braiding of a module of type 1 with itself has the matrix of the braiding of
the matrix module of the quantum group, with the two factors exchanged. -/
theorem braiding_eq_op₂ (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ)
    (w : List I) :
    braiding C s ρ ρ w = BMW.op₂ b
      ((QuantumGroup.braiding C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b)
        (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w).submatrix Prod.swap Prod.swap :
          Matrix (ι × ι) (ι × ι) k) := by
  have h := (toMatrixAlgEquiv_endTensorEndAlgHom b b (rMatrix C s ρ ρ w)).trans
    (braiding_uqMatrix hq (val_qRoot_sub_val_inv_ne_zero hq) hρ hρ w).symm
  refine (b.tensorProduct b).ext fun ⟨x, y⟩ => ?_
  have h1 : Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (rMatrix C s ρ ρ w)
      (b x ⊗ₜ[k] b y) = ∑ p : ι × ι, (QuantumGroup.braiding C s
        (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b)
        (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w) p (y, x) • (b p.1 ⊗ₜ[k] b p.2) := by
    have h2 := congrArg (Matrix.toLinAlgEquiv (b.tensorProduct b)) h
    rw [Matrix.toLinAlgEquiv_toMatrixAlgEquiv] at h2
    have h3 := Matrix.toLinAlgEquiv_self (b.tensorProduct b)
      ((QuantumGroup.braiding C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b)
        (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w).submatrix id Prod.swap) (x, y)
    rw [← h2, Basis.tensorProduct_apply] at h3
    simp only [Basis.tensorProduct_apply'] at h3
    exact h3
  rw [Basis.tensorProduct_apply, BMW.op₂_tmul, braiding, LinearMap.comp_apply, h1, map_sum,
    ← Fintype.sum_prod_type', ← (Equiv.prodComm ι ι).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

/-- An irreducible module of the restricted quantum group with a highest weight vector of weight
`wt` is, as a matrix module of the quantum group, an irreducible module of highest weight `wt`. -/
theorem isHighestWeightSum_uqMatrix (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {wt : I → ℤ}
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ wt)
    (hE : ∀ i, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0)
    (hirr : ∀ p : Submodule k V, (∀ a, ∀ y ∈ p, ρ a y ∈ p) → p = ⊥ ∨ p = ⊤) :
    IsHighestWeightSum C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) fun _ => wt := by
  have hsurj : Function.Surjective (ofUq (RootDatum.rootLattice C) k (s ^ C.index)
      (val_qRoot_sub_val_inv_ne_zero hq)) := by
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← adjoin_E_one_F_one_K hq, Algebra.adjoin_le_iff]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨_, ofUq_E _ _ _ _ i⟩
    · exact ⟨_, ofUq_F _ _ _ _ i⟩
    · exact ⟨_, ofUq_K _ _ _ _ μ⟩
  refine ⟨fun u a c h => absurd rfl h, fun a => ⟨⟨b.equivFun v, fun h => hv0 (by simpa using h),
    fun _ h => absurd rfl h, mem_weightVectors.1 (equivFun_mem_weightVectors hv), fun i => ?_⟩, ?_⟩⟩
  · refine (toMatrixAlgEquiv_mulVec_equivFun b (ρ (ofUq (RootDatum.rootLattice C) k
      (s ^ C.index) (val_qRoot_sub_val_inv_ne_zero hq) (Uq.E k _ _ i))) v).trans ?_
    rw [ofUq_E, hE, map_zero]
  · intro y hy _ t _
    let p : Submodule k V := LinearMap.range
      ((LinearMap.applyₗ (R := k) (b.equivFun.symm y)) ∘ₗ ρ.toLinearMap)
    have hp : p = ⊤ := by
      refine (hirr p ?_).resolve_left fun h0 => ?_
      · rintro a _ ⟨c, rfl⟩
        exact ⟨a * c, by simp⟩
      · have h1 : b.equivFun.symm y ∈ p := ⟨1, by simp⟩
        rw [h0, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h1
        exact hy h1
    obtain ⟨a, ha⟩ : b.equivFun.symm t ∈ p := hp ▸ Submodule.mem_top
    obtain ⟨u, rfl⟩ := hsurj a
    refine ⟨u, ?_⟩
    have h2 := toMatrixAlgEquiv_mulVec_equivFun b (ρ (ofUq (RootDatum.rootLattice C) k
      (s ^ C.index) (val_qRoot_sub_val_inv_ne_zero hq) u)) (b.equivFun.symm y)
    rw [LinearEquiv.apply_symm_apply] at h2
    exact h2.trans ((congrArg b.equivFun ha).trans (b.equivFun.apply_symm_apply t))

section Complex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : ℂˣ} {V : Type*}
  [AddCommGroup V] [Module ℂ V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index) →ₐ[ℂ] Module.End ℂ V} {N : ℕ}
  (b : Basis (Fin N) ℂ V)

/-- The tensor power of an endomorphism has the tensor power of its matrix as its matrix in the
basis of pure tensors of basis vectors. -/
theorem piTensorProduct_map_eq_toLin (m : ℕ) (f : Module.End ℂ V) :
    (PiTensorProduct.map fun _ : Fin m => f) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b) (powOp (LinearMap.toMatrix b b f)) := by
  refine (Basis.piTensorProduct fun _ : Fin m => b).ext fun g => ?_
  rw [Matrix.toLin_self, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  have h1 : (fun j : Fin m => f (b (g j))) =
      fun j => ∑ a : Fin N, LinearMap.toMatrix b b f a (g j) • b a := by
    funext j
    simp only [LinearMap.toMatrix_apply]
    exact (b.sum_repr (f (b (g j)))).symm
  rw [h1, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MultilinearMap.map_smul_univ, powOp_apply, Basis.piTensorProduct_apply]

variable [FiniteDimensional ℂ V]

/-- **The invariant of a braid word.**  For an enhanced Yang–Baxter operator on a module of type 1
of the restricted quantum group at a parameter that is not a root of unity, given by the braiding
and by `K_{2ρ}`, the invariant of the braid of a word is the state sum of the matrix module of the
quantum group on the reversed word. -/
theorem invariant_mk_eq (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (E : EnhancedYangBaxterOperator V)
    (hR : E.R.toLinearMap = braiding C s ρ ρ w₀)
    (hμ : E.μ.toLinearMap = ρ (K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho))
    (hb : E.b = 1) {n : ℕ} (u : List (Fin (n - 1) × Bool)) :
    E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk u)) =
      (E.a : ℂ) ^ (-wordWrithe u) *
        wordTrace C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w₀ u.reverse := by
  set ρ' := uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b with hρ'
  set c := QuantumGroup.braiding C s ρ' ρ' w₀ with hc
  have hR' : E.R.toLinearMap = BMW.op₂ b (c.submatrix Prod.swap Prod.swap) :=
    hR.trans (braiding_eq_op₂ b hq hρ w₀)
  have hR'' : E.R.symm.toLinearMap = BMW.op₂ b (c.submatrix Prod.swap Prod.swap)⁻¹ := by
    have h1 : BMW.op₂ b (c.submatrix Prod.swap Prod.swap) * E.R.symm.toLinearMap = 1 := by
      rw [← hR']
      exact LinearMap.ext fun x => E.R.apply_symm_apply x
    have h2 := congrArg (BMW.op₂ b).symm h1
    rw [map_mul, AlgEquiv.symm_apply_apply, map_one] at h2
    rw [Matrix.inv_eq_right_inv h2, AlgEquiv.apply_symm_apply]
  have hG : LinearMap.toMatrix b b E.μ.toLinearMap =
      ρ' (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) C.twoRho) := by
    rw [hμ, hρ', uqMatrix_K]
    rfl
  have hconj : E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk u)) =
      E.invariant (Braid.BraidGroup.mk n
        (FreeGroup.mk (u.map fun x : Fin (n - 1) × Bool => (x.1.rev, x.2)))) := by
    rw [Braid.mk_flip]
    have h := E.invariant_conj (Braid.garside n)⁻¹ (Braid.BraidGroup.mk n (FreeGroup.mk u))
    rw [inv_inv] at h
    exact h.symm
  have hw : wordWrithe (u.map fun x : Fin (n - 1) × Bool => (x.1.rev, x.2)) = wordWrithe u := by
    have h : Braid.BraidGroup.exponentSum n (Braid.garside n *
        Braid.BraidGroup.mk n (FreeGroup.mk u) * (Braid.garside n)⁻¹) =
          Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk u)) := by
      rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    rw [wordWrithe, Braid.mk_flip, h, wordWrithe]
  have hrev : (u.map fun x : Fin (n - 1) × Bool => (x.1.rev, x.2)).reverse.map
      (fun x : Fin (n - 1) × Bool => (x.1.rev, x.2)) = u.reverse := by
    rw [← List.map_reverse, List.map_map]
    convert List.map_id _ using 2
    funext x
    simp
  rw [hconj, EnhancedYangBaxterOperator.invariant, E.braidRep_mk b _ _ hR' hR'',
    piTensorProduct_map_eq_toLin b, ← Matrix.toLin_mul, LinearMap.trace_eq_matrix_trace ℂ
      (Basis.piTensorProduct fun _ : Fin n => b), LinearMap.toMatrix_toLin,
    wordMatrix_eq_wordOp_reverse, Matrix.trace_mul_comm, hG, trace_wordOp_swap, hrev, hc,
    trace_powOp_K_twoRho_mul_wordOp two_ne_zero hq (iSup_weightVectors_uqMatrix hρ) hw₀, hb,
    Units.val_one, one_zpow, mul_one]
  congr 2
  exact congrArg Neg.neg hw

/-- If two enhanced Yang–Baxter operators with `b = 1` attach to every braid word `a ^ (-w)` times
the same number, with the scalar `a` of the operator and the exponent sum `w` of the word, their
invariants agree: a stabilisation multiplies the number by `a`. -/
theorem invariant_eq_of_forall_mk {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (E : EnhancedYangBaxterOperator V) (E' : EnhancedYangBaxterOperator W)
    (X : (n : ℕ) → List (Fin (n - 1) × Bool) → ℂ)
    (hE : ∀ {n : ℕ} (u : List (Fin (n - 1) × Bool)),
      E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk u)) = (E.a : ℂ) ^ (-wordWrithe u) * X n u)
    (hE' : ∀ {n : ℕ} (u : List (Fin (n - 1) × Bool)),
      E'.invariant (Braid.BraidGroup.mk n (FreeGroup.mk u)) =
        (E'.a : ℂ) ^ (-wordWrithe u) * X n u) {n : ℕ} (β : Braid.BraidGroup n) :
    E.invariant β = E'.invariant β := by
  obtain ⟨u, rfl⟩ := Braid.exists_mk_eq β
  rcases n with _ | n
  · have hu : u = [] := by
      rcases u with _ | ⟨x, u⟩
      · rfl
      · exact x.1.elim0
    subst hu
    have h0 : wordWrithe ([] : List (Fin (0 - 1) × Bool)) = 0 := by
      rw [wordWrithe, ← FreeGroup.one_eq_mk, map_one, map_one]
      rfl
    rw [hE, hE', h0, neg_zero, zpow_zero, zpow_zero]
  · obtain ⟨v, hv⟩ := Braid.exists_mk_eq (Braid.BraidGroup.inclSucc (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk u)) * Braid.BraidGroup.σ (n := n + 2) (Fin.last n))
    have hw : wordWrithe v = wordWrithe u + 1 := by
      rw [wordWrithe, hv, map_mul, YangBaxter.EnhancedYangBaxterOperator.exponentSum_inclSucc]
      simp [Braid.BraidGroup.exponentSum, wordWrithe]
    have key : ∀ a : ℂˣ, (a : ℂ) ^ (-wordWrithe v) * X (n + 2) v =
        (a : ℂ) ^ (-wordWrithe u) * X (n + 1) u → X (n + 2) v = a * X (n + 1) u := by
      intro a h
      have ha : (a : ℂ) ≠ 0 := a.ne_zero
      rw [hw, neg_add, zpow_add₀ ha, mul_assoc] at h
      have h' := mul_left_cancel₀ (zpow_ne_zero _ ha) h
      rw [← h', zpow_neg_one, mul_inv_cancel_left₀ ha]
    have h1 := E.invariant_stabilise (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk u))
      (Fin.last n) rfl
    have h2 := E'.invariant_stabilise (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk u))
      (Fin.last n) rfl
    rw [← hv, hE, hE] at h1
    rw [← hv, hE', hE'] at h2
    rw [hE, hE']
    rcases eq_or_ne (X (n + 1) u) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · have h3 : (E.a : ℂ) = E'.a :=
        mul_right_cancel₀ h0 ((key _ h1).symm.trans (key _ h2))
      rw [h3]

/-- **The invariant of an irreducible module.**  At a parameter that is not a root of unity, the
invariant of an irreducible module of highest weight `wt` and of type 1 of the restricted quantum
group, for the operator with the braiding and `K_{2ρ}`, is the invariant of the matrix module of
the quantum group. -/
theorem invariant_mk_eq_deframe (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ)
    (hN : 0 < N) {wt : I → ℤ} (hwt : IsHighestWeightSum C s
      (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) fun _ => wt)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (E : EnhancedYangBaxterOperator V)
    (hR : E.R.toLinearMap = braiding C s ρ ρ w₀)
    (hμ : E.μ.toLinearMap = ρ (K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho))
    (hb : E.b = 1) {n : ℕ} (u : List (Fin (n - 1) × Bool)) :
    E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk u)) =
      IsKnotValue.deframe C s wt (wordWrithe u)
        (wordTrace C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w₀ u.reverse) := by
  obtain ⟨E', hR', hμ', ha', hb'⟩ := exists_enhancedOperator C s hq wt _ hwt w₀ hw₀
  have hE' := fun {n : ℕ} (u : List (Fin (n - 1) × Bool)) =>
    enhancedOperator_invariant_mk C s hq wt hN _ hwt w₀ hw₀ E' hR' hμ' hb' u
  rw [← hE' u]
  refine invariant_eq_of_forall_mk E E' (fun n u => wordTrace C s
    (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w₀ u.reverse)
    (invariant_mk_eq b hq hρ hw₀ E hR hμ hb) (fun u => ?_) _
  rw [hE' u, ha', IsKnotValue.deframe, ← Units.val_zpow_eq_zpow_val, ← zpow_mul, mul_neg,
    mul_comm (IsKnotValue.scaledCasimir C wt)]

end Complex

section Schur

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : ℂˣ} {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index) →ₐ[ℂ] Module.End ℂ V} {N : ℕ}
  (b : Basis (Fin N) ℂ V)

/-- The twist of an irreducible module is a scalar. -/
theorem exists_twist_eq_smul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ)
    (hN : 0 < N) {wt : I → ℤ} (hwt : IsHighestWeightSum C s
      (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) fun _ => wt)
    {w : List I} (hw : C.IsLongestWord w) : ∃ a : ℂ, twist C s ρ w = a • 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial V := ⟨⟨b ⟨0, hN⟩, 0, b.ne_zero _⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (twist C s ρ w)
  obtain ⟨v, hv, hv0⟩ := ha.exists_hasEigenvector
  refine ⟨a, LinearMap.ext fun t => ?_⟩
  obtain ⟨u, hu⟩ := (hwt.2 ⟨0, hN⟩).2 (b.equivFun v) (fun h => hv0 (by simpa using h))
    (fun _ h => absurd rfl h) (b.equivFun t) fun _ h => absurd rfl h
  have hu' : ρ (ofUq (RootDatum.rootLattice C) ℂ (s ^ C.index)
      (val_qRoot_sub_val_inv_ne_zero hq) u) v = t :=
    b.equivFun.injective ((toMatrixAlgEquiv_mulVec_equivFun b _ v).symm.trans hu)
  have hhom := LinearMap.congr_fun (isRepHom_twist_fdRep C s (M := ⟨V, ρ⟩) hρ hw
    (ofUq (RootDatum.rootLattice C) ℂ (s ^ C.index) (val_qRoot_sub_val_inv_ne_zero hq) u)) v
  rw [Module.End.mem_eigenspace_iff] at hv
  rw [← hu', LinearMap.smul_apply, Module.End.one_apply]
  refine hhom.trans ((congrArg (ρ (ofUq (RootDatum.rootLattice C) ℂ (s ^ C.index)
    (val_qRoot_sub_val_inv_ne_zero hq) u)) hv).trans ?_)
  rw [map_smul]

end Schur

end QuantumGroup.RestrictedUq

end
