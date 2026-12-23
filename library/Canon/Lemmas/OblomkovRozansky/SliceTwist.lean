import Canon.Lemmas.OblomkovRozansky.SliceContraction
import Canon.Lemmas.OblomkovRozansky.TensorContraction

/-!
# Contraction of a twisted factorisation to a slice

A twisted complex over a slice complex `R` with coefficients in a space `W` has the operator
`d ⊗ 1 + P`, where `P (r ⊗ w) = σ r · Φ w` for a linear map `Φ : W → R ⊗ W`: the action of the
unipotent radical on `W`, the differential and all its corrections.  If the contraction lowers an
exhaustive filtration of `W` on the values of `Φ` and the operator squares to a scalar fixed by the
slice, the complex is homotopy equivalent to its restriction to the slice, by maps with all the
symmetries of the operator (`IsSliceComplex.exists_twist_contraction`).
-/

open TensorProduct

namespace OblomkovRozansky

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R] {W : Type*} [AddCommGroup W]
  [Module K W]

variable (K W) in
/-- The left multiplications of `R ⊗ W`. -/
noncomputable def leftMul : R →ₗ[K] Module.End K (R ⊗[K] W) :=
  LinearMap.rTensorHom W ∘ₗ LinearMap.mul K R

/-- Left multiplication on a tensor. -/
theorem leftMul_tmul (a r : R) (w : W) : leftMul K W a (r ⊗ₜ w) = (a * r) ⊗ₜ w :=
  rfl

/-- The twist of `R ⊗ W` by a map from `W`, extended by the parity automorphism. -/
noncomputable def twist (σ : R →ₐ[K] R) (Φ : W →ₗ[K] R ⊗[K] W) : Module.End K (R ⊗[K] W) :=
  TensorProduct.lift (LinearMap.compl₂ (leftMul K W ∘ₗ σ.toLinearMap) Φ)

/-- The twist on a tensor. -/
theorem twist_tmul (σ : R →ₐ[K] R) (Φ : W →ₗ[K] R ⊗[K] W) (r : R) (w : W) :
    twist σ Φ (r ⊗ₜ w) = leftMul K W (σ r) (Φ w) :=
  rfl

/-- The twisted operator. -/
noncomputable def twistedOperator (σ : R →ₐ[K] R) (d : Module.End K R)
    (Φ : W →ₗ[K] R ⊗[K] W) : Module.End K (R ⊗[K] W) :=
  d.rTensor W + twist σ Φ

variable {n : ℕ} {σ : R →ₐ[K] R} {d ι : Module.End K R} {β γ θ : Matrix (Fin n) (Fin n) R}
  {S₀ : Set R}

/-- The contraction of a multiple. -/
theorem IsSliceComplex.ι_leftMul (h : IsSliceComplex σ d ι β γ θ S₀) (a : R) (x : R ⊗[K] W) :
    ι.rTensor W (leftMul K W a x) =
      leftMul K W (ι a) x + leftMul K W (σ a) (ι.rTensor W x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w =>
    rw [leftMul_tmul, LinearMap.rTensor_tmul, h.ι_mul, leftMul_tmul, LinearMap.rTensor_tmul,
      leftMul_tmul, add_tmul]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

/-- A projection along the other eigenspaces kills the products with its kernel. -/
theorem IsSliceComplex.proj_mul_eq_zero [CharZero K] (h : IsSliceComplex σ d ι β γ θ S₀)
    {π : Module.End K R} (hπL : π * (d * ι + ι * d) = 0)
    (hfix : ∀ y ∈ Algebra.adjoin K S₀, π y = y) {a : R} (ha : π a = 0) (b : R) :
    π (a * b) = 0 := by
  set L := d * ι + ι * d with hL
  have hpos : ∀ (m : ℕ) (x : R), x ∈ L.eigenspace ((m + 1 : ℕ) : K) → π x = 0 := fun m x hx => by
    have h0 := LinearMap.congr_fun hπL x
    rw [Module.End.mul_apply, Module.End.mem_eigenspace_iff.1 hx, map_smul,
      LinearMap.zero_apply] at h0
    exact (smul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 m.succ_ne_zero)
  have key : ∀ x ∈ ⨆ k : ℕ, L.eigenspace (k : K), π (x * b) = π (π x * b) := fun x hx => by
    induction hx using Submodule.iSup_induction' with
    | mem k y hy =>
      rcases k with _ | k
      · rw [hfix y (h.mem_adjoin_of_euler_eq_zero (by
          rw [Module.End.mem_eigenspace_iff.1 hy, Nat.cast_zero, zero_smul]))]
      · rw [hpos k y hy, zero_mul, map_zero]
        have hb : b ∈ ⨆ k : ℕ, L.eigenspace (k : K) :=
          h.iSup_eigenspace_eq_top.symm ▸ Submodule.mem_top
        induction hb using Submodule.iSup_induction' with
        | mem l z hz =>
          refine hpos (k + l) _ (Module.End.mem_eigenspace_iff.2 ?_)
          rw [hL, h.euler_mul, ← hL, Module.End.mem_eigenspace_iff.1 hy,
            Module.End.mem_eigenspace_iff.1 hz, smul_mul_assoc, mul_smul_comm, ← add_smul]
          congr 1
          push_cast
          ring
        | zero => rw [mul_zero, map_zero]
        | add z z' _ _ hz hz' => rw [mul_add, map_add, hz, hz', add_zero]
    | zero => simp
    | add y y' _ _ hy hy' => simp only [add_mul, map_add, hy, hy']
  rw [key a (h.iSup_eigenspace_eq_top.symm ▸ Submodule.mem_top), ha, zero_mul, map_zero]

/-- The projection along the other eigenspaces is multiplicative. -/
theorem IsSliceComplex.proj_mul [CharZero K] (h : IsSliceComplex σ d ι β γ θ S₀)
    {π J : Module.End K R} (hπL : π * (d * ι + ι * d) = 0)
    (hLJ : (d * ι + ι * d) * J = 1 - π) (hmem : ∀ x, π x ∈ Algebra.adjoin K S₀)
    (hfix : ∀ y ∈ Algebra.adjoin K S₀, π y = y) (a b : R) : π (a * b) = π a * π b := by
  have h1 : π ((a - π a) * b) = 0 :=
    h.proj_mul_eq_zero hπL hfix (by rw [map_sub, hfix _ (hmem a), sub_self]) b
  have h2 : π (π a * (b - π b)) = 0 := by
    have hb : (d * ι + ι * d) (J b) = b - π b := LinearMap.congr_fun hLJ b
    have hL : (d * ι + ι * d) (π a * J b) = π a * (b - π b) := by
      rw [h.euler_mul, h.euler_adjoin (hmem a), zero_mul, zero_add, hb]
    rw [← hL]
    exact LinearMap.congr_fun hπL _
  calc π (a * b) = π ((a - π a) * b + π a * (b - π b) + π a * π b) := by
        congr 1
        noncomm_ring
    _ = π a * π b := by
        rw [map_add, map_add, h1, h2, zero_add, zero_add,
          hfix _ (mul_mem (hmem a) (hmem b))]

/-- The anticommutator of the twisted operator and the contraction differs from the Euler operator
by the contraction of the twist. -/
theorem IsSliceComplex.twisted_anticommutator (h : IsSliceComplex σ d ι β γ θ S₀)
    (Φ : W →ₗ[K] R ⊗[K] W) (r : R) (w : W) :
    twistedOperator σ d Φ (ι.rTensor W (r ⊗ₜ w)) + ι.rTensor W (twistedOperator σ d Φ (r ⊗ₜ w)) -
        (d * ι + ι * d).rTensor W (r ⊗ₜ w) =
      leftMul K W r (ι.rTensor W (Φ w)) := by
  simp only [twistedOperator, LinearMap.add_apply, LinearMap.rTensor_tmul, twist_tmul, map_add,
    h.ι_leftMul, h.σ_σ, h.σ_ι, map_neg, LinearMap.neg_apply, Module.End.mul_apply, add_tmul]
  abel

/-- **Contraction to the slice.**  A twisted complex is homotopy equivalent to its restriction to
the slice, by maps commuting with all symmetries of the operator, the contraction and the Euler
operator. -/
theorem IsSliceComplex.exists_twist_contraction [CharZero K]
    (h : IsSliceComplex σ d ι β γ θ S₀) {Φ : W →ₗ[K] R ⊗[K] W} {G : ℕ → Submodule K W}
    (hG0 : G 0 = ⊥) (hmono : Monotone G) (hex : ∀ w, ∃ j, w ∈ G j)
    (hΦ : ∀ j, ∀ w ∈ G (j + 1),
      ι.rTensor W (Φ w) ∈ TensorContraction.tensorFiltration R (G j))
    {F : R} (hF : F ∈ Algebra.adjoin K S₀) (hσF : σ F = F)
    (hsq : ∀ x, twistedOperator σ d Φ (twistedOperator σ d Φ x) = leftMul K W F x) :
    ∃ π : Module.End K R, (∀ x, π x ∈ Algebra.adjoin K S₀) ∧
      (∀ y ∈ Algebra.adjoin K S₀, π y = y) ∧ (∀ a b, π a = 0 → π (a * b) = 0) ∧ Commute d π ∧
      ∃ i k : Module.End K (R ⊗[K] W),
        (∀ x, π.rTensor W (i x) = π.rTensor W x) ∧ (∀ x, i (π.rTensor W x) = i x) ∧
        (∀ x, π.rTensor W x = x →
          twistedOperator σ d Φ (i x) = i (π.rTensor W (twistedOperator σ d Φ x))) ∧
        (∀ x, x - i x = twistedOperator σ d Φ (k x) + k (twistedOperator σ d Φ x)) ∧
        ∀ S : Module.End K (R ⊗[K] W), Commute S (twistedOperator σ d Φ) →
          Commute S (ι.rTensor W) → Commute S (π.rTensor W) → Commute S i ∧ Commute S k := by
  obtain ⟨π, J, hππ, hπL, hπJ, hJL, hLJ, hmem, hfix, hdπ, hιπ, hall⟩ := h.exists_projection
  have hideal : ∀ a b, π a = 0 → π (a * b) = 0 := fun a b ha => h.proj_mul_eq_zero hπL hfix ha b
  have hσπ : ∀ r, π r = 0 → π (σ r) = 0 := fun r hr => by
    have hc : Commute σ.toLinearMap (d * ι + ι * d) := by
      refine LinearMap.ext fun x => ?_
      simp only [Module.End.mul_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, map_add,
        h.σ_d, h.σ_ι, map_neg, neg_neg]
    have := LinearMap.congr_fun (hall _ hc).1.eq r
    simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, hr, map_zero] at this
    exact this.symm
  refine ⟨π, hmem, hfix, hideal, hdπ, TensorContraction.exists_homotopy_inverse_range
    (L₀ := d * ι + ι * d) (J := J) (G := G)
    (fun r hr => (LinearMap.congr_fun hιπ.eq r).symm.trans (by
      rw [Module.End.mul_apply, hr, map_zero]))
    hπL hπJ hJL hLJ hππ hG0 hmono hex (fun x hx => ?_) (fun j x hx => ?_) (fun y hy => ?_)
    (fun x hx => ?_)⟩
  · have hmul : ∀ a, π a = 0 → ∀ y : R ⊗[K] W, π.rTensor W (leftMul K W a y) = 0 :=
      fun a ha y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul r w => rw [leftMul_tmul, LinearMap.rTensor_tmul, hideal a r ha, zero_tmul]
        | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
    rw [show x = (1 - π).rTensor W x by
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, hx, sub_zero]
      exact (LinearMap.rTensor_id_apply W R x).symm]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r w =>
      have h1 : π ((1 - π) r) = 0 := by
        rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← Module.End.mul_apply, hππ,
          sub_self]
      rw [twistedOperator, LinearMap.rTensor_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul,
        twist_tmul, map_add, hmul _ (hσπ _ h1), LinearMap.rTensor_tmul, add_zero,
        ← Module.End.mul_apply π d, ← hdπ.eq, Module.End.mul_apply, h1, map_zero, zero_tmul]
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  · obtain ⟨z, rfl⟩ := hx
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r w =>
      rw [LinearMap.lTensor_tmul, h.twisted_anticommutator]
      exact TensorContraction.rTensor_mem_tensorFiltration _ (hΦ j w w.2)
    | add a b ha hb =>
      convert add_mem ha hb using 1
      simp only [map_add]
      abel
  · have hfixed : ∀ z : R ⊗[K] W,
        π.rTensor W (leftMul K W F (π.rTensor W z)) = leftMul K W F (π.rTensor W z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r w =>
        rw [LinearMap.rTensor_tmul, leftMul_tmul, LinearMap.rTensor_tmul,
          hfix _ ((Algebra.adjoin K S₀).mul_mem hF (hmem r))]
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hsq, ← hy]
    exact hfixed y
  · rw [hsq, hsq, h.ι_leftMul, hσF, twistedDerivation_eq_zero_of_mem_adjoin h.ι_mul h.ι_S₀ hF,
      map_zero, LinearMap.zero_apply, zero_add]

end OblomkovRozansky
