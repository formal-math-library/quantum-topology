import Canon.Lemmas.StatementNotions.GenusOne.SemilinearRange
import Canon.Lemmas.StatementNotions.GenusOne.SliceTorsion
import Canon.Lemmas.StatementNotions.GenusOne.TwistedLattice

/-!
# Semilinear automorphisms of quotients

A matrix that intertwines an action of an algebra on `V ⊗ D` with a twist of this action gives a
semilinear automorphism of `V ⊗ D`.  If it commutes with a matrix `X`, it keeps the kernel of the
largest quotient of `V ⊗ D e` without torsion on which `X` is the scalar `χ`.

## Main result

* `StatementNotions.GenusOne.exists_semilinear_quotient_of_mul`
-/

open TensorProduct Module MulOpposite
open scoped Matrix

namespace StatementNotions.GenusOne

variable {R S F D H ι : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  [Module.Flat R S] [Ring F] [Algebra R F] [Ring D] [Algebra R D] [CommRing H] [Algebra R H]
  [Algebra H D] [IsScalarTower R H D] [Fintype ι] [DecidableEq ι]

omit [IsDomain R] in
/-- Induction over the vectors in the kernel of the extension of a linear map. -/
private theorem induction_ker {P : Type*} [AddCommGroup P] [Module R P] (f : (ι → D) →ₗ[R] P)
    {motive : (ι → S ⊗[R] D) → Prop} (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v + w))
    (tmul : ∀ s w, f w = 0 → motive fun i => s ⊗ₜ w i) {w : ι → S ⊗[R] D}
    (hw : f.baseChange S ((TensorProduct.piRight R S S fun _ => D).symm w) = 0) : motive w := by
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map f) _).1 hw
  obtain rfl : w = TensorProduct.piRight R S S (fun _ => D) (f.ker.subtype.lTensor S z) := by
    rw [hz, LinearEquiv.apply_symm_apply]
  clear hz hw
  induction z with
  | zero => simpa using zero
  | add z z' h h' => rw [map_add, map_add]; exact add _ _ h h'
  | tmul s w => exact tmul s w w.2

/-- **The semilinear map of a quotient**: a matrix that intertwines an action on `V ⊗ D` with its
twist gives a semilinear automorphism of the quotient of `V ⊗ D e` by the image of `X - χ`, up to
torsion, if the idempotent `e` is equivalent to its twist. -/
theorem exists_semilinear_quotient_of_mul {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [IsTorsionFree R N] [Module F N] [IsScalarTower R F N] [Module H N]
    [IsScalarTower R H N]
    {δ : F →ₐ[R] Matrix ι ι D} {X : Matrix ι ι D} {χ : H} {e : D} {π : (ι → D) →ₗ[R] N}
    (hπ : Function.Surjective π) (hπF : ∀ (a : F) w, π (δ a *ᵥ w) = a • π w)
    (hπH : ∀ (c : H) w, π (c • w) = c • π w)
    (hπ0 : ∀ w, π w = 0 ↔ ∃ r : R, r ≠ 0 ∧ ∃ u : ι → D, ∀ i,
      r • (w i * e) = ((X *ᵥ u) i - χ • u i) * e)
    {ψ : S ≃+* S} {θ : S ⊗[R] F ≃+* S ⊗[R] F} {θ' : S ⊗[R] D ≃+* S ⊗[R] D}
    {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hψ : ∀ s, θ' (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hκ : ∀ c, θ' (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c) =
      Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c))
    (hχ : κ (1 ⊗ₜ χ) = 1 ⊗ₜ χ) {δ' : S ⊗[R] F →+* Matrix ι ι (S ⊗[R] D)}
    (hδ' : ∀ s a, δ' (s ⊗ₜ a) = (δ a).map fun d => s ⊗ₜ d) {T : (Matrix ι ι (S ⊗[R] D))ˣ}
    (hT : ∀ u, T * δ' (θ u) = (δ' u).map θ' * T)
    (hTX : T * X.map (fun d => (1 : S) ⊗ₜ[R] d) = (X.map fun d => θ' (1 ⊗ₜ d)) * T)
    (he : e * e = e) {a b : S ⊗[R] D} (ha : θ' (1 ⊗ₜ e) * a = a * (1 ⊗ₜ e))
    (hb : (1 ⊗ₜ e) * b = b * θ' (1 ⊗ₜ e)) {r : R} (hr : r ≠ 0)
    (hab : r • (a * b - θ' (1 ⊗ₜ e)) = 0) (hba : r • (b * a - 1 ⊗ₜ e) = 0) :
    ∃ σ : Extend R S N ≃+ Extend R S N, (∀ (u : S ⊗[R] F) n, σ (u • n) = θ u • σ n) ∧
      ∀ (c : S ⊗[R] H) n, σ (c • n) = κ c • σ n := by
  let m := Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D)
  have hreg (ψ : S ≃+* S) {r : R} (hr : r ≠ 0) {x : Extend R S N}
      (h : ψ (algebraMap R S r) • x = 0) : x = 0 := eq_zero_of_map_smul_eq_zero ψ hr h
  -- the projection to the lattice
  let p : (ι → S ⊗[R] D) →ₗ[S] Extend R S N :=
    Extend.baseMap S π ∘ₗ (TensorProduct.piRight R S S fun _ => D).symm.toLinearMap
  have hp (s : S) (w : ι → D) : p (fun i => s ⊗ₜ w i) = Extend.tmul R S s (π w) := by
    change Extend.baseMap S π ((TensorProduct.piRight R S S fun _ => D).symm fun i => s ⊗ₜ w i) = _
    rw [TensorProduct.piRight_symm_apply]
    rfl
  -- `X - χ`
  let M : Matrix ι ι (S ⊗[R] D) := X.map (fun d => (1 : S) ⊗ₜ[R] d) - Matrix.scalar ι (m (1 ⊗ₜ χ))
  have hM : T * M = M.map θ' * T := by
    have h := mul_scalar_eq_map_mul (T := T.1) hκ (1 ⊗ₜ χ)
    rw [hχ] at h
    rw [Matrix.map_sub _ (map_sub θ'), sub_mul, mul_sub, h, hTX]
    rfl
  have hMu (s : S) (u : ι → D) :
      M *ᵥ (fun i => s ⊗ₜ u i) = fun i => s ⊗ₜ ((X *ᵥ u) i - χ • u i) := by
    ext i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, tmul_sub]
    simp [m, Matrix.mulVec, dotProduct, tmul_sum, Algebra.smul_def]
  have hMp (u) : p (M *ᵥ u) = 0 := by
    refine induction_ker (0 : (ι → D) →ₗ[R] N) (motive := fun u => p (M *ᵥ u) = 0) (by simp)
      (fun v w hv hw => by rw [Matrix.mulVec_add, map_add, hv, hw, add_zero]) (fun s u _ => ?_)
      (by simp)
    rw [hMu, hp, (hπ0 _).2 ⟨1, one_ne_zero, u, fun i => one_smul R _⟩, Extend.tmul_zero]
  -- the factor `e` on the right
  have hep (v) (hv : op ((1 : S) ⊗ₜ[R] e) • v = 0) : p v = 0 := by
    refine induction_ker ((LinearMap.mulRight R e).compLeft ι) (motive := fun v => p v = 0)
      (by simp) (fun v w hv hw => by rw [map_add, hv, hw, add_zero]) (fun s w hw => ?_) ?_
    · rw [hp, (hπ0 _).2 ⟨1, one_ne_zero, 0, fun i => ?_⟩, Extend.tmul_zero]
      simpa using congrFun hw i
    · have h (y : S ⊗[R] (ι → D)) : TensorProduct.piRight R S S (fun _ => D)
          (((LinearMap.mulRight R e).compLeft ι).baseChange S y) =
          op ((1 : S) ⊗ₜ[R] e) • TensorProduct.piRight R S S (fun _ => D) y := by
        induction y with
        | zero => simp
        | add y y' h h' => simp only [map_add, h, h', smul_add]
        | tmul s w => ext i; simp
      refine (TensorProduct.piRight R S S fun _ => D).injective ?_
      rw [h, LinearEquiv.apply_symm_apply, hv, map_zero]
  -- the kernel of the projection is stable
  have key {ψ : S ≃+* S} {s : (ι → S ⊗[R] D) →+ ι → S ⊗[R] D} (hs : ∀ a w, s (a • w) = ψ a • s w)
      (hsM : ∀ w, s (M *ᵥ w) = M *ᵥ s w)
      (hse : ∀ w, s (op ((1 : S) ⊗ₜ[R] e) • w) = op ((1 : S) ⊗ₜ[R] e) • s w) {w}
      (hw : p w = 0) : p (s w) = 0 := by
    refine induction_ker π (motive := fun w => p (s w) = 0) (by simp)
      (fun v w hv hw => by rw [map_add, map_add, hv, hw, add_zero]) (fun a w hw => ?_) hw
    obtain ⟨r, hr, u, hu⟩ := (hπ0 w).1 hw
    have h1 : (fun i => a ⊗ₜ[R] w i) = a • fun i => (1 : S) ⊗ₜ[R] w i := by
      ext i
      simp [smul_tmul']
    have h2 : op ((1 : S) ⊗ₜ[R] e) • (algebraMap R S r • (fun i => (1 : S) ⊗ₜ[R] w i) -
        M *ᵥ fun i => (1 : S) ⊗ₜ[R] u i) = 0 := by
      ext i
      have h := congrArg (fun d => (1 : S) ⊗ₜ[R] d) (hu i)
      rw [hMu]
      simp only [tmul_smul] at h
      simp [sub_mul, h]
    have h3 := hep (s (algebraMap R S r • (fun i => (1 : S) ⊗ₜ[R] w i) -
      M *ᵥ fun i => (1 : S) ⊗ₜ[R] u i)) (by rw [← hse, h2, map_zero])
    rw [map_sub, map_sub, hsM, hMp, sub_zero, hs, map_smul] at h3
    rw [h1, hs, map_smul, hreg ψ hr h3, smul_zero]
  -- the semilinear maps of vectors
  let s₀ := twistVector θ' T 1
  have hs₀ (c : S) (w) : s₀ (c • w) = ψ c • s₀ w := by
    have h : θ' ∘ (c • w) = ψ c • (θ' ∘ w) := funext fun i => by
      change θ' (c • w i) = ψ c • θ' (w i)
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * θ' (w i)) (hψ c)
    change twistVector θ' T 1 (c • w) = ψ c • twistVector θ' T 1 w
    rw [twistVector_apply, h, Matrix.mulVec_smul, smul_comm, twistVector_apply]
  have hs₀e (w) : s₀ (op ((1 : S) ⊗ₜ[R] e) • w) = op (θ' ((1 : S) ⊗ₜ[R] e)) • s₀ w :=
    twistVector_op_smul (by rw [Units.val_one, mul_one, one_mul]) w
  let s : (ι → S ⊗[R] D) →+ ι → S ⊗[R] D :=
    (DistribSMul.toAddMonoidHom _ (op a)).comp s₀.toAddMonoidHom
  let s' : (ι → S ⊗[R] D) →+ ι → S ⊗[R] D :=
    s₀.symm.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (op b))
  have hsT {M M' : Matrix ι ι (S ⊗[R] D)} (h : T * M' = M.map θ' * T) (w) :
      s (M *ᵥ w) = M' *ᵥ s w := by
    change op a • s₀ (M *ᵥ w) = M' *ᵥ (op a • s₀ w)
    rw [Matrix.mulVec_smul]
    exact congrArg (op a • ·) (twistVector_mulVec h w)
  have hs0 {w} (hw : p w = 0) : p (s w) = 0 := by
    refine key (ψ := ψ) (fun c w => ?_) (hsT hM) (fun w => ?_) hw
    · exact (congrArg (op a • ·) (hs₀ c w)).trans (smul_comm _ _ _)
    · change op a • s₀ _ = op _ • op a • s₀ w
      rw [hs₀e, smul_smul, smul_smul, ← op_mul, ← op_mul, ha]
  have hs0' {w} (hw : p w = 0) : p (s' w) = 0 := by
    refine key (ψ := ψ.symm) (fun c w => s₀.injective ?_) (fun w => s₀.injective ?_)
      (fun w => s₀.injective ?_) hw
    · change s₀ (s₀.symm (op b • c • w)) = s₀ (ψ.symm c • s₀.symm (op b • w))
      rw [hs₀, s₀.apply_symm_apply, s₀.apply_symm_apply, ψ.apply_symm_apply, smul_comm]
    · change s₀ (s₀.symm (op b • (M *ᵥ w))) = s₀ (M *ᵥ s₀.symm (op b • w))
      rw [show s₀ (M *ᵥ s₀.symm (op b • w)) = M *ᵥ s₀ (s₀.symm (op b • w)) from
        twistVector_mulVec hM _, s₀.apply_symm_apply, s₀.apply_symm_apply, Matrix.mulVec_smul]
    · change s₀ (s₀.symm (op b • op ((1 : S) ⊗ₜ[R] e) • w)) =
        s₀ (op ((1 : S) ⊗ₜ[R] e) • s₀.symm (op b • w))
      rw [hs₀e, s₀.apply_symm_apply, s₀.apply_symm_apply, smul_smul, smul_smul, ← op_mul, ← op_mul,
        hb]
  -- they are inverse to each other on the lattice
  have hpe (w) : p (op ((1 : S) ⊗ₜ[R] e) • w) = p w := by
    rw [← sub_eq_zero, ← map_sub]
    refine hep _ ?_
    rw [smul_sub, smul_smul, ← op_mul, Algebra.TensorProduct.tmul_mul_tmul, he, mul_one, sub_self]
  have hop {d : S ⊗[R] D} (hd : r • d = 0) (w : ι → S ⊗[R] D) :
      algebraMap R S r • op d • w = 0 := by
    ext i
    change algebraMap R S r • (w i * d) = 0
    rw [← mul_smul_comm, algebraMap_smul, hd, mul_zero]
  have hss' (w) : p (s (s' w)) = p w := by
    have h : s (s' w) - op ((1 : S) ⊗ₜ[R] e) • w = op (b * a - (1 : S) ⊗ₜ[R] e) • w := by
      change op a • s₀ (s₀.symm (op b • w)) - _ = _
      rw [s₀.apply_symm_apply, smul_smul, ← op_mul, op_sub, sub_smul]
    rw [← hpe w, ← sub_eq_zero, ← map_sub, h]
    refine hreg (RingEquiv.refl S) hr ?_
    rw [RingEquiv.refl_apply, ← map_smul, hop hba, map_zero]
  have hs's (w) : p (s' (s w)) = p w := by
    have h : s' (s w) - op ((1 : S) ⊗ₜ[R] e) • w =
        s₀.symm (op (a * b - θ' ((1 : S) ⊗ₜ[R] e)) • s₀ w) := s₀.injective <| by
      change s₀ (s₀.symm (op b • op a • s₀ w) - _) = _
      rw [map_sub, s₀.apply_symm_apply, s₀.apply_symm_apply, hs₀e, smul_smul, ← op_mul, op_sub,
        sub_smul]
    rw [← hpe w, ← sub_eq_zero, ← map_sub, h]
    refine hreg ψ.symm hr ?_
    rw [← map_smul]
    refine (congrArg p (s₀.injective ?_)).trans (map_zero p)
    rw [hs₀, ψ.apply_symm_apply, s₀.apply_symm_apply, hop hab, map_zero]
  have hpsurj : Function.Surjective p := (LinearMap.lTensor_surjective S hπ).comp
    (TensorProduct.piRight R S S fun _ => D).symm.surjective
  obtain ⟨σ, hσ⟩ : ∃ σ : Extend R S N ≃+ Extend R S N, ∀ w, σ (p w) = p (s w) :=
    exists_addEquiv_of_ker (f := p.toAddMonoidHom) (f' := p.toAddMonoidHom.comp s) hpsurj
      (fun n => by
        obtain ⟨w, rfl⟩ := hpsurj n
        exact ⟨s' w, hss' w⟩)
      fun w => ⟨hs0, fun h => (hs's w).symm.trans (hs0' h)⟩
  -- the two actions
  have hpF (u : S ⊗[R] F) (w) : u • p w = p (δ' u *ᵥ w) := by
    induction u with
    | zero => simp
    | add u u' h h' => rw [add_smul, map_add, Matrix.add_mulVec, map_add, h, h']
    | tmul s a =>
      refine induction_ker (0 : (ι → D) →ₗ[R] N)
        (motive := fun w => (s ⊗ₜ[R] a) • p w = p (δ' (s ⊗ₜ[R] a) *ᵥ w)) (by simp)
        (fun v w hv hw => by rw [Matrix.mulVec_add, map_add, smul_add, map_add, hv, hw])
        (fun t w _ => ?_) (by simp)
      rw [hp, Extend.tmul_smul_tmul, ← hπF, ← hp]
      congr 1
      ext i
      simp [hδ', Matrix.mulVec, dotProduct, tmul_sum]
  have hpH (c : S ⊗[R] H) (w) : c • p w = p (Matrix.scalar ι (m c) *ᵥ w) := by
    induction c with
    | zero => simp
    | add u u' h h' => rw [add_smul, map_add, map_add, Matrix.add_mulVec, map_add, h, h']
    | tmul s a =>
      refine induction_ker (0 : (ι → D) →ₗ[R] N)
        (motive := fun w => (s ⊗ₜ[R] a) • p w = p (Matrix.scalar ι (m (s ⊗ₜ[R] a)) *ᵥ w)) (by simp)
        (fun v w hv hw => by rw [Matrix.mulVec_add, map_add, smul_add, map_add, hv, hw])
        (fun t w _ => ?_) (by simp)
      rw [hp, Extend.tmul_smul_tmul, ← hπH, ← hp]
      congr 1
      ext i
      simp [m, Matrix.mulVec_diagonal, Algebra.smul_def]
  refine ⟨σ, fun u n => ?_, fun c n => ?_⟩
  · obtain ⟨w, rfl⟩ := hpsurj n
    rw [hpF, hσ, hσ, hpF]
    exact congrArg p (hsT (hT u) w)
  · obtain ⟨w, rfl⟩ := hpsurj n
    rw [hpH, hσ, hσ, hpH]
    exact congrArg p (hsT (mul_scalar_eq_map_mul hκ c) w)

end StatementNotions.GenusOne
