import Canon.Models.TuraevBraid.Stabilization

namespace TuraevBraid

open TensorProduct

section AddStrand

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The placement of `addStrand β` on `V^{⊗(n+2)}` as `ρ(β) ⊗ id` holds for every `β` once it
holds for the generators `σ_i` of `B_{n+1}`. -/
theorem addStrand_placement_of_generators (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h₁ : TuraevBraid.ArtinRelatorsActTrivially S (n + 1))
    (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2))
    (hgen : ∀ i : Fin n,
      (QuantumGroup.braidWordHom S.R (n + 2) (FreeGroup.of i.castSucc)).toLinearMap =
        (lastSplit (n + 1)).conj
          ((QuantumGroup.braidWordHom S.R (n + 1)
            (FreeGroup.of i)).toLinearMap.rTensor V))
    (β : BraidGroup (n + 1)) :
    (braidGroupRep S (n + 2) h₂ (BraidGroup.addStrand n β)).toLinearMap =
      (lastSplit (n + 1)).conj ((braidGroupRep S (n + 1) h₁ β).toLinearMap.rTensor V) := by
  set ρ₂ := TuraevBraid.braidGroupRep S (n + 2) h₂
  set ρ₁ := TuraevBraid.braidGroupRep S (n + 1) h₁
  have hmul : ∀ x y : BraidGroup (n + 1),
      (lastSplit (n + 1)).conj ((ρ₁ (x * y)).toLinearMap.rTensor V) =
        (lastSplit (n + 1)).conj ((ρ₁ x).toLinearMap.rTensor V) *
          (lastSplit (n + 1)).conj ((ρ₁ y).toLinearMap.rTensor V) := fun x y =>
    LinearMap.ext fun v => by
      simp [LinearEquiv.conj_apply_apply, map_mul, ← LinearMap.rTensor_comp_apply]
      rfl
  have hβ : β ∈ Subgroup.closure (Set.range (PresentedGroup.of :
      Fin (n + 1 - 1) → BraidGroup (n + 1))) :=
    (PresentedGroup.closure_range_of _) ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have h1 := braidGroupRep_of S (n + 1) h₁ i
    have h2 := braidGroupRep_of S (n + 2) h₂ (Fin.castSucc i)
    have ha : BraidGroup.addStrand n (PresentedGroup.of i) =
        BraidGroup.sigma (n := n + 2) (Fin.castSucc i) :=
      PresentedGroup.toGroup.of _
    rw [ha]
    exact (congrArg LinearEquiv.toLinearMap h2).trans
      ((hgen i).trans (congrArg (fun e : ⨂[K]^(n + 1) V ≃ₗ[K] ⨂[K]^(n + 1) V =>
        (lastSplit (n + 1)).conj (e.toLinearMap.rTensor V)) h1.symm))
  | one =>
    rw [map_one, map_one, map_one]
    show (LinearEquiv.refl K _).toLinearMap =
      (lastSplit (n + 1)).conj ((LinearEquiv.refl K _).toLinearMap.rTensor V)
    refine LinearMap.ext fun v => ?_
    simp
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, LinearEquiv.coe_toLinearMap_mul, hx, hy]
    exact (hmul x y).symm
  | inv x _ hx =>
    refine LinearMap.ext fun v => ?_
    apply (ρ₂ (BraidGroup.addStrand n x)).injective
    have h := LinearMap.congr_fun hx
      ((lastSplit (n + 1)).conj ((ρ₁ x⁻¹).toLinearMap.rTensor V) v)
    refine Eq.trans ?_ h.symm
    have e2 : ρ₂ (BraidGroup.addStrand n x) (ρ₂ (BraidGroup.addStrand n x⁻¹) v) = v := by
      rw [map_inv, map_inv]
      exact LinearEquiv.apply_symm_apply _ v
    refine Eq.trans e2 ?_
    have e1 : (ρ₁ x).toLinearMap ∘ₗ (ρ₁ x⁻¹).toLinearMap = LinearMap.id :=
      LinearMap.ext fun w => by
        rw [map_inv]
        exact LinearEquiv.apply_symm_apply _ w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply, e1, LinearMap.rTensor_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]

end AddStrand

end TuraevBraid

namespace TuraevBraid

/-- Adding a strand does not change the writhe. -/
theorem writheHom_addStrand (n : ℕ) (β : BraidGroup (n + 1)) :
    writheHom (n + 2) (BraidGroup.addStrand n β) = writheHom (n + 1) β := by
  have hβ : β ∈ Subgroup.closure (Set.range (PresentedGroup.of :
      Fin (n + 1 - 1) → BraidGroup (n + 1))) :=
    (PresentedGroup.closure_range_of _) ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have ha : BraidGroup.addStrand n (PresentedGroup.of i) =
        BraidGroup.sigma (n := n + 2) (Fin.castSucc i) :=
      PresentedGroup.toGroup.of _
    rw [ha]
    exact (writheHom_sigma _ _).trans (writheHom_sigma (n + 1) i).symm
  | one => rw [map_one, map_one, map_one]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | inv x _ hx =>
    have h1 := map_inv (writheHom (n + 2)) (BraidGroup.addStrand n x)
    have h2 := map_inv (BraidGroup.addStrand n) x
    have h3 := map_inv (writheHom (n + 1)) x
    exact ((congrArg (writheHom (n + 2)) h2).trans h1).trans
      ((congrArg (·⁻¹) hx).trans h3.symm)

/-- The writhe of the stabilized braid `addStrand β · σ_{n+1}^{ε}` is the writhe of `β` plus `ε`. -/
theorem writheHom_stab (n : ℕ) (β : BraidGroup (n + 1)) (ε : ℤˣ) :
    writheHom (n + 2) (BraidGroup.addStrand n β * BraidGroup.sigma (n := n + 2) (Fin.last n) ^
        (ε : ℤ)) = writheHom (n + 1) β * Multiplicative.ofAdd (ε : ℤ) := by
  rw [map_mul, writheHom_addStrand, map_zpow, writheHom_sigma, ← ofAdd_zsmul, smul_eq_mul,
    mul_one]

end TuraevBraid

namespace TuraevBraid

open TensorProduct TensorPower

/-- Pure tensors in a tensor power (`PiTensorProduct.tprod`). -/
local notation "tp" => PiTensorProduct.tprod

section Splits

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `lastSplit k` on `x ⊗ v` is `mulEquiv` on `x ⊗ v`, the factor `v` read in `V^{⊗1}`. -/
theorem lastSplit_tmul (k : ℕ) (x : ⨂[K]^k V) (v : V) :
    TuraevBraid.lastSplit k (x ⊗ₜ v) =
      mulEquiv (n := k) (m := 1) (x ⊗ₜ tp K (fun _ : Fin 1 => v)) := by
  simp [TuraevBraid.lastSplit, PiTensorProduct.subsingletonEquiv_symm_apply']

/-- The splitting `V^{⊗n} ⊗ (V ⊗ V) ≃ V^{⊗(n+2)}` by the last two factors agrees with `mulEquiv`
and `tensorSquareEquiv`. -/
theorem lastTwoSplit_tmul (n : ℕ) (x : ⨂[K]^n V) (t : V ⊗[K] V) :
    lastTwoSplit n (x ⊗ₜ t) = mulEquiv (n := n) (m := 2) (x ⊗ₜ tensorSquareEquiv t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul a b =>
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [← TensorProduct.smul_tmul', map_smul]
      congr 1
      simp only [TuraevBraid.lastTwoSplit, LinearEquiv.trans_apply, TensorProduct.assoc_symm_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, lastSplit_tmul,
        TuraevBraid.mulEquiv_tmul_tprod, TuraevBraid.tensorSquareEquiv_tmul]
      congr 1
      funext k
      simp only [TuraevBraid.append_apply_dite, TuraevBraid.vecTwo_apply]
      split_ifs <;> first | rfl | omega
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]

end Splits

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- (B1) The braid `addStrand β` acts on `V^{⊗(n+2)}` as `ρ(β) ⊗ id`, placed along
`lastSplit (n + 1)`. -/
theorem addStrand_placement (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h₁ : TuraevBraid.ArtinRelatorsActTrivially S (n + 1))
    (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2)) (β : BraidGroup (n + 1)) :
    (braidGroupRep S (n + 2) h₂ (BraidGroup.addStrand n β)).toLinearMap =
      (TuraevBraid.lastSplit (n + 1)).conj
        ((braidGroupRep S (n + 1) h₁ β).toLinearMap.rTensor V) := by
  have h := TuraevBraid.braidGroupRepresentation_addStrand S.R n h₁ h₂ β
  unfold TuraevBraid.braidGroupRep
  rw [h]
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (TuraevBraid.lastSplit (K := K) (V := V) (n + 1)).surjective v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, lastSplit_tmul, lastSplit_tmul, TuraevBraid.extendRight_mulEquiv]
    rfl

/-- (B2) The last generator `σ_{n+1}` of `B_{n+2}` acts on `V^{⊗(n+2)}` as `id^{⊗n} ⊗ R`, placed
along `lastTwoSplit n`. -/
theorem lastGenerator_placement (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2)) :
    (braidGroupRep S (n + 2) h₂ (BraidGroup.sigma (n := n + 2) (Fin.last n))).toLinearMap =
      (TuraevBraid.lastTwoSplit n).conj (S.R.toLinearMap.lTensor (⨂[K]^n V)) := by
  have hσ : TuraevBraid.braidGroupRep S (n + 2) h₂ (BraidGroup.sigma (n := n + 2) (Fin.last n)) =
      QuantumGroup.braidGeneratorAction S.R (n + 2) (Fin.last n : Fin (n + 2 - 1)) :=
    PresentedGroup.toGroup.of h₂
  rw [hσ]
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (TuraevBraid.lastTwoSplit (K := K) (V := V) n).surjective v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x t =>
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, lastTwoSplit_tmul, lastTwoSplit_tmul,
      TuraevBraid.braidGeneratorAction_last_mulEquiv]
    rfl

/-- Markov move M2. Stabilization `β ↦ addStrand β · σ_{n+1}^{±1}` from `B_{n+1}` into
`B_{n+2}` multiplies the enhanced trace by `a^{±1} b`. -/
theorem stabilization (S : EnhancedYangBaxterOperator K V) : TuraevBraid.StabilizationStatement S :=
  TuraevBraid.stabilization_of_placement S (addStrand_placement S) (lastGenerator_placement S)

/-- The stabilization statement, unfolded. -/
theorem stabilization_unfolded (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h₁ : TuraevBraid.ArtinRelatorsActTrivially S (n + 1))
    (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2)) (β : BraidGroup (n + 1)) (ε : ℤˣ) :
    TuraevBraid.braidTrace S (n + 2) h₂
        (BraidGroup.addStrand n β * BraidGroup.sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)) =
      ((S.a ^ (ε : ℤ) * S.b : Kˣ) : K) * TuraevBraid.braidTrace S (n + 1) h₁ β :=
  stabilization S n h₁ h₂ β ε

end Operator

end TuraevBraid

namespace TuraevBraid

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Turaev's invariant of a braid `β ∈ B_n`: `a^{-w(β)} b^{-n} Tr(Φ(β) μ^{⊗n})`, `w` the writhe. -/
noncomputable def braidInvariant (S : EnhancedYangBaxterOperator K V) (x : Σ n, BraidGroup n) :
    K :=
  ((S.a ^ (-Multiplicative.toAdd (TuraevBraid.writheHom x.1 x.2)) * S.b ^ (-(x.1 : ℤ)) : Kˣ) : K) *
    TuraevBraid.braidTrace S x.1 (TuraevBraid.braidRelations S x.1) x.2

/-- On the braid of a word, `braidInvariant` is Turaev's invariant of the word. -/
theorem braidInvariant_wordProd (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    braidInvariant S ⟨n, TuraevBraid.wordProd n w⟩ = S.turaevInvariant n w := by
  rw [turaevInvariant_eq_braidTrace S n (braidRelations S n), braidInvariant]
  dsimp only
  rw [TuraevBraid.writheHom_wordProd, toAdd_ofAdd]

/-- `braidInvariant` is unchanged by conjugation in `B_n`. -/
theorem braidInvariant_conj (S : EnhancedYangBaxterOperator K V) (n : ℕ) (a b : BraidGroup n) :
    braidInvariant S ⟨n, a * b * a⁻¹⟩ = braidInvariant S ⟨n, b⟩ := by
  have hw : TuraevBraid.writheHom n (a * b * a⁻¹) = TuraevBraid.writheHom n b := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  unfold braidInvariant
  dsimp only
  rw [TuraevBraid.conjugation S n _ a b, hw]

/-- The scalar identity behind stabilization: `x y⁻¹ (z b⁻¹) (y b) = x z` for `y, b ≠ 0`. -/
theorem stab_scalar (x y z b : K) (hy : y ≠ 0) (hb : b ≠ 0) :
    x * y⁻¹ * (z * b⁻¹) * (y * b) = x * z := by
  field_simp

/-- `braidInvariant` is unchanged by stabilization `β ↦ addStrand β · σ_{n+1}^{ε}`. -/
theorem braidInvariant_stab (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (β : BraidGroup (n + 1)) (ε : ℤˣ) :
    braidInvariant S ⟨n + 2,
        BraidGroup.addStrand n β * BraidGroup.sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)⟩ =
      braidInvariant S ⟨n + 1, β⟩ := by
  unfold braidInvariant
  dsimp only
  rw [stabilization S n (braidRelations S (n + 1)), writheHom_stab, toAdd_mul,
    toAdd_ofAdd, ← mul_assoc, ← Units.val_mul]
  congr 1
  have hn : (-((n + 2 : ℕ) : ℤ)) = -((n + 1 : ℕ) : ℤ) + -1 := by push_cast; ring
  rw [hn, neg_add, zpow_add, zpow_add, zpow_neg S.a (ε : ℤ), zpow_neg_one]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  exact stab_scalar _ _ _ _ (Units.ne_zero _) (Units.ne_zero _)

/-- Turaev's invariant descends to braids and is unchanged by Markov moves. -/
theorem markovInvariant (S : EnhancedYangBaxterOperator K V) :
    TuraevBraid.MarkovInvariantStatement S := by
  refine ⟨braidInvariant S, braidInvariant_wordProd S, fun x y h => ?_⟩
  cases h with
  | conj a b => exact (braidInvariant_conj S _ a b).symm
  | stab b ε => exact (braidInvariant_stab S _ b ε).symm
  | destab b ε => exact braidInvariant_stab S _ b ε

end Operator

end TuraevBraid
