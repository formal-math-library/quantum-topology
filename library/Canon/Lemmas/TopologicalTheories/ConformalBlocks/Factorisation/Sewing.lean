/-
The sewing elements of a dual pair.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Nodal
import Canon.Lemmas.ConformalBlock.Sewing.Formal

/-!
# Sewing elements at a node

For integrable modules of dual weights the sewing elements exist; their element of degree zero is
a non-zero invariant vector of the two top levels, so that to order zero sewing is the
factorisation at the node.

## Main definitions

* `FarTopology.ConformalBlocks.branchInsert`: any tensor of the two modules put at the branches.
* `FarTopology.ConformalBlocks.topInclusion`: the tensors of top levels among all tensors.

## Main results

* `FarTopology.ConformalBlocks.exists_invariant_topInclusion`: the element of degree zero.
* `FarTopology.ConformalBlocks.exists_invariant_of_sewing`: it is not zero.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Branch

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {ι : Type*} [DecidableEq ι]
  {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]

variable (H) in
/-- A tensor of the modules at the two branches, put there. -/
def branchInsert : H (some none) ⊗[ℂ] H none →ₗ[ℂ]
    (⨂[ℂ] i, H (some (some i))) →ₗ[ℂ] ⨂[ℂ] j, H j :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun m m' => insertNone m' ∘ₗ insertNone (H := fun j => H (some j)) m)
    (fun m₁ m₂ m' => by simp [LinearMap.comp_add])
    (fun r m m' => by simp [LinearMap.comp_smul])
    (fun m m₁ m₂ => by simp [LinearMap.add_comp])
    (fun r m m' => by simp [LinearMap.smul_comp])

/-- A pure tensor put at the branches. -/
@[simp]
theorem branchInsert_tmul (m : H (some none)) (m' : H none) (t : ⨂[ℂ] i, H (some (some i))) :
    branchInsert H (m ⊗ₜ m') t = insertNone m' (insertNone (H := fun j => H (some j)) m t) :=
  rfl

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- The tensors of the top levels among all tensors of two modules. -/
def topInclusion (ρ : LevelModule hκ hκs ℓ M) (ρ' : LevelModule hκ hκs ℓ M') :
    topSpace ρ ⊗[ℂ] topSpace ρ' →ₗ[ℂ] M ⊗[ℂ] M' :=
  TensorProduct.map (topSpace ρ).subtype (topSpace ρ').subtype

/-- The inclusion of the tensors of top levels is injective. -/
theorem topInclusion_injective (ρ : LevelModule hκ hκs ℓ M) (ρ' : LevelModule hκ hκs ℓ M') :
    Function.Injective (topInclusion ρ ρ') := fun x y h => by
  obtain ⟨p, hp⟩ := (topSpace ρ).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨q, hq⟩ := (topSpace ρ').subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have := congrArg (TensorProduct.map p q) h
  rwa [topInclusion, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hp,
    hq, TensorProduct.map_id] at this

/-- A vector killed by the positive modes of a smooth module is in its top level. -/
theorem mem_topSpace_of_modeMap {ρ : LevelModule hκ hκs ℓ M} (hρ : IsSmoothModule ρ) {w : M}
    (hw : ∀ m : ℤ, 0 < m → ∀ x, modeMap ρ m x w = 0) : w ∈ topSpace ρ := by
  refine mem_topSpace.2 fun f hf x => ?_
  obtain ⟨N, hN⟩ := hρ w
  rw [op, loop_apply_eq_sum ρ (fun d hd => hN d x hd) (lo := 1) (hi := max N 1)
    (fun k hk => hf k hk) (by omega)]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [hw k (by simp only [Finset.mem_Icc] at hk; omega) x, smul_zero]

end Branch

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}

/-- **The sewing pairing of a dual pair.**  A module of the dual weight is the graded dual of the
module, the transposed modes changing sign and degree, and the tensors with the endomorphisms the
projections on the levels are sewing elements. -/
theorem exists_sewingPairing (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
    {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : LevelModule hκ hκs (K : ℂ) M}
    {a : Fin (n + 1) → ℕ} {v : M} (h : IsIntegrableModule ρ a v)
    {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {ρ' : LevelModule hκ hκs (K : ℂ) M'}
    {a' : Fin (n + 1) → ℕ} {v' : M'} (h' : IsIntegrableModule ρ' a' v')
    (hrev : a' = fun i => a i.rev) :
    ∃ (hρ : IsSmoothModule ρ) (G : (currents ρ hρ).Grading) (e : M' ≃ₗ[ℂ] G.boundedDual)
      (γ : ℤ → M ⊗[ℂ] M'),
      (∀ d, 0 < d → G.level d ≤
        ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k))) ∧
      (∀ m x w' w, (e (modeMap ρ' m x w') : Module.Dual ℂ M) w =
        -(e w' : Module.Dual ℂ M) (modeMap ρ (-m) x w)) ∧
      (∀ d, G.tensorHom (e.toLinearMap.lTensor M (γ d)) = G.proj d) ∧
      (∀ d < 0, γ d = 0) ∧
      ∀ m d x, (modeMap ρ m x).rTensor M' (γ (d + m)) +
        (modeMap ρ' (-m) x).lTensor M (γ d) = 0 := by
  subst hrev
  have hℓ := level_add_ne_zero K n
  obtain ⟨hρ, G, σ, φ, hfg, hspan, hσm, hφ, hφpos, hφupper, hφwt, hσirr⟩ :=
    exists_dual_highestWeight_sl ρ htr hℓ h.ne_zero h.pos h.upper
      (irreducible_of_isIntegrableModule htr h) h.nil a h.weight
  obtain ⟨e, he, -⟩ := exists_linearEquiv_highestWeight_sl ρ' σ htr hℓ
    (fun i => (a i.rev : ℂ)) h'.ne_zero hφ h'.pos hφpos h'.upper hφupper h'.weight hφwt
    (irreducible_of_isIntegrableModule htr h') hσirr
  have he' : ∀ m x w' w, (e (modeMap ρ' m x w') : Module.Dual ℂ M) w =
      -(e w' : Module.Dual ℂ M) (modeMap ρ (-m) x w) := fun m x w' w => by
    refine Eq.trans ?_ (hσm m x (e w') w)
    exact congrArg (fun χ : G.boundedDual => (χ : Module.Dual ℂ M) w) (he _ w')
  obtain ⟨γ, hγ, hneg, hsew⟩ := G.exists_sewing_of_linearEquiv hfg (modeMap ρ') e he'
  exact ⟨hρ, G, e, γ, hspan, he', hγ, hneg, hsew⟩

/-- **Degree zero of sewing elements.**  Of tensors which vanish in negative degree, and on which
the modes of the two smooth factors cancel, the one of degree zero is an invariant tensor of the
two top levels. -/
theorem exists_invariant_topInclusion {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : LevelModule hκ hκs (K : ℂ) M} (hρ : IsSmoothModule ρ)
    {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {ρ' : LevelModule hκ hκs (K : ℂ) M'}
    (hρ' : IsSmoothModule ρ') {γ : ℤ → M ⊗[ℂ] M'} (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ m d x, (modeMap ρ m x).rTensor M' (γ (d + m)) +
      (modeMap ρ' (-m) x).lTensor M (γ d) = 0) :
    ∃ z : topSpace ρ ⊗[ℂ] topSpace ρ',
      γ 0 = topInclusion ρ ρ' z ∧ z ∈ diagInvariants (topPairAction ρ ρ') := by
  have hker : γ 0 ∈
      (⨅ p : {m : ℤ // 0 < m} × sl (Fin (n + 2)) ℂ,
        LinearMap.ker ((modeMap ρ p.1.1 p.2).rTensor M')) ⊓
      ⨅ p : {m : ℤ // 0 < m} × sl (Fin (n + 2)) ℂ,
        LinearMap.ker ((modeMap ρ' p.1.1 p.2).lTensor M) := by
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun p => rTensor_modeMap_eq_zero hneg hsew p.1.2 p.2,
      fun p => lTensor_modeMap_eq_zero hneg hsew p.1.2 p.2⟩
  rw [TensorProduct.iInf_ker_rTensor_inf_iInf_ker_lTensor] at hker
  obtain ⟨z₀, hz₀⟩ := hker
  have hle : (⨅ p : {m : ℤ // 0 < m} × sl (Fin (n + 2)) ℂ,
      LinearMap.ker (modeMap ρ p.1.1 p.2)) ≤ topSpace ρ := fun w hw =>
    mem_topSpace_of_modeMap hρ fun m hm x =>
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hw (⟨m, hm⟩, x))
  have hle' : (⨅ p : {m : ℤ // 0 < m} × sl (Fin (n + 2)) ℂ,
      LinearMap.ker (modeMap ρ' p.1.1 p.2)) ≤ topSpace ρ' := fun w hw =>
    mem_topSpace_of_modeMap hρ' fun m hm x =>
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hw (⟨m, hm⟩, x))
  set z := TensorProduct.map (Submodule.inclusion hle) (Submodule.inclusion hle') z₀
  have hz : γ 0 = topInclusion ρ ρ' z := by
    rw [← hz₀, topInclusion, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl
  refine ⟨z, hz, mem_diagInvariants.2 fun x => ?_⟩
  refine topInclusion_injective ρ ρ' ?_
  have hcomp : ∀ u, topInclusion ρ ρ' (topPairAction ρ ρ' (x, x) u) =
      (modeMap ρ 0 x).rTensor M' (topInclusion ρ ρ' u) +
        (modeMap ρ' 0 x).lTensor M (topInclusion ρ ρ' u) := fun u => by
    induction u with
    | zero => simp
    | tmul m m' =>
      simp [topPairAction, topInclusion, factorsAction_tmul, modeMap_zero_apply, op]
    | add p q hp hq => simp only [map_add, hp, hq]; abel
  have h0 := hsew 0 0 x
  rw [add_zero, neg_zero, hz] at h0
  rw [hcomp, map_zero]
  exact h0

/-- **The leading sewing element.**  The element of degree zero of the sewing pairing is a
non-zero invariant vector of the two top levels. -/
theorem exists_invariant_of_sewing {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : LevelModule hκ hκs (K : ℂ) M} {a : Fin (n + 1) → ℕ} {v : M}
    (h : IsIntegrableModule ρ a v) {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    {ρ' : LevelModule hκ hκs (K : ℂ) M'} {a' : Fin (n + 1) → ℕ} {v' : M'}
    (h' : IsIntegrableModule ρ' a' v') {hρ : IsSmoothModule ρ}
    {G : (currents ρ hρ).Grading} {e : M' ≃ₗ[ℂ] G.boundedDual} {γ : ℤ → M ⊗[ℂ] M'}
    (hspan : ∀ d, 0 < d → G.level d ≤
      ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k)))
    (hγ : ∀ d, G.tensorHom (e.toLinearMap.lTensor M (γ d)) = G.proj d)
    (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ m d x, (modeMap ρ m x).rTensor M' (γ (d + m)) +
      (modeMap ρ' (-m) x).lTensor M (γ d) = 0) :
    ∃ z : topSpace ρ ⊗[ℂ] topSpace ρ',
      γ 0 = topInclusion ρ ρ' z ∧ z ≠ 0 ∧ z ∈ diagInvariants (topPairAction ρ ρ') := by
  obtain ⟨z, hz, hinv⟩ :=
    exists_invariant_topInclusion hρ (isSmoothModule_of_cyclic h'.pos h'.gen) hneg hsew
  refine ⟨z, hz, fun h0 => ?_, hinv⟩
  -- otherwise the projection on the level zero, and with it the module, would vanish
  have hp : G.proj 0 = 0 := by rw [← hγ 0, hz, h0, map_zero, map_zero, map_zero]
  have hlev : ∀ d : ℕ, G.level (d : ℤ) = ⊥ := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact (Submodule.eq_bot_iff _).2 fun w hw => by
          rw [← G.proj_of_mem hw, Nat.cast_zero, hp, LinearMap.zero_apply]
      · refine le_bot_iff.1 ((hspan d (by omega)).trans (iSup₂_le fun k hk => ?_))
        rcases lt_or_ge ((d : ℤ) - k) 0 with hneg' | hnn
        · rw [G.level_neg _ hneg', Submodule.map₂_bot_right]
        · obtain ⟨e', he'⟩ := Int.eq_ofNat_of_zero_le hnn
          rw [he', ih e' (by omega), Submodule.map₂_bot_right]
  refine h.ne_zero (LinearMap.congr_fun (G.ext_level (f := LinearMap.id) (f' := 0)
    fun d w hw => ?_) v)
  rcases lt_or_ge d 0 with hd | hd
  · rw [G.level_neg d hd, Submodule.mem_bot] at hw
    simp [hw]
  · obtain ⟨e', rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [hlev e', Submodule.mem_bot] at hw
    simp [hw]

end FarTopology.ConformalBlocks
