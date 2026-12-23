/-
Modules of the loops of sl_N rotated by a series and a cyclic permutation.
-/
import Canon.Lemmas.ConformalBlock.Propagation.SpecialLinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.AlcoveRotation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxUpper
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SeriesOrder

/-!
# Rotated modules

Permuting the indices of `sl_N` keeps blocks, and so does the twist by an invertible function.
Together, for a cyclic shift by `k` and the degrees of the indices which do not wrap round, they
rotate the highest weights at a zero of the function.

## Main definitions

* `LieAlgebra.SpecialLinear.permute`: the permutation of indices.
* `LieAlgebra.AffineLaurent.LevelModule.permute`, `LevelModule.rotate`: the modules.

## Main results

* `CFT.mem_conformalBlocks_rotate`: blocks stay blocks.
* `LieAlgebra.AffineLaurent.op_rotate_eq_zero`: vectors killed by the loops vanishing at zero.
* `LieAlgebra.AffineLaurent.rotate_stable`: the stable subspaces are the same.
* `LieAlgebra.AffineLaurent.exists_pow_rootLoop_rotate`: local nilpotence.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

variable {N : ℕ}

/-- **The permutation of the indices** on `sl_N`. -/
def permute (π : Fin N ≃ Fin N) : sl (Fin N) ℂ →ₗ⁅ℂ⁆ sl (Fin N) ℂ where
  toFun X := ⟨X.1.submatrix π.symm π.symm, by
    show (X.1.submatrix π.symm π.symm).trace = 0
    exact (Equiv.sum_comp π.symm fun a => X.1 a a).trans X.2⟩
  map_add' X Y := rfl
  map_smul' r X := rfl
  map_lie' {X Y} := Subtype.ext (by
    show (X.1 * Y.1 - Y.1 * X.1).submatrix π.symm π.symm = _
    rw [Matrix.submatrix_sub]
    show (X.1 * Y.1).submatrix π.symm π.symm - (Y.1 * X.1).submatrix π.symm π.symm = _
    rw [← Matrix.submatrix_mul_equiv X.1 Y.1 π.symm π.symm π.symm,
      ← Matrix.submatrix_mul_equiv Y.1 X.1 π.symm π.symm π.symm]
    rfl)

/-- The entries of a permuted matrix. -/
theorem permute_apply (π : Fin N ≃ Fin N) (X : sl (Fin N) ℂ) (a b : Fin N) :
    (permute π X).1 a b = X.1 (π.symm a) (π.symm b) := rfl

/-- A permutation moves the elementary matrices. -/
theorem permute_single (π : Fin N ≃ Fin N) (a b : Fin N) (h : a ≠ b) :
    permute π (single a b h (1 : ℂ)) = single (π a) (π b) (π.injective.ne h) (1 : ℂ) := by
  ext i j
  simp [permute_apply, Matrix.single_apply, Equiv.eq_symm_apply]

/-- A permutation moves the coroots. -/
theorem permute_singleSubSingle (π : Fin N ≃ Fin N) (a b : Fin N) :
    permute π (singleSubSingle a b (1 : ℂ)) = singleSubSingle (π a) (π b) (1 : ℂ) := by
  ext i j
  simp [permute_apply, Matrix.single_apply, Equiv.eq_symm_apply]

/-- Every matrix is a permuted one. -/
theorem permute_surjective (π : Fin N ≃ Fin N) : Function.Surjective (permute π) := fun X =>
  ⟨permute π.symm X, by ext i j; simp [permute_apply]⟩

/-- The trace form does not see the indices. -/
theorem slTraceForm_permute (π : Fin N ≃ Fin N) (X Y : sl (Fin N) ℂ) :
    CFT.slTraceForm N (permute π X) (permute π Y) = CFT.slTraceForm N X Y := by
  show (X.1.submatrix π.symm π.symm * Y.1.submatrix π.symm π.symm).trace = (X.1 * Y.1).trace
  rw [Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp π.symm fun a => (X.1 * Y.1) a a

end LieAlgebra.SpecialLinear

namespace LieAlgebra.AffineLaurent

open CFT.Propagation LieAlgebra.SpecialLinear FarTopology.ConformalBlocks

variable {N : ℕ}

/-- The permutation on the loops and the central element, as a linear map. -/
def loopPermuteLinear (π : Fin N ≃ Fin N) :
    AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) →ₗ[ℂ]
      AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) :=
  loop _ _ ∘ₗ TensorProduct.map LinearMap.id (SpecialLinear.permute π).toLinearMap ∘ₗ
      loopCoord (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) +
    (centralCoord (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N)).smulRight
      (center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N))

/-- The permutation of a loop. -/
theorem loopPermuteLinear_loop (π : Fin N ≃ Fin N) (z : LaurentSeries ℂ ⊗[ℂ] sl (Fin N) ℂ) :
    loopPermuteLinear π (loop _ _ z) =
      loop _ _ (TensorProduct.map LinearMap.id (SpecialLinear.permute π).toLinearMap z) := by
  simp [loopPermuteLinear, (coord_loop _ _ z).1, (coord_loop _ _ z).2]

/-- The permutation fixes the central element. -/
theorem loopPermuteLinear_center (π : Fin N ≃ Fin N) :
    loopPermuteLinear π (center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N)) =
      center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) := by
  simp [loopPermuteLinear, (coord_center (CFT.slTraceForm_lieInvariant N)
    (CFT.slTraceForm_isSymm N)).1, (coord_center (CFT.slTraceForm_lieInvariant N)
    (CFT.slTraceForm_isSymm N)).2]

/-- **The permutation of the affine algebra.** -/
def loopPermute (π : Fin N ≃ Fin N) :
    AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) →ₗ⁅ℂ⁆
      AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) where
  toLinearMap := loopPermuteLinear π
  map_lie' {u v} := map_lie_of_map_lie_loop (fun _ => 0) (loopPermuteLinear π)
    (loopPermuteLinear_center π) (fun f h _ _ X Y _ _ => by
      rw [loop_lie_loop, map_add, map_smul, loopPermuteLinear_loop, loopPermuteLinear_loop,
        loopPermuteLinear_loop, loopPermuteLinear_center]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LieHom.coe_toLinearMap]
      rw [loop_lie_loop, LieHom.map_lie, slTraceForm_permute]) u v

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The permuted module.** -/
def LevelModule.permute (π : Fin N ≃ Fin N)
    (ρ : LevelModule (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ℓ M) :
    LevelModule (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ℓ M :=
  ⟨ρ.toLieHom.comp (loopPermute π), by
    exact (congrArg ρ.toLieHom (loopPermuteLinear_center π)).trans ρ.map_center⟩

/-- A loop in the permuted module. -/
theorem op_permute (π : Fin N ≃ Fin N)
    (ρ : LevelModule (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ℓ M)
    (f : LaurentSeries ℂ) (X : sl (Fin N) ℂ) :
    op (ρ.permute π) f X = op ρ f (SpecialLinear.permute π X) :=
  congrArg ρ.toLieHom (loopPermuteLinear_loop π (f ⊗ₜ X))

/-- **The module rotated** by `k` along the series `s`. -/
def LevelModule.rotate {n : ℕ} (k : Fin (n + 2)) {s : LaurentSeries ℂ} (hs : s ≠ 0)
    (ρ : LevelModule (CFT.slTraceForm_lieInvariant (n + 2)) (CFT.slTraceForm_isSymm (n + 2)) ℓ M) :
    LevelModule (CFT.slTraceForm_lieInvariant (n + 2)) (CFT.slTraceForm_isSymm (n + 2)) ℓ M :=
  (ρ.loopTwist (cutDegree k) hs).permute (Equiv.addRight k)

variable {n : ℕ} {k : Fin (n + 2)} {e : ℤ} {s : LaurentSeries ℂ}
  {ρ : LevelModule (CFT.slTraceForm_lieInvariant (n + 2)) (CFT.slTraceForm_isSymm (n + 2)) ℓ M}

/-- An elementary matrix in the rotated module. -/
theorem op_rotate_single (hs : s ≠ 0) (f : LaurentSeries ℂ) {a b : Fin (n + 2)} (h : a ≠ b) :
    op (ρ.rotate k hs) f (single a b h (1 : ℂ)) =
      op ρ (f * s ^ (cutDegree k (a + k) - cutDegree k (b + k)))
        (single (a + k) (b + k) ((add_left_injective k).ne h) (1 : ℂ)) := by
  rw [LevelModule.rotate, op_permute, permute_single]
  have hX : IsOfDegree (cutDegree k) (cutDegree k (a + k) - cutDegree k (b + k))
      (single (a + k) (b + k) ((add_left_injective k).ne h) (1 : ℂ)) := fun i j hij => by
    simp only [val_single, Matrix.single_apply]
    exact if_neg fun hij' => hij (by rw [← hij'.1, ← hij'.2])
  refine (op_loopTwist hs ρ f hX).trans ?_
  have h0 : diagonalForm (fun i => ((cutDegree k i : ℤ) : ℂ))
      (single (a + k) (b + k) ((add_left_injective k).ne h) (1 : ℂ)) = 0 := by
    simp only [diagonalForm, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [val_single, Matrix.single_apply]
    rw [if_neg fun hi => (add_left_injective k).ne h (hi.1.trans hi.2.symm), mul_zero]
  simp [h0]

/-- A coroot in the rotated module. -/
theorem op_rotate_coroot (hs : s ≠ 0) (f : LaurentSeries ℂ) (a b : Fin (n + 2)) :
    op (ρ.rotate k hs) f (singleSubSingle a b (1 : ℂ)) =
      op ρ f (singleSubSingle (a + k) (b + k) (1 : ℂ)) +
        (logResidue s f * ((cutDegree k (a + k) : ℂ) - cutDegree k (b + k)) * ℓ) •
          (1 : Module.End ℂ M) := by
  rw [LevelModule.rotate, op_permute, permute_singleSubSingle]
  have hX : IsOfDegree (cutDegree k) 0 (singleSubSingle (a + k) (b + k) (1 : ℂ)) :=
    fun i j hij => singleSubSingle_mem_diagonalPart _ _ i j fun h => hij (by rw [h, sub_self])
  refine (op_loopTwist hs ρ f hX).trans ?_
  rw [zpow_zero, mul_one, diagonalForm_singleSubSingle]

/-- The rotation changes a degree by at most one. -/
theorem abs_cutDegree_sub_le (k a b : Fin (n + 2)) :
    cutDegree k a - cutDegree k b = -1 ∨ cutDegree k a - cutDegree k b = 0 ∨
      cutDegree k a - cutDegree k b = 1 := by
  simp only [cutDegree]
  split_ifs <;> simp

/-- **A vector killed by the loops vanishing at zero stays one**, if where the rotation lowers the
order it is killed by the constants met. -/
theorem op_rotate_eq_zero (hs : HasOrder e s) (he : e = -1 ∨ e = 0 ∨ e = 1) {v : M}
    (hpos : ∀ f, VanishesBelow 1 f → ∀ x, op ρ f x v = 0)
    (hconst : ∀ (a b : Fin (n + 2)) (h : a ≠ b), e ≠ 0 → cutDegree k a - cutDegree k b = -e →
      op ρ 1 (single a b h (1 : ℂ)) v = 0)
    {f : LaurentSeries ℂ} (hf : VanishesBelow 1 f) (x : sl (Fin (n + 2)) ℂ) :
    op (ρ.rotate k hs.ne_zero) f x v = 0 := by
  let L : Submodule ℂ (sl (Fin (n + 2)) ℂ) :=
    LinearMap.ker (LinearMap.applyₗ v ∘ₗ (ρ.rotate k hs.ne_zero).toLieHom.toLinearMap ∘ₗ
      loop _ _ ∘ₗ TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin (n + 2)) ℂ) f)
  suffices hL : (diagonalPart (n + 2) ⊔ Submodule.span ℂ
      (Set.range fun p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} =>
        single p.1.1 p.1.2 p.2 (1 : ℂ))) ≤ L from
    hL (diagonalPart_sup_span_single_eq_top.symm ▸ Submodule.mem_top : x ∈ _)
  refine sup_le (diagonalPart_le_span_coroot.trans (Submodule.span_le.2
    (Set.range_subset_iff.2 fun i => ?_))) (Submodule.span_le.2
    (Set.range_subset_iff.2 fun ⟨⟨a, b⟩, h⟩ => ?_))
  · show op (ρ.rotate k hs.ne_zero) f (singleSubSingle i.castSucc i.succ (1 : ℂ)) v = 0
    rw [op_rotate_coroot, hs.logResidue (hf.mono zero_le_one), hf 0 zero_lt_one]
    simp [hpos f hf]
  · show op (ρ.rotate k hs.ne_zero) f (single a b h (1 : ℂ)) v = 0
    rw [op_rotate_single]
    set j := cutDegree k (a + k) - cutDegree k (b + k) with hj
    have hv := hs.vanishesBelow_mul_zpow hf j
    rcases le_or_gt 0 (j * e) with hje | hje
    · exact hpos _ (hv.mono (by omega)) _
    have hje' : j * e = -1 ∧ e ≠ 0 ∧ j = -e := by
      rcases abs_cutDegree_sub_le k (a + k) (b + k) with h' | h' | h' <;>
        rcases he with rfl | rfl | rfl <;> simp [hj, h'] at hje ⊢
    rw [op_eq_coeff_zero_smul ρ hpos (hv.mono (by omega)), hconst _ _ _ hje'.2.1 hje'.2.2,
      smul_zero]

/-- **The stable subspaces** of the rotated module are stable for the module. -/
theorem rotate_stable (hs : s ≠ 0) {S : Submodule ℂ M}
    (hS : ∀ f x, ∀ m ∈ S, op (ρ.rotate k hs) f x m ∈ S) (f : LaurentSeries ℂ)
    (x : sl (Fin (n + 2)) ℂ) {m : M} (hm : m ∈ S) : op ρ f x m ∈ S := by
  have htw : ∀ f x, op (ρ.loopTwist (cutDegree k) hs) f x m ∈ S := fun f x => by
    obtain ⟨y, rfl⟩ := permute_surjective (Equiv.addRight k) x
    rw [← op_permute]
    exact hS f y m hm
  rw [← sum_gradedPart (cutDegree k) x, op, TensorProduct.tmul_sum, map_sum, map_sum,
    LinearMap.sum_apply]
  refine S.sum_mem fun j _ => ?_
  have h := htw (f * s ^ (-j)) (gradedPart (cutDegree k) j x)
  rw [op_loopTwist hs ρ _ (isOfDegree_gradedPart _ j x), mul_assoc, ← zpow_add₀ hs,
    neg_add_cancel, zpow_zero, mul_one, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply] at h
  exact (Submodule.add_mem_iff_left S (S.smul_mem _ hm)).1 h

/-- **The root loops of a rotated module** are locally nilpotent. -/
theorem exists_pow_rootLoop_rotate (hs : s ≠ 0) (hρ : IsSmoothModule ρ)
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ p, (ρ.toLieHom (rootLoop _ _ i j h m) ^ p) w = 0)
    (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M) :
    ∃ p, ((ρ.rotate k hs).toLieHom (rootLoop _ _ i j h m) ^ p) w = 0 := by
  have heq : (ρ.rotate k hs).toLieHom (rootLoop _ _ i j h m) = op ρ _ _ := op_rotate_single hs _ h
  rw [heq]
  refine exists_pow_loop_apply_eq_zero ρ hρ ?_ (fun p u => hnil _ _ _ p u) _ w
  show ((single (i + k) (j + k) _ (1 : ℂ)).1 * (single (i + k) (j + k) _ (1 : ℂ)).1).trace = 0
  rw [val_single, Matrix.single_mul_single_of_ne _ _ _ _ ((add_left_injective k).ne h).symm,
    Matrix.trace_zero]

end LieAlgebra.AffineLaurent

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent Propagation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Blocks stay blocks** for rotated modules. -/
theorem mem_conformalBlocks_rotate [Nonempty ι] {n : ℕ} (k : Fin (n + 2)) {ℓ : ℂ}
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (P : InsertionData X ι)
    (ρ : ∀ i, LevelModule (slTraceForm_lieInvariant (n + 2)) (slTraceForm_isSymm (n + 2)) ℓ (H i))
    {s : ι → LaurentSeries ℂ} (hs : s ∈ P.expansions) (hs' : (fun i => (s i)⁻¹) ∈ P.expansions)
    (hs0 : ∀ i, s i ≠ 0) {φ : Module.Dual ℂ (⨂[ℂ] i, H i)} (hφ : φ ∈ conformalBlocks P ρ) :
    φ ∈ conformalBlocks P fun i => (ρ i).rotate k (hs0 i) := by
  have h := mem_conformalBlocks_loopTwist (FarTopology.ConformalBlocks.cutDegree k) P ρ hs hs' hs0
    hφ
  rw [mem_conformalBlocks_iff] at h ⊢
  intro c hc x
  have hact : tupleAction (fun i => (ρ i).rotate k (hs0 i)) c x =
      tupleAction (fun i => (ρ i).loopTwist (FarTopology.ConformalBlocks.cutDegree k) (hs0 i)) c
        (SpecialLinear.permute (Equiv.addRight k) x) := by
    simp only [tupleAction_apply]
    refine Finset.sum_congr rfl fun i _ => PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_
    simp only [LinearMap.compMultilinearMap_apply, loopMap_apply, factorMap_tprod]
    exact congrArg (fun A => PiTensorProduct.tprod ℂ (Function.update v i (A (v i))))
      (op_permute (Equiv.addRight k)
        ((ρ i).loopTwist (FarTopology.ConformalBlocks.cutDegree k) (hs0 i)) (c i) x)
  rw [hact]
  exact h c hc _

end CFT

end
