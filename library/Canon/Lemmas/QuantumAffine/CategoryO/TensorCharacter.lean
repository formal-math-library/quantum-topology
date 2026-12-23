import Canon.Lemmas.QuantumAffine.CategoryO.JointEigen
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# ℓ-weights of tensor products

A tensor product of two modules of category `O` for the coproduct of the Borel algebra is in
category `O`, and its ℓ-weight dimensions are the convolution of those of the factors, as the
coproduct of the Cartan currents is diagonal up to raising the weight of the second factor.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.IsBinaryTensor.isCategoryO`.
* `QuantumGroup.QuantumAffine.CategoryO.IsBinaryTensor.lWeightDim_eq`.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {M N T : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
  [IsScalarTower ℂ (borel C q) M] [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
  [IsScalarTower ℂ (borel C q) N] [AddCommGroup T] [Module ℂ T] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T]

variable (C q) in
/-- `e` presents `T` as the tensor product `M ⊗ N` for the coproduct of the generators. -/
structure IsBinaryTensor (e : M ⊗[ℂ] N ≃ₗ[ℂ] T) : Prop where
  /-- The action of the `k_i^{±1}`. -/
  k : ∀ s i m n, Borel.k C q s i • e (m ⊗ₜ n) = e ((Borel.k C q s i • m) ⊗ₜ (Borel.k C q s i • n))
  /-- The action of the `e_i`. -/
  raising : ∀ i m n, Borel.e C q i • e (m ⊗ₜ n) =
    e ((Borel.e C q i • m) ⊗ₜ n) + e ((Borel.k C q 1 i • m) ⊗ₜ (Borel.e C q i • n))
  /-- The action of the `e_0`. -/
  eZero : ∀ (l : List I) (j : I) (h : IsHighestRootPath C l j) m n,
    eZeroBorel (q := q) h • e (m ⊗ₜ n) =
    e ((eZeroBorel (q := q) h • m) ⊗ₜ n) +
      e ((Borel.kZero C q 1 • m) ⊗ₜ (eZeroBorel (q := q) h • n))

/-- The weight of an invertible ℓ-weight. -/
noncomputable def seriesWeight (Φ : I → (PowerSeries ℂ)ˣ) : I → ℂˣ :=
  fun i => Units.map (PowerSeries.constantCoeff (R := ℂ) : PowerSeries ℂ →* ℂ) (Φ i)

omit [Fintype I] [DecidableEq I] in
/-- The value of the weight. -/
theorem seriesWeight_coe (Φ : I → (PowerSeries ℂ)ˣ) (i : I) :
    (seriesWeight Φ i : ℂ) = PowerSeries.constantCoeff (Φ i : PowerSeries ℂ) := rfl

omit [Fintype I] [DecidableEq I] in
/-- The weights multiply. -/
theorem seriesWeight_mul (Φ Φ' : I → (PowerSeries ℂ)ˣ) :
    seriesWeight (Φ * Φ') = seriesWeight Φ * seriesWeight Φ' :=
  funext fun _ => map_mul _ _ _

/-- The series of an invertible ℓ-weight. -/
abbrev series (Φ : I → (PowerSeries ℂ)ˣ) : I → PowerSeries ℂ := fun i => (Φ i : PowerSeries ℂ)

/-- The dimension of an ℓ-weight space. -/
noncomputable def lWeightDim (hB : BorelModes C q) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (Φ : I → (PowerSeries ℂ)ˣ) : ℕ :=
  finrank ℂ (lWeightPart hB V (series Φ))

omit [Fintype I] [DecidableEq I] in
/-- The pairs of a highest and a lower weight. -/
theorem lowerWeight_mul_lowerWeight [Fintype I] (t t' : I → ℂˣ) (n n' : I → ℕ) :
    lowerWeight C q t n * lowerWeight C q t' n' = lowerWeight C q (t * t') (n + n') := by
  rw [lowerWeight, lowerWeight, lowerWeight, mul_mul_mul_comm, ← rootShift_add]
  congr 2
  funext i
  simp
  ring

/-- Finitely many pairs of weights of two objects of category `O` have a given product. -/
theorem finite_weight_pairs (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N) (χ : I → ℂˣ) :
    {ω : I → ℂˣ | Borel.weightSpace C q M ω ≠ ⊥ ∧
      Borel.weightSpace C q N (χ / ω) ≠ ⊥}.Finite := by
  obtain ⟨-, -, S, hS⟩ := hM
  obtain ⟨-, -, S', hS'⟩ := hN
  have hfin : ∀ p : (I → ℂˣ) × (I → ℂˣ),
      {ω | ∃ n n', ω = lowerWeight C q p.1 n ∧ χ / ω = lowerWeight C q p.2 n'}.Finite := fun p => by
    rcases Set.eq_empty_or_nonempty
      {ω | ∃ n n', ω = lowerWeight C q p.1 n ∧ χ / ω = lowerWeight C q p.2 n'}
      with h | ⟨ω₀, n₀, n₀', h₀, h₀'⟩
    · rw [h]; exact Set.finite_empty
    refine ((Set.finite_Iic (n₀ + n₀')).image fun n => lowerWeight C q p.1 n).subset ?_
    rintro ω ⟨n, n', hn, hn'⟩
    refine ⟨n, ?_, hn.symm⟩
    have : n + n' = n₀ + n₀' := lowerWeight_injective hC hq (p.1 * p.2) <| by
      rw [← lowerWeight_mul_lowerWeight, ← lowerWeight_mul_lowerWeight, ← hn, ← hn', ← h₀, ← h₀',
        mul_div_cancel, mul_div_cancel]
    rw [Set.mem_Iic, ← this]
    exact le_self_add
  refine ((S ×ˢ S').finite_toSet.biUnion fun p _ => hfin p).subset ?_
  rintro ω ⟨h1, h2⟩
  obtain ⟨t, ht, n, hn⟩ := hS ω h1
  obtain ⟨t', ht', n', hn'⟩ := hS' _ h2
  rw [← lowerWeight_eq_prod] at hn hn'
  exact Set.mem_biUnion (x := (t, t')) (by simp [ht, ht']) ⟨n, n', hn, hn'⟩

variable (e : M ⊗[ℂ] N ≃ₗ[ℂ] T)

/-- The image of a tensor product of two subspaces. -/
noncomputable def tensorImage (P : Submodule ℂ M) (Q : Submodule ℂ N) : Submodule ℂ T :=
  LinearMap.range (e.toLinearMap ∘ₗ TensorProduct.map P.subtype Q.subtype)

variable {e} {P P' : Submodule ℂ M} {Q Q' : Submodule ℂ N}

omit [Fintype I] [DecidableEq I] [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
  [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- Pure tensors of its members lie in the image. -/
theorem mem_tensorImage {m : M} {n : N} (hm : m ∈ P) (hn : n ∈ Q) :
    e (m ⊗ₜ n) ∈ tensorImage e P Q :=
  ⟨(⟨m, hm⟩ : P) ⊗ₜ (⟨n, hn⟩ : Q), rfl⟩

omit [Fintype I] [DecidableEq I] [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
  [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- The image is spanned by the pure tensors. -/
theorem tensorImage_le {S : Submodule ℂ T} (h : ∀ m ∈ P, ∀ n ∈ Q, e (m ⊗ₜ n) ∈ S) :
    tensorImage e P Q ≤ S := by
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem S
  | tmul m n => exact h m m.2 n n.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

omit [Fintype I] [DecidableEq I] [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
  [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- Its dimension is the product of the dimensions. -/
theorem finrank_tensorImage :
    finrank ℂ (tensorImage e P Q) = finrank ℂ P * finrank ℂ Q := by
  rw [← Module.finrank_tensorProduct]
  exact LinearMap.finrank_range_of_inj (e.injective.comp
    (TensorProduct.map_injective_of_flat_flat _ _ P.injective_subtype Q.injective_subtype))

omit [Fintype I] [DecidableEq I] [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
  [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- It is monotone. -/
theorem tensorImage_mono (hP : P ≤ P') (hQ : Q ≤ Q') : tensorImage e P Q ≤ tensorImage e P' Q' :=
  tensorImage_le fun _ hm _ hn => mem_tensorImage (hP hm) (hQ hn)

omit [Fintype I] [DecidableEq I] [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
  [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- It distributes over sums. -/
theorem tensorImage_iSup_le {κ κ' : Sort*} {p : κ → Submodule ℂ M} {p' : κ' → Submodule ℂ N}
    {S : Submodule ℂ T} (h : ∀ a b, tensorImage e (p a) (p' b) ≤ S) :
    tensorImage e (⨆ a, p a) (⨆ b, p' b) ≤ S := by
  refine tensorImage_le fun m hm n hn => ?_
  induction hm using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hn using Submodule.iSup_induction' with
    | mem b y hy => exact h a b (mem_tensorImage hx hy)
    | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem S
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add, map_add]; exact add_mem hy hz
  | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem S
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact add_mem hx hy

variable (e)

/-- The action of the Borel algebra on the first factor. -/
noncomputable def leftAction : borel C q →ₐ[ℂ] End ℂ T :=
  (e.conjAlgEquiv ℂ).toAlgHom.comp ((End.rTensorAlgHom ℂ M N).comp (Algebra.lsmul ℂ ℂ M))

/-- The action of the Borel algebra on the second factor. -/
noncomputable def rightAction : borel C q →ₐ[ℂ] End ℂ T :=
  (e.conjAlgEquiv ℂ).toAlgHom.comp ((End.lTensorAlgHom ℂ N M).comp (Algebra.lsmul ℂ ℂ N))

omit [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- The first action on a pure tensor. -/
theorem leftAction_apply (a : borel C q) (m : M) (n : N) :
    leftAction e a (e (m ⊗ₜ n)) = e ((a • m) ⊗ₜ n) := by
  show e ((End.rTensorAlgHom ℂ M N (Algebra.lsmul ℂ ℂ M a)) (e.symm (e (m ⊗ₜ n)))) = _
  rw [e.symm_apply_apply]
  rfl

omit [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- The second action on a pure tensor. -/
theorem rightAction_apply (b : borel C q) (m : M) (n : N) :
    rightAction e b (e (m ⊗ₜ n)) = e (m ⊗ₜ (b • n)) := by
  show e ((End.lTensorAlgHom ℂ N M (Algebra.lsmul ℂ ℂ N b)) (e.symm (e (m ⊗ₜ n)))) = _
  rw [e.symm_apply_apply]
  rfl

variable {e}

omit [Fintype I] [DecidableEq I] [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
  [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- Operators agreeing on pure tensors are equal. -/
theorem end_ext_tmul {f g : End ℂ T} (h : ∀ m n, f (e (m ⊗ₜ n)) = g (e (m ⊗ₜ n))) : f = g := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨x, rfl⟩ := e.surjective t
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => exact h m n
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

namespace IsBinaryTensor

variable (he : IsBinaryTensor C q e)
include he

/-- **A tensor product gives a coproduct triple.** -/
theorem isComulTriple :
    IsComulTriple (leftAction (C := C) (q := q) e) (rightAction e) (Algebra.lsmul ℂ ℂ T) where
  commute a b := end_ext_tmul fun m n => by
    rw [End.mul_apply, End.mul_apply, rightAction_apply, leftAction_apply, leftAction_apply,
      rightAction_apply]
  k s i := end_ext_tmul fun m n => by
    rw [End.mul_apply, rightAction_apply, leftAction_apply]
    exact he.k s i m n
  e i := end_ext_tmul fun m n => by
    rw [LinearMap.add_apply, End.mul_apply, rightAction_apply, leftAction_apply, leftAction_apply]
    exact he.raising i m n
  eZero l j h := end_ext_tmul fun m n => by
    rw [LinearMap.add_apply, End.mul_apply, rightAction_apply, leftAction_apply, leftAction_apply]
    exact he.eZero l j h m n

/-- A product of two weight spaces has the product weight. -/
theorem tensorImage_le_weightSpace (ω η : I → ℂˣ) :
    tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N η) ≤
      Borel.weightSpace C q T (ω * η) := by
  refine tensorImage_le fun m hm n hn => mem_weightSpace.2 fun i => ?_
  rw [he.k, mem_weightSpace.1 hm i, mem_weightSpace.1 hn i, ← smul_tmul', tmul_smul, smul_smul,
    map_smul, Pi.mul_apply, Units.val_mul]

/-- **The weight spaces of a tensor product.** -/
theorem weightSpace_eq (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N)
    (χ : I → ℂˣ) :
    Borel.weightSpace C q T χ =
      ⨆ ω, tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N (χ / ω)) := by
  refine (eq_of_le_of_iSup_eq (a := fun χ => ⨆ ω, tensorImage e (Borel.weightSpace C q M ω)
    (Borel.weightSpace C q N (χ / ω))) (fun χ => iSup_le fun ω => ?_) iSupIndep_weightSpace ?_
    χ).symm
  · exact (he.tensorImage_le_weightSpace ω (χ / ω)).trans (by rw [mul_div_cancel])
  · refine le_trans ?_ (tensorImage_iSup_le (e := e) (p := Borel.weightSpace C q M)
      (p' := Borel.weightSpace C q N) fun ω η => ?_)
    · rintro t -
      obtain ⟨x, rfl⟩ := e.surjective t
      rw [hM.1, hN.1]
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul m n => exact mem_tensorImage Submodule.mem_top Submodule.mem_top
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · exact le_iSup_of_le (ω * η) (le_iSup_of_le ω (le_of_eq (by rw [mul_div_cancel_left])))

/-- **A tensor product of two objects of category `O` is one.** -/
theorem isCategoryO (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N) :
    Borel.IsCategoryO C q T := by
  classical
  refine ⟨eq_top_iff.2 ?_, fun χ => ?_, ?_⟩
  · rintro t -
    obtain ⟨x, rfl⟩ := e.surjective t
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul m n =>
      refine (tensorImage_iSup_le (e := e) (p := Borel.weightSpace C q M)
        (p' := Borel.weightSpace C q N) fun ω η =>
          le_iSup_of_le (ω * η) (he.tensorImage_le_weightSpace ω η))
        (mem_tensorImage (hM.1 ▸ Submodule.mem_top) (hN.1 ▸ Submodule.mem_top))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · have hfin := finite_weight_pairs hC hq hM hN χ
    rw [he.weightSpace_eq hM hN]
    have hle : (⨆ ω, tensorImage e (Borel.weightSpace C q M ω)
        (Borel.weightSpace C q N (χ / ω))) ≤ ⨆ ω ∈ hfin.toFinset,
          tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N (χ / ω)) := by
      refine iSup_le fun ω => ?_
      by_cases h : ω ∈ hfin.toFinset
      · exact le_iSup₂_of_le ω h le_rfl
      · refine tensorImage_le fun m hm n hn => ?_
        have : m = 0 ∨ n = 0 := by
          by_contra hne
          push Not at hne
          exact h (hfin.mem_toFinset.2 ⟨fun h' => hne.1 ((Submodule.mem_bot ℂ).1 (h' ▸ hm)),
            fun h' => hne.2 ((Submodule.mem_bot ℂ).1 (h' ▸ hn))⟩)
        rcases this with rfl | rfl <;> simp
    rw [le_antisymm hle (iSup₂_le fun ω _ => le_iSup_of_le ω le_rfl), ← Finset.sup_eq_iSup]
    refine Module.Finite.iff_fg.2 (Submodule.fg_finset_sup _ _ fun ω _ => ?_)
    have := hM.2.1 ω
    have := hN.2.1 (χ / ω)
    exact Module.Finite.iff_fg.1 (Module.Finite.range _)
  · obtain ⟨S, hS⟩ := hM.2.2
    obtain ⟨S', hS'⟩ := hN.2.2
    refine ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun χ hχ => ?_⟩
    obtain ⟨ω, hω⟩ : ∃ ω, tensorImage e (Borel.weightSpace C q M ω)
        (Borel.weightSpace C q N (χ / ω)) ≠ ⊥ := by
      by_contra h
      push Not at h
      exact hχ ((he.weightSpace_eq hM hN χ).trans (iSup_eq_bot.2 h))
    obtain ⟨t, ht, n, hn⟩ := hS ω fun h => hω (le_bot_iff.1 (tensorImage_le fun m hm k _ => by
      rw [h] at hm
      rw [(Submodule.mem_bot ℂ).1 hm, zero_tmul, map_zero]
      exact zero_mem _))
    obtain ⟨t', ht', n', hn'⟩ := hS' (χ / ω) fun h => hω (le_bot_iff.1
      (tensorImage_le fun m _ k hk => by
        rw [h] at hk
        rw [(Submodule.mem_bot ℂ).1 hk, tmul_zero, map_zero]
        exact zero_mem _))
    refine ⟨t * t', Finset.mem_image.2 ⟨(t, t'), Finset.mem_product.2 ⟨ht, ht'⟩, rfl⟩, n + n', ?_⟩
    rw [← lowerWeight_eq_prod] at hn hn' ⊢
    rw [← lowerWeight_mul_lowerWeight, ← hn, ← hn', mul_div_cancel]

end IsBinaryTensor

/-- The coefficients of an invertible ℓ-weight. -/
noncomputable def seriesCoeff (Φ : I → (PowerSeries ℂ)ˣ) : I × ℕ → ℂ :=
  fun p => PowerSeries.coeff p.2 (series Φ p.1)

omit [Fintype I] [DecidableEq I] in
/-- They determine it. -/
theorem seriesCoeff_injective : Function.Injective (seriesCoeff (I := I)) := fun _ _ h =>
  funext fun i => Units.ext (PowerSeries.ext fun m => congrFun h (i, m))

section Current

variable (hB : BorelModes C q)

variable (e) in
/-- The diagonal part of the coproduct of `φ⁺_{i,m}`. -/
noncomputable def diagCurrent (p : I × ℕ) : End ℂ T :=
  ∑ s ∈ Finset.range (p.2 + 1),
    leftAction e (phiPos hB p.1 s) * rightAction e (phiPos hB p.1 (p.2 - s))

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- The two actions commute. -/
theorem commute_leftAction_rightAction (a b : borel C q) :
    Commute (leftAction e a) (rightAction e b) :=
  end_ext_tmul fun m n => by
    rw [End.mul_apply, End.mul_apply, rightAction_apply, leftAction_apply, leftAction_apply,
      rightAction_apply]

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- The Cartan currents of the factors commute. -/
theorem commute_factorCurrent (a b : (I × ℕ) ⊕ (I × ℕ)) :
    Commute (Sum.elim (fun p => leftAction e (phiPos hB p.1 p.2))
        (fun p => rightAction e (phiPos hB p.1 p.2)) a)
      (Sum.elim (fun p => leftAction e (phiPos hB p.1 p.2))
        (fun p => rightAction e (phiPos hB p.1 p.2)) b) := by
  rcases a with a | a <;> rcases b with b | b
  · exact (phiPos_commute hB a.1 b.1 a.2 b.2).map (leftAction e)
  · exact commute_leftAction_rightAction _ _
  · exact (commute_leftAction_rightAction _ _).symm
  · exact (phiPos_commute hB a.1 b.1 a.2 b.2).map (rightAction e)

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- The diagonal parts commute. -/
theorem commute_diagCurrent (a b : I × ℕ) :
    Commute (diagCurrent e hB a) (diagCurrent e hB b) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun r _ => by
    have h := commute_factorCurrent (e := e) hB
    exact ((h (.inl (a.1, s)) (.inl (b.1, r))).mul_right
      (h (.inl (a.1, s)) (.inr (b.1, b.2 - r)))).mul_left
      ((h (.inr (a.1, a.2 - s)) (.inl (b.1, r))).mul_right
        (h (.inr (a.1, a.2 - s)) (.inr (b.1, b.2 - r))))

omit [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- Generalised eigenvectors of the first factor. -/
theorem mem_maxGenEigenspace_leftAction {a : borel C q} {c : ℂ} {m : M}
    (hm : m ∈ (Algebra.lsmul ℂ ℂ M a).maxGenEigenspace c) (n : N) :
    e (m ⊗ₜ n) ∈ (leftAction e a).maxGenEigenspace c :=
  map_mem_maxGenEigenspace (g := e.toLinearMap ∘ₗ (TensorProduct.mk ℂ M N).flip n)
    (fun m' => (leftAction_apply e a m' n).symm) hm

omit [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- Generalised eigenvectors of the second factor. -/
theorem mem_maxGenEigenspace_rightAction {b : borel C q} {c : ℂ} (m : M) {n : N}
    (hn : n ∈ (Algebra.lsmul ℂ ℂ N b).maxGenEigenspace c) :
    e (m ⊗ₜ n) ∈ (rightAction e b).maxGenEigenspace c :=
  map_mem_maxGenEigenspace (g := e.toLinearMap ∘ₗ TensorProduct.mk ℂ M N m)
    (fun n' => (rightAction_apply e b m n').symm) hn

variable (Φ Φ' : I → (PowerSeries ℂ)ˣ)

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- Products of ℓ-weight spaces are joint eigenspaces of the currents of the factors. -/
theorem tensorImage_lWeightPart_le_factor :
    tensorImage e (lWeightPart hB M (series Φ)) (lWeightPart hB N (series Φ')) ≤
      jointEigen (Sum.elim (fun p => leftAction e (phiPos hB p.1 p.2))
        (fun p => rightAction e (phiPos hB p.1 p.2)))
        (Sum.elim (seriesCoeff Φ) (seriesCoeff Φ')) := by
  refine tensorImage_le fun m hm n hn => Submodule.mem_iInf _ |>.2 ?_
  rintro (p | p)
  · exact mem_maxGenEigenspace_leftAction (((mem_lWeightPart hB).1 hm).2 p.1 p.2) n
  · exact mem_maxGenEigenspace_rightAction m (((mem_lWeightPart hB).1 hn).2 p.1 p.2)

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- **The diagonal part multiplies the ℓ-weights.** -/
theorem tensorImage_lWeightPart_le_diag :
    tensorImage e (lWeightPart hB M (series Φ)) (lWeightPart hB N (series Φ')) ≤
      jointEigen (diagCurrent e hB) (seriesCoeff (Φ * Φ')) := by
  intro t ht
  have ht' := Submodule.mem_iInf _ |>.1 (tensorImage_lWeightPart_le_factor hB Φ Φ' ht)
  refine Submodule.mem_iInf _ |>.2 fun p => ?_
  have h := commute_factorCurrent (e := e) hB
  have hc : seriesCoeff (Φ * Φ') p = ∑ s ∈ Finset.range (p.2 + 1),
      seriesCoeff Φ (p.1, s) * seriesCoeff Φ' (p.1, p.2 - s) := by
    simp only [seriesCoeff, series, Pi.mul_apply, Units.val_mul, PowerSeries.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (Φ p.1 : PowerSeries ℂ) *
        PowerSeries.coeff b (Φ' p.1 : PowerSeries ℂ)) p.2
  rw [hc]
  refine mem_maxGenEigenspace_sum _ (fun s _ r _ => ?_) fun s _ =>
    mem_maxGenEigenspace_mul (h (.inl (p.1, s)) (.inr (p.1, p.2 - s))) (ht' (.inl (p.1, s)))
      (ht' (.inr (p.1, p.2 - s)))
  exact ((h (.inl (p.1, s)) (.inl (p.1, r))).mul_right
    (h (.inl (p.1, s)) (.inr (p.1, p.2 - r)))).mul_left
    ((h (.inr (p.1, p.2 - s)) (.inl (p.1, r))).mul_right
      (h (.inr (p.1, p.2 - s)) (.inr (p.1, p.2 - r))))

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- The diagonal part preserves the products of weight spaces. -/
theorem diagCurrent_mem {ω η : I → ℂˣ} (p : I × ℕ) {t : T}
    (ht : t ∈ tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N η)) :
    diagCurrent e hB p t ∈
      tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N η) := by
  refine (tensorImage_le (S := Submodule.comap (diagCurrent e hB p)
    (tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N η)))
    fun m hm n hn => ?_) ht
  rw [Submodule.mem_comap, diagCurrent, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [End.mul_apply, rightAction_apply, leftAction_apply]
  have h0 : rootShift C q (0 : I → ℤ) = 1 := funext fun i => by
    simp [rootShift, C.toWeight_zero]
  have h1 := smul_mem_weightSpace (phiPos_mem_weightPart hB p.1 s) hm
  have h2 := smul_mem_weightSpace (phiPos_mem_weightPart hB p.1 (p.2 - s)) hn
  rw [h0, mul_one] at h1 h2
  exact mem_tensorImage h1 h2

end Current

namespace IsBinaryTensor

variable (he : IsBinaryTensor C q e)
include he

/-- **The coproduct of the Cartan currents on a product of weight spaces**: it is the diagonal part
up to lowering the weight of the first factor and raising that of the second. -/
theorem current_sub_diagCurrent_mem (hB : BorelModes C q) (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {ω η : I → ℂˣ}
    (p : I × ℕ) {t : T}
    (ht : t ∈ tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N η)) :
    phiPos hB p.1 p.2 • t - diagCurrent e hB p t ∈ ⨆ γ ∈ offSet (I := I),
      tensorImage e (Borel.weightSpace C q M (ω * rootShift C q (-γ)))
        (Borel.weightSpace C q N (η * rootShift C q γ)) := by
  have hX := he.isComulTriple.map_phi hB hC hq hind p.1 p.2
  set S := ⨆ γ ∈ offSet (I := I),
    tensorImage e (Borel.weightSpace C q M (ω * rootShift C q (-γ)))
      (Borel.weightSpace C q N (η * rootShift C q γ))
  refine (tensorImage_le (S := Submodule.comap (Algebra.lsmul ℂ ℂ T (phiPos hB p.1 p.2) -
    diagCurrent e hB p) S) fun m hm n hn => ?_) ht
  refine Submodule.mem_comap.2 ((?_ : splitSpan (leftAction e) (rightAction e)
    (fun γ => weightPart C q (-γ)) (fun γ => weightPart C q γ) offSet ≤
      S.comap (LinearMap.applyₗ (R := ℂ) (e (m ⊗ₜ n)))) hX)
  refine iSup₂_le fun γ hγ => Submodule.mul_le.2 ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  show (leftAction e a * rightAction e b) (e (m ⊗ₜ n)) ∈ S
  rw [End.mul_apply, rightAction_apply, leftAction_apply]
  exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hγ
    (mem_tensorImage (smul_mem_weightSpace ha hm) (smul_mem_weightSpace hb hn)))

/-- **On a weight space the coproduct of the Cartan currents is triangular.** -/
theorem finrank_inf_jointEigen_diagCurrent (hB : BorelModes C q) (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N) (χ : I → ℂˣ) (c : I × ℕ → ℂ) :
    finrank ℂ (Borel.weightSpace C q T χ ⊓
        jointEigen (fun p => Algebra.lsmul ℂ ℂ T (phiPos hB p.1 p.2)) c : Submodule ℂ T) =
      finrank ℂ (Borel.weightSpace C q T χ ⊓ jointEigen (diagCurrent e hB) c :
        Submodule ℂ T) := by
  classical
  set P := Borel.weightSpace C q T χ
  have : Module.Finite ℂ P := (he.isCategoryO hC hq hM hN).2.1 χ
  set Ω := (finite_weight_pairs hC hq hM hN χ).toFinset
  set piece : (I → ℂˣ) → Submodule ℂ T := fun ω =>
    tensorImage e (Borel.weightSpace C q M ω) (Borel.weightSpace C q N (χ / ω))
  have hP : P = ⨆ ω, piece ω := he.weightSpace_eq hM hN χ
  have hout : ∀ ω ∉ Ω, piece ω = ⊥ := fun ω hω => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and_or, not_not, not_not] at hω
    refine le_bot_iff.1 (tensorImage_le fun m hm n hn => ?_)
    rcases hω with h | h
    · rw [h] at hm
      rw [(Submodule.mem_bot ℂ).1 hm, zero_tmul, map_zero]
      exact zero_mem _
    · rw [h] at hn
      rw [(Submodule.mem_bot ℂ).1 hn, tmul_zero, map_zero]
      exact zero_mem _
  set lev : (I → ℂˣ) → ℕ := fun ω =>
    (Ω.filter fun ω' => ∃ γ ∈ offSet (I := I), ω = ω' * rootShift C q (-γ)).card
  have hlev : ∀ ω ∈ Ω, ∀ γ ∈ offSet (I := I), lev ω < lev (ω * rootShift C q (-γ)) := by
    intro ω hω γ hγ
    refine Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset ?_).2 ⟨ω, ?_, ?_⟩)
    · intro ω' hω'
      obtain ⟨h, δ, hδ, rfl⟩ := Finset.mem_filter.1 hω'
      refine Finset.mem_filter.2 ⟨h, δ + γ, ⟨add_nonneg hδ.1 hγ.1, fun h0 => hδ.2 ?_⟩, ?_⟩
      · exact le_antisymm ((le_add_of_nonneg_right hγ.1).trans h0.le) hδ.1
      · rw [mul_assoc, ← rootShift_add, neg_add]
    · exact Finset.mem_filter.2 ⟨hω, γ, hγ, rfl⟩
    · intro h
      obtain ⟨-, δ, hδ, h'⟩ := Finset.mem_filter.1 h
      refine hδ.2 (neg_eq_zero.1 (hC.toWeight_injective (funext fun i => ?_)))
      refine injective_zpow_iff_not_isOfFinOrder.2 (hq i) ?_
      have h1 := congrFun (mul_left_cancel ((mul_one ω).trans h')) i
      simp only [Pi.one_apply, rootShift] at h1
      simp [← h1, C.toWeight_zero]
  set F : ℕ → Submodule ℂ T := fun k => ⨆ ω ∈ Ω.filter fun ω => k ≤ lev ω, piece ω
  have hFP : ∀ k, F k ≤ P := fun k => iSup₂_le fun ω _ => hP ▸ le_iSup piece ω
  have hF0 : P ≤ F 0 := hP.le.trans (iSup_le fun ω => by
    by_cases hω : ω ∈ Ω
    · exact le_iSup₂_of_le ω (Finset.mem_filter.2 ⟨hω, Nat.zero_le _⟩) le_rfl
    · rw [hout ω hω]; exact bot_le)
  have hdiag : ∀ (p : I × ℕ) k, ∀ t ∈ F k, diagCurrent e hB p t ∈ F k := by
    intro p k
    refine (iSup₂_le fun ω hω => ?_ : F k ≤ (F k).comap (diagCurrent e hB p))
    exact fun t ht =>
        Submodule.mem_iSup_of_mem ω (Submodule.mem_iSup_of_mem hω (diagCurrent_mem hB p ht))
  have hoff : ∀ (p : I × ℕ) k, ∀ t ∈ F k,
      Algebra.lsmul ℂ ℂ T (phiPos hB p.1 p.2) t - diagCurrent e hB p t ∈ F (k + 1) := by
    intro p k
    refine (iSup₂_le fun ω hω => ?_ : F k ≤ (F (k + 1)).comap
      (Algebra.lsmul ℂ ℂ T (phiPos hB p.1 p.2) - diagCurrent e hB p))
    intro t ht
    suffices hle : (⨆ γ ∈ offSet (I := I),
        tensorImage e (Borel.weightSpace C q M (ω * rootShift C q (-γ)))
          (Borel.weightSpace C q N (χ / ω * rootShift C q γ))) ≤ F (k + 1) from
      hle (he.current_sub_diagCurrent_mem hB hC hind hq p ht)
    refine iSup₂_le fun γ hγ => ?_
    obtain ⟨hω, hk⟩ := Finset.mem_filter.1 hω
    have hinv : rootShift C q (-γ) = (rootShift C q γ)⁻¹ :=
      funext fun i => by simp [rootShift, C.toWeight_neg, zpow_neg]
    rw [show χ / ω * rootShift C q γ = χ / (ω * rootShift C q (-γ)) by
      rw [hinv, ← div_eq_mul_inv, div_div_eq_mul_div, div_mul_eq_mul_div]]
    by_cases h : ω * rootShift C q (-γ) ∈ Ω
    · exact le_iSup₂_of_le (ω * rootShift C q (-γ))
        (Finset.mem_filter.2 ⟨h, Nat.succ_le_of_lt (hk.trans_lt (hlev ω hω γ hγ))⟩) le_rfl
    · exact (le_of_eq (hout _ h)).trans bot_le
  have hmono : ∀ k, F (k + 1) ≤ F k := fun k => biSup_mono fun ω hω =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hω).1,
        (Nat.le_succ k).trans (Finset.mem_filter.1 hω).2⟩
  have hcur : ∀ (p : I × ℕ) k, ∀ t ∈ F k, Algebra.lsmul ℂ ℂ T (phiPos hB p.1 p.2) t ∈ F k :=
      fun p k t ht => by
    have := add_mem (hmono k (hoff p k t ht)) (hdiag p k t ht)
    rwa [sub_add_cancel] at this
  have hfP : ∀ p : I × ℕ, ∀ t ∈ P, Algebra.lsmul ℂ ℂ T (phiPos hB p.1 p.2) t ∈ P := fun p t ht =>
    hFP 0 (hcur p 0 t (hF0 ht))
  have hgP : ∀ p : I × ℕ, ∀ t ∈ P, diagCurrent e hB p t ∈ P := fun p t ht =>
    hFP 0 (hdiag p 0 t (hF0 ht))
  rw [finrank_inf_jointEigen P hfP, finrank_inf_jointEigen P hgP]
  refine finrank_jointEigen_of_filtration (fun a b => LinearMap.ext fun v => Subtype.ext
      (LinearMap.congr_fun ((phiPos_commute hB a.1 b.1 a.2 b.2).map
        (Algebra.lsmul ℂ ℂ T)).eq (v : T)))
    (fun a b => LinearMap.ext fun v => Subtype.ext
      (LinearMap.congr_fun (commute_diagCurrent hB a b).eq (v : T)))
    (fun k => (F k).comap P.subtype) ?_ (Ω.card + 1) ?_ (fun k => Submodule.comap_mono (hmono k))
    (fun p k v hv => hcur p k v hv) (fun p k v hv => hdiag p k v hv)
    (fun p k v hv => hoff p k v hv) c
  · exact eq_top_iff.2 fun v _ => hF0 v.2
  · rw [← le_bot_iff, ← Submodule.ker_subtype P, ← Submodule.comap_bot]
    refine Submodule.comap_mono (iSup₂_le fun ω hω => ?_)
    exact absurd ((Finset.mem_filter.1 hω).2.trans (Finset.card_le_card (Finset.filter_subset _ _)))
      (Nat.not_succ_le_self _)

/-- **The ℓ-weight dimensions of a tensor product.** -/
theorem lWeightDim_eq (hB : BorelModes C q) (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N)
    (Φ : I → (PowerSeries ℂ)ˣ) :
    lWeightDim hB T Φ = ∑ᶠ Φ₁, lWeightDim hB M Φ₁ * lWeightDim hB N (Φ / Φ₁) := by
  classical
  set χ := seriesWeight Φ
  set P := Borel.weightSpace C q T χ
  have : Module.Finite ℂ P := (he.isCategoryO hC hq hM hN).2.1 χ
  have hfinM : ∀ Φ₁, Module.Finite ℂ (lWeightPart hB M (series Φ₁)) := fun Φ₁ =>
    finite_lWeightPart hB hM fun i => (seriesWeight Φ₁ i).ne_zero
  have hfinN : ∀ Φ₁, Module.Finite ℂ (lWeightPart hB N (series Φ₁)) := fun Φ₁ =>
    finite_lWeightPart hB hN fun i => (seriesWeight Φ₁ i).ne_zero
  set A : (I → (PowerSeries ℂ)ˣ) → (I → (PowerSeries ℂ)ˣ) → Submodule ℂ T := fun Ψ Φ₁ =>
    tensorImage e (lWeightPart hB M (series Φ₁)) (lWeightPart hB N (series (Ψ / Φ₁))) with hA
  have hAP : ∀ Ψ Φ₁, A Ψ Φ₁ ≤ Borel.weightSpace C q T (seriesWeight Ψ) := fun Ψ Φ₁ => by
    refine (tensorImage_mono (lWeightPart_le_weightSpace hB fun i => seriesWeight_coe Φ₁ i)
      (lWeightPart_le_weightSpace hB fun i => seriesWeight_coe (Ψ / Φ₁) i)).trans ?_
    refine (he.tensorImage_le_weightSpace _ _).trans (le_of_eq ?_)
    rw [← seriesWeight_mul, mul_div_cancel]
  have hind' : iSupIndep (A Φ) := by
    refine ((iSupIndep_jointEigen (commute_factorCurrent (e := e) hB)).comp
      (f := fun Φ₁ => Sum.elim (seriesCoeff Φ₁) (seriesCoeff (Φ / Φ₁))) fun a b h =>
        seriesCoeff_injective (funext fun p => congrFun h (.inl p))).mono fun Φ₁ =>
      tensorImage_lWeightPart_le_factor hB Φ₁ (Φ / Φ₁)
  have : ∀ Φ₁, FiniteDimensional ℂ (A Φ Φ₁) :=
      fun Φ₁ => Submodule.finiteDimensional_of_le (hAP Φ Φ₁)
  set s := (finite_ne_bot_of_le hind' P (hAP Φ)).toFinset
  have hterm : ∀ Φ₁, finrank ℂ (A Φ Φ₁) = lWeightDim hB M Φ₁ * lWeightDim hB N (Φ / Φ₁) :=
    fun Φ₁ => finrank_tensorImage
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun Φ₁ hΦ₁ => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h0
      exact hΦ₁ (by show _ * _ = 0; rw [← hterm, h0, finrank_bot]),
    ← Finset.sum_congr rfl fun Φ₁ _ => hterm Φ₁, ← finrank_finset_sup hind' s,
    show s.sup (A Φ) = P ⊓ jointEigen (diagCurrent e hB) (seriesCoeff Φ) from ?_,
    ← he.finrank_inf_jointEigen_diagCurrent hB hC hind hq hM hN]
  · refine congrArg (fun S : Submodule ℂ T => finrank ℂ S) (le_antisymm ?_ ?_)
    · intro t ht
      refine ⟨lWeightPart_le_weightSpace hB (fun i => seriesWeight_coe Φ i) ht, ?_⟩
      exact Submodule.mem_iInf _ |>.2 fun p => ((mem_lWeightPart hB).1 ht).2 p.1 p.2
    · rintro t ⟨ht, ht'⟩
      exact (mem_lWeightPart hB).2 ⟨fun i => mem_weightSpace.1 ht i,
        fun i m => Submodule.mem_iInf _ |>.1 ht' (i, m)⟩
  rw [Finset.sup_eq_iSup, le_antisymm (iSup₂_le fun Φ₁ _ => le_iSup (A Φ) Φ₁) (iSup_le fun Φ₁ => by
    by_cases h : A Φ Φ₁ = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup₂_of_le Φ₁ ((Set.Finite.mem_toFinset _).2 h) le_rfl)]
  refine eq_of_le_of_iSup_eq (a := fun Ψ : {Ψ // seriesWeight Ψ = χ} => ⨆ Φ₁, A Ψ.1 Φ₁)
    (b := fun Ψ => P ⊓ jointEigen (diagCurrent e hB) (seriesCoeff Ψ.1)) (fun Ψ => ?_) ?_ ?_ ⟨Φ, rfl⟩
  · refine iSup_le fun Φ₁ => le_inf ((hAP Ψ.1 Φ₁).trans (le_of_eq (by rw [Ψ.2]))) ?_
    have := tensorImage_lWeightPart_le_diag (e := e) hB Φ₁ (Ψ.1 / Φ₁)
    rwa [mul_div_cancel] at this
  · exact ((iSupIndep_jointEigen (commute_diagCurrent hB)).comp
      (f := fun Ψ : {Ψ // seriesWeight Ψ = χ} => seriesCoeff Ψ.1)
      fun a b h => Subtype.ext (seriesCoeff_injective h)).mono fun Ψ => inf_le_right
  · refine (iSup_le fun Ψ => inf_le_left).trans ?_
    rw [show P = _ from he.weightSpace_eq hM hN χ]
    refine iSup_le fun ω => ?_
    have := hM.2.1 ω
    have := hN.2.1 (χ / ω)
    refine (tensorImage_mono (weightSpace_le_iSup_lWeightPart hB ω)
      (weightSpace_le_iSup_lWeightPart hB (χ / ω))).trans (tensorImage_iSup_le fun Ψ₁ Ψ₂ => ?_)
    have hu : ∀ (ω : I → ℂˣ) (Ψ : {Φ : I → PowerSeries ℂ //
        ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)}),
        ∃ U : I → (PowerSeries ℂ)ˣ, series U = Ψ.1 ∧ seriesWeight U = ω := fun ω Ψ => by
      refine ⟨fun i => (PowerSeries.isUnit_iff_constantCoeff.2 (Ψ.2 i ▸ (ω i).isUnit)).unit,
        funext fun i => IsUnit.unit_spec _, funext fun i => Units.ext ?_⟩
      rw [seriesWeight_coe]
      simp [Ψ.2 i]
    obtain ⟨U₁, h₁, h₁'⟩ := hu ω Ψ₁
    obtain ⟨U₂, h₂, h₂'⟩ := hu (χ / ω) Ψ₂
    refine le_iSup_of_le (⟨U₁ * U₂, by rw [seriesWeight_mul, h₁', h₂', mul_div_cancel]⟩ :
      {Ψ // seriesWeight Ψ = χ}) (le_iSup_of_le U₁ ?_)
    rw [hA]
    simp only [mul_div_cancel_left, h₁, h₂, le_refl]

end IsBinaryTensor

end QuantumGroup.QuantumAffine.CategoryO
