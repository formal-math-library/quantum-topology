/-
The open-closed topological field theory of a finite set of colours, with complex state spaces.
-/
import Canon.Lemmas.OpenClosedTFT.Colourings
import Canon.Lemmas.OpenClosedTFT.ScalarTheory

/-!
# The open-closed theory of a finite set of colours

For a finite set `X` every state space is the space `X → ℂ` of functions on `X`, all of whose
vectors are even, and the matrix of a surface in the bases of delta functions counts the
colourings of the surface that are constant on connected components.  These products obey the
axioms of an open-closed topological field theory; it is the theory of the algebra of functions
on `X`, and for two or more colours its state spaces are no lines.

## Main definitions

* `OpenClosedTopologicalFieldTheory.colouringTheory L X`: the theory.

## Main statements

* `OpenClosedTopologicalFieldTheory.colouringTheory_amplitude`: its number for a connected
  surface without outgoing string boundaries is `∑ c, x₁ c * ⋯ * x_m c`.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory

open TensorProduct OpenClosedBorderedSurface

variable {L : Type} {X : Type} [Fintype X] [DecidableEq X]

/-- The tensor of the delta functions at the colours `b`. -/
def colourTensor {n : ℕ} (b : Fin n → X) : ⨂[ℂ] _ : Fin n, X → ℂ :=
  ⨂ₜ[ℂ] j, Pi.single (b j) (1 : ℂ)

/-- The linear map whose matrix in the tensors of delta functions is `c`. -/
def colourMatrixMap {m n : ℕ} (c : (Fin m → X) → (Fin n → X) → ℕ) :
    (⨂[ℂ] _ : Fin m, X → ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, X → ℂ :=
  ∑ a : Fin m → X, ∑ b : Fin n → X, (c a b : ℂ) •
    ((LinearMap.toSpanSingleton ℂ _ (colourTensor b)) ∘ₗ
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compLinearMap
        fun i => LinearMap.proj (a i)))

/-- The matrix map on a tensor of functions. -/
theorem colourMatrixMap_tprod {m n : ℕ} (c : (Fin m → X) → (Fin n → X) → ℕ)
    (x : Fin m → X → ℂ) :
    colourMatrixMap c (⨂ₜ[ℂ] i, x i) =
      ∑ a : Fin m → X, ∑ b : Fin n → X, ((c a b : ℂ) * ∏ i, x i (a i)) • colourTensor b := by
  simp [colourMatrixMap, smul_smul]

/-- The matrix map on a tensor of delta functions. -/
theorem colourMatrixMap_colourTensor {m n : ℕ} (c : (Fin m → X) → (Fin n → X) → ℕ)
    (a : Fin m → X) :
    colourMatrixMap c (colourTensor a) = ∑ b : Fin n → X, (c a b : ℂ) • colourTensor b := by
  rw [colourTensor, colourMatrixMap_tprod, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _), mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- Linear maps that agree on the tensors of delta functions are equal. -/
theorem ext_colourTensor {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : (⨂[ℂ] _ : Fin m, X → ℂ) →ₗ[ℂ] V}
    (h : ∀ a : Fin m → X, f (colourTensor a) = g (colourTensor a)) : f = g := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  have hx : x = fun i => ∑ c : X, x i c • Pi.single c (1 : ℂ) :=
    funext fun i => pi_eq_sum_univ' (x i)
  change f (⨂ₜ[ℂ] i, x i) = g (⨂ₜ[ℂ] i, x i)
  rw [hx, MultilinearMap.map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_smul_univ, map_smul, map_smul]
  exact congrArg _ (h a)

omit [Fintype X] in
/-- The graded permutation of a tensor of even delta functions permutes the colours. -/
theorem gradedReindex_colourTensor {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → X) :
    gradedReindex (fun _ : Fin n => evenGrading (X → ℂ)) σ (colourTensor a) =
      colourTensor (a ∘ σ) := by
  rw [colourTensor, gradedReindex_tprod _ σ (d := fun _ => 0) fun i => Submodule.mem_top]
  have h : OpenClosedTFT.koszulSign σ (fun _ => 0) = 1 := by
    unfold OpenClosedTFT.koszulSign
    exact Finset.prod_eq_one fun p _ => by simp
  rw [h, one_smul]
  rfl

omit [Fintype X] [DecidableEq X] in
/-- Listing the incoming string boundaries in another order permutes their values. -/
theorem colouringCount_comp_inc {S : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n) (σ : Equiv.Perm (Fin m)) (a : Fin m → X)
    (b : Fin n → X) :
    colouringCount S (fun i => inc (σ i)) out (a ∘ σ) b = colouringCount S inc out a b := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => and_congr_left fun _ => ?_)
  refine ⟨fun h j x hx => ?_, fun h j => h (σ j)⟩
  have := h (σ.symm j) x (by simpa using hx)
  simpa using this

open ComplementaryLemmas.OpenClosedTFT in
omit [Fintype X] in
/-- The join of two tensors of delta functions is the tensor at the joined colours. -/
theorem joinTensors_colourTensor {m n : ℕ} (a : Fin m → Option (L × L))
    (b : Fin n → Option (L × L)) (x : Fin m → X) (y : Fin n → X) :
    joinTensors (fun _ => X → ℂ) a b (colourTensor x ⊗ₜ[ℂ] colourTensor y) =
      colourTensor (Fin.append x y) := by
  refine (joinTensors_tmul (H := fun _ : Option (L × L) => X → ℂ) (a := a) (b := b)
    (fun i => Pi.single (x i) 1) fun j => Pi.single (y j) 1).trans ?_
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i =>
    rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
  | right i =>
    rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]

variable (L X)

/-- **The theory of a finite set of colours**: every state space is the space of functions on
`X`, and the products count colourings. -/
def colouringTheory : OpenClosedTopologicalFieldTheory.{0} L where
  H _ := X → ℂ
  grading _ := evenGrading (X → ℂ)
  Φ {_ _ _ _} S {inc out} _ := colourMatrixMap (colouringCount S inc out)
  Φ_congr _ _ he :=
    congrArg colourMatrixMap (funext₂ fun a b => colouringCount_of_isEquivalent he a b)
  union {_ n₁ _ n₂ a₁ b₁ a₂ b₂ S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out} _ _ _ hS := by
    refine ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _, .inl ?_⟩
    rw [ComplementaryLemmas.OpenClosedTFT.signOperator_zero, LinearMap.comp_id]
    refine TensorProduct.ext (ext_colourTensor fun x => ext_colourTensor fun y => ?_)
    change colourMatrixMap (colouringCount S inc out)
        (ComplementaryLemmas.OpenClosedTFT.joinTensors (fun _ => X → ℂ) a₁ a₂
          (colourTensor x ⊗ₜ[ℂ] colourTensor y)) =
      ComplementaryLemmas.OpenClosedTFT.joinTensors (fun _ => X → ℂ) b₁ b₂
        (colourMatrixMap (colouringCount S₁ inc₁ out₁) (colourTensor x) ⊗ₜ[ℂ]
          colourMatrixMap (colouringCount S₂ inc₂ out₂) (colourTensor y))
    rw [joinTensors_colourTensor, colourMatrixMap_colourTensor, colourMatrixMap_colourTensor,
      colourMatrixMap_colourTensor, ← (Fin.appendEquiv n₁ n₂).sum_comp]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, joinTensors_colourTensor, Fintype.sum_prod_type,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [show Fin.appendEquiv n₁ n₂ (w, v) = Fin.append w v from rfl,
      colouringCount_of_isFreeUnion hS, Nat.cast_mul, mul_comm, mul_smul]
  degree_one _ _ _ := hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _
  degree_metric _ := ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _⟩
  sewing _ _ _ hs := by
    refine .inl (ext_colourTensor fun a => ?_)
    simp only [LinearMap.comp_apply, colourMatrixMap_colourTensor, map_sum, map_smul,
      Finset.smul_sum, smul_smul, colouringCount_of_isSewing hs, Nat.cast_sum, Finset.sum_smul,
      Nat.cast_mul]
    exact Finset.sum_comm
  perm_in {_ _ _ _ S inc out} σ _ _ _ := by
    refine .inl (ext_colourTensor fun a => ?_)
    simp only [LinearMap.comp_apply, gradedReindex_colourTensor, colourMatrixMap_colourTensor,
      colouringCount_comp_inc]
  perm_out {_ n _ _ S inc out} τ _ _ _ := by
    refine .inl (ext_colourTensor fun a => ?_)
    simp only [LinearMap.comp_apply, colourMatrixMap_colourTensor, map_sum, map_smul,
      gradedReindex_colourTensor]
    refine (Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl X)) _ _ fun b => ?_).symm
    change (colouringCount S inc out a b : ℂ) • colourTensor (b ∘ τ) =
      (colouringCount S inc (fun j => out (τ j)) a (b ∘ τ) : ℂ) • colourTensor (b ∘ τ)
    rw [colouringCount_comp_out]
  normalization _ hS := by
    refine ext_colourTensor fun a => ?_
    simp [colourMatrixMap_colourTensor, colouringCount_of_isIdentity hS]

variable {L X}

/-- **The numbers of the colouring theory**: a connected surface without outgoing string
boundaries and with an incoming one gives `∑ c, x₁ c * ⋯ * x_m c`. -/
theorem colouringTheory_amplitude {m : ℕ} {a : Fin (m + 1) → Option (L × L)}
    {b : Fin 0 → Option (L × L)} (S : OpenClosedBorderedSurface.{0} L) [PreconnectedSpace S.W]
    {inc : Fin (m + 1) → Fin S.n} {out : Fin 0 → Fin S.n} (h : IsEnumeration S a b inc out)
    (x : Fin (m + 1) → X → ℂ) :
    PiTensorProduct.isEmptyEquiv (Fin 0) ((colouringTheory L X).Φ S h (⨂ₜ[ℂ] i, x i)) =
      ∑ c : X, ∏ i, x i c := by
  have hcount : ∀ (v : Fin (m + 1) → X) (w : Fin 0 → X),
      colouringCount S inc out v w = if ∀ i, v i = v 0 then 1 else 0 := by
    intro v w
    have hconst : ∀ (f : LocallyConstant S.W X) (y z : S.W), f y = f z := fun f y z =>
      f.isLocallyConstant.apply_eq_of_preconnectedSpace y z
    have hval : ∀ i, ∃ y, y ∈ (S.piece (inc i)).carrier := fun i =>
      (isConnected_carrier S (inc i)).nonempty
    split_ifs with hv
    · refine Nat.card_eq_one_iff_unique.2
        ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun y => ?_)⟩,
          ⟨⟨LocallyConstant.const _ (v 0), fun i y _ => (hv i).symm, fun j => j.elim0⟩⟩⟩
      obtain ⟨z, hz⟩ := hval 0
      rw [hconst f.1 y z, hconst g.1 y z, f.2.1 0 z hz, g.2.1 0 z hz]
    · have : IsEmpty {f : LocallyConstant S.W X //
          HasBoundaryValues f inc v ∧ HasBoundaryValues f out w} := ⟨fun f => hv fun i => by
        obtain ⟨y, hy⟩ := hval i
        obtain ⟨z, hz⟩ := hval 0
        rw [← f.2.1 i y hy, ← f.2.1 0 z hz]
        exact hconst f.1 y z⟩
      exact Nat.card_of_isEmpty
  change PiTensorProduct.isEmptyEquiv (Fin 0)
    (colourMatrixMap (colouringCount S inc out) (⨂ₜ[ℂ] i, x i)) = _
  rw [colourMatrixMap_tprod, map_sum]
  simp only [map_smul, colourTensor, PiTensorProduct.isEmptyEquiv_apply_tprod,
    smul_eq_mul, mul_one, Fintype.sum_unique, hcount]
  refine (Finset.sum_of_injOn (fun c _ => c) ?_ ?_ ?_ ?_).symm
  · intro c _ c' _ e
    exact congrFun e 0
  · intro c _
    simp
  · intro v _ hv
    rw [if_neg fun hc => hv ⟨v 0, Finset.mem_univ _, funext fun i => (hc i).symm⟩, Nat.cast_zero,
      zero_mul]
  · intro c _
    simp

end OpenClosedTopologicalFieldTheory

end
