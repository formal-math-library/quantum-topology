/-
The spaces spanned by the entries of matrices with values in an algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.Coefficients
import Canon.Lemmas.ChainFactorization.CharacterVariety.Twist

/-!
# Spans of entries of matrices

For a matrix `X` with entries in an algebra `A` the range of `entriesOf X` is the space of its
entries.  It shrinks under linear maps of the matrices, is at most the product for a product of
matrices, and the product of the spaces of two matrices is that of their product on a tensor
product.  When a natural family has the shape of a fusion on `V* ⊗ V`, the entries of the inverse
of its matrix on `V` lie in the space of entries on `V*`.

* `ChainFactorization.entrySpan`: the space of entries.
* `ChainFactorization.entrySpan_of_contraction`: the entries of an inverse matrix.
-/

open TensorProduct

noncomputable section

namespace ChainFactorization

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {V W : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

/-- The space of the entries of a matrix. -/
abbrev entrySpan {E : Type*} [AddCommGroup E] [Module k E] (X : E ⊗[k] A) : Submodule k A :=
  LinearMap.range (entriesOf X)

/-- The entries of the image of a matrix under a linear map are entries of the matrix. -/
theorem entriesOf_map_left {E E' : Type*} [AddCommGroup E] [Module k E] [AddCommGroup E']
    [Module k E'] (f : E →ₗ[k] E') (X : E ⊗[k] A) (ξ : Module.Dual k E') :
    entriesOf (TensorProduct.map f LinearMap.id X) ξ = entriesOf X (ξ ∘ₗ f) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- A linear map of the matrices shrinks the space of entries. -/
theorem entrySpan_map_le {E E' : Type*} [AddCommGroup E] [Module k E] [AddCommGroup E']
    [Module k E'] (f : E →ₗ[k] E') (X : E ⊗[k] A) :
    entrySpan (TensorProduct.map f LinearMap.id X) ≤ entrySpan X := by
  rintro _ ⟨ξ, rfl⟩
  exact ⟨ξ ∘ₗ f, (entriesOf_map_left f X ξ).symm⟩

/-- The entries of a constant matrix are scalars. -/
theorem entrySpan_const_le {E : Type*} [AddCommGroup E] [Module k E] (e : E) :
    entrySpan (e ⊗ₜ[k] (1 : A)) ≤ 1 := by
  rintro _ ⟨ξ, rfl⟩
  exact Submodule.mem_one.2 ⟨ξ e, by rw [entriesOf_tmul, Algebra.algebraMap_eq_smul_one]⟩

section FiniteDimensional

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- The coefficients span the entries. -/
theorem entrySpan_le_of_coef {X : Module.End k V ⊗[k] A} {S : Submodule k A}
    (h : ∀ v φ, coef X v φ ∈ S) : entrySpan X ≤ S := by
  rintro _ ⟨ξ, rfl⟩
  let b := Module.finBasis k V
  have hξ : ξ = ∑ j, ∑ i, ξ (LinearMap.smulRight (b.coord j) (b i)) •
      (b.coord i ∘ₗ LinearMap.applyₗ (R := k) (b j)) := LinearMap.ext fun f => by
    have hf : f = ∑ j, ∑ i, b.coord i (f (b j)) • LinearMap.smulRight (b.coord j) (b i) :=
      b.ext fun m => by simp [LinearMap.sum_apply, Finsupp.single_apply, b.sum_repr]
    conv_lhs => rw [hf]
    simp [LinearMap.sum_apply, mul_comm]
  rw [hξ, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact S.smul_mem _ (h (b j) (b.coord i))

omit [FiniteDimensional k V] in
/-- A coefficient of a product of matrices. -/
theorem coef_mul (X Y : Module.End k V ⊗[k] A) (v : V) (φ : Module.Dual k V) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k V) :
    coef (X * Y) v φ = ∑ i, coef X (b i) φ * coef Y v (b.coord i) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e a =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul f c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, coef_tmul, Module.End.mul_apply]
      simp only [coef_tmul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.sum_smul]
      congr 1
      conv_lhs => rw [← b.sum_repr (f v)]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    | add s t hs ht =>
      simp only [coef, mul_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib] at *
      rw [hs, ht]
  | add s t hs ht =>
    simp only [coef, add_mul, map_add, LinearMap.add_apply, Finset.sum_add_distrib] at *
    rw [hs, ht]

/-- The entries of a product lie in the product of the spaces of entries. -/
theorem entrySpan_mul_le (X Y : Module.End k V ⊗[k] A) :
    entrySpan (X * Y) ≤ entrySpan X * entrySpan Y :=
  entrySpan_le_of_coef fun v φ => by
    rw [coef_mul X Y v φ (Module.finBasis k V)]
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

/-- A product of the spaces of two matrices lies in the space of their product on a tensor
product. -/
theorem entrySpan_mul_entrySpan_le (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A) :
    entrySpan X * entrySpan Y ≤ entrySpan (leftFactor W X * rightFactor V Y) := by
  let S := entrySpan (leftFactor W X * rightFactor V Y)
  have h1 : ∀ w ψ, entrySpan X ≤ S.comap (LinearMap.mulRight k (coef Y w ψ)) := fun w ψ =>
    entrySpan_le_of_coef fun v φ => ⟨_, coef_leftFactor_mul_rightFactor X Y v w φ ψ⟩
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  exact entrySpan_le_of_coef (X := Y) (S := S.comap (LinearMap.mulLeft k x))
    (fun w ψ => h1 w ψ hx) hy

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- A matrix on the first factor has the entries of the matrix. -/
theorem entrySpan_leftFactor_le (X : Module.End k V ⊗[k] A) :
    entrySpan (leftFactor W X) ≤ entrySpan X := by
  have h : leftFactor W X = TensorProduct.map
      (Module.End.rTensorAlgHom k V W).toLinearMap LinearMap.id X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [leftFactor]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [h]
  exact entrySpan_map_le _ X

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- A matrix on the second factor has the entries of the matrix. -/
theorem entrySpan_rightFactor_le (Y : Module.End k W ⊗[k] A) :
    entrySpan (rightFactor V Y) ≤ entrySpan Y := by
  have h : rightFactor V Y = TensorProduct.map
      (Module.End.lTensorAlgHom k W V).toLinearMap LinearMap.id Y := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [rightFactor]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [h]
  exact entrySpan_map_le _ Y

/-- A constant between the two factors twists their product. -/
theorem leftFactor_const_rightFactor (c : Module.End k V ⊗[k] Module.End k W)
    (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A) :
    leftFactor W X * (endTensor k V W c ⊗ₜ[k] (1 : A)) * rightFactor V Y =
      TensorProduct.map (twist c) LinearMap.id (leftFactor W X * rightFactor V Y) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [TensorProduct.map_zero_left]
  | tmul x y =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul f b =>
        simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          mul_one]
        congr 1
        refine TensorProduct.ext' fun v w => ?_
        rw [sandwich_tmul]
        change LinearMap.rTensor W e (endTensor k V W (x ⊗ₜ[k] y)
            (LinearMap.lTensor V f (v ⊗ₜ[k] w))) =
          LinearMap.lTensor V y (LinearMap.rTensor W e (LinearMap.lTensor V f
            (LinearMap.rTensor W x (v ⊗ₜ[k] w))))
        simp
      | add s t hs ht => simp only [map_add, mul_add, hs, ht]
    | add s t hs ht => simp only [map_add, add_mul, hs, ht]
  | add s t hs ht =>
    simp only [map_add, TensorProduct.add_tmul, mul_add, add_mul, hs, ht,
      TensorProduct.map_add_left, LinearMap.add_apply]

/-- The entries of two matrices with a constant between them recover the product of their spaces
of entries, when twisting by the constant is undone by twisting by another one. -/
theorem entrySpan_mul_entrySpan_le_twisted {c d : Module.End k V ⊗[k] Module.End k W}
    (h : twist d * twist c = 1) (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A) :
    entrySpan X * entrySpan Y ≤
      entrySpan (leftFactor W X * (endTensor k V W c ⊗ₜ[k] (1 : A)) * rightFactor V Y) := by
  refine (entrySpan_mul_entrySpan_le X Y).trans ?_
  conv_lhs => rw [show leftFactor W X * rightFactor V Y = TensorProduct.map (twist d)
    LinearMap.id (TensorProduct.map (twist c) LinearMap.id
      (leftFactor W X * rightFactor V Y)) by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← Module.End.mul_eq_comp, h,
      LinearMap.id_comp, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]]
  rw [leftFactor_const_rightFactor]
  exact entrySpan_map_le _ _

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- An entry of a product on a tensor product at a functional that is a sum of products. -/
theorem entriesOf_leftFactor_mul_rightFactor {ι : Type*} [Fintype ι]
    (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A)
    (Ξ : Module.Dual k (Module.End k (V ⊗[k] W))) (η : ι → Module.Dual k (Module.End k V))
    (θ : ι → Module.Dual k (Module.End k W))
    (h : ∀ e f, Ξ (TensorProduct.map e f) = ∑ i, η i e * θ i f) :
    entriesOf (leftFactor W X * rightFactor V Y) Ξ =
      ∑ i, entriesOf X (η i) * entriesOf Y (θ i) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      rw [show leftFactor W (e ⊗ₜ[k] a) * rightFactor V (f ⊗ₜ[k] b) =
        TensorProduct.map e f ⊗ₜ[k] (a * b) from by
          simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul]
          exact congrArg (· ⊗ₜ[k] _) (TensorProduct.ext' fun _ _ => rfl)]
      simp only [entriesOf_tmul, h, Finset.sum_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    | add s t hs ht =>
      simp only [map_add, mul_add, LinearMap.add_apply, Finset.sum_add_distrib, hs, ht]
  | add s t hs ht =>
    simp only [map_add, add_mul, LinearMap.add_apply, Finset.sum_add_distrib, hs, ht]

/-- **The entries of an inverse matrix**: if `ev` pairs `V'` perfectly with `V`, the matrix
`F (X'₁ X₂)` on `V' ⊗ V` has `ev` as a fixed functional and `F` commutes with composition on the
right by maps of the second factor, then the entries of the inverse of `X` are entries of `X'`. -/
theorem entrySpan_of_contraction {V' : Type*} [AddCommGroup V'] [Module k V']
    [FiniteDimensional k V'] (ev : V' ⊗[k] V →ₗ[k] k)
    (hev : ∀ φ : Module.Dual k V, ∃ c : V', ∀ v, ev (c ⊗ₜ[k] v) = φ v)
    {X Z : Module.End k V ⊗[k] A} (hXZ : X * Z = 1) (X' : Module.End k V' ⊗[k] A)
    (F : Module.End k (V' ⊗[k] V) →ₗ[k] Module.End k (V' ⊗[k] V))
    (hF : ∀ S f, F (S ∘ₗ LinearMap.lTensor V' f) = F S ∘ₗ LinearMap.lTensor V' f)
    (h : ∀ t, entriesOf (TensorProduct.map F LinearMap.id
        (leftFactor V X' * rightFactor V' X)) (ev ∘ₗ LinearMap.applyₗ (R := k) t) =
        algebraMap k A (ev t)) :
    entrySpan Z ≤ entrySpan X' := by
  let b := Module.finBasis k V
  choose c hc using fun i => hev (b.coord i)
  let η : Fin (Module.finrank k V) → Fin (Module.finrank k V) →
      Module.Dual k (Module.End k V') := fun i j =>
    (ev ∘ₗ LinearMap.applyₗ (R := k) (c i ⊗ₜ[k] b j)) ∘ₗ F ∘ₗ
      (Module.End.rTensorAlgHom k V' V).toLinearMap
  let Y : Module.End k V ⊗[k] A :=
    ∑ i, ∑ j, LinearMap.smulRight (b.coord j) (b i) ⊗ₜ[k] entriesOf X' (η i j)
  have hY : ∀ i j, coef Y (b j) (b.coord i) = entriesOf X' (η i j) := fun i j => by
    simp [Y, coef, map_sum, LinearMap.sum_apply, entriesOf_tmul, Finsupp.single_apply,
      apply_ite b.repr, ite_smul, apply_ite (fun z : Fin _ →₀ k => z i), Finset.sum_ite_eq]
  have hYX : Y * X = 1 := eq_of_coef b fun i j => by
    rw [coef_mul Y X (b j) (b.coord i) b, coef_one]
    have hh := h (c i ⊗ₜ[k] b j)
    rw [entriesOf_map_left, entriesOf_leftFactor_mul_rightFactor X' X _ (η i)
      (fun l => b.coord l ∘ₗ LinearMap.applyₗ (R := k) (b j)) fun e f => ?_] at hh
    · simp only [hY]
      exact hh.trans (by rw [hc])
    · have hm : TensorProduct.map e f =
          LinearMap.rTensor V e ∘ₗ LinearMap.lTensor V' f :=
        (LinearMap.rTensor_comp_lTensor _ _ _).symm
      rw [LinearMap.comp_apply, hm, hF]
      have hb : c i ⊗ₜ[k] f (b j) = ∑ l, b.coord l (f (b j)) • (c i ⊗ₜ[k] b l) := by
        conv_lhs => rw [← b.sum_repr (f (b j))]
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, Module.Basis.coord_apply]
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.lTensor_tmul, hb,
        map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [show Z = Y from (left_inv_eq_right_inv hYX hXZ).symm]
  refine entrySpan_le_of_coef fun v φ => ?_
  simp only [Y, coef, map_sum, LinearMap.sum_apply, entriesOf_tmul]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ⟨_, rfl⟩

end FiniteDimensional

end ChainFactorization

end
