/-
The double of a Lie bialgebra, its canonical tensor and its action on dimodules.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Enveloping

/-!
# The double of a Lie bialgebra

The double of a Lie bialgebra `g` is the Lie algebra `g ⊕ g*` whose bracket combines that of `g`,
the opposite of the bracket dual to the cobracket and the two coadjoint actions.  A dimodule of `g`
is a module of the double: a linear form acts by the coaction, followed by the form on the factor
`g`.  When `g` is free of finite rank, the double has an invariant tensor, the sum of
`eᵢ ⊗ eⁱ + eⁱ ⊗ eᵢ` over a basis `e` of `g` and its dual basis.

## Main definitions

* `SharedLemmas.Double`: the double of a Lie bialgebra, a Lie algebra.
* `SharedLemmas.Double.canonicalTensor`: its canonical tensor.
* `SharedLemmas.Double.action`: its action on a dimodule.

## Main results

* `SharedLemmas.Double.lie_canonicalTensor`: the canonical tensor is invariant.
-/

open TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SharedLemmas

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The map `a ⊗ v ↦ ξ(a) v` on `g ⊗ V`, for a linear form `ξ` on `g`. -/
noncomputable def contractFst (V : Type w) [AddCommGroup V] [Module k V] :
    Module.Dual k g →ₗ[k] g ⊗[k] V →ₗ[k] V where
  toFun ξ := (TensorProduct.lid k V).toLinearMap ∘ₗ ξ.rTensor V
  map_add' ξ η := TensorProduct.ext' fun a v => by simp
  map_smul' c ξ := TensorProduct.ext' fun a v => by simp

/-- On a pure tensor `contractFst` is the value of the form times the second factor. -/
@[simp]
theorem contractFst_tmul {V : Type w} [AddCommGroup V] [Module k V] (ξ : Module.Dual k g) (a : g)
    (v : V) : contractFst V ξ (a ⊗ₜ[k] v) = ξ a • v := by
  simp [contractFst]

variable (L : LieBialgebra k g)

/-- The coadjoint action of a linear form `ξ` on a Lie bialgebra with cobracket `δ`, the map
`x ↦ (ξ ⊗ 1)(δ x)`. -/
noncomputable def coad : Module.Dual k g →ₗ[k] Module.End k g :=
  (LinearMap.lcomp k g L.cobracket) ∘ₗ contractFst g

/-- The value of the coadjoint action. -/
theorem coad_apply (ξ : Module.Dual k g) (x : g) : coad L ξ x = contractFst g ξ (L.cobracket x) :=
  rfl

/-- A form vanishes on what it acts on. -/
theorem apply_coad_self (ξ : Module.Dual k g) (x : g) : ξ (coad L ξ x) = 0 := by
  rw [coad_apply]
  refine Submodule.span_induction (p := fun t _ => ξ (contractFst g ξ t) = 0) ?_ ?_ ?_ ?_
    (L.cobracket_mem_span x)
  · rintro _ ⟨a, b, rfl⟩
    simp [mul_comm]
  · simp
  · intro s t _ _ hs ht
    rw [map_add, map_add, hs, ht, add_zero]
  · intro c t _ ht
    rw [map_smul, map_smul, ht, smul_zero]

/-- The value of a form on the coadjoint action of another one is antisymmetric in the forms. -/
theorem apply_coad_comm (ξ η : Module.Dual k g) (x : g) : ξ (coad L η x) = -η (coad L ξ x) := by
  have h := apply_coad_self L (ξ + η) x
  simp only [map_add, LinearMap.add_apply, apply_coad_self] at h
  linear_combination h

/-- The cobracket is antisymmetric. -/
theorem comm_cobracket (x : g) : TensorProduct.comm k g g (L.cobracket x) = -L.cobracket x := by
  refine Submodule.span_induction (p := fun t _ => TensorProduct.comm k g g t = -t) ?_ ?_ ?_ ?_
    (L.cobracket_mem_span x)
  · rintro _ ⟨a, b, rfl⟩
    simp
  · simp
  · intro s t _ _ hs ht
    rw [map_add, hs, ht, neg_add]
  · intro c t _ ht
    rw [map_smul, ht, smul_neg]

/-- The contraction of `x · t` with a form, for the adjoint action of `x` on `g ⊗ g`. -/
theorem contractFst_lie (ξ : Module.Dual k g) (x : g) (t : g ⊗[k] g) :
    contractFst g ξ ⁅x, t⁆ = contractFst g (ξ ∘ₗ LieModule.toEnd k g g x) t +
      ⁅x, contractFst g ξ t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.LieModule.lie_tmul_right]
  | add s t hs ht => simp only [lie_add, map_add, hs, ht]; abel

/-- The coadjoint action of a form on a bracket. -/
theorem coad_lie (ξ : Module.Dual k g) (x y : g) :
    coad L ξ ⁅x, y⁆ = coad L (ξ ∘ₗ LieModule.toEnd k g g x) y + ⁅x, coad L ξ y⁆ -
      (coad L (ξ ∘ₗ LieModule.toEnd k g g y) x + ⁅y, coad L ξ x⁆) := by
  simp only [coad_apply, L.cobracket_lie, map_sub, contractFst_lie]

/-- The coadjoint action of the forms is an action, for the bracket `ξ ∘ coad η` of two forms `ξ`
and `η`. -/
theorem coad_comp (ξ η : Module.Dual k g) :
    coad L (ξ ∘ₗ coad L η) = coad L ξ * coad L η - coad L η * coad L ξ := by
  have h₁ : contractFst g ξ ∘ₗ contractFst (g ⊗[k] g) η ∘ₗ L.cobracket.lTensor g =
      coad L ξ ∘ₗ contractFst g η := TensorProduct.ext' fun a b => by simp [coad_apply]
  have h₂ : contractFst g ξ ∘ₗ contractFst (g ⊗[k] g) η ∘ₗ
      (TensorProduct.assoc k g g g).toLinearMap ∘ₗ L.cobracket.rTensor g =
      contractFst g (ξ ∘ₗ coad L η) := TensorProduct.ext' fun a b => by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, contractFst_tmul, coad_apply]
    induction L.cobracket a using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [mul_smul]
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht, add_smul]
  have h₃ : contractFst g ξ ∘ₗ contractFst (g ⊗[k] g) η ∘ₗ
      (TensorProduct.assoc k g g g).toLinearMap ∘ₗ
        (TensorProduct.comm k g g).toLinearMap.rTensor g ∘ₗ
          (TensorProduct.assoc k g g g).symm.toLinearMap ∘ₗ L.cobracket.lTensor g =
      coad L η ∘ₗ contractFst g ξ := TensorProduct.ext' fun a b => by
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, contractFst_tmul, map_smul, coad_apply]
    induction L.cobracket b using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [smul_comm (ξ a)]
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht, smul_add]
  ext x
  have h := congrArg (fun f => contractFst g ξ (contractFst (g ⊗[k] g) η (f x))) L.coJacobi
  simp only [LinearMap.add_apply, map_add] at h
  have e₁ := LinearMap.congr_fun h₁ (L.cobracket x)
  have e₂ := LinearMap.congr_fun h₂ (L.cobracket x)
  have e₃ := LinearMap.congr_fun h₃ (L.cobracket x)
  simp only [LinearMap.comp_apply] at h e₁ e₂ e₃
  rw [e₁, e₂, e₃] at h
  exact (sub_eq_of_eq_add h).symm

/-- The double `g ⊕ g*` of a Lie bialgebra `g`. -/
def Double (_ : LieBialgebra k g) : Type max u v := g × Module.Dual k g

instance : AddCommGroup (Double L) := inferInstanceAs (AddCommGroup (g × Module.Dual k g))

instance : Module k (Double L) := inferInstanceAs (Module k (g × Module.Dual k g))

namespace Double

/-- The bracket of the double. -/
noncomputable instance : Bracket (Double L) (Double L) where
  bracket X Y := (⁅X.1, Y.1⁆ + coad L X.2 Y.1 - coad L Y.2 X.1,
    X.2 ∘ₗ LieModule.toEnd k g g Y.1 - Y.2 ∘ₗ LieModule.toEnd k g g X.1 + X.2 ∘ₗ coad L Y.2)

variable {L}

/-- The component in `g` of a bracket. -/
theorem fst_lie (X Y : Double L) :
    ⁅X, Y⁆.1 = ⁅X.1, Y.1⁆ + coad L X.2 Y.1 - coad L Y.2 X.1 := rfl

/-- The linear form of a bracket. -/
theorem snd_lie (X Y : Double L) :
    ⁅X, Y⁆.2 = X.2 ∘ₗ LieModule.toEnd k g g Y.1 - Y.2 ∘ₗ LieModule.toEnd k g g X.1 +
      X.2 ∘ₗ coad L Y.2 := rfl

/-- The values of the linear form of a bracket. -/
theorem snd_lie_apply (X Y : Double L) (w : g) :
    ⁅X, Y⁆.2 w = X.2 ⁅Y.1, w⁆ - Y.2 ⁅X.1, w⁆ + X.2 (coad L Y.2 w) := rfl

/-- The component in `g` of a sum. -/
theorem fst_add (X Y : Double L) : (X + Y).1 = X.1 + Y.1 := rfl

/-- The linear form of a sum. -/
theorem snd_add (X Y : Double L) : (X + Y).2 = X.2 + Y.2 := rfl

/-- Two elements of the double with the same components are equal. -/
theorem ext {X Y : Double L} (h₁ : X.1 = Y.1) (h₂ : ∀ w, X.2 w = Y.2 w) : X = Y :=
  Prod.ext h₁ (LinearMap.ext h₂)

noncomputable instance : LieRing (Double L) where
  add_lie X Y Z := by
    refine ext ?_ fun w => ?_
    · simp only [fst_lie, fst_add, snd_add, add_lie, map_add, LinearMap.add_apply]
      abel
    · simp only [snd_lie_apply, fst_add, snd_add, add_lie, map_add, LinearMap.add_apply]
      ring
  lie_add X Y Z := by
    refine ext ?_ fun w => ?_
    · simp only [fst_lie, fst_add, snd_add, lie_add, map_add, LinearMap.add_apply]
      abel
    · simp only [snd_lie_apply, fst_add, snd_add, add_lie, map_add, LinearMap.add_apply]
      ring
  lie_self X := by
    refine ext ?_ fun w => ?_
    · rw [fst_lie, lie_self, zero_add, sub_self]
      rfl
    · rw [snd_lie_apply, sub_self, zero_add, apply_coad_self]
      rfl
  leibniz_lie X Y Z := by
    refine ext ?_ fun w => ?_
    · simp only [fst_lie, fst_add, snd_lie, map_add, map_sub, LinearMap.add_apply,
        LinearMap.sub_apply, coad_comp, coad_lie, Module.End.mul_apply, add_lie, lie_add, sub_lie,
        lie_sub]
      rw [leibniz_lie X.1 Y.1 Z.1, ← lie_skew (coad L X.2 Y.1) Z.1, ← lie_skew (coad L Y.2 X.1) Z.1]
      abel
    · have h₁ := apply_coad_comm L Y.2 (X.2 ∘ₗ LieModule.toEnd k g g Z.1) w
      have h₂ := apply_coad_comm L X.2 (Y.2 ∘ₗ LieModule.toEnd k g g w) Z.1
      have h₃ := apply_coad_comm L Y.2 (X.2 ∘ₗ coad L Z.2) w
      have h₄ := apply_coad_comm L X.2 (Z.2 ∘ₗ LieModule.toEnd k g g w) Y.1
      have h₅ := apply_coad_comm L Y.2 (Z.2 ∘ₗ LieModule.toEnd k g g w) X.1
      have h₆ := congrArg X.2 (LinearMap.congr_fun (coad_comp L Y.2 Z.2) w)
      simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, LinearMap.sub_apply, map_sub,
        Module.End.mul_apply] at h₁ h₂ h₃ h₄ h₅ h₆
      simp only [snd_add, fst_lie, snd_lie, map_add, map_sub, LinearMap.add_apply,
        LinearMap.sub_apply, coad_lie, lie_lie, LinearMap.comp_apply,
        LieModule.toEnd_apply_apply, ← lie_skew (coad L _ _) w, map_neg]
      linear_combination -h₁ + h₂ - h₃ - h₄ + h₅ + h₆

noncomputable instance : LieAlgebra k (Double L) where
  lie_smul c X Y := by
    refine ext ?_ fun w => ?_
    · change ⁅X.1, c • Y.1⁆ + coad L X.2 (c • Y.1) - coad L (c • Y.2) X.1 = c • ⁅X, Y⁆.1
      simp only [fst_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_add, smul_sub]
    · change X.2 ⁅c • Y.1, w⁆ - (c • Y.2) ⁅X.1, w⁆ + X.2 (coad L (c • Y.2) w) = c • ⁅X, Y⁆.2 w
      simp only [snd_lie_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_add, smul_sub]

variable (L) in
/-- The inclusion of a Lie bialgebra in its double. -/
def inl : g →ₗ[k] Double L := LinearMap.inl k g (Module.Dual k g)

variable (L) in
/-- The inclusion of the dual space of a Lie bialgebra in the double. -/
def inr : Module.Dual k g →ₗ[k] Double L := LinearMap.inr k g (Module.Dual k g)

/-- The bracket with an element of the Lie bialgebra. -/
theorem lie_inl (X : Double L) (y : g) :
    ⁅X, inl L y⁆ = inl L (⁅X.1, y⁆ + coad L X.2 y) + inr L (X.2 ∘ₗ LieModule.toEnd k g g y) := by
  refine ext ?_ fun w => ?_
  · change ⁅X.1, y⁆ + coad L X.2 y - coad L 0 X.1 = ⁅X.1, y⁆ + coad L X.2 y + 0
    simp
  · change X.2 ⁅y, w⁆ - 0 + X.2 (coad L 0 w) = 0 + X.2 ⁅y, w⁆
    simp

/-- The bracket with a linear form. -/
theorem lie_inr (X : Double L) (η : Module.Dual k g) :
    ⁅X, inr L η⁆ = -inl L (coad L η X.1) -
      inr L (η ∘ₗ (LieModule.toEnd k g g X.1 + coad L X.2)) := by
  refine ext ?_ fun w => ?_
  · change ⁅X.1, (0 : g)⁆ + coad L X.2 0 - coad L η X.1 = -coad L η X.1 - 0
    simp
  · change X.2 ⁅(0 : g), w⁆ - η ⁅X.1, w⁆ + X.2 (coad L η w) = -0 - η (⁅X.1, w⁆ + coad L X.2 w)
    rw [apply_coad_comm, map_add, zero_lie, map_zero]
    ring

section Tensor

variable {ι : Type*} [Fintype ι] (e : Module.Basis ι k g)

/-- A tensor in `g ⊗ V` is the sum of its contractions with a dual basis, tensored with the
basis. -/
theorem sum_tmul_contractFst {V : Type*} [AddCommGroup V] [Module k V] (t : g ⊗[k] V) :
    ∑ i, e i ⊗ₜ[k] contractFst V (e.coord i) t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [contractFst_tmul, ← smul_tmul, ← sum_tmul, Module.Basis.coord_apply, e.sum_repr]
  | add s t hs ht => simp only [map_add, tmul_add, Finset.sum_add_distrib, hs, ht]

/-- In the pairing of a basis with its dual basis an endomorphism moves from one to the other. -/
theorem sum_apply_end {N : Type*} [AddCommGroup N] [Module k N]
    (F : g →ₗ[k] Module.Dual k g →ₗ[k] N) (T : Module.End k g) :
    ∑ i, F (T (e i)) (e.coord i) = ∑ i, F (e i) (e.coord i ∘ₗ T) := by
  have h₁ : ∀ i, F (T (e i)) (e.coord i) = ∑ j, e.coord j (T (e i)) • F (e j) (e.coord i) :=
    fun i => by
      rw [← LinearMap.flip_apply]
      conv_lhs => rw [← e.sum_repr (T (e i)), map_sum]
      simp only [map_smul, LinearMap.flip_apply, Module.Basis.coord_apply]
  have h₂ : ∀ i, F (e i) (e.coord i ∘ₗ T) = ∑ j, e.coord i (T (e j)) • F (e i) (e.coord j) :=
    fun i => by
      conv_lhs => rw [← e.sum_dual_apply_smul_coord (e.coord i ∘ₗ T), map_sum]
      simp only [map_smul, LinearMap.comp_apply]
  rw [Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_congr rfl fun i _ => h₂ i, Finset.sum_comm]

/-- The forms `ξ ∘ ad eᵢ` and `eⁱ` pair to an antisymmetric tensor. -/
theorem sum_dual_lie_add {N : Type*} [AddCommGroup N] [Module k N]
    (F : Module.Dual k g →ₗ[k] Module.Dual k g →ₗ[k] N) (ξ : Module.Dual k g) :
    ∑ i, (F (ξ ∘ₗ LieModule.toEnd k g g (e i)) (e.coord i) +
      F (e.coord i) (ξ ∘ₗ LieModule.toEnd k g g (e i))) = 0 := by
  have h : ∀ i, ξ ∘ₗ LieModule.toEnd k g g (e i) = ∑ j, ξ ⁅e i, e j⁆ • e.coord j := fun i =>
    (e.sum_dual_apply_smul_coord _).symm
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_smul, ← map_add, ← lie_skew, neg_add_cancel, map_zero, zero_smul]

variable (L) in
/-- The canonical tensor `∑ (eᵢ ⊗ eⁱ + eⁱ ⊗ eᵢ)` of the double, for a basis `e` of the Lie
bialgebra. -/
noncomputable def canonicalTensor : Double L ⊗[k] Double L :=
  ∑ i, (inl L (e i) ⊗ₜ[k] inr L (e.coord i) + inr L (e.coord i) ⊗ₜ[k] inl L (e i))

/-- **The canonical tensor of the double is invariant.** -/
theorem lie_canonicalTensor (X : Double L) : ⁅X, canonicalTensor L e⁆ = 0 := by
  have h₁ := sum_apply_end e ((TensorProduct.mk k (Double L) (Double L)).compl₁₂ (inl L) (inr L))
    (LieModule.toEnd k g g X.1 + coad L X.2)
  have h₂ := sum_apply_end e
    ((TensorProduct.mk k (Double L) (Double L)).flip.compl₁₂ (inl L) (inr L))
    (LieModule.toEnd k g g X.1 + coad L X.2)
  have h₃ := sum_dual_lie_add e
    ((TensorProduct.mk k (Double L) (Double L)).compl₁₂ (inr L) (inr L)) X.2
  have h₄ := congrArg (TensorProduct.map (inl L) (inl L))
    (sum_tmul_contractFst e (L.cobracket X.1))
  have h₅ := congrArg (fun t => TensorProduct.map (inl L) (inl L) (TensorProduct.comm k g g t))
    (sum_tmul_contractFst e (L.cobracket X.1))
  simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul, comm_cobracket, map_neg,
    ← coad_apply, LinearMap.compl₁₂_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
    LinearMap.add_apply, LieModule.toEnd_apply_apply] at h₁ h₂ h₃ h₄ h₅
  simp only [canonicalTensor, lie_sum, lie_add, TensorProduct.LieModule.lie_tmul_right,
    lie_inl, lie_inr, add_tmul, tmul_add, sub_tmul, tmul_sub, neg_tmul, tmul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, map_add]
    at h₁ h₂ h₃ h₄ h₅ ⊢
  linear_combination (norm := abel) h₁ + h₂ + h₃ - h₄ - h₅

end Tensor

section Action

open LieBialgebra

variable {V : Type w} [AddCommGroup V] [Module k V] (a : Dimodule L V)

/-- The action of a linear form after that of an element of the Lie bialgebra. -/
theorem contractFst_coact_act (ξ : Module.Dual k g) (y : g) :
    contractFst V ξ ∘ₗ a.coact ∘ₗ a.act y =
      contractFst V (ξ ∘ₗ LieModule.toEnd k g g y) ∘ₗ a.coact +
        a.act y ∘ₗ contractFst V ξ ∘ₗ a.coact + a.act (coad L ξ y) := by
  have h₁ : contractFst V ξ ∘ₗ (LieModule.toEnd k g g y).rTensor V =
      contractFst V (ξ ∘ₗ LieModule.toEnd k g g y) := TensorProduct.ext' fun b v => by simp
  have h₂ : contractFst V ξ ∘ₗ (a.act y).lTensor g = a.act y ∘ₗ contractFst V ξ :=
    TensorProduct.ext' fun b v => by simp
  have h₃ : ∀ t, contractFst V ξ ∘ₗ insertAct a.act t = a.act (contractFst g ξ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => ext v; simp
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, hs, ht]
  rw [a.coact_act, LinearMap.comp_add, h₃, ← LinearMap.comp_assoc, LinearMap.comp_add, h₁, h₂,
    LinearMap.add_comp, LinearMap.comp_assoc, coad_apply]

/-- The action of a linear form after that of another one. -/
theorem contractFst_coact_comp (ξ η : Module.Dual k g) :
    contractFst V ξ ∘ₗ a.coact ∘ₗ contractFst V η ∘ₗ a.coact =
      contractFst V (ξ ∘ₗ coad L η) ∘ₗ a.coact +
        contractFst V η ∘ₗ a.coact ∘ₗ contractFst V ξ ∘ₗ a.coact := by
  have h₁ : contractFst V ξ ∘ₗ contractFst (g ⊗[k] V) η ∘ₗ a.coact.lTensor g =
      contractFst V ξ ∘ₗ a.coact ∘ₗ contractFst V η := TensorProduct.ext' fun b v => by simp
  have h₂ : contractFst V ξ ∘ₗ contractFst (g ⊗[k] V) η ∘ₗ
      (TensorProduct.assoc k g g V).toLinearMap ∘ₗ L.cobracket.rTensor V =
      contractFst V (ξ ∘ₗ coad L η) := TensorProduct.ext' fun b v => by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, contractFst_tmul, coad_apply]
    induction L.cobracket b using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [mul_smul]
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht, add_smul]
  have h₃ : contractFst V ξ ∘ₗ contractFst (g ⊗[k] V) η ∘ₗ
      (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ a.coact.lTensor g =
      contractFst V η ∘ₗ a.coact ∘ₗ contractFst V ξ := TensorProduct.ext' fun b v => by
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, contractFst_tmul, map_smul]
    induction a.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [smul_comm (ξ b)]
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht, smul_add]
  have h := congrArg (fun f => contractFst V ξ ∘ₗ contractFst (g ⊗[k] V) η ∘ₗ f) a.coassoc
  simp only [LinearMap.comp_add, ← LinearMap.comp_assoc] at h h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃] at h
  exact h

/-- The action of the double on a dimodule: the Lie bialgebra acts as before, and a linear form
acts by the coaction, followed by the form on the factor `g`. -/
noncomputable def action : Double L →ₗ⁅k⁆ Module.End k V where
  toFun X := a.act X.1 + contractFst V X.2 ∘ₗ a.coact
  map_add' X Y := by
    rw [fst_add, snd_add, map_add, map_add, LinearMap.add_comp]
    abel
  map_smul' c X := by
    change a.act (c • X.1) + contractFst V (c • X.2) ∘ₗ a.coact = _
    rw [map_smul, map_smul, LinearMap.smul_comp, ← smul_add, RingHom.id_apply]
  map_lie' {X Y} := by
    have h₁ := contractFst_coact_act a X.2 Y.1
    have h₂ := contractFst_coact_act a Y.2 X.1
    have h₃ := contractFst_coact_comp a X.2 Y.2
    rw [Ring.lie_def, fst_lie, snd_lie]
    simp only [map_add, map_sub, a.act_lie, LinearMap.add_comp, LinearMap.sub_comp, mul_add,
      add_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc, h₁, h₂, h₃]
    abel

/-- The Lie bialgebra acts on a dimodule as before. -/
theorem action_inl (x : g) : action a (inl L x) = a.act x := by
  change a.act x + contractFst V 0 ∘ₗ a.coact = a.act x
  rw [map_zero, LinearMap.zero_comp, add_zero]

/-- The action of a linear form on a dimodule. -/
theorem action_inr (ξ : Module.Dual k g) : action a (inr L ξ) = contractFst V ξ ∘ₗ a.coact := by
  change a.act 0 + contractFst V ξ ∘ₗ a.coact = contractFst V ξ ∘ₗ a.coact
  rw [map_zero, zero_add]

end Action

end Double

end SharedLemmas
