/-
Tensor products of Bott–Samelson bimodules.
-/
import Canon.RepresentationTheory.Soergel.BottSamelson

/-!
# Tensor products of Bott–Samelson bimodules

## Main results

* `CoxeterMatrix.Realization.exists_bottSamelson_ringHom`: the universal property of `B_w`.
* `CoxeterMatrix.Realization.exists_bottSamelson_tensor_equiv`: `B_v ⊗_R B_w ≅ B_{vw}`.
-/

open Module TensorProduct

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W) {A : Type*} [CommRing A]

/-- The ring map `f ↦ 1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` to the factor `i` of `B_w`. -/
noncomputable def bottSamelsonHom (w : List B) (i : Fin (w.length + 1)) :
    SymmetricAlgebra k (Dual k h) →+* P.BottSamelson cs w :=
  (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w)).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ SymmetricAlgebra k (Dual k h)) i).toRingHom

@[simp]
theorem bottSamelsonHom_apply (w : List B) (i : Fin (w.length + 1))
    (f : SymmetricAlgebra k (Dual k h)) :
    P.bottSamelsonHom cs w i f = P.bottSamelsonSingle cs w i f :=
  rfl

/-- An invariant passes through the tensor sign. -/
theorem bottSamelsonHom_eq {w : List B} (i : Fin w.length) {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ P.invariantSubalgebra cs w[i]) :
    P.bottSamelsonHom cs w i.castSucc f = P.bottSamelsonHom cs w i.succ f :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, f, hf, rfl⟩)

/-- The scalars are the same in all factors. -/
theorem bottSamelsonHom_algebraMap (w : List B) (i : Fin (w.length + 1)) (c : k) :
    P.bottSamelsonHom cs w i (algebraMap k _ c) = P.bottSamelsonHom cs w 0 (algebraMap k _ c) :=
  congrArg (Ideal.Quotient.mk _) ((AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm)

/-- Ring maps from `B_w` are determined on the factors. -/
theorem bottSamelson_ringHom_ext {w : List B} {φ ψ : P.BottSamelson cs w →+* A}
    (hφ : ∀ i f, φ (P.bottSamelsonSingle cs w i f) = ψ (P.bottSamelsonSingle cs w i f)) :
    φ = ψ := by
  let _ : Algebra k A := (φ.comp ((P.bottSamelsonHom cs w 0).comp (algebraMap k _))).toAlgebra
  have hs : ∀ c, Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (algebraMap k _ c) =
      P.bottSamelsonHom cs w 0 (algebraMap k _ c) := fun c ↦
    congrArg (Ideal.Quotient.mk _) (AlgHom.commutes _ c).symm
  let φ' : (⨂[k] _ : Fin (w.length + 1), SymmetricAlgebra k (Dual k h)) →ₐ[k] A :=
    { φ.comp (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w)) with
      commutes' := fun c ↦ congrArg φ (hs c) }
  let ψ' : (⨂[k] _ : Fin (w.length + 1), SymmetricAlgebra k (Dual k h)) →ₐ[k] A :=
    { ψ.comp (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w)) with
      commutes' := fun c ↦ (congrArg ψ (hs c)).trans (hφ 0 _).symm }
  have key : φ' = ψ' := PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext (hφ i)
  exact Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ DFunLike.congr_fun key x)

/-- The universal property of `B_w`: ring maps on the factors that agree on scalars and, on the two
sides of a tensor sign, on invariants. -/
theorem exists_bottSamelson_ringHom {w : List B}
    (g : Fin (w.length + 1) → SymmetricAlgebra k (Dual k h) →+* A)
    (hk : ∀ i c, g i (algebraMap k _ c) = g 0 (algebraMap k _ c))
    (hg : ∀ (i : Fin w.length), ∀ f ∈ P.invariantSubalgebra cs w[i],
      g i.castSucc f = g i.succ f) :
    ∃ φ : P.BottSamelson cs w →+* A, ∀ i f, φ (P.bottSamelsonSingle cs w i f) = g i f := by
  let _ : Algebra k A := ((g 0).comp (algebraMap k _)).toAlgebra
  let g' : Fin (w.length + 1) → SymmetricAlgebra k (Dual k h) →ₐ[k] A := fun i ↦
    { g i with commutes' := hk i }
  let ψ : (⨂[k] _ : Fin (w.length + 1), SymmetricAlgebra k (Dual k h)) →ₐ[k] A :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra k _ A).compLinearMap fun i ↦ (g' i).toLinearMap)
      (by simp) fun x y ↦ by simp [Finset.prod_mul_distrib]
  have hψ : ∀ i f, ψ (PiTensorProduct.singleAlgHom i f) = g i f := fun i f ↦ by
    refine (PiTensorProduct.lift.tprod _).trans ?_
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Fintype.prod_eq_single i fun j hj ↦ by simp [Pi.mulSingle_eq_of_ne hj]]
    simp [g']
  refine ⟨Ideal.Quotient.lift (P.bottSamelsonIdeal cs w) ψ.toRingHom fun a ha ↦
    (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).mpr ?_ ha, hψ⟩
  rintro _ ⟨i, f, hf, rfl⟩
  exact (map_sub ψ _ _).trans (by rw [hψ, hψ, hg i f hf, sub_self])

/-- The factor `i` of `v` in `vw`. -/
def appendLeft {v : List B} (w : List B) (i : Fin (v.length + 1)) : Fin ((v ++ w).length + 1) :=
  ⟨i, by rw [List.length_append]; omega⟩

/-- The factor `j` of `w` in `vw`. -/
def appendRight (v : List B) {w : List B} (j : Fin (w.length + 1)) : Fin ((v ++ w).length + 1) :=
  ⟨v.length + j, by rw [List.length_append]; omega⟩

/-- The factors of `vw` are those of `v` and those of `w`. -/
theorem exists_append {v w : List B} (i : Fin ((v ++ w).length + 1)) :
    (∃ i', appendLeft w i' = i) ∨ ∃ j, appendRight v j = i := by
  have hlen : (v ++ w).length = v.length + w.length := List.length_append
  by_cases h : (i : ℕ) < v.length + 1
  · exact .inl ⟨⟨i, h⟩, rfl⟩
  · exact .inr ⟨⟨i - v.length, by omega⟩, Fin.ext (by simp only [appendRight]; omega)⟩

/-- The tensor product over `R` of two Bott–Samelson bimodules is that of the joined word. -/
theorem exists_bottSamelson_tensor_equiv (v w : List B) :
    let _ : Algebra (SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs v) :=
      (P.bottSamelsonHom cs v (Fin.last _)).toAlgebra
    let _ : Algebra (SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs w) :=
      (P.bottSamelsonHom cs w 0).toAlgebra
    ∃ e : P.BottSamelson cs v ⊗[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs w ≃+*
        P.BottSamelson cs (v ++ w),
      (∀ i f, e (P.bottSamelsonSingle cs v i f ⊗ₜ 1) =
        P.bottSamelsonSingle cs (v ++ w) (appendLeft w i) f) ∧
      ∀ j f, e (1 ⊗ₜ P.bottSamelsonSingle cs w j f) =
        P.bottSamelsonSingle cs (v ++ w) (appendRight v j) f := by
  intro _ _
  obtain ⟨α, hα⟩ := P.exists_bottSamelson_ringHom cs (w := v)
    (fun i ↦ P.bottSamelsonHom cs (v ++ w) (appendLeft w i))
    (fun i c ↦ (P.bottSamelsonHom_algebraMap cs _ _ c).trans
      (P.bottSamelsonHom_algebraMap cs _ _ c).symm) fun i f hf ↦
      P.bottSamelsonHom_eq cs (w := v ++ w) ⟨i, by rw [List.length_append]; omega⟩
        (by simpa using hf)
  obtain ⟨β, hβ⟩ := P.exists_bottSamelson_ringHom cs (w := w)
    (fun j ↦ P.bottSamelsonHom cs (v ++ w) (appendRight v j))
    (fun i c ↦ (P.bottSamelsonHom_algebraMap cs _ _ c).trans
      (P.bottSamelsonHom_algebraMap cs _ _ c).symm) fun j f hf ↦
      P.bottSamelsonHom_eq cs (w := v ++ w) ⟨v.length + j, by rw [List.length_append]; omega⟩
        (by simpa using hf)
  let _ : Algebra (SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs (v ++ w)) :=
    (P.bottSamelsonHom cs (v ++ w) (appendLeft w (Fin.last _))).toAlgebra
  let φ : P.BottSamelson cs v ⊗[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs w
      →ₐ[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs (v ++ w) :=
    Algebra.TensorProduct.productMap { α with commutes' := hα _ } { β with commutes' := hβ 0 }
  have hφ : ∀ x y, φ (x ⊗ₜ y) = α x * β y := fun x y ↦ rfl
  let l : _ →+* P.BottSamelson cs v ⊗[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs w :=
    Algebra.TensorProduct.includeLeftRingHom
  let r : _ →+* P.BottSamelson cs v ⊗[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs w :=
    (Algebra.TensorProduct.includeRight (R := SymmetricAlgebra k (Dual k h))).toRingHom
  have hlr : ∀ f, l (P.bottSamelsonHom cs v (Fin.last _) f) = r (P.bottSamelsonHom cs w 0 f) :=
    fun f ↦
      (Algebra.TensorProduct.algebraMap_apply (S := SymmetricAlgebra k (Dual k h)) f).symm.trans
        (Algebra.TensorProduct.algebraMap_apply' f)
  have hlen : (v ++ w).length = v.length + w.length := List.length_append
  let g (i : Fin ((v ++ w).length + 1)) : SymmetricAlgebra k (Dual k h) →+*
      P.BottSamelson cs v ⊗[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs w :=
    if h : (i : ℕ) < v.length + 1 then l.comp (P.bottSamelsonHom cs v ⟨i, h⟩) else
      r.comp (P.bottSamelsonHom cs w ⟨i - v.length, by omega⟩)
  have hgl : ∀ i f, g (appendLeft w i) f = l (P.bottSamelsonHom cs v i f) := fun i f ↦ by
    rw [show g (appendLeft w i) = _ from dif_pos i.2]
    rfl
  have hgr : ∀ j f, g (appendRight v j) f = r (P.bottSamelsonHom cs w j f) := fun j f ↦ by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · obtain rfl : j = 0 := Fin.ext h
      exact (hgl (Fin.last _) f).trans (hlr f)
    · rw [show g (appendRight v j) = _ from dif_neg (show ¬ v.length + j < v.length + 1 by omega)]
      exact congrArg (fun j ↦ r (P.bottSamelsonHom cs w j f))
        (Fin.ext (Nat.add_sub_cancel_left v.length j))
  have hk : ∀ i c, g i (algebraMap k _ c) = l (P.bottSamelsonHom cs v 0 (algebraMap k _ c)) :=
    fun i c ↦ by
      obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_append i
      · rw [hgl, P.bottSamelsonHom_algebraMap]
      · rw [hgr, P.bottSamelsonHom_algebraMap, ← hlr, P.bottSamelsonHom_algebraMap]
  obtain ⟨γ, hγ⟩ := P.exists_bottSamelson_ringHom cs (w := v ++ w) g
    (fun i c ↦ (hk i c).trans (hk 0 c).symm) fun i f hf ↦ by
      by_cases h : (i : ℕ) < v.length
      · exact (hgl (Fin.castSucc ⟨i, h⟩) f).trans ((congrArg l (P.bottSamelsonHom_eq cs ⟨i, h⟩
          (by simpa [List.getElem_append_left h] using hf))).trans (hgl (Fin.succ ⟨i, h⟩) f).symm)
      · obtain ⟨j, rfl⟩ : ∃ j : Fin w.length, i =
            ⟨v.length + j, hlen ▸ Nat.add_lt_add_left j.2 _⟩ :=
          ⟨⟨i - v.length, by omega⟩, Fin.ext (by simp only; omega)⟩
        exact (hgr j.castSucc f).trans ((congrArg r (P.bottSamelsonHom_eq cs j
          (by simpa using hf))).trans (hgr j.succ f).symm)
  have hφl : ∀ x, φ (l x) = α x := fun x ↦ (congrArg (α x * ·) (map_one β)).trans (mul_one _)
  have hφr : ∀ x, φ (r x) = β x := fun x ↦ (congrArg (· * β x) (map_one α)).trans (one_mul _)
  have h₁ : φ.toRingHom.comp γ = RingHom.id _ := P.bottSamelson_ringHom_ext cs fun i f ↦ by
    refine (congrArg φ (hγ i f)).trans ?_
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_append i
    · rw [hgl, hφl]
      exact hα i f
    · rw [hgr, hφr]
      exact hβ j f
  have hγα : γ.comp α = l := P.bottSamelson_ringHom_ext cs fun i f ↦
    (congrArg γ (hα i f)).trans ((hγ _ f).trans (hgl i f))
  have hγβ : γ.comp β = r := P.bottSamelson_ringHom_ext cs fun j f ↦
    (congrArg γ (hβ j f)).trans ((hγ _ f).trans (hgr j f))
  have h₂ : ∀ z, γ (φ z) = z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      rw [hφ, map_mul]
      refine (congrArg₂ (· * ·) (DFunLike.congr_fun hγα x) (DFunLike.congr_fun hγβ y)).trans ?_
      exact (Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans (by rw [mul_one, one_mul])
  exact ⟨RingEquiv.ofRingHom φ.toRingHom γ h₁ (RingHom.ext h₂),
    fun i f ↦ (hφl _).trans (hα i f), fun j f ↦ (hφr _).trans (hβ j f)⟩

end CoxeterMatrix.Realization
