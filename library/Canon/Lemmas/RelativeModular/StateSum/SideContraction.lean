/-
Products of multilinear maps contracted along pairs of slots.
-/
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Contraction along sides glued in pairs

A product of multilinear maps, one for each of finitely many tetrahedra, is multilinear in one
vector for each side of each face. Its contraction by pairs of families of vectors depends only
on the tensor of the pair at each face.

## Main definitions

* `MultilinearMap.sidesMap`: the product as a map of the vectors on the two sides of the faces.

## Main results

* `MultilinearMap.sum_prod_eq_of_tensor`: the contraction sees only the tensors.
-/

open scoped TensorProduct

namespace MultilinearMap

variable {k V T F : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype T]
  (side : F × Bool ≃ T × Fin 4) (m : T → MultilinearMap k (fun _ : Fin 4 => V) k)

/-- The product of the maps as a multilinear map of one vector for each side. -/
noncomputable def sidesProd : MultilinearMap k (fun _ : F × Bool => V) k where
  toFun W := ∏ t, m t fun a => W (side.symm (t, a))
  map_update_add' {inst} W p x y := by
    classical
    obtain ⟨⟨t₀, a₀⟩, rfl⟩ := side.symm.surjective p
    have hW : ∀ z, (fun t => m t fun a => Function.update W (side.symm (t₀, a₀)) z
        (side.symm (t, a))) = Function.update (fun t => m t fun a => W (side.symm (t, a))) t₀
        (m t₀ (Function.update (fun a => W (side.symm (t₀, a))) a₀ z)) := by
      intro z
      funext t
      by_cases h : t = t₀
      · subst h
        rw [Function.update_self]
        exact congrArg _ (funext fun a => by simp [Function.update_apply])
      · simp [h]
    simp [hW, Finset.prod_update_of_mem, add_mul]
  map_update_smul' {inst} W p c x := by
    classical
    obtain ⟨⟨t₀, a₀⟩, rfl⟩ := side.symm.surjective p
    have hW : ∀ z, (fun t => m t fun a => Function.update W (side.symm (t₀, a₀)) z
        (side.symm (t, a))) = Function.update (fun t => m t fun a => W (side.symm (t, a))) t₀
        (m t₀ (Function.update (fun a => W (side.symm (t₀, a))) a₀ z)) := by
      intro z
      funext t
      by_cases h : t = t₀
      · subst h
        rw [Function.update_self]
        exact congrArg _ (funext fun a => by simp [Function.update_apply])
      · simp [h]
    simp [hW, Finset.prod_update_of_mem, mul_assoc]

/-- The pairs of sides as two copies of the faces. -/
def sidesEquiv (F : Type*) : F × Bool ≃ F ⊕ F where
  toFun p := bif p.2 then Sum.inr p.1 else Sum.inl p.1
  invFun := Sum.elim (fun f => (f, false)) fun f => (f, true)
  left_inv := by rintro ⟨f, _ | _⟩ <;> rfl
  right_inv := by rintro (f | f) <;> rfl

/-- The product as a map of the vectors on the first and on the second sides. -/
noncomputable def sidesMap :
    MultilinearMap k (fun _ : F => V) (MultilinearMap k (fun _ : F => V) k) :=
  currySum ((sidesProd side m).domDomCongr (sidesEquiv F))

/-- The product at the vectors on the two sides. -/
theorem sidesMap_apply (U W : F → V) :
    sidesMap side m U W =
      ∏ t, m t fun a => bif (side.symm (t, a)).2 then W (side.symm (t, a)).1
        else U (side.symm (t, a)).1 := by
  simp only [sidesMap, currySum_apply', domDomCongr_apply]
  refine Finset.prod_congr rfl fun t _ => congrArg _ (funext fun a => ?_)
  rcases side.symm (t, a) with ⟨f, _ | _⟩ <;> rfl

variable [Fintype F] [DecidableEq F]

/-- The contraction depends only on the tensor of the two families at each face. -/
theorem sum_prod_eq_of_tensor {n n' : F → ℕ} (u v : ∀ f, Fin (n f) → V)
    (u' v' : ∀ f, Fin (n' f) → V)
    (h : ∀ f, ∑ i, u' f i ⊗ₜ[k] v' f i = ∑ r, u f r ⊗ₜ[k] v f r) :
    ∑ i : ∀ f, Fin (n' f), ∏ t, m t (fun a =>
        bif (side.symm (t, a)).2 then v' (side.symm (t, a)).1 (i (side.symm (t, a)).1)
        else u' (side.symm (t, a)).1 (i (side.symm (t, a)).1)) =
      ∑ r : ∀ f, Fin (n f), ∏ t, m t (fun a =>
        bif (side.symm (t, a)).2 then v (side.symm (t, a)).1 (r (side.symm (t, a)).1)
        else u (side.symm (t, a)).1 (r (side.symm (t, a)).1)) := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let B : Finset _ := (Finset.univ.biUnion fun f => Finset.univ.biUnion fun i : Fin (n f) =>
      (b.repr (u f i)).support ∪ (b.repr (v f i)).support) ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i : Fin (n' f) =>
      (b.repr (u' f i)).support ∪ (b.repr (v' f i)).support
  have hexp : ∀ w, (b.repr w).support ⊆ B → w = ∑ j ∈ B, b.repr w j • b j := by
    intro w hw
    conv_lhs => rw [← b.linearCombination_repr w]
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _ hw _ fun j _ => zero_smul _ _
  let N := sidesMap side m
  have key : ∀ {l : F → ℕ} (p q : ∀ f, Fin (l f) → V),
      (∀ f i, (b.repr (p f i)).support ⊆ B) → (∀ f i, (b.repr (q f i)).support ⊆ B) →
      ∑ i : ∀ f, Fin (l f), N (fun f => p f (i f)) (fun f => q f (i f)) =
        ∑ x ∈ Fintype.piFinset fun _ : F => B, ∑ y ∈ Fintype.piFinset fun _ : F => B,
          (∏ f, ∑ i, b.repr (p f i) (x f) * b.repr (q f i) (y f)) *
            N (fun f => b (x f)) fun f => b (y f) := by
    intro l p q hp hq
    have h₁ : ∀ i : ∀ f, Fin (l f), N (fun f => p f (i f)) (fun f => q f (i f)) =
        ∑ x ∈ Fintype.piFinset fun _ : F => B, ∑ y ∈ Fintype.piFinset fun _ : F => B,
          (∏ f, b.repr (p f (i f)) (x f) * b.repr (q f (i f)) (y f)) *
            N (fun f => b (x f)) fun f => b (y f) := by
      intro i
      have hp' : (fun f => p f (i f)) = fun f => ∑ j ∈ B, b.repr (p f (i f)) j • b j :=
        funext fun f => hexp _ (hp f _)
      have hq' : (fun f => q f (i f)) = fun f => ∑ j ∈ B, b.repr (q f (i f)) j • b j :=
        funext fun f => hexp _ (hq f _)
      rw [hp', map_sum_finset, sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul_univ, smul_apply, hq', map_sum_finset, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul_univ, smul_smul, smul_eq_mul, ← Finset.prod_mul_distrib]
    simp only [h₁]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    exact congrArg (· * _) (Fintype.prod_sum fun f i =>
      b.repr (p f i) (x f) * b.repr (q f i) (y f)).symm
  have hconv : ∀ {l : F → ℕ} (p q : ∀ f, Fin (l f) → V),
      (∑ i : ∀ f, Fin (l f), ∏ t, m t fun a =>
        bif (side.symm (t, a)).2 then q (side.symm (t, a)).1 (i (side.symm (t, a)).1)
        else p (side.symm (t, a)).1 (i (side.symm (t, a)).1)) =
      ∑ i : ∀ f, Fin (l f), N (fun f => p f (i f)) (fun f => q f (i f)) := fun p q =>
    Finset.sum_congr rfl fun i _ =>
      (sidesMap_apply side m (fun f => p f (i f)) fun f => q f (i f)).symm
  rw [hconv u' v', hconv u v, key u' v', key u v]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    refine congrArg (· * _) (Finset.prod_congr rfl fun f _ => ?_)
    simpa using congrArg
      (TensorProduct.lift ((b.coord (x f)).smulRight (b.coord (y f)))) (h f)
  all_goals
    intro f i j hj
    simp only [B, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    first
      | exact .inl ⟨f, i, .inl hj⟩
      | exact .inl ⟨f, i, .inr hj⟩
      | exact .inr ⟨f, i, .inl hj⟩
      | exact .inr ⟨f, i, .inr hj⟩

end MultilinearMap
