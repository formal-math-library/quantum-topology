/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorNetwork.OpenNetwork

/-!
# Networks of tetrahedra with frozen triangles

In a network of tetrahedra some triangles may be frozen: they may be used once or not at all,
and the sum over their states may carry weights.  If every other triangle is used exactly once
as a vector and exactly once as a covector, the sum over all states does not change when the
dual pairs at the triangles that are not frozen are replaced by other dual pairs
(`TensorNetwork.sum_prod_weight_mul_eq_of_forall_frozen`).

## Main definitions and results

* `TensorNetwork.glue`: an assignment to all triangles from one to the frozen and one to the
  other triangles.
* `TensorNetwork.sum_prod_weight_mul_eq_of_forall_frozen`: the independence of the dual pairs.
-/

open scoped BigOperators

namespace TensorNetwork

variable {k : Type*} [CommRing k] {T Θ : Type*} (F : T → Prop) [DecidablePred F]

section Glue

variable {Z : T → Type*}

/-- The assignment that agrees with `z` at the frozen triangles and with `w` at the others. -/
def glue (z : ∀ t : {t // F t}, Z t) (w : ∀ t : {t // ¬ F t}, Z t) (t : T) : Z t :=
  if h : F t then z ⟨t, h⟩ else w ⟨t, h⟩

theorem glue_of_mem (z : ∀ t : {t // F t}, Z t) (w : ∀ t : {t // ¬ F t}, Z t) {t : T} (h : F t) :
    glue F z w t = z ⟨t, h⟩ :=
  dif_pos h

theorem glue_of_not_mem (z : ∀ t : {t // F t}, Z t) (w : ∀ t : {t // ¬ F t}, Z t) {t : T}
    (h : ¬ F t) : glue F z w t = w ⟨t, h⟩ :=
  dif_neg h

/-- Gluing the two restrictions of an assignment gives it back. -/
theorem glue_restrict (v : ∀ t, Z t) :
    glue F (fun t : {t // F t} => v t) (fun t : {t // ¬ F t} => v t) = v := by
  funext t
  by_cases ht : F t
  · rw [glue_of_mem F _ _ ht]
  · rw [glue_of_not_mem F _ _ ht]

/-- Changing the assignment at a triangle that is not frozen changes the glued one there. -/
theorem glue_update [DecidableEq T] (z : ∀ t : {t // F t}, Z t) (w : ∀ t : {t // ¬ F t}, Z t)
    (t : {t // ¬ F t}) (v : Z t) :
    glue F z (Function.update w t v) = Function.update (glue F z w) (t : T) v := by
  funext u
  by_cases hu : u = t.1
  · subst hu
    rw [Function.update_self, glue_of_not_mem F z _ t.2, Function.update_self]
  · rw [Function.update_of_ne hu]
    by_cases hF : F u
    · rw [glue_of_mem F z _ hF, glue_of_mem F z _ hF]
    · rw [glue_of_not_mem F z _ hF, glue_of_not_mem F z _ hF,
        Function.update_of_ne fun h => hu (congrArg Subtype.val h)]

end Glue

variable {X Y : T → Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, AddCommGroup (Y t)] [∀ t, Module k (Y t)]
  [DecidableEq T] [Fintype Θ]
  (pos : Θ → Prop) [DecidablePred pos] (f0 f1 f2 f3 : Θ → T)
  (wp : ∀ σ, X (f1 σ) →ₗ[k] X (f3 σ) →ₗ[k] Y (f0 σ) →ₗ[k] Y (f2 σ) →ₗ[k] k)
  (wn : ∀ σ, X (f0 σ) →ₗ[k] X (f2 σ) →ₗ[k] Y (f1 σ) →ₗ[k] Y (f3 σ) →ₗ[k] k)

variable [Fintype T]

/-- **Independence of the dual pairs away from the frozen triangles.**  The sum over the states
of the product of the weights of the tetrahedra and of factors `g` at the triangles, which are
one at every triangle that is not frozen, is the same in two systems of dual pairs that agree
at the frozen triangles. -/
theorem sum_prod_weight_mul_eq_of_forall_frozen (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ)
    (hv : ∀ t, ¬ F t → ∃! σ, IsVectorSlot pos f0 f1 f2 f3 σ t)
    (hc : ∀ t, ¬ F t → ∃! σ, IsCovectorSlot pos f0 f1 f2 f3 σ t)
    (p : ∀ t, X t →ₗ[k] Y t →ₗ[k] k) {ι : Type*} [Fintype ι]
    (b : ∀ t, ι → X t) (b' : ∀ t, ι → Y t) (c : ∀ t, ι → X t) (c' : ∀ t, ι → Y t)
    (hb : ∀ t, ¬ F t → IsDualPair (p t) (b t) (b' t))
    (hc' : ∀ t, ¬ F t → IsDualPair (p t) (c t) (c' t))
    (heq : ∀ t, F t → b t = c t ∧ b' t = c' t) (g : T → ι → k)
    (hg : ∀ t, ¬ F t → ∀ i, g t i = 1) :
    ∑ s : T → ι, (∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => b t (s t))
        (fun t => b' t (s t))) * ∏ t, g t (s t) =
      ∑ s : T → ι, (∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => c t (s t))
        (fun t => c' t (s t))) * ∏ t, g t (s t) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd F (fun _ : T => ι)
  let W (xF : ∀ t : {t // F t}, X t) (yF : ∀ t : {t // F t}, Y t) (σ : Θ)
      (x : ∀ t : {t // ¬ F t}, X t) (y : ∀ t : {t // ¬ F t}, Y t) : k :=
    weight pos f0 f1 f2 f3 wp wn σ (glue F xF x) (glue F yF y)
  have key : ∀ (u : ∀ t, ι → X t) (u' : ∀ t, ι → Y t),
      ∑ s : T → ι, (∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => u t (s t))
          (fun t => u' t (s t))) * ∏ t, g t (s t) =
        ∑ z : {t // F t} → ι, (∏ t : {t // F t}, g t (z t)) *
          ∑ w : {t // ¬ F t} → ι, ∏ σ,
            W (fun t => u t.1 (z t)) (fun t => u' t.1 (z t)) σ
              (fun t => u t.1 (w t)) (fun t => u' t.1 (w t)) := by
    intro u u'
    simp only [Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (f := fun (z : {t // F t} → ι) (w : {t // ¬ F t} → ι) => _)]
    refine Fintype.sum_equiv e _ _ fun s => ?_
    have h1 : ∏ t, g t (s t) = ∏ t : {t // F t}, g t.1 (s t.1) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype F fun t => g t (s t),
        Finset.prod_eq_one (s := (Finset.univ : Finset {t // ¬ F t}))
          fun t _ => hg t.1 t.2 _, mul_one]
    have h2 : (glue F (fun t : {t // F t} => u t ((e s).1 t))
        (fun t : {t // ¬ F t} => u t ((e s).2 t))) = fun t => u t (s t) :=
      glue_restrict F (fun t => u t (s t))
    have h3 : (glue F (fun t : {t // F t} => u' t ((e s).1 t))
        (fun t : {t // ¬ F t} => u' t ((e s).2 t))) = fun t => u' t (s t) :=
      glue_restrict F (fun t => u' t (s t))
    rw [h1, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun σ _ => by simp only [W, h2, h3]
  rw [key b b', key c c']
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  have hF : (fun t : {t // F t} => b t.1 (z t)) = fun t : {t // F t} => c t.1 (z t) :=
    funext fun t => by rw [(heq t.1 t.2).1]
  have hF' : (fun t : {t // F t} => b' t.1 (z t)) = fun t : {t // F t} => c' t.1 (z t) :=
    funext fun t => by rw [(heq t.1 t.2).2]
  rw [hF, hF']
  refine sum_prod_factors_eq (W _ _) (fun t => ?_) (fun t => ?_) (fun t => p t.1) _ _ _ _
    (fun t => hb t.1 t.2) (fun t => hc' t.1 t.2)
  · obtain ⟨σ, hσ, huniq⟩ := hv t.1 t.2
    refine ⟨σ, fun x y => ?_, fun σ' hne x y v => ?_⟩
    · simp only [W, glue_update]
      exact isLinearMap_weight_update_vector wp wn hd σ t.1 hσ _ _
    · simp only [W, glue_update]
      exact weight_update_vector_of_not wp wn σ' t.1 (fun h => hne (huniq σ' h)) _ _ v
  · obtain ⟨σ, hσ, huniq⟩ := hc t.1 t.2
    refine ⟨σ, fun x y => ?_, fun σ' hne x y v => ?_⟩
    · simp only [W, glue_update]
      exact isLinearMap_weight_update_covector wp wn hd σ t.1 hσ _ _
    · simp only [W, glue_update]
      exact weight_update_covector_of_not wp wn σ' t.1 (fun h => hne (huniq σ' h)) _ _ v

end TensorNetwork
