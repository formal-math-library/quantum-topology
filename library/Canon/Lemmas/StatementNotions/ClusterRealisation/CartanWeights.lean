import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanConjugation
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix

/-!
# The Cartan factor at joint eigenvectors

The Cartan factor of the universal R-matrix is `q ^ (∑ c i j H i ⊗ H' j)` for the logarithms of the
elements `K i ⊗ 1 = q ^ H i` and `1 ⊗ K' j = q ^ H' j`.  So where these elements are the scalars
`q ^ a i` and `q ^ b j`, it is the scalar `q ^ (∑ c i j a i b j)`.

## Main results

* `StatementNotions.ClusterRealisation.cartanR_mul_eq_smul`: the value of the Cartan factor.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Matrix TensorProduct

variable {k : Type*} [Field k] {n : ℕ}

/-- An element on which the functions `g i` are the scalars `c i` is one on which `f` is `d`, if `f`
is `d` wherever the `g i` are the `c i`. -/
private theorem map_mul_eq_smul {S A ι : Type*} [Ring A] [Algebra k A] (φ : (S → k) →ₐ[k] A)
    (t : Finset ι) {f : S → k} {g : ι → S → k} {c : ι → k} {d : k} {x : A}
    (h : ∀ i ∈ t, φ (g i) * x = c i • x) (hf : ∀ s, (∀ i ∈ t, g i s = c i) → f s = d) :
    φ f * x = d • x := by
  induction t using Finset.cons_induction generalizing f with
  | empty =>
    rw [show f = algebraMap k _ d from funext fun s => hf s (by simp), AlgHom.commutes,
      Algebra.smul_def]
  | cons i t hi ih =>
    have h0 : φ (g i - algebraMap k _ (c i)) * x = 0 := by
      rw [map_sub, sub_mul, h i (Finset.mem_cons_self i t), AlgHom.commutes, Algebra.smul_def,
        sub_self]
    have hfd : f = (fun s => f s - (f s - d) * (g i s - c i)⁻¹ * (g i s - c i)) +
        (fun s => (f s - d) * (g i s - c i)⁻¹) * (g i - algebraMap k _ (c i)) := by
      funext s
      simp
    rw [hfd, map_add, map_mul, add_mul, mul_assoc, h0, mul_zero, add_zero]
    refine ih (fun j hj => h j (Finset.mem_cons_of_mem hj)) fun s hs => ?_
    by_cases hc : g i s = c i
    · simp only [hc, sub_self, mul_zero, sub_zero]
      exact hf s (Finset.forall_mem_cons hi _ |>.2 ⟨hc, hs⟩)
    · simp [inv_mul_cancel_right₀ (sub_ne_zero.2 hc)]

/-- Where the elements `K i ⊗ 1` and `1 ⊗ K' j` are the scalars `q ^ a i` and `q ^ b j`, the Cartan
factor `𝒦` is the scalar `q ^ (∑ c i j a i b j)`, for the inverse `(c i j)` of the Cartan matrix. -/
theorem cartanR_mul_eq_smul {q : kˣ} (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) {a b : Fin n → ℤ} {m : ℤ}
    (hm : ∑ i, ∑ j, inverseCartan n i j * a i * b j = m) {x : TensorCompletion k q n}
    (h : ∀ i, ofTensorSquare k q n (BorelDouble.K k q n i ⊗ₜ 1) * x = ((q ^ a i : kˣ) : k) • x)
    (h' : ∀ j, ofTensorSquare k q n (1 ⊗ₜ BorelDouble.K' k q n j) * x = ((q ^ b j : kˣ) : k) • x) :
    cartanR k q n * x = ((q ^ m : kˣ) : k) • x := by
  let φ : ((Fin n → ℤ) × (Fin n → ℤ) → k) →ₐ[k] TensorCompletion k q n :=
    { (HahnSeries.C : _ →+* TensorCompletion k q n).comp
        (LogExtension.ofFun q (fun i => BorelDouble.K k q n i ⊗ₜ[k] 1)
          fun i => (1 : BorelDouble k q n) ⊗ₜ[k] BorelDouble.K' k q n i).toRingHom with
      commutes' := fun c => congrArg HahnSeries.C (AlgHom.commutes _ c) }
  have hinj {m m' : ℤ} (h : ((q ^ m : kˣ) : k) = ((q ^ m' : kˣ) : k)) : m = m' := by
    by_contra hne
    refine hq (m - m') (sub_ne_zero.2 hne) ?_
    rw [zpow_sub, Units.ext h, mul_inv_cancel]
  have hK (i : Fin n) : ofTensorSquare k q n (BorelDouble.K k q n i ⊗ₜ 1) =
      φ fun h => ((q ^ (CartanMatrix.A n *ᵥ h.1) i : kˣ) : k) := by
    rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    refine (gradedMap_gen _ _ (.K i)).trans ?_
    rw [show genHeight (.K i) = 0 from rfl, mul_zero]
    exact congrArg (HahnSeries.single 0) (RingQuot.mkAlgHom_rel k (LogRel.exp i))
  have hK' (i : Fin n) : ofTensorSquare k q n (1 ⊗ₜ BorelDouble.K' k q n i) =
      φ fun h => ((q ^ (CartanMatrix.A n *ᵥ h.2) i : kˣ) : k) := by
    rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    refine (gradedMap_gen _ _ (.K' i)).trans ?_
    rw [show genHeight (.K' i) = 0 from rfl, mul_zero]
    exact congrArg (HahnSeries.single 0) (RingQuot.mkAlgHom_rel k (LogRel.exp' i))
  refine map_mul_eq_smul φ (Finset.univ : Finset (Fin n ⊕ Fin n))
    (g := Sum.elim (fun i h => ((q ^ (CartanMatrix.A n *ᵥ h.1) i : kˣ) : k))
      fun i h => ((q ^ (CartanMatrix.A n *ᵥ h.2) i : kˣ) : k))
    (c := Sum.elim (fun i => ((q ^ a i : kˣ) : k)) fun i => ((q ^ b i : kˣ) : k)) ?_ ?_
  · rintro (i | i) -
    · exact (hK i) ▸ h i
    · exact (hK' i) ▸ h' i
  · intro s hs
    have ha (i) : (CartanMatrix.A n *ᵥ s.1) i = a i := hinj (hs (.inl i) (Finset.mem_univ _))
    have hb (i) : (CartanMatrix.A n *ᵥ s.2) i = b i := hinj (hs (.inr i) (Finset.mem_univ _))
    simp only [ha, hb, hm, Int.floor_intCast]

end StatementNotions.ClusterRealisation
