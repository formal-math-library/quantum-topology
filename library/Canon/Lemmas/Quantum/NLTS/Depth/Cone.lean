import Canon.Lemmas.Quantum.OperatorSpreading
import Canon.Lemmas.Quantum.ProductOperator
import Canon.Lemmas.Quantum.LocalOperator

/-!
# Light cones of circuits without geometry

A unitary has a light cone of width `K` when conjugation by it carries an operator on a set of
qubits to one on the union of prescribed sets attached to these qubits, each of them of size at
most `K` and each qubit lying in at most `K` of them. A layer of gates on disjoint sets of at most
`k` qubits has width `k`, widths multiply under products, and a product of one-qubit unitaries has
width one.
-/

namespace Quantum.NLTS

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operators on the state space of the qubits `ι`. -/
abbrev Op (ι : Type*) [Fintype ι] := QubitSpace ι →L[ℂ] QubitSpace ι

/-- Conjugation by the unitary spreads each qubit over a set of size at most `K`, every qubit being
reached from at most `K` qubits. -/
def HasCone (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (K : ℕ) : Prop :=
  ∃ R : ι → Finset ι, (∀ i, (R i).card ≤ K) ∧ (∀ q, (univ.filter fun i ↦ q ∈ R i).card ≤ K) ∧
    ∀ (S : Finset ι) (O : Op ι), SupportedOn S O →
      SupportedOn (S.biUnion R) ((U : Op ι) * O * star (U : Op ι))

/-- The identity has width one. -/
theorem hasCone_one : HasCone (1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) 1 := by
  refine ⟨fun i ↦ {i}, fun i ↦ (card_singleton i).le, fun q ↦ ?_, fun S O hO ↦ ?_⟩
  · exact card_le_one.2 fun a ha b hb ↦ by
      simp only [mem_filter, mem_singleton] at ha hb
      exact ha.2.symm.trans hb.2
  · simpa using hO

/-- Widths multiply under products. -/
theorem HasCone.mul {U V : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} {K L : ℕ}
    (hU : HasCone U K) (hV : HasCone V L) : HasCone (U * V) (K * L) := by
  obtain ⟨R, hR, hR', hRc⟩ := hU
  obtain ⟨T, hT, hT', hTc⟩ := hV
  refine ⟨fun i ↦ (T i).biUnion R, fun i ↦ ?_, fun q ↦ ?_, fun S O hO ↦ ?_⟩
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ K fun j _ ↦ hR j).trans ?_)
    rw [smul_eq_mul, mul_comm K L]
    exact Nat.mul_le_mul_right K (hT i)
  · refine le_trans (card_le_card (t := (univ.filter fun j ↦ q ∈ R j).biUnion
      fun j ↦ univ.filter fun i ↦ j ∈ T i) ?_) ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hi ⊢
      obtain ⟨j, hj, hq⟩ := hi
      exact ⟨j, hq, hj⟩
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ L fun j _ ↦ hT' j).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right L (hR' q)
  · have h := hRc _ _ (hTc S O hO)
    rw [biUnion_biUnion] at h
    simpa only [Submonoid.coe_mul, star_mul, mul_assoc] using h

/-- A larger bound is also a width. -/
theorem HasCone.mono {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} {K L : ℕ} (hU : HasCone U K)
    (h : K ≤ L) : HasCone U L :=
  let ⟨R, hR, hR', hRc⟩ := hU
  ⟨R, fun i ↦ (hR i).trans h, fun q ↦ (hR' q).trans h, hRc⟩

/-- A product of unitaries of width `K` has width `K` to the power of their number. -/
theorem hasCone_list_prod {K : ℕ} :
    ∀ l : List (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)), (∀ u ∈ l, HasCone u K) →
      HasCone l.prod (K ^ l.length)
  | [], _ => by simpa using hasCone_one
  | u :: l, h => by
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (h u List.mem_cons_self).mul
      (hasCone_list_prod l fun v hv ↦ h v (List.mem_cons_of_mem u hv))

/-- A layer of gates on pairwise disjoint sets of at most `k` qubits has width `max 1 k`. -/
theorem hasCone_layer {m k : ℕ} (hk : 1 ≤ k)
    (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (A : Fin m → Finset ι)
    (hA : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hg : ∀ j, SupportedOn (A j) (g j : Op ι))
    (hcard : ∀ j, (A j).card ≤ k) : HasCone (List.ofFn g).prod k := by
  set R : ι → Finset ι := fun i ↦ insert i ((univ.filter fun j ↦ i ∈ A j).biUnion A) with hR
  have mem_R : ∀ i q, q ∈ R i ↔ q = i ∨ ∃ j, i ∈ A j ∧ q ∈ A j := fun i q ↦ by simp [hR]
  have symm : ∀ i q, q ∈ R i → i ∈ R q := fun i q h ↦ by
    rw [mem_R] at h ⊢
    rcases h with h | ⟨j, h₁, h₂⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨j, h₂, h₁⟩
  have card_R : ∀ i, (R i).card ≤ k := fun i ↦ by
    by_cases h : ∃ j, i ∈ A j
    · obtain ⟨j, hj⟩ := h
      refine le_trans (card_le_card fun q hq ↦ ?_) (hcard j)
      rcases (mem_R i q).1 hq with rfl | ⟨j', hi, hq'⟩
      · exact hj
      · by_cases e : j' = j
        · exact e ▸ hq'
        · exact absurd hj (Finset.disjoint_left.1 (hA e) hi)
    · refine le_trans (card_le_card (t := {i}) fun q hq ↦ ?_) ((card_singleton i).le.trans hk)
      rcases (mem_R i q).1 hq with rfl | ⟨j, hj, _⟩
      · exact mem_singleton_self _
      · exact absurd ⟨j, hj⟩ h
  refine ⟨R, card_R, fun q ↦ ?_, fun S O hO ↦ ?_⟩
  · refine le_trans (card_le_card fun i hi ↦ ?_) (card_R q)
    exact symm i q (mem_filter.1 hi).2
  · have h := supportedOn_layer_conj g A hA hg hO (List.finRange m) (List.nodup_finRange m)
    rw [← List.ofFn_eq_map] at h
    refine h.mono fun q hq ↦ ?_
    simp only [mem_union, mem_biUnion, mem_filter, List.mem_toFinset] at hq ⊢
    rcases hq with hq | ⟨j, ⟨-, hj⟩, hq⟩
    · exact ⟨q, hq, (mem_R q q).2 (Or.inl rfl)⟩
    · obtain ⟨i, hij, hiS⟩ := Finset.not_disjoint_iff.1 hj
      exact ⟨i, hiS, (mem_R i q).2 (Or.inr ⟨j, hij, hq⟩)⟩

/-- A product operator that is the identity outside a set is supported on that set. -/
theorem supportedOn_tensorOp {u : ι → Matrix (ZMod 2) (ZMod 2) ℂ} {S : Finset ι}
    (h : ∀ j, j ∉ S → u j = 1) : SupportedOn S (tensorOp u) := by
  rw [supportedOn_iff]
  simp only [tensorOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  refine ⟨fun x y hxy ↦ ?_, fun x y t ht ↦ prod_congr rfl fun j _ ↦ ?_⟩
  · push Not at hxy
    obtain ⟨j, hj, hne⟩ := hxy
    exact prod_eq_zero (mem_univ j) (by rw [h j hj, Matrix.one_apply_ne hne])
  · by_cases hj : j ∈ S
    · simp [ht j hj]
    · simp [h j hj, Matrix.one_apply]

/-- A product of one-qubit unitaries has width one. -/
theorem hasCone_tensorOp {u : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : ∀ j, u j ∈ Matrix.unitaryGroup (ZMod 2) ℂ) :
    HasCone ⟨tensorOp u, tensorOp_mem_unitary hu⟩ 1 := by
  refine ⟨fun i ↦ {i}, fun i ↦ (card_singleton i).le, fun q ↦ ?_, fun S O hO ↦ ?_⟩
  · exact card_le_one.2 fun a ha b hb ↦ by
      simp only [mem_filter, mem_singleton] at ha hb
      exact ha.2.symm.trans hb.2
  set a : ι → Matrix (ZMod 2) (ZMod 2) ℂ := fun j ↦ if j ∈ S then u j else 1 with ha
  set b : ι → Matrix (ZMod 2) (ZMod 2) ℂ := fun j ↦ if j ∈ S then 1 else u j with hb
  have split : tensorOp u = tensorOp a * tensorOp b := by
    rw [tensorOp_mul]
    exact congrArg _ (funext fun j ↦ by by_cases h : j ∈ S <;> simp [ha, hb, h])
  have hcomm : Commute O (tensorOp b) :=
    hO.commute_of_disjoint (supportedOn_tensorOp (S := Sᶜ) fun j hj ↦ by
      simp [hb, not_not.1 (mem_compl.not.1 hj)]) disjoint_compl_right
  have hbu : tensorOp b * star (tensorOp b) = 1 :=
    Unitary.mul_star_self_of_mem (tensorOp_mem_unitary fun j ↦ by
      by_cases h : j ∈ S <;> simp [hb, h, hu j, one_mem])
  have hsa : SupportedOn S (tensorOp a) := supportedOn_tensorOp fun j hj ↦ by simp [ha, hj]
  change SupportedOn (S.biUnion fun i ↦ {i}) (tensorOp u * O * star (tensorOp u))
  rw [biUnion_singleton, image_id', split, star_mul, ← mul_assoc, mul_assoc (tensorOp a),
    ← hcomm.eq, ← mul_assoc (tensorOp a) O, mul_assoc (tensorOp a * O), hbu, mul_one]
  exact (hsa.mul_same hO).mul_same hsa.star

end Quantum.NLTS
