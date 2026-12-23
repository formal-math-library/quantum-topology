import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The symplectic picture of stabilizer codes: cleaning, unions and expansion

Up to phases a Pauli operator on the qubits `ι` is a vector `ι → 𝔽₂ × 𝔽₂`, and two operators
commute exactly when the symplectic pairing of their vectors vanishes. A stabilizer group becomes
a subspace `W` contained in its orthogonal, and a set of qubits is correctable when every vector
orthogonal to `W` that it carries lies in `W`.

This file proves the cleaning lemma for a correctable set, the union lemma for correctable sets
that no generator connects, the expansion of a correctable set by a correctable neighbourhood, and
the bound `k ≤ |C|` when the qubits split into two correctable sets and a set `C`.
-/

namespace Quantum.SymplecticCode

variable (ι : Type*) [Fintype ι]

/-- The symplectic pairing of two Pauli vectors: it vanishes exactly when the operators commute. -/
def pairing : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun u v => ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1))
    (fun u u' v => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun u v v' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

variable {ι}

/-- The pairing is the sum over the qubits of the pairings of the single-qubit vectors. -/
theorem pairing_apply (u v : ι → ZMod 2 × ZMod 2) :
    pairing ι u v = ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1) := rfl

/-- The pairing is symmetric. -/
theorem pairing_comm (u v : ι → ZMod 2 × ZMod 2) : pairing ι u v = pairing ι v u := by
  simp only [pairing_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pairing is reflexive. -/
theorem pairing_isRefl : (pairing ι).IsRefl := fun u v h => by rwa [pairing_comm]

/-- The pairing is nondegenerate. -/
theorem pairing_nondegenerate : (pairing ι).Nondegenerate := by
  classical
  have key : ∀ u : ι → ZMod 2 × ZMod 2, (∀ v, pairing ι u v = 0) → u = 0 := fun u h => by
    funext i
    have h1 := h (Pi.single i (0, 1))
    have h2 := h (Pi.single i (1, 0))
    rw [pairing_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1 h2
    simp only [Pi.single_eq_same, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  exact ⟨key, fun v h => key v fun u => by rw [pairing_comm]; exact h u⟩

/-- The Pauli vectors on `ι` form a space of dimension twice the number of qubits. -/
theorem finrank_vectors :
    Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
  simp [Module.finrank_pi_fintype, mul_comm]

/-- The dimensions of a subspace and of its orthogonal add up to twice the number of qubits. -/
theorem finrank_add_finrank_orthogonal (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) ((pairing ι).orthogonal W) =
      2 * Fintype.card ι := by
  rw [LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate, ← finrank_vectors (ι := ι)]
  have := Submodule.finrank_le W
  lia

/-- The restriction of Pauli vectors to a set of qubits, with zero elsewhere. -/
noncomputable def restrict (M : Set ι) :
    (ι → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2) where
  toFun := M.indicator
  map_add' u v := Set.indicator_add M u v
  map_smul' c v := Set.indicator_const_smul M c v

omit [Fintype ι] in
/-- The restriction of a vector is its indicator. -/
theorem restrict_apply (M : Set ι) (v : ι → ZMod 2 × ZMod 2) :
    restrict M v = M.indicator v := rfl

omit [Fintype ι] in
/-- A restriction agrees with the vector on the set. -/
theorem restrict_of_mem {M : Set ι} {i : ι} (h : i ∈ M) (v : ι → ZMod 2 × ZMod 2) :
    restrict M v i = v i := Set.indicator_of_mem h v

omit [Fintype ι] in
/-- A restriction vanishes outside the set. -/
theorem restrict_of_notMem {M : Set ι} {i : ι} (h : i ∉ M) (v : ι → ZMod 2 × ZMod 2) :
    restrict M v i = 0 := Set.indicator_of_notMem h v

/-- Restriction is self-adjoint for the pairing. -/
theorem pairing_restrict (M : Set ι) (u v : ι → ZMod 2 × ZMod 2) :
    pairing ι u (restrict M v) = pairing ι (restrict M u) v := by
  simp only [pairing_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ M <;> simp [restrict_of_mem, restrict_of_notMem, h]

/-- Vectors with disjoint supports pair to zero. -/
theorem pairing_eq_zero_of_disjoint {u v : ι → ZMod 2 × ZMod 2}
    (h : ∀ i, u i = 0 ∨ v i = 0) : pairing ι u v = 0 := by
  rw [pairing_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with h | h <;> simp [h]

/-- A set of qubits is correctable for `W` when each vector orthogonal to `W` that vanishes
outside the set lies in `W`. -/
abbrev Correctable (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) (M : Set ι) : Prop :=
  ∀ v ∈ (pairing ι).orthogonal W, (∀ i ∉ M, v i = 0) → v ∈ W

/-- A subset of a correctable set is correctable. -/
theorem Correctable.mono {W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)} {M N : Set ι}
    (h : Correctable W M) (hNM : N ⊆ M) : Correctable W N :=
  fun v hv hN => h v hv fun i hi => hN i fun h' => hi (hNM h')

/-- The empty set is correctable. -/
theorem correctable_empty (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    Correctable W (∅ : Set ι) := fun v _ h => by
  rw [show v = 0 from funext fun i => h i (Set.notMem_empty i)]
  exact zero_mem W

/-- A set with fewer qubits than the support of every vector orthogonal to `W` outside `W` is
correctable. -/
theorem correctable_of_card_lt {W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)} {d : ℕ}
    (hd : ∀ v ∈ (pairing ι).orthogonal W, v ∉ W → d ≤ {i | v i ≠ 0}.ncard)
    {M : Set ι} (hM : M.ncard < d) : Correctable W M := by
  intro v hv hvM
  by_contra hW
  have h1 := hd v hv hW
  have h2 : {i | v i ≠ 0}.ncard ≤ M.ncard :=
    Set.ncard_le_ncard (fun i hi => by_contra fun hiM => hi (hvM i hiM))
  lia

variable {α : Type*}

/-- A vector is orthogonal to the span of a family when it pairs to zero with each member. -/
theorem mem_orthogonal_span_range {g : α → ι → ZMod 2 × ZMod 2} {v : ι → ZMod 2 × ZMod 2}
    (h : ∀ a, pairing ι (g a) v = 0) :
    v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)) := by
  intro n hn
  induction hn using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- Cleaning lemma: a vector orthogonal to the span of `g` agrees on a correctable set with a
combination of the members of `g` that meet the set. -/
theorem exists_eqOn_of_correctable (g : α → ι → ZMod 2 × ZMod 2) {M : Set ι}
    (hM : Correctable (Submodule.span (ZMod 2) (Set.range g)) M) {v : ι → ZMod 2 × ZMod 2}
    (hv : v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) :
    ∃ w ∈ Submodule.span (ZMod 2) (g '' {a | ∃ i ∈ M, g a i ≠ 0}), ∀ i ∈ M, w i = v i := by
  set J : Set α := {a | ∃ i ∈ M, g a i ≠ 0}
  set U : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    (Submodule.span (ZMod 2) (g '' J)).map (restrict M)
  have hU : restrict M v ∈ U := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal pairing_nondegenerate pairing_isRefl U]
    intro u hu
    rw [pairing_restrict]
    have hmem : restrict M u ∈ Submodule.span (ZMod 2) (Set.range g) := by
      refine hM (restrict M u) (mem_orthogonal_span_range fun a => ?_) fun i hi =>
        restrict_of_notMem hi u
      rw [pairing_restrict]
      by_cases ha : a ∈ J
      · exact hu _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, ha, rfl⟩))
      · refine pairing_eq_zero_of_disjoint fun i => Or.inl ?_
        by_cases hi : i ∈ M
        · rw [restrict_of_mem hi]
          exact by_contra fun h => ha ⟨i, hi, h⟩
        · exact restrict_of_notMem hi _
    exact hv _ hmem
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hU
  refine ⟨w, hw, fun i hi => ?_⟩
  have := congrFun hwv i
  rwa [restrict_of_mem hi, restrict_of_mem hi] at this

/-- Union lemma: a set is correctable when it is cut into correctable parts, labelled by `key`,
such that the qubits where a single generator meets the set all lie in one part. -/
theorem correctable_of_separated {κ : Type*} (g : α → ι → ZMod 2 × ZMod 2) {M : Set ι}
    (key : ι → κ)
    (hsep : ∀ a, ∀ i ∈ M, ∀ j ∈ M, g a i ≠ 0 → g a j ≠ 0 → key i = key j)
    (hpart : ∀ x, Correctable (Submodule.span (ZMod 2) (Set.range g)) {i ∈ M | key i = x}) :
    Correctable (Submodule.span (ZMod 2) (Set.range g)) M := by
  classical
  intro v hv hvM
  have hdec : v = ∑ x ∈ Finset.univ.image key, restrict {i ∈ M | key i = x} v := by
    funext i
    rw [Finset.sum_apply,
      Finset.sum_eq_single (key i) (fun x _ hx => restrict_of_notMem (fun h => hx h.2.symm) v)
        (by simp)]
    by_cases hi : i ∈ M
    · exact (restrict_of_mem (M := {j ∈ M | key j = key i}) ⟨hi, rfl⟩ v).symm
    · rw [restrict_of_notMem (fun h => hi h.1), hvM i hi]
  rw [hdec]
  refine sum_mem fun x _ => hpart x _ (mem_orthogonal_span_range fun a => ?_) fun i hi =>
    restrict_of_notMem hi v
  by_cases hax : ∃ i ∈ M, key i = x ∧ g a i ≠ 0
  · obtain ⟨j, hjM, hjx, hj⟩ := hax
    rw [← hv _ (Submodule.subset_span (Set.mem_range_self a)), pairing_apply, pairing_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hgi : g a i = 0
    · simp [hgi]
    · by_cases hi : i ∈ M
      · rw [restrict_of_mem (M := {k ∈ M | key k = x}) ⟨hi, (hsep a i hi j hjM hgi hj).trans hjx⟩]
      · rw [restrict_of_notMem (fun h => hi h.1), hvM i hi]
  · refine pairing_eq_zero_of_disjoint fun i => ?_
    by_cases hi : i ∈ {i ∈ M | key i = x}
    · exact Or.inl (by_contra fun h => hax ⟨i, hi.1, hi.2, h⟩)
    · exact Or.inr (restrict_of_notMem hi v)

/-- Expansion lemma: a correctable set `M` grows to `M ∪ C` when `C` is correctable and every
generator that meets `M` is carried by `M ∪ C`. -/
theorem Correctable.union_of_boundary (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {M C : Set ι}
    (hM : Correctable (Submodule.span (ZMod 2) (Set.range g)) M)
    (hC : Correctable (Submodule.span (ZMod 2) (Set.range g)) C)
    (hbd : ∀ a, (∃ i ∈ M, g a i ≠ 0) → ∀ j, g a j ≠ 0 → j ∈ M ∪ C) :
    Correctable (Submodule.span (ZMod 2) (Set.range g)) (M ∪ C) := by
  intro v hv hvMC
  obtain ⟨w, hw, hwv⟩ := exists_eqOn_of_correctable g hM hv
  have hwS : w ∈ Submodule.span (ZMod 2) (Set.range g) :=
    Submodule.span_mono (Set.image_subset_range g _) hw
  have hwsupp : ∀ i ∉ M ∪ C, w i = 0 := fun i hi => by
    clear hwv hwS
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact by_contra fun h => hi (hbd a ha i h)
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hdiff : v - w ∈ Submodule.span (ZMod 2) (Set.range g) := by
    refine hC _ (sub_mem hv (hg hwS)) fun i hi => ?_
    by_cases hiM : i ∈ M
    · simp [hwv i hiM]
    · have hi' : i ∉ M ∪ C := by simp [hi, hiM]
      simp [hvMC i hi', hwsupp i hi']
  have := add_mem hdiff hwS
  rwa [sub_add_cancel] at this

/-- If the qubits are covered by two correctable sets `A`, `B` and a set `C`, then the dimension of
the space orthogonal to the stabilizers exceeds theirs by at most `2 |C|`. -/
theorem finrank_orthogonal_le_add (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {A B C : Set ι}
    (hA : Correctable (Submodule.span (ZMod 2) (Set.range g)) A)
    (hB : Correctable (Submodule.span (ZMod 2) (Set.range g)) B)
    (hcover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C) :
    Module.finrank (ZMod 2) ((pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) + 2 * C.ncard := by
  classical
  set W := Submodule.span (ZMod 2) (Set.range g)
  set X : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    (pairing ι).orthogonal W ⊓ LinearMap.ker (restrict A)
  have hXA : ∀ v ∈ X, ∀ i ∈ A, v i = 0 := fun v hv i hi => by
    have := congrFun (show restrict A v = 0 from (Submodule.mem_inf.mp hv).2) i
    rwa [restrict_of_mem hi] at this
  have hsplit : (pairing ι).orthogonal W ≤ W ⊔ X := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := exists_eqOn_of_correctable g hA hv
    have hwW : w ∈ W := Submodule.span_mono (Set.image_subset_range g _) hw
    refine Submodule.mem_sup.mpr ⟨w, hwW, v - w, Submodule.mem_inf.mpr ⟨sub_mem hv (hg hwW), ?_⟩,
      add_sub_cancel w v⟩
    rw [LinearMap.mem_ker]
    funext i
    by_cases hi : i ∈ A
    · simp [restrict_of_mem hi, hwv i hi]
    · simp [restrict_of_notMem hi]
  let p : (ι → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (C → ZMod 2 × ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) ((↑) : C → ι)
  have hker : LinearMap.ker (p.domRestrict X) ≤ W.comap X.subtype := by
    rintro ⟨v, hv⟩ hpv
    refine hB v (Submodule.mem_inf.mp hv).1 fun i hi => ?_
    rcases hcover i with h | h | h
    · exact hXA v hv i h
    · exact absurd h hi
    · exact congrFun (show p v = 0 from hpv) ⟨i, h⟩
  have h1 : Module.finrank (ZMod 2) (LinearMap.range (p.domRestrict X)) ≤ 2 * C.ncard := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [finrank_vectors, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h2 := LinearMap.finrank_range_add_finrank_ker (p.domRestrict X)
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker (p.domRestrict X)) ≤
      Module.finrank (ZMod 2) (W ⊓ X : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) := by
    refine (Submodule.finrank_mono hker).trans_eq ?_
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq W X
  have h5 := Submodule.finrank_mono hsplit
  lia

/-- A stabilizer code with `k ≥ 1` is not covered by two correctable sets. -/
theorem not_correctable_of_cover (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {A B : Set ι}
    (hA : Correctable (Submodule.span (ZMod 2) (Set.range g)) A)
    (hB : Correctable (Submodule.span (ZMod 2) (Set.range g)) B)
    (hcover : ∀ i, i ∈ A ∨ i ∈ B) {v : ι → ZMod 2 × ZMod 2}
    (hv : v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) :
    v ∈ Submodule.span (ZMod 2) (Set.range g) := by
  have h := finrank_orthogonal_le_add g hg hA hB (C := ∅)
    fun i => (hcover i).imp_right Or.inl
  rw [Set.ncard_empty, mul_zero, add_zero] at h
  rw [Submodule.eq_of_le_of_finrank_le hg h]
  exact hv

end Quantum.SymplecticCode
