/-
Highest weight vectors of modules of type one of a quantum group: existence, dominance and the
submodules they generate.
-/
import Canon.Lemmas.QuantumGroup.TypeOneModules
import Canon.Lemmas.QuantumGroup.Reducibility.Vanishing

/-!
# Highest and lowest weight vectors of modules of type one

For root data of finite type at a parameter that is not a root of unity, every non-zero
submodule of a finite-dimensional module of type one has a highest and a lowest weight vector,
highest weights are dominant, and a highest weight vector generates the span of its translates
by the words in the `F_i`.

## Main results

* `Uq.exists_mem_torusWeightSpace_ne_zero`: a non-zero subspace stable under the torus has a
  weight vector.
* `Uq.exists_highest`, `Uq.exists_lowest`: the extreme vectors of a submodule.
* `Uq.pairing_nonneg_of_highest`: dominance.
* `Uq.mapsTo_wordSpan_F`, `Uq.mapsTo_wordSpan_E`: the span of the translates by words is stable.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ} {V : Type*} [AddCommGroup V]
  [Module k V] {π : Uq k q R →ₐ[k] Module.End k V}

/-- The span of the translates of a set of vectors by the words in a family of elements. -/
def wordSpan (π : Uq k q R →ₐ[k] Module.End k V) (a : I → Uq k q R) (s : Set V) : Submodule k V :=
  Submodule.span k {u | ∃ w : List I, ∃ v ∈ s, u = π (w.map a).prod v}

/-- The set lies in the span of its translates. -/
theorem subset_wordSpan (a : I → Uq k q R) (s : Set V) : s ⊆ wordSpan π a s := fun v hv =>
  Submodule.subset_span ⟨[], v, hv, by simp⟩

/-- A translate of a weight vector by a word is a weight vector. -/
theorem prod_map_mem_torusWeightSpace {a : I → Uq k q R} {γ : I → Λ}
    (ha : ∀ i (x : Λ) v, v ∈ torusWeightSpace χ π x → π (a i) v ∈ torusWeightSpace χ π (x + γ i))
    (w : List I) {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x) :
    π (w.map a).prod v ∈ torusWeightSpace χ π (x + (w.map γ).sum) := by
  induction w with
  | nil => simpa using hv
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Module.End.mul_apply]
    rw [add_comm (γ i), ← add_assoc]
    exact ha i _ _ ih

/-- A submodule that contains a set contains the span of its translates. -/
theorem wordSpan_le (a : I → Uq k q R) {s : Set V} {p : Submodule k V} (hs : s ⊆ p)
    (hp : ∀ u, ∀ v ∈ p, π u v ∈ p) : wordSpan π a s ≤ p :=
  Submodule.span_le.mpr (by rintro _ ⟨w, v, hv, rfl⟩; exact hp _ _ (hs hv))

section stable

variable {a b : I → Uq k q R}

/-- The span of the translates by words in the `a i` of eigenvectors of the torus killed by the
`b i` is stable, if the `a i` and `b i` are the `E i` and `F i` in some order, the `K_μ` rescale
the `a i` and the commutators of `b i` and `a j` lie in the span of the torus. -/
theorem mapsTo_wordSpan {s : Set V}
    (hE : ∀ i, E k q R i ∈ Set.range a ∪ Set.range b)
    (hF : ∀ i, F k q R i ∈ Set.range a ∪ Set.range b)
    (hK : ∀ μ j, ∃ c : k, K k q R μ * a j = c • (a j * K k q R μ))
    (hba : ∀ i j, b i * a j - a j * b i ∈ Submodule.span k (Set.range (K k q R)))
    (hs : ∀ v ∈ s, (∀ i, π (b i) v = 0) ∧ ∀ μ, π (K k q R μ) v ∈ Submodule.span k {v}) :
    ∀ u, ∀ v ∈ wordSpan π a s, π u v ∈ wordSpan π a s := by
  set S := wordSpan π a s
  have hmap : ∀ u, (∀ w : List I, ∀ v ∈ s, π (u * (w.map a).prod) v ∈ S) →
      ∀ v ∈ S, π u v ∈ S := by
    intro u hu v hv
    refine (Submodule.span_le (p := S.comap (π u))).mpr ?_ hv
    rintro _ ⟨w, v, hv, rfl⟩
    simpa [map_mul] using hu w v hv
  have ha : ∀ i, ∀ v ∈ S, π (a i) v ∈ S := fun i => hmap _ fun w v hv =>
    Submodule.subset_span ⟨i :: w, v, hv, by simp⟩
  have hK' : ∀ μ, ∀ v ∈ S, π (K k q R μ) v ∈ S := fun μ => hmap _ fun w v hv => by
    induction w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (subset_wordSpan a s hv))
        ((hs v hv).2 μ)
    | cons i w ih =>
      obtain ⟨c, hc⟩ := hK μ i
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hc, smul_mul_assoc, map_smul, mul_assoc,
        map_mul]
      exact S.smul_mem _ (ha i _ ih)
  have hspan : ∀ t ∈ Submodule.span k (Set.range (K k q R)), ∀ v ∈ S, π t v ∈ S := by
    intro t ht v hv
    refine (Submodule.span_le (p := S.comap ((LinearMap.applyₗ (R := k) v).comp π.toLinearMap))).mpr
      ?_ ht
    rintro _ ⟨μ, rfl⟩
    exact hK' μ v hv
  have hb : ∀ i, ∀ v ∈ S, π (b i) v ∈ S := fun i => hmap _ fun w v hv => by
    induction w with
    | nil => simp [(hs v hv).1 i]
    | cons j w ih =>
      have h := eq_add_of_sub_eq' (rfl : b i * a j - a j * b i = b i * a j - a j * b i)
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h, add_mul, map_add, LinearMap.add_apply,
        mul_assoc (a j), map_mul, map_mul (π) (b i * a j - a j * b i), Module.End.mul_apply,
        Module.End.mul_apply]
      exact S.add_mem (ha j _ ih) (hspan _ (hba i j) _ (Submodule.subset_span ⟨w, v, hv, rfl⟩))
  have hgen : ∀ x ∈ Set.range a ∪ Set.range b, ∀ v ∈ S, π x v ∈ S := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ha i
    · exact hb i
  intro u
  induction u using Uq.induction_on with
  | algebraMap r => exact fun v hv => by simpa [Module.algebraMap_end_apply] using S.smul_mem r hv
  | E i => exact hgen _ (hE i)
  | F i => exact hgen _ (hF i)
  | K μ => exact hK' μ
  | add x y hx hy => exact fun v hv => by simpa using S.add_mem (hx v hv) (hy v hv)
  | mul x y hx hy => exact fun v hv => by simpa using hx _ (hy v hv)

end stable

/-- A torus weight vector spans a line stable under the torus. -/
theorem K_apply_mem_span_singleton {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x) (μ : Λ) :
    π (K k q R μ) v ∈ Submodule.span k {v} := by
  rw [K_apply_of_mem hv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- The commutator of `E i` and `F j` lies in the span of the torus. -/
theorem E_mul_F_sub_mem_span (i j : I) :
    E k q R i * F k q R j - F k q R j * E k q R i ∈ Submodule.span k (Set.range (K k q R)) := by
  rcases eq_or_ne i j with rfl | h
  · rw [E_mul_F_sub]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩))
  · rw [E_mul_F_comm h, sub_self]
    exact zero_mem _

/-- The span of the translates of highest weight vectors by words in the `F i` is stable. -/
theorem mapsTo_wordSpan_F {s : Set V}
    (hs : ∀ v ∈ s, ∃ x, v ∈ torusWeightSpace χ π x ∧ ∀ i, π (E k q R i) v = 0) :
    ∀ u, ∀ v ∈ wordSpan π (F k q R) s, π u v ∈ wordSpan π (F k q R) s :=
  mapsTo_wordSpan (b := E k q R) (fun i => Or.inr ⟨i, rfl⟩) (fun i => Or.inl ⟨i, rfl⟩)
    (fun μ j => ⟨_, K_mul_F μ j⟩) E_mul_F_sub_mem_span fun v hv => by
      obtain ⟨x, hx, hE⟩ := hs v hv
      exact ⟨hE, K_apply_mem_span_singleton hx⟩

/-- The span of the translates of lowest weight vectors by words in the `E i` is stable. -/
theorem mapsTo_wordSpan_E {s : Set V}
    (hs : ∀ v ∈ s, ∃ x, v ∈ torusWeightSpace χ π x ∧ ∀ i, π (F k q R i) v = 0) :
    ∀ u, ∀ v ∈ wordSpan π (E k q R) s, π u v ∈ wordSpan π (E k q R) s :=
  mapsTo_wordSpan (b := F k q R) (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩)
    (fun μ j => ⟨_, K_mul_E μ j⟩)
    (fun i j => by
      rw [← neg_sub]
      exact neg_mem (E_mul_F_sub_mem_span j i))
    fun v hv => by
      obtain ⟨x, hx, hF⟩ := hs v hv
      exact ⟨hF, K_apply_mem_span_singleton hx⟩

variable (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
include hχ hπ

/-- A non-zero subspace stable under the torus has a non-zero weight vector. -/
theorem exists_mem_torusWeightSpace_ne_zero {p : Submodule k V}
    (hp : ∀ μ, ∀ v ∈ p, π (K k q R μ) v ∈ p) (h0 : p ≠ ⊥) :
    ∃ x v, v ∈ p ∧ v ∈ torusWeightSpace χ π x ∧ v ≠ 0 := by
  classical
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff p).mp h0
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).mp (hπ ▸ trivial :
    v ∈ ⨆ x, torusWeightSpace χ π x)
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ hv0)
  exact ⟨x, f x, mem_of_sum_mem hχ hp _ f (fun y _ => hf y) (by rw [← hsum] at hv; exact hv) x hx,
    hf x, hx0⟩

/-- A non-zero subspace stable under the torus and under a family that shifts the weights and
whose long products vanish has a weight vector killed by the family. -/
theorem exists_killed {a : I → Uq k q R} {γ : I → Λ}
    (ha : ∀ i (x : Λ) v, v ∈ torusWeightSpace χ π x → π (a i) v ∈ torusWeightSpace χ π (x + γ i))
    {N : ℕ} (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => π (a i)).prod = 0)
    {p : Submodule k V} (hp : ∀ u, ∀ v ∈ p, π u v ∈ p) (h0 : p ≠ ⊥) :
    ∃ x v, v ∈ p ∧ v ∈ torusWeightSpace χ π x ∧ v ≠ 0 ∧ ∀ i, π (a i) v = 0 := by
  obtain ⟨x, v, hv, hvx, hv0⟩ :=
    exists_mem_torusWeightSpace_ne_zero hχ hπ (fun μ => hp _) h0
  have key : ∀ n, ∀ x v, v ∈ p → v ∈ torusWeightSpace χ π x → v ≠ 0 →
      (∀ w : List I, w.length = n → (w.map fun i => π (a i)).prod v = 0) →
      ∃ x v, v ∈ p ∧ v ∈ torusWeightSpace χ π x ∧ v ≠ 0 ∧ ∀ i, π (a i) v = 0 := by
    intro n
    induction n with
    | zero => exact fun x v _ _ hv0 h => absurd (by simpa using h [] rfl) hv0
    | succ n ih =>
      intro x v hv hvx hv0 h
      by_cases hall : ∀ i, π (a i) v = 0
      · exact ⟨x, v, hv, hvx, hv0, hall⟩
      obtain ⟨i, hi⟩ := not_forall.mp hall
      refine ih _ _ (hp _ _ hv) (ha i x v hvx) hi fun w hw => ?_
      simpa using h (w ++ [i]) (by simp [hw])
  exact key N x v hv hvx hv0 fun w hw => by simp [hN w hw.ge]

variable [FiniteDimensional k V] [Fintype I] (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hC hq

/-- A non-zero submodule has a highest weight vector. -/
theorem exists_highest {p : Submodule k V} (hp : ∀ u, ∀ v ∈ p, π u v ∈ p) (h0 : p ≠ ⊥) :
    ∃ x v, v ∈ p ∧ v ∈ torusWeightSpace χ π x ∧ v ≠ 0 ∧ ∀ i, π (E k q R i) v = 0 := by
  obtain ⟨N, hN⟩ :=
    Words.exists_length_bound hC hq (Words.isPreRep_map π isPreRep_generators)
  exact exists_killed hχ hπ (γ := R.root) (fun i x v hv => E_mem_torusWeightSpace hχ i hv)
    (fun w hw => (hN w hw).1) hp h0

/-- A non-zero submodule has a lowest weight vector. -/
theorem exists_lowest {p : Submodule k V} (hp : ∀ u, ∀ v ∈ p, π u v ∈ p) (h0 : p ≠ ⊥) :
    ∃ x v, v ∈ p ∧ v ∈ torusWeightSpace χ π x ∧ v ≠ 0 ∧ ∀ i, π (F k q R i) v = 0 := by
  obtain ⟨N, hN⟩ :=
    Words.exists_length_bound hC hq (Words.isPreRep_map π isPreRep_generators)
  exact exists_killed hχ hπ (γ := fun i => -R.root i)
    (fun i x v hv => by simpa [← sub_eq_add_neg] using F_mem_torusWeightSpace hχ i hv)
    (fun w hw => (hN w hw).2.1) hp h0

omit hπ in
/-- Highest weights are dominant. -/
theorem pairing_nonneg_of_highest {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x)
    (hv0 : v ≠ 0) (hE : ∀ i, π (E k q R i) v = 0) (i : I) : 0 ≤ R.pairing i x := by
  obtain ⟨u, hu, hu0, -, c, m, hc, hc2⟩ := Words.exists_primitive hC hq
    (Words.isPreRep_map π isPreRep_generators) (W := Submodule.span k {v})
    (by simpa using hv0)
    (fun i u hu => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul, hE, smul_zero]
      exact zero_mem _)
    (fun i u hu => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul]
      exact Submodule.smul_mem _ _ (K_apply_mem_span_singleton hv _))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have h := hc i
  simp only [map_smul, K_apply_of_mem hv, hχ.root_left] at h
  have hci : ((q ^ R.pairing i x : kˣ) : k) = c i := by
    rw [smul_comm (c i)] at h
    exact smul_left_injective k hv0 (smul_right_injective V (left_ne_zero_of_smul hu0) h)
  have h2 := hc2 i
  rw [← hci, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul] at h2
  have h3 := Words.zpow_injective_of_not_root hq (Units.ext h2)
  push_cast at h3
  have := mul_nonneg (Int.natCast_nonneg (C.d i : ℕ)) (Int.natCast_nonneg (m i))
  linarith

end Uq

end QuantumGroup
