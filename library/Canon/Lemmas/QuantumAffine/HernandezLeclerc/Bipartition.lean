/-
A diagram of finite type is bipartite.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.BipartitionUnique

/-!
# The bipartition of a diagram of finite type

A Dynkin diagram of finite type has no cycles, so its vertices fall into two parts such that every
edge joins the two parts.

## Main statements

* `QuantumGroup.QuantumAffine.exists_bipartition`: a bipartition exists.
* `QuantumGroup.QuantumAffine.exists_forall_iff_eq_bipartiteHeight`: on a connected diagram exactly
  two numberings by `0` and `1` alternate along the edges, those of the two orders of the parts.
-/

namespace QuantumGroup.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- In a diagram of finite type every nonempty set of vertices contains one with at most one
neighbour in the set: else the sum of the simple roots of the set would have square length at most
`0`. -/
theorem exists_mem_subsingleton_neighbours (hC : C.IsFiniteType) {J : Finset I} (hJ : J.Nonempty) :
    ∃ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, C.cartan i j < 0 → C.cartan i k < 0 → j = k := by
  by_contra! h
  have hrow : ∀ i ∈ J, ∑ l ∈ J, C.cartan i l ≤ 0 := fun i hi => by
    obtain ⟨j, hj, k, hk, hij, hik, hne⟩ := h i hi
    have hji : j ≠ i := fun e => by simp [e, C.cartan_diag] at hij
    have hki : k ≠ i := fun e => by simp [e, C.cartan_diag] at hik
    have h3 : ∑ l ∈ {i, j, k}, C.cartan i l = 2 + (C.cartan i j + C.cartan i k) := by
      rw [Finset.sum_insert (by simp [hji.symm, hki.symm]), Finset.sum_pair hne, C.cartan_diag]
    have hsub : ({i, j, k} : Finset I) ⊆ J := by
      simp [Finset.insert_subset_iff, hi, hj, hk]
    rw [← Finset.sum_sdiff hsub, h3]
    have := Finset.sum_nonpos (s := J \ {i, j, k}) (f := fun l => C.cartan i l) fun l hl =>
      C.cartan_nonpos i l fun e => by simp [← e] at hl
    omega
  obtain ⟨i, hi⟩ := hJ
  refine absurd (hC (fun l => if l ∈ J then 1 else 0) fun e => ?_) (not_lt.2 ?_)
  · simpa [hi] using congrFun e i
  · have : C.rootNorm (fun l => if l ∈ J then 1 else 0) =
        ∑ i ∈ J, (C.d i : ℤ) * ∑ l ∈ J, C.cartan i l := by
      simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
        ite_apply]
    rw [this]
    exact Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (by positivity) (hrow i hi)

/-- **The bipartition**: the vertices of a diagram of finite type fall into two parts such that every
edge joins the two parts. -/
theorem exists_bipartition (hC : C.IsFiniteType) :
    ∃ I₀ : Finset I, ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀) := by
  have hsymm : ∀ i j, C.cartan i j < 0 → C.cartan j i < 0 := fun i j h => by
    have h1 := C.symm i j
    have h2 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    have h3 : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    exact neg_of_mul_neg_right (h1 ▸ mul_neg_of_pos_of_neg h2 h) h3.le
  have key : ∀ J : Finset I, ∃ I₀ : Finset I, ∀ i ∈ J, ∀ j ∈ J, C.cartan i j < 0 →
      (i ∈ I₀ ↔ j ∉ I₀) := fun J => by
    induction J using Finset.strongInduction with
    | H J ih =>
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · exact ⟨∅, by simp⟩
      obtain ⟨a, ha, hone⟩ := exists_mem_subsingleton_neighbours hC hJ
      obtain ⟨I₀, hI₀⟩ := ih (J.erase a) (Finset.erase_ssubset ha)
      have hne : ∀ {i j}, C.cartan i j < 0 → i ≠ j := fun h e => by simp [e, C.cartan_diag] at h
      by_cases hn : ∃ b ∈ J, C.cartan a b < 0 ∧ b ∈ I₀
      · obtain ⟨b, hb, hab, hbI⟩ := hn
        refine ⟨I₀.erase a, fun i hi j hj hij => ?_⟩
        by_cases hia : i = a
        · obtain rfl := hia
          obtain rfl := hone j hj b hb hij hab
          simp [hbI, (hne hij).symm]
        by_cases hja : j = a
        · obtain rfl := hja
          obtain rfl := hone i hi b hb (hsymm i j hij) hab
          simp [hbI, hne hij]
        simpa [hia, hja] using
          hI₀ i (Finset.mem_erase.2 ⟨hia, hi⟩) j (Finset.mem_erase.2 ⟨hja, hj⟩) hij
      · push Not at hn
        refine ⟨insert a I₀, fun i hi j hj hij => ?_⟩
        by_cases hia : i = a
        · obtain rfl := hia
          simp [hn j hj hij, (hne hij).symm]
        by_cases hja : j = a
        · obtain rfl := hja
          simp [hn i hi (hsymm i j hij), hne hij]
        simpa [hia, hja] using
          hI₀ i (Finset.mem_erase.2 ⟨hia, hi⟩) j (Finset.mem_erase.2 ⟨hja, hj⟩) hij
  obtain ⟨I₀, h⟩ := key Finset.univ
  exact ⟨I₀, fun i j => h i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

/-- **The numbers `ξ_i`.**  On a connected diagram of finite type exactly two numberings of the
vertices by `0` and `1` alternate along the edges: they are `bipartiteHeight` of the two parts of the
bipartition. -/
theorem exists_forall_iff_eq_bipartiteHeight (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    ∃ I₀ : Finset I, bipartiteHeight I₀ ≠ bipartiteHeight I₀ᶜ ∧ ∀ ξ : I → ℤ,
      ((∀ i, ξ i = 0 ∨ ξ i = 1) ∧ ∀ i j, C.cartan i j < 0 → ξ i ≠ ξ j) ↔
        ξ = bipartiteHeight I₀ ∨ ξ = bipartiteHeight I₀ᶜ := by
  obtain ⟨I₀, hI₀⟩ := exists_bipartition hC
  have hval : ∀ (J : Finset I) i, bipartiteHeight J i = 0 ∨ bipartiteHeight J i = 1 :=
    fun J i => by unfold bipartiteHeight; split_ifs <;> simp
  have halt : ∀ {J : Finset I}, (∀ i j, C.cartan i j < 0 → (i ∈ J ↔ j ∉ J)) → ∀ i j,
      C.cartan i j < 0 → bipartiteHeight J i ≠ bipartiteHeight J j := fun hJ i j h => by
    have := hJ i j h
    unfold bipartiteHeight
    split_ifs <;> simp_all
  have hcompl : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ᶜ ↔ j ∉ I₀ᶜ) := fun i j h => by
    have := hI₀ i j h
    simp only [Finset.mem_compl]
    tauto
  refine ⟨I₀, fun e => ?_, fun ξ => ⟨fun ⟨h01, hξ⟩ => ?_, ?_⟩⟩
  · obtain ⟨i⟩ := hind.1
    have := congrFun e i
    by_cases hi : i ∈ I₀ <;> simp [bipartiteHeight, hi] at this
  · have hJ : ξ = bipartiteHeight (Finset.univ.filter fun i => ξ i = 0) := funext fun i => by
      rcases h01 i with h | h <;> simp [bipartiteHeight, h]
    have := bipartition_eq_or_eq_compl hind hI₀
      (J₀ := Finset.univ.filter fun i => ξ i = 0) fun i j h => by
        have h1 := hξ i j h
        have h2 := h01 i
        have h3 := h01 j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    exact this.imp (fun h => hJ.trans (congrArg _ h)) fun h => hJ.trans (congrArg _ h)
  · rintro (rfl | rfl)
    exacts [⟨hval _, halt hI₀⟩, ⟨hval _, halt hcompl⟩]

end QuantumGroup.QuantumAffine
