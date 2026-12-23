/-
Highest weight vectors of representations of the small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.TopDegree
import Canon.Lemmas.StatementNotions.SmallHopf.WeightIdempotent

/-!
# Highest weight vectors

Every nonzero representation of the small quantum group has a vector that the `E_i` kill and on
which the `K_μ` act as on a weight.

* `StatementNotions.SmallHopf.exists_highest`
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- The weight idempotents. -/
private theorem exists_idempotents : ∃ (p : Λ → SmallHopf G q) (s : Finset (SmallHopf G q)),
    (∀ e ∈ s, ∃ x, p x = e) ∧ ∑ e ∈ s, e = 1 ∧ (∀ i x, E G q i * p x = p (x + G.root i) * E G q i) ∧
      ∀ μ x, K G q μ * p x = ((q ^ μ x : ℂˣ) : ℂ) • p x := by
  classical
  choose p hp using exists_weightIdempotent (G := G) (q := q)
  have hp (x : Λ) (V : FreeLusztigRep G ℂ q) (y : Λ) (w) (hw : w ∈ V.obj.weight y) :
      rep V (p x) w = if ∀ μ : Λ →+ ℤ, q ^ μ y = q ^ μ x then w else 0 := by
    split_ifs with h
    · exact (hp x V y w hw).1 h
    · exact (hp x V y w hw).2 (not_forall.1 h)
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  have : Module.Finite ℂ P.obj.V := P.property.1
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep P.obj.iSupIndep_weight
  refine ⟨p, hfin.toFinset.image p, fun e he => ?_, hP (P.obj.linearMap_ext fun y w hw => ?_),
    fun i x => ext_weight fun V y w hw => ?_, fun μ x => ext_weight fun V y w hw => ?_⟩
  · obtain ⟨x, -, h⟩ := Finset.mem_image.1 he
    exact ⟨x, h⟩
  · rw [map_sum, LinearMap.sum_apply, map_one, Module.End.one_apply, Finset.sum_eq_single (p y)]
    · rw [hp y P y w hw, if_pos fun _ => rfl]
    · intro e he hne
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
      rw [hp x P y w hw, if_neg fun h => hne (ext_weight fun V z v hv => ?_)]
      simp only [hp x V z v hv, hp y V z v hv, h]
    · intro h
      have h0 : P.obj.weight y = ⊥ := by
        by_contra hy
        exact h (Finset.mem_image_of_mem p (hfin.mem_toFinset.2 hy))
      rw [h0, Submodule.mem_bot] at hw
      rw [hw, map_zero]
  · have h1 : rep V (E G q i) w ∈ V.obj.weight (y + G.root i) :=
      one_smul ℕ (G.root i) ▸ V.obj.E_mem i 1 y w hw
    have h2 (μ : Λ →+ ℤ) : q ^ μ (y + G.root i) = q ^ μ (x + G.root i) ↔ q ^ μ y = q ^ μ x := by
      rw [map_add, map_add, zpow_add, zpow_add, mul_left_inj]
    simp only [map_mul, Module.End.mul_apply, hp x V y w hw, hp _ V _ _ h1, h2]
    split_ifs
    · rfl
    · exact map_zero _
  · simp only [map_mul, map_smul, LinearMap.smul_apply, Module.End.mul_apply, hp x V y w hw]
    split_ifs with h
    · rw [rep_K_apply V μ hw, h]
    · rw [map_zero, smul_zero]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M)

/-- Some vector is killed by the `E_i`. -/
private theorem exists_killed [Nontrivial M] : ∃ m : M, m ≠ 0 ∧ ∀ i, ρ (E G q i) m = 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_ne (0 : M)
  let N : ℕ := ∑ i, ((orderOf q - 1 : ℤ) * G.cartan.twoRho i).toNat
  let T : Set (List I) := {l | ρ (l.map (E G q)).prod u ≠ 0}
  have hN (l : List I) (hl : l ∈ T) : l.length ≤ N := by
    rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := .univ) fun i _ => Finset.mem_univ i]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Multiset.coe_count]
    by_contra h
    exact hl (by rw [(prod_map_eq_zero (i := i) (by omega)).1, map_zero, LinearMap.zero_apply])
  obtain ⟨l, hl, hmax⟩ := (measure fun l : List I => N - l.length).wf.has_min T ⟨[], by simpa [T]⟩
  refine ⟨_, hl, fun i => ?_⟩
  by_contra h
  have h1 : i :: l ∈ T := by
    rwa [← Module.End.mul_apply, ← map_mul, ← List.prod_cons, ← List.map_cons] at h
  have h2 := hN _ h1
  refine hmax _ h1 ?_
  show N - (i :: l).length < N - l.length
  rw [List.length_cons] at h2 ⊢
  omega

/-- Every representation of the small quantum group has a highest weight vector. -/
theorem exists_highest [Nontrivial M] : ∃ (m : M) (y : Λ), m ≠ 0 ∧ (∀ i, ρ (E G q i) m = 0) ∧
    ∀ μ, ρ (K G q μ) m = ((q ^ μ y : ℂˣ) : ℂ) • m := by
  obtain ⟨w, hw, hE⟩ := exists_killed ρ
  obtain ⟨p, s, hs, h1, hpE, hpK⟩ := exists_idempotents (G := G) (q := q)
  obtain ⟨e, he, hew⟩ : ∃ e ∈ s, ρ e w ≠ 0 := by
    by_contra! h
    refine hw ?_
    rw [← LinearMap.id_apply (R := ℂ) w, ← Module.End.one_eq_id, ← map_one ρ, ← h1, map_sum,
      LinearMap.sum_apply, Finset.sum_eq_zero h]
  obtain ⟨x, rfl⟩ := hs e he
  refine ⟨_, x, hew, fun i => ?_, fun μ => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, hpE, map_mul, Module.End.mul_apply, hE, map_zero]
  · rw [← Module.End.mul_apply, ← map_mul, hpK, map_smul, LinearMap.smul_apply]

end StatementNotions.SmallHopf
