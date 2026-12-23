import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.LinearPart

/-!
# Resolving a strand system by linear parts

An element on `a` strands is recovered from the linear parts of its pull-backs along all maps
`Fin m → Fin a`, joined back block by block and weighted by `1 / m!`.
-/

noncomputable section

namespace Canon.FiniteType.StrandSystem

open Finset Multilinear

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
  (S : StrandSystem k V) {a m M : ℕ}

variable [CharZero k]

/-- The copies of the old strands that make up the block over `j` of a pull-back along `p`. -/
theorem flatMap_blocks_copies (p : Fin m → Fin a) (u : Fin m → ℕ) (j : Fin a) :
    ((blocks p j).flatMap (copies u)).flatMap (fun i => [p i]) =
      copies (fun j => ∑ i ∈ univ.filter (fun i => p i = j), u i) j := by
  refine List.eq_replicate_iff.2 ⟨?_, fun l hl => ?_⟩
  · rw [List.flatMap_assoc, List.length_flatMap]
    simp only [copies, List.flatMap_replicate, List.length_flatten, List.map_replicate,
      List.length_singleton, List.sum_replicate, smul_eq_mul, mul_one]
    rw [blocks, ← List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  · simp only [List.mem_flatMap, copies, List.mem_singleton] at hl
    obtain ⟨i, ⟨i', hi', hi⟩, rfl⟩ := hl
    rw [List.eq_of_mem_replicate hi]
    exact of_decide_eq_true (List.mem_filter.1 hi').2

omit [CharZero k] in
/-- The block sum of one pull-back as an extraction from the copies of `x`. -/
theorem subst_blocks_linearPart_pull (p : Fin m → Fin a)
    (x : V a) :
    S.subst (blocks p) (S.linearPart M (S.pull p x)) =
      extract k (Fin m) M fun u =>
        S.subst (copies fun j => ∑ i ∈ univ.filter (fun i => p i = j), u i) x := by
  rw [S.subst_linearPart_eq_extract, pull]
  refine congrArg (extract k (Fin m) M) (funext fun u => ?_)
  rw [S.subst_subst]
  exact congrArg (fun σ => S.subst σ x) (funext (flatMap_blocks_copies p u))

/-- The weight that the resolution gives to a monomial in the numbers of copies. -/
theorem sum_extract_blockMonomial {W : Type*} [AddCommGroup W] [Module k W] {N : ℕ} (hN : N ≤ M)
    {b : Fin a → ℕ} (hb : ∀ j, b j ≤ N) (w : W) :
    ∑ p : Fin m → Fin a, extract k (Fin m) M (fun u =>
        (∏ j, ((∑ i ∈ univ.filter (fun i => p i = j), u i : ℕ) : k) ^ b j) • w) =
      (if (∑ j, b j) = m then (m.factorial : k) else 0) • w := by
  classical
  let F : (Fin m → Fin a) → Finset ((Σ j, Fin (b j)) → Fin m) := fun p =>
    Fintype.piFinset fun x : Σ j, Fin (b j) => univ.filter fun i => p i = x.1
  let e : ((Σ j, Fin (b j)) → Fin m) → Fin m → ℕ := fun f i => (univ.filter fun x => f x = i).card
  have hexp : ∀ (p : Fin m → Fin a) (u : Fin m → ℕ),
      (∏ j, ((∑ i ∈ univ.filter (fun i => p i = j), u i : ℕ) : k) ^ b j) =
        ∑ f ∈ F p, ∏ i, ((u i : ℕ) : k) ^ e f i := by
    intro p u
    calc (∏ j, ((∑ i ∈ univ.filter (fun i => p i = j), u i : ℕ) : k) ^ b j)
        = ∏ x : Σ j, Fin (b j), ∑ i ∈ univ.filter (fun i => p i = x.1), ((u i : ℕ) : k) := by
          rw [Fintype.prod_sigma]
          simp
      _ = ∑ f ∈ F p, ∏ x, ((u (f x) : ℕ) : k) := Finset.prod_univ_sum _ _
      _ = _ := Finset.sum_congr rfl fun f _ => by
          rw [← Finset.prod_fiberwise (s := univ) (g := f)]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have he : ∀ p, ∀ f ∈ F p, ∀ i, e f i ≤ M := fun p f hf i => by
    refine le_trans (Finset.card_le_card (t := univ.filter fun x : Σ j, Fin (b j) => x.1 = p i)
      fun x hx => ?_) (le_trans (le_of_eq ?_) ((hb (p i)).trans hN))
    · have := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hf x)).2
      rw [(Finset.mem_filter.1 hx).2] at this
      simp [this]
    · rw [show (univ.filter fun x : Σ j, Fin (b j) => x.1 = p i) =
        (univ : Finset (Fin (b (p i)))).map (Function.Embedding.sigmaMk (p i)) by
          ext ⟨j, t⟩
          constructor
          · intro h
            obtain rfl : j = p i := (Finset.mem_filter.1 h).2
            exact Finset.mem_map.2 ⟨t, Finset.mem_univ t, rfl⟩
          · intro h
            obtain ⟨t', -, h⟩ := Finset.mem_map.1 h
            simp [← h]]
      simp
  have hbij : ∀ f : (Σ j, Fin (b j)) → Fin m, (∀ i, e f i = 1) ↔ Function.Bijective f := by
    intro f
    simp only [e, Finset.card_eq_one, Function.bijective_iff_existsUnique]
    refine forall_congr' fun i => ⟨fun ⟨x, hx⟩ => ⟨x, ?_, fun y hy => ?_⟩,
      fun ⟨x, hx, hu⟩ => ⟨x, ?_⟩⟩
    · exact (Finset.mem_filter.1 (hx ▸ Finset.mem_singleton_self x :)).2
    · exact Finset.mem_singleton.1 (hx ▸ Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩)
    · ext y
      simpa using ⟨hu y, fun h => h ▸ hx⟩
  have hterm : ∀ p, extract k (Fin m) M (fun u =>
      (∏ j, ((∑ i ∈ univ.filter (fun i => p i = j), u i : ℕ) : k) ^ b j) • w) =
      ∑ f ∈ F p, (if Function.Bijective f then (1 : k) else 0) • w := by
    intro p
    simp only [hexp, Finset.sum_smul]
    rw [show (fun u : Fin m → ℕ => ∑ f ∈ F p, (∏ i, ((u i : ℕ) : k) ^ e f i) • w) =
        ∑ f ∈ F p, fun u : Fin m → ℕ => (∏ i, ((u i : ℕ) : k) ^ e f i) • w from
      funext fun u => by rw [Finset.sum_apply], map_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [extract_monomial k (he p f hf)]
    simp only [hbij f]
  simp only [hterm, ← Finset.sum_smul]
  congr 1
  have hone : ∀ f : (Σ j, Fin (b j)) → Fin m,
      (∑ p : Fin m → Fin a, if f ∈ F p then (if Function.Bijective f then (1 : k) else 0) else 0) =
        if Function.Bijective f then 1 else 0 := by
    intro f
    by_cases hf : Function.Bijective f
    · rw [Fintype.sum_eq_single fun i => ((Equiv.ofBijective f hf).symm i).1]
      · rw [if_pos]
        exact Fintype.mem_piFinset.2 fun x => Finset.mem_filter.2
          ⟨Finset.mem_univ _, congrArg Sigma.fst ((Equiv.ofBijective f hf).symm_apply_apply x)⟩
      · intro p hp
        refine if_neg fun h => hp (funext fun i => ?_)
        have := (Finset.mem_filter.1
          (Fintype.mem_piFinset.1 h ((Equiv.ofBijective f hf).symm i))).2
        rwa [Equiv.ofBijective_apply_symm_apply f hf i] at this
    · simp only [if_neg hf, ite_self, Finset.sum_const_zero]
  calc ∑ p : Fin m → Fin a, ∑ f ∈ F p, (if Function.Bijective f then (1 : k) else 0)
      = ∑ p : Fin m → Fin a, ∑ f, if f ∈ F p then
          (if Function.Bijective f then (1 : k) else 0) else 0 :=
        Finset.sum_congr rfl fun p _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ f : (Σ j, Fin (b j)) → Fin m, if Function.Bijective f then (1 : k) else 0 := by
        rw [Finset.sum_comm]
        simp only [hone]
    _ = _ := by
        rw [Finset.sum_boole]
        have hS : Fintype.card (Σ j, Fin (b j)) = ∑ j, b j := by simp
        split_ifs with hm
        · congr 1
          rw [← Fintype.card_subtype, Fintype.card_congr (β := (Σ j, Fin (b j)) ≃ Fin m)
            { toFun := fun f => Equiv.ofBijective f.1 f.2
              invFun := fun e => ⟨e, e.bijective⟩
              left_inv := fun f => rfl
              right_inv := fun e => Equiv.ext fun _ => rfl },
            Fintype.card_equiv (Fintype.equivFinOfCardEq (hS.trans hm)), hS, hm]
        · rw [Finset.filter_eq_empty_iff.2 fun f _ hf => hm ?_]
          · simp
          · simpa [hS] using Fintype.card_of_bijective hf

/-- Every element is the weighted sum, over all maps of strands to its strands, of the joined
linear parts of its pull-backs. -/
theorem sum_blocks_linearPart (hN : S.degree ≤ M) (x : V a) :
    ∑ m ∈ Finset.range (a * S.degree + 1), (m.factorial : k)⁻¹ •
      ∑ p : Fin m → Fin a, S.subst (blocks p) (S.linearPart M (S.pull p x)) = x := by
  let A : ((Fin a → ℕ) → V a) →ₗ[k]
      V a :=
    ∑ m ∈ Finset.range (a * S.degree + 1), (m.factorial : k)⁻¹ • ∑ p : Fin m → Fin a,
      (extract k (Fin m) M).comp (LinearMap.funLeft k _
        fun (u : Fin m → ℕ) j => ∑ i ∈ univ.filter (fun i => p i = j), u i)
  have h := eqOn_boundedPoly k A (LinearMap.proj fun _ => 1) ?_ (S.mem_boundedPoly_copies x)
  · simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply] at h
    simp only [S.subst_blocks_linearPart_pull]
    refine h.trans ?_
    exact (congrArg (fun σ => S.subst σ x) (funext fun _ => rfl)).trans (S.subst_id x)
  · intro b w hb
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Nat.cast_one, one_pow, Finset.prod_const_one, one_smul]
    erw [Finset.sum_congr rfl fun m _ => congrArg ((m.factorial : k)⁻¹ • ·)
      (sum_extract_blockMonomial (m := m) hN hb w)]
    simp only [smul_smul]
    rw [Finset.sum_eq_single_of_mem (∑ j, b j)]
    · rw [if_pos rfl, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
    · refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      calc ∑ j, b j ≤ ∑ _j : Fin a, S.degree := Finset.sum_le_sum fun j _ => hb j
        _ = a * S.degree := by simp
    · intro m _ hm
      rw [if_neg (Ne.symm hm)]
      simp

end Canon.FiniteType.StrandSystem
