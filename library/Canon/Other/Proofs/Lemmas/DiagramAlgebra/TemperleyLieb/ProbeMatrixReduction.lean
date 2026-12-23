import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing

/-!
# Splitting a matching of two blocks of strands

A crossingless matching of a row made of a first block and a reversed second block consists of the
arcs inside each block and of the nested arcs between them. Each block with its inner arcs is a
reduction of its strands to the ones that run across, and the two reductions determine the
matching.
-/

noncomputable section

open Function Sum

namespace Canon.PlanarMatching

variable {n k a b : ℕ}

/-- An arc of a matching of a row does not separate the ends of another. -/
theorem rowMap_not_separated (D : PlanarMatching 0 n) (x y : Fin n) :
    ¬(x < y ∧ y < rowMap D x ∧ rowMap D x < rowMap D y) := by
  rintro ⟨h₁, h₂, h₃⟩
  have := D.noncrossing (inr (rowMap D y)) (inr (rowMap D x))
  simp only [partner_inr_eq, rowMap_involutive D _, boundaryPosition_inr] at this
  omega

/-- An involution of a row without fixed points and without crossings is a matching. -/
theorem exists_rowMap_eq {f : Fin n → Fin n} (h₁ : Involutive f) (h₂ : ∀ x, f x ≠ x)
    (h₃ : ∀ x y, ¬(x < y ∧ y < f x ∧ f x < f y)) :
    ∃ D : PlanarMatching 0 n, rowMap D = f := by
  let r : Fin 0 ⊕ Fin n → Fin 0 ⊕ Fin n := Sum.elim (fun i => i.elim0) fun x => inr (f x)
  have hinr : ∀ z : Fin 0 ⊕ Fin n, ∃ y, z = inr y := fun z => by
    rcases z with i | y
    exacts [i.elim0, ⟨y, rfl⟩]
  refine ⟨⟨r, fun z => ?_, fun z hz => ?_, fun z w => ?_⟩, funext fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hinr z
    simp [r, h₁ x]
  · obtain ⟨x, rfl⟩ := hinr z
    exact h₂ x (inr_injective hz)
  · obtain ⟨x, rfl⟩ := hinr z
    obtain ⟨y, rfl⟩ := hinr w
    have := h₃ (f y) (f x)
    rw [h₁, h₁] at this
    simp only [r, Sum.elim_inr, boundaryPosition_inr]
    omega
  · exact inr_injective ((partner_inr_eq _ x).symm.trans rfl)

/-- A matching of a row restricts along a monotone map to an invariant set of points. -/
theorem exists_rowMap_comp (D : PlanarMatching 0 n) {ι : Fin k → Fin n} (hι : StrictMono ι)
    (h : ∀ x, ∃ y, rowMap D (ι x) = ι y) :
    ∃ D' : PlanarMatching 0 k, ∀ x, rowMap D (ι x) = ι (rowMap D' x) := by
  choose g hg using h
  obtain ⟨D', hD'⟩ := exists_rowMap_eq (f := g)
    (fun x => hι.injective (by rw [← hg, ← hg, rowMap_involutive]))
    (fun x hx => rowMap_ne D (ι x) (by rw [hg, hx]))
    (fun x y hxy => rowMap_not_separated D (ι x) (ι y)
      ⟨hι hxy.1, by rw [hg]; exact hι hxy.2.1, by rw [hg, hg]; exact hι hxy.2.2⟩)
  exact ⟨D', fun x => by rw [hD', hg]⟩

/-- The first block of a row in order, then the second one in reverse. -/
def blockRow (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

/-- A point of the first block in the row. -/
theorem blockRow_inl_val (i : Fin a) : (blockRow a b (inl i) : ℕ) = i := by
  simp [blockRow]

/-- A point of the second block in the row. -/
theorem blockRow_inr_val (j : Fin b) : (blockRow a b (inr j) : ℕ) = a + (b - 1 - j) := by
  simp [blockRow]
  omega

/-- A crossingless reduction of `a` strands in a row to `k` of them: the strands kept, in order,
and a crossingless pairing of the others whose arcs cover no kept strand. -/
@[ext]
structure BlockReduction (a k : ℕ) where
  /-- The partner of a strand, itself for a kept strand. -/
  pair : Fin a → Fin a
  /-- The kept strands. -/
  kept : Fin k → Fin a
  pair_involutive : Involutive pair
  kept_strictMono : StrictMono kept
  pair_eq_self_iff : ∀ i, pair i = i ↔ ∃ j, kept j = i
  not_interleaved : ∀ i j, ¬(i < j ∧ j < pair i ∧ pair i < pair j)
  not_covered : ∀ i j, ¬(i < kept j ∧ kept j < pair i)

namespace BlockReduction

instance : Finite (BlockReduction a k) :=
  Finite.of_injective (fun R => (R.pair, R.kept)) fun _ _ h =>
    BlockReduction.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable (R : BlockReduction a k)

/-- A kept strand is fixed. -/
theorem pair_kept (j : Fin k) : R.pair (R.kept j) = R.kept j :=
  (R.pair_eq_self_iff _).2 ⟨j, rfl⟩

/-- No more strands are kept than there are. -/
theorem le (R : BlockReduction a k) : k ≤ a := by
  simpa using Fintype.card_le_of_injective _ R.kept_strictMono.injective

/-- Only the trivial reduction keeps all strands. -/
theorem kept_eq_id (R : BlockReduction a a) : R.kept = id ∧ R.pair = id := by
  have h : R.kept = id := (R.kept_strictMono.range_inj strictMono_id).1 <| by
    rw [Set.range_id]
    exact (Finite.injective_iff_surjective.1 R.kept_strictMono.injective).range_eq
  exact ⟨h, funext fun i => (R.pair_eq_self_iff i).2 ⟨i, by rw [h]; rfl⟩⟩

/-- The reduction keeping everything. -/
def refl (a : ℕ) : BlockReduction a a where
  pair := id
  kept := id
  pair_involutive _ := rfl
  kept_strictMono := strictMono_id
  pair_eq_self_iff i := iff_of_true rfl ⟨i, rfl⟩
  not_interleaved _ _ h := by
    simp only [id] at h
    omega
  not_covered _ _ h := by
    simp only [id] at h
    omega

end BlockReduction

/-- The matching `D` of two blocks consists of the arcs of the two reductions and of arcs joining
their kept strands in order. -/
structure Glues (R : BlockReduction a k) (S : BlockReduction b k)
    (D : PlanarMatching 0 (a + b)) : Prop where
  rowMap_kept : ∀ j, rowMap D (blockRow a b (inl (R.kept j))) = blockRow a b (inr (S.kept j))
  rowMap_left : ∀ i, R.pair i ≠ i →
    rowMap D (blockRow a b (inl i)) = blockRow a b (inl (R.pair i))
  rowMap_right : ∀ i, S.pair i ≠ i →
    rowMap D (blockRow a b (inr i)) = blockRow a b (inr (S.pair i))

variable {R : BlockReduction a k} {S : BlockReduction b k} {D D' : PlanarMatching 0 (a + b)}

/-- Where a kept strand of the second block goes. -/
theorem Glues.rowMap_kept' (h : Glues R S D) (j : Fin k) :
    rowMap D (blockRow a b (inr (S.kept j))) = blockRow a b (inl (R.kept j)) := by
  rw [← h.rowMap_kept, rowMap_involutive]

/-- The glued matching in all cases. -/
theorem Glues.cases (h : Glues R S D) (z : Fin a ⊕ Fin b) :
    (∃ j, z = inl (R.kept j) ∧ rowMap D (blockRow a b z) = blockRow a b (inr (S.kept j))) ∨
    (∃ j, z = inr (S.kept j) ∧ rowMap D (blockRow a b z) = blockRow a b (inl (R.kept j))) ∨
    (∃ i, z = inl i ∧ R.pair i ≠ i ∧ rowMap D (blockRow a b z) = blockRow a b (inl (R.pair i))) ∨
    (∃ i, z = inr i ∧ S.pair i ≠ i ∧
      rowMap D (blockRow a b z) = blockRow a b (inr (S.pair i))) := by
  rcases z with i | i
  · by_cases hi : R.pair i = i
    · obtain ⟨j, rfl⟩ := (R.pair_eq_self_iff i).1 hi
      exact .inl ⟨j, rfl, h.rowMap_kept j⟩
    · exact .inr (.inr (.inl ⟨i, rfl, hi, h.rowMap_left i hi⟩))
  · by_cases hi : S.pair i = i
    · obtain ⟨j, rfl⟩ := (S.pair_eq_self_iff i).1 hi
      exact .inr (.inl ⟨j, rfl, h.rowMap_kept' j⟩)
    · exact .inr (.inr (.inr ⟨i, rfl, hi, h.rowMap_right i hi⟩))

/-- Two reductions determine the matching. -/
theorem Glues.matching_unique (h : Glues R S D) (h' : Glues R S D') : D = D' := by
  refine rowMap_injective (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (blockRow a b).surjective x
  rcases h.cases z with ⟨j, rfl, e⟩ | ⟨j, rfl, e⟩ | ⟨i, rfl, hi, e⟩ | ⟨i, rfl, hi, e⟩
  · rw [e, h'.rowMap_kept]
  · rw [e, h'.rowMap_kept']
  · rw [e, h'.rowMap_left i hi]
  · rw [e, h'.rowMap_right i hi]

/-- A strand of the first block is kept if and only if it runs across. -/
theorem Glues.exists_kept_iff (h : Glues R S D) (i : Fin a) :
    (∃ j, R.kept j = i) ↔ ∃ q, rowMap D (blockRow a b (inl i)) = blockRow a b (inr q) := by
  refine ⟨fun ⟨j, hj⟩ => ⟨_, hj ▸ h.rowMap_kept j⟩, fun ⟨q, hq⟩ => ?_⟩
  by_contra hk
  rw [h.rowMap_left i fun e => hk ((R.pair_eq_self_iff i).1 e)] at hq
  simpa using (blockRow a b).injective hq

/-- The matching determines the number of strands across and both reductions. -/
theorem Glues.reduction_unique (h : Glues R S D) {k' : ℕ} {R' : BlockReduction a k'}
    {S' : BlockReduction b k'} (h' : Glues R' S' D) : k = k' ∧ HEq R R' ∧ HEq S S' := by
  have hr : Set.range R.kept = Set.range R'.kept :=
    Set.ext fun i => (h.exists_kept_iff i).trans (h'.exists_kept_iff i).symm
  have hk : k = k' := by
    have := congrArg Set.ncard hr
    rwa [Set.ncard_range_of_injective R.kept_strictMono.injective,
      Set.ncard_range_of_injective R'.kept_strictMono.injective, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at this
  subst hk
  have hR : R.kept = R'.kept := (R.kept_strictMono.range_inj R'.kept_strictMono).1 hr
  have hS : S.kept = S'.kept := funext fun j => inr_injective ((blockRow a b).injective
    ((h.rowMap_kept j).symm.trans (by rw [hR]; exact h'.rowMap_kept j)))
  refine ⟨rfl, heq_of_eq (BlockReduction.ext (funext fun i => ?_) hR),
    heq_of_eq (BlockReduction.ext (funext fun i => ?_) hS)⟩
  · by_cases hi : ∃ j, R.kept j = i
    · rw [(R.pair_eq_self_iff i).2 hi, (R'.pair_eq_self_iff i).2 (hR ▸ hi)]
    · have e := h.rowMap_left i fun e => hi ((R.pair_eq_self_iff i).1 e)
      rw [h'.rowMap_left i fun e => hi (hR ▸ (R'.pair_eq_self_iff i).1 e)] at e
      exact (inl_injective ((blockRow a b).injective e)).symm
  · by_cases hi : ∃ j, S.kept j = i
    · rw [(S.pair_eq_self_iff i).2 hi, (S'.pair_eq_self_iff i).2 (hS ▸ hi)]
    · have e := h.rowMap_right i fun e => hi ((S.pair_eq_self_iff i).1 e)
      rw [h'.rowMap_right i fun e => hi (hS ▸ (S'.pair_eq_self_iff i).1 e)] at e
      exact (inr_injective ((blockRow a b).injective e)).symm

/-- Two reductions to the same number of strands glue to a matching. -/
theorem exists_glues (R : BlockReduction a k) (S : BlockReduction b k) :
    ∃ D, Glues R S D := by
  classical
  let g : Fin a ⊕ Fin b → Fin a ⊕ Fin b := Sum.elim
    (fun i => if h : ∃ j, R.kept j = i then inr (S.kept h.choose) else inl (R.pair i))
    (fun i => if h : ∃ j, S.kept j = i then inl (R.kept h.choose) else inr (S.pair i))
  have gl : ∀ j, g (inl (R.kept j)) = inr (S.kept j) := fun j => by
    have h : ∃ j', R.kept j' = R.kept j := ⟨j, rfl⟩
    simp only [g, Sum.elim_inl, dif_pos h]
    rw [R.kept_strictMono.injective h.choose_spec]
  have gr : ∀ j, g (inr (S.kept j)) = inl (R.kept j) := fun j => by
    have h : ∃ j', S.kept j' = S.kept j := ⟨j, rfl⟩
    simp only [g, Sum.elim_inr, dif_pos h]
    rw [S.kept_strictMono.injective h.choose_spec]
  have gl' : ∀ i, R.pair i ≠ i → g (inl i) = inl (R.pair i) := fun i hi => by
    simp only [g, Sum.elim_inl, dif_neg fun h => hi ((R.pair_eq_self_iff i).2 h)]
  have gr' : ∀ i, S.pair i ≠ i → g (inr i) = inr (S.pair i) := fun i hi => by
    simp only [g, Sum.elim_inr, dif_neg fun h => hi ((S.pair_eq_self_iff i).2 h)]
  have hg : ∀ z, (∃ j, z = inl (R.kept j) ∧ g z = inr (S.kept j)) ∨
      (∃ j, z = inr (S.kept j) ∧ g z = inl (R.kept j)) ∨
      (∃ i, z = inl i ∧ R.pair i ≠ i ∧ g z = inl (R.pair i)) ∨
      (∃ i, z = inr i ∧ S.pair i ≠ i ∧ g z = inr (S.pair i)) := by
    rintro (i | i)
    · by_cases hi : R.pair i = i
      · obtain ⟨j, rfl⟩ := (R.pair_eq_self_iff i).1 hi
        exact .inl ⟨j, rfl, gl j⟩
      · exact .inr (.inr (.inl ⟨i, rfl, hi, gl' i hi⟩))
    · by_cases hi : S.pair i = i
      · obtain ⟨j, rfl⟩ := (S.pair_eq_self_iff i).1 hi
        exact .inr (.inl ⟨j, rfl, gr j⟩)
      · exact .inr (.inr (.inr ⟨i, rfl, hi, gr' i hi⟩))
  obtain ⟨D, hD⟩ : ∃ D : PlanarMatching 0 (a + b),
      rowMap D = blockRow a b ∘ g ∘ (blockRow a b).symm := by
    refine exists_rowMap_eq ?_ ?_ ?_
    · intro x
      obtain ⟨z, rfl⟩ := (blockRow a b).surjective x
      simp only [comp_apply, Equiv.symm_apply_apply]
      refine congrArg _ ?_
      rcases hg z with ⟨j, rfl, e⟩ | ⟨j, rfl, e⟩ | ⟨i, rfl, hi, e⟩ | ⟨i, rfl, hi, e⟩ <;> rw [e]
      · exact gr j
      · exact gl j
      · rw [gl' _ fun h => hi (R.pair_involutive.injective h), R.pair_involutive]
      · rw [gr' _ fun h => hi (S.pair_involutive.injective h), S.pair_involutive]
    · intro x
      obtain ⟨z, rfl⟩ := (blockRow a b).surjective x
      simp only [comp_apply, Equiv.symm_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      rcases hg z with ⟨j, rfl, e⟩ | ⟨j, rfl, e⟩ | ⟨i, rfl, hi, e⟩ | ⟨i, rfl, hi, e⟩ <;>
        simp_all
    · intro x y
      obtain ⟨z, rfl⟩ := (blockRow a b).surjective x
      obtain ⟨w, rfl⟩ := (blockRow a b).surjective y
      simp only [comp_apply, Equiv.symm_apply_apply, Fin.lt_def]
      have hRm : ∀ j j', (R.kept j : ℕ) < R.kept j' → (S.kept j : ℕ) < S.kept j' := fun j j' h =>
        S.kept_strictMono (R.kept_strictMono.lt_iff_lt.1 h)
      have hR₁ := fun i j => R.not_interleaved i j
      have hR₂ := fun i j => R.not_covered i j
      have hS₁ := fun i j => S.not_interleaved i j
      have hS₂ := fun i j => S.not_covered i j
      simp only [Fin.lt_def] at hR₁ hR₂ hS₁ hS₂
      rcases hg z with ⟨j, rfl, e⟩ | ⟨j, rfl, e⟩ | ⟨i, rfl, hi, e⟩ | ⟨i, rfl, hi, e⟩ <;>
        rcases hg w with ⟨j', rfl, e'⟩ | ⟨j', rfl, e'⟩ | ⟨i', rfl, hi', e'⟩ | ⟨i', rfl, hi', e'⟩ <;>
        rw [e, e'] <;> simp only [blockRow_inl_val, blockRow_inr_val]
      all_goals
        first
        | omega
        | (have := hRm j j'; omega)
        | (have := hR₁ i i'; omega)
        | (have := hR₂ i j'; omega)
        | (have := hS₂ (S.pair i') j
           rw [S.pair_involutive] at this
           omega)
        | (have := hS₁ (S.pair i') (S.pair i)
           rw [S.pair_involutive, S.pair_involutive] at this
           omega)
  exact ⟨D, fun j => by simp [hD, gl], fun i hi => by simp [hD, gl' i hi],
    fun i hi => by simp [hD, gr' i hi]⟩

/-- Every matching of two blocks arises from two reductions. -/
theorem exists_reductions (D : PlanarMatching 0 (a + b)) :
    ∃ (k : ℕ) (R : BlockReduction a k) (S : BlockReduction b k), Glues R S D := by
  classical
  let ψ : Fin a ⊕ Fin b → Fin a ⊕ Fin b :=
    (blockRow a b).symm ∘ rowMap D ∘ blockRow a b
  have hψ : Involutive ψ := fun z => by simp [ψ, rowMap_involutive D _]
  have hne : ∀ z, ψ z ≠ z := fun z h =>
    rowMap_ne D (blockRow a b z) (by simpa [ψ, Equiv.symm_apply_eq] using h)
  have hnc : ∀ z w, ¬((blockRow a b z : ℕ) < blockRow a b w ∧
      (blockRow a b w : ℕ) < blockRow a b (ψ z) ∧
      (blockRow a b (ψ z) : ℕ) < blockRow a b (ψ w)) := fun z w => by
    simpa [ψ] using rowMap_not_separated D (blockRow a b z) (blockRow a b w)
  let T := Finset.univ.filter fun i => (ψ (inl i)).isRight
  let f := T.orderEmbOfFin rfl
  have hf : ∀ j, ∃ q, ψ (inl (f j)) = inr q := fun j => by
    have := (Finset.mem_filter.1 (T.orderEmbOfFin_mem rfl j)).2
    exact Sum.isRight_iff.1 this
  choose g hg using hf
  have hfr : ∀ i q, ψ (inl i) = inr q → ∃ j, f j = i := fun i q h => by
    have : i ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      simp [T, h]
    exact this
  let pl : Fin a → Fin a := fun i => Sum.elim id (fun _ => i) (ψ (inl i))
  let pr : Fin b → Fin b := fun i => Sum.elim (fun _ => i) id (ψ (inr i))
  have hgmono : StrictMono g := fun j j' h => by
    have hlt : (f j : ℕ) < f j' := f.strictMono h
    have hgne : g j ≠ g j' := fun e => by
      have e' : inl (f j) = (inl (f j') : Fin a ⊕ Fin b) :=
        hψ.injective (by rw [hg, hg, e])
      exact hlt.ne (congrArg Fin.val (inl_injective e'))
    have := hnc (inl (f j)) (inl (f j'))
    simp only [hg, blockRow_inl_val, blockRow_inr_val] at this
    have := Fin.val_injective.ne hgne
    exact Fin.lt_def.2 (by omega)
  have hgr : ∀ i q, ψ (inr i) = inl q → ∃ j, g j = i := fun i q h => by
    have h' : ψ (inl q) = inr i := by rw [← h, hψ]
    obtain ⟨j, rfl⟩ := hfr q i h'
    exact ⟨j, inr_injective ((hg j).symm.trans h')⟩
  have hplspec : ∀ i, (∃ j, f j = i ∧ pl i = i) ∨
      (ψ (inl i) = inl (pl i) ∧ ψ (inl (pl i)) = inl i ∧ pl i ≠ i) := fun i => by
    rcases h : ψ (inl i) with q | q
    · have hq : ψ (inl q) = inl i := by rw [← h, hψ]
      refine .inr ?_
      simp only [pl, h, Sum.elim_inl, id, hq, true_and]
      exact fun e => hne (inl i) (by rw [h, e])
    · obtain ⟨j, hj⟩ := hfr i q h
      exact .inl ⟨j, hj, by simp [pl, h]⟩
  have hprspec : ∀ i, (∃ j, g j = i ∧ pr i = i) ∨
      (ψ (inr i) = inr (pr i) ∧ ψ (inr (pr i)) = inr i ∧ pr i ≠ i) := fun i => by
    rcases h : ψ (inr i) with q | q
    · obtain ⟨j, hj⟩ := hgr i q h
      exact .inl ⟨j, hj, by simp [pr, h]⟩
    · have hq : ψ (inr q) = inr i := by rw [← h, hψ]
      refine .inr ?_
      simp only [pr, h, Sum.elim_inr, id, hq, true_and]
      exact fun e => hne (inr i) (by rw [h, e])
  have hgi : ∀ j, ψ (inr (g j)) = inl (f j) := fun j => by rw [← hg, hψ]
  refine ⟨T.card, ⟨pl, f, ?_, f.strictMono, ?_, ?_, ?_⟩, ⟨pr, g, ?_, hgmono, ?_, ?_, ?_⟩,
    fun j => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · intro i
    rcases hplspec i with ⟨j, -, e⟩ | ⟨-, h₂, -⟩
    · rw [e, e]
    · simp [pl, h₂]
  · intro i
    rcases hplspec i with ⟨j, hj, e⟩ | ⟨h₁, -, hn⟩
    · exact iff_of_true e ⟨j, hj⟩
    · refine iff_of_false hn ?_
      rintro ⟨j, rfl⟩
      simp [hg] at h₁
  · rintro i i' ⟨h, h', h''⟩
    rcases hplspec i with ⟨j, hj, e⟩ | ⟨e₁, -, -⟩
    · simp only [e, Fin.lt_def] at h h'
      omega
    rcases hplspec i' with ⟨j, hj, e⟩ | ⟨e₁', -, -⟩
    · simp only [e, Fin.lt_def] at h' h''
      omega
    have := hnc (inl i) (inl i')
    simp only [e₁, e₁', blockRow_inl_val] at this
    exact this ⟨h, h', h''⟩
  · rintro i j ⟨h, h'⟩
    rcases hplspec i with ⟨j', hj, e⟩ | ⟨e₁, -, -⟩
    · simp only [e, Fin.lt_def] at h h'
      omega
    have := hnc (inl i) (inl (f j))
    simp only [e₁, hg, blockRow_inl_val, blockRow_inr_val] at this
    exact this ⟨h, h', by omega⟩
  · intro i
    rcases hprspec i with ⟨j, -, e⟩ | ⟨-, h₂, -⟩
    · rw [e, e]
    · simp [pr, h₂]
  · intro i
    rcases hprspec i with ⟨j, hj, e⟩ | ⟨h₁, -, hn⟩
    · exact iff_of_true e ⟨j, hj⟩
    · refine iff_of_false hn ?_
      rintro ⟨j, rfl⟩
      simp [hgi] at h₁
  · rintro i i' ⟨h, h', h''⟩
    rcases hprspec i with ⟨j, hj, e⟩ | ⟨-, e₁, -⟩
    · simp only [e, Fin.lt_def] at h h'
      omega
    rcases hprspec i' with ⟨j, hj, e⟩ | ⟨-, e₁', -⟩
    · simp only [e, Fin.lt_def] at h' h''
      omega
    have := hnc (inr (pr i')) (inr (pr i))
    simp only [e₁, e₁', blockRow_inr_val] at this
    simp only [Fin.lt_def] at h h' h''
    have := (pr i').isLt
    omega
  · rintro i j ⟨h, h'⟩
    rcases hprspec i with ⟨j', hj, e⟩ | ⟨-, e₁, -⟩
    · simp only [e, Fin.lt_def] at h h'
      omega
    have := hnc (inl (f j)) (inr (pr i))
    simp only [e₁, hg, blockRow_inl_val, blockRow_inr_val] at this
    simp only [Fin.lt_def] at h h'
    have := (f j).isLt
    have := (pr i).isLt
    omega
  · simpa [ψ, Equiv.symm_apply_eq] using hg j
  · rcases hplspec i with ⟨j, -, e⟩ | ⟨e₁, -, -⟩
    · exact absurd e hi
    · simpa [ψ, Equiv.symm_apply_eq] using e₁
  · rcases hprspec i with ⟨j, -, e⟩ | ⟨e₁, -, -⟩
    · exact absurd e hi
    · simpa [ψ, Equiv.symm_apply_eq] using e₁

end Canon.PlanarMatching
