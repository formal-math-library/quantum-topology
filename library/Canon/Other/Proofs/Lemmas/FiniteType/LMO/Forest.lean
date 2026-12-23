import Canon.Other.Proofs.FiniteType.LMO.Forest
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CombTree

/-!
# The forests behave like a solid circle

`T^n_m` is invariant under rotation, exchanging two neighbouring points changes it by the grafted
`T^n_{m-1}`, and it vanishes below `2n` points (Le, Murakami and Ohtsuki, Proposition 2.8).
-/

namespace Canon.FiniteType.LMO

open LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {m a b : ℕ}

/-- The class of `F` on the points of the block `S` beside that of `G` on the other points. -/
noncomputable def blockTerm (F G : ∀ b, LeggedSpace R (Fin b)) (S : Finset (Fin m)) :
    LeggedSpace R (Fin m) :=
  mapLegsCls R (finSumEquivOfFinset rfl rfl) (unionCls R (F S.card) (G Sᶜ.card))

/-- The term of a forest given by the block `S`. -/
noncomputable def forestTerm (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ) (S : Finset (Fin m)) :
    LeggedSpace R (Fin m) :=
  blockTerm (treeOn R) (forest R n) S

/-- The recursion of the forests, by terms. -/
theorem forest_succ (n m : ℕ) :
    forest R (n + 1) m = algebraMap ℚ R (1 / (n + 1)) • ∑ S, forestTerm R n (m := m) S := by
  rw [forest]
  rfl

omit [Algebra ℚ R] in
/-- Any numbering that keeps the order of the block and of the other points gives the term. -/
theorem blockTerm_eq (F G : ∀ b, LeggedSpace R (Fin b)) (S : Finset (Fin m))
    (E : Fin a ⊕ Fin b ≃ Fin m)
    (hl : StrictMono fun i => E (.inl i)) (hr : StrictMono fun i => E (.inr i))
    (hS : ∀ x, E x ∈ S ↔ x.isLeft = true) :
    blockTerm F G S = mapLegsCls R E (unionCls R (F a) (G b)) := by
  have ha : S.card = a := by
    rw [show S = Finset.univ.map ⟨fun i => E (.inl i), hl.injective⟩ from ?_, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    rcases x with i | i <;> simp [hS, E.injective.eq_iff]
  have hb : Sᶜ.card = b := by
    have := Fintype.card_congr E
    rw [Finset.card_compl, ha]
    simp at this ⊢
    omega
  subst ha
  subst hb
  rw [blockTerm, show E = finSumEquivOfFinset rfl rfl from Equiv.ext fun x => ?_]
  rcases x with i | i
  · exact congrFun (Finset.orderEmbOfFin_unique rfl (fun j => (hS _).2 rfl) hl) i
  · exact congrFun (Finset.orderEmbOfFin_unique rfl
      (fun j => Finset.mem_compl.2 fun h => by simpa using (hS _).1 h) hr) i

/-- Any numbering that keeps the order of the block and of the other points gives the term of a
forest. -/
theorem forestTerm_eq (n : ℕ) (S : Finset (Fin m)) (E : Fin a ⊕ Fin b ≃ Fin m)
    (hl : StrictMono fun i => E (.inl i)) (hr : StrictMono fun i => E (.inr i))
    (hS : ∀ x, E x ∈ S ↔ x.isLeft = true) :
    forestTerm R n S = mapLegsCls R E (unionCls R (treeOn R a) (forest R n b)) :=
  blockTerm_eq _ _ S E hl hr hS

/-- The first summand numbers the block. -/
theorem finSumEquivOfFinset_mem (S : Finset (Fin m)) (ha : S.card = a) (hb : Sᶜ.card = b)
    (x : Fin a ⊕ Fin b) : finSumEquivOfFinset ha hb x ∈ S ↔ x.isLeft = true := by
  rcases x with i | i
  · simp [Finset.orderEmbOfFin_mem]
  · simpa using Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ hb i)

/-! ### The tree on any number of legs -/

/-- Fewer than two legs carry no tree. -/
theorem treeOn_eq_zero : ∀ {b : ℕ}, b < 2 → treeOn R b = 0
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, h => absurd h (by omega)

/-- The trees are invariant under rotation. -/
theorem treeOn_rotate : ∀ b, mapLegsCls R (finRotate b) (treeOn R b) = treeOn R b
  | 0 => map_zero _
  | 1 => map_zero _
  | k + 2 => combTree_rotate k

/-- STU for the trees on any number of legs. -/
theorem treeOn_stu : ∀ (b : ℕ) (p : Fin (b + 1)), treeOn R (b + 2) -
    mapLegsCls R (Equiv.swap p.castSucc p.succ) (treeOn R (b + 2)) =
      graftCls R p (treeOn R (b + 1))
  | 0, p => by
    obtain rfl : p = 0 := Fin.ext (by omega)
    rw [show treeOn R 1 = 0 from rfl, map_zero, show treeOn R 2 = combTree R 0 from rfl]
    have h := combTree_rotate (R := R) 0
    rw [show finRotate (0 + 2) = Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ from
      Equiv.ext (by decide)] at h
    rw [h, sub_self]
  | k + 1, p => combTree_stu k p

/-! ### Grafts in a disjoint union -/

omit [Algebra ℚ R] in
/-- A graft in the first of two components, numbered in the union. -/
theorem mapLegsCls_union_graftCls_left {i : Fin (a + 1)} {p : Fin (m + 1)}
    (e : Fin (a + 1) ⊕ Fin b ≃ Fin (m + 1)) (he : e (.inl i) = p)
    (E : Fin (a + 2) ⊕ Fin b ≃ Fin (m + 2))
    (h₁ : ∀ j, E (.inl (i.castSucc.succAbove j)) = p.castSucc.succAbove (e (.inl j)))
    (h₂ : E (.inl i.castSucc) = p.castSucc)
    (h₃ : ∀ j, E (.inr j) = p.castSucc.succAbove (e (.inr j)))
    (u : LeggedSpace R (Fin (a + 1))) (v : LeggedSpace R (Fin b)) :
    mapLegsCls R E (unionCls R (graftCls R i u) v) =
      graftCls R p (mapLegsCls R e (unionCls R u v)) := by
  subst he
  rw [graftCls_apply, graftCls_apply, unionCls_mapLegsCls_left, mapLegsCls_trans,
    attachCls_mapLegs, attachCls_union, mapLegsCls_trans, mapLegsCls_trans]
  congr 2
  refine Equiv.ext ?_
  rintro ((j | j) | j)
  · exact h₁ j
  · exact h₂
  · exact h₃ j

omit [Algebra ℚ R] in
/-- A graft in the second of two components, numbered in the union. -/
theorem mapLegsCls_union_graftCls_right {i : Fin (b + 1)} {p : Fin (m + 1)}
    (e : Fin a ⊕ Fin (b + 1) ≃ Fin (m + 1)) (he : e (.inr i) = p)
    (E : Fin a ⊕ Fin (b + 2) ≃ Fin (m + 2))
    (h₁ : ∀ j, E (.inr (i.castSucc.succAbove j)) = p.castSucc.succAbove (e (.inr j)))
    (h₂ : E (.inr i.castSucc) = p.castSucc)
    (h₃ : ∀ j, E (.inl j) = p.castSucc.succAbove (e (.inl j)))
    (u : LeggedSpace R (Fin a)) (v : LeggedSpace R (Fin (b + 1))) :
    mapLegsCls R E (unionCls R u (graftCls R i v)) =
      graftCls R p (mapLegsCls R e (unionCls R u v)) := by
  rw [unionCls_comm (graftCls R i v) u, mapLegsCls_trans, unionCls_comm v u,
    mapLegsCls_trans (Equiv.sumComm _ _) e]
  exact mapLegsCls_union_graftCls_left _ he _ h₁ h₂ h₃ v u

/-! ### Lifting blocks along a doubled point -/

/-- The blocks of `m + 2` points that contain both or none of `p`, `p + 1`. -/
def liftBlock (p : Fin (m + 1)) (S : Finset (Fin (m + 1))) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun j => Fin.predAbove p j ∈ S

/-- Membership in a lifted block. -/
theorem mem_liftBlock {p : Fin (m + 1)} {S : Finset (Fin (m + 1))} {j : Fin (m + 2)} :
    j ∈ liftBlock p S ↔ Fin.predAbove p j ∈ S := by
  simp [liftBlock]

/-- Lifting blocks loses nothing. -/
theorem liftBlock_injective (p : Fin (m + 1)) : Function.Injective (liftBlock p) := by
  intro S T h
  ext x
  have := congrArg (fun U : Finset (Fin (m + 2)) => p.castSucc.succAbove x ∈ U) h
  simpa [mem_liftBlock, Fin.predAbove_succAbove] using this

/-- A block with both or none of two neighbouring points is lifted. -/
theorem exists_liftBlock (p : Fin (m + 1)) {S : Finset (Fin (m + 2))}
    (h : p.castSucc ∈ S ↔ p.succ ∈ S) : ∃ T, liftBlock p T = S := by
  refine ⟨Finset.univ.filter fun x => p.castSucc.succAbove x ∈ S, Finset.ext fun j => ?_⟩
  simp only [mem_liftBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain rfl | ⟨x, rfl⟩ := Fin.eq_self_or_eq_succAbove p.castSucc j
  · rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, h]
  · rw [Fin.predAbove_succAbove]

/-- The numbering of a doubled point and its neighbours keeps their order. -/
theorem strictMono_of_graft {i : Fin (a + 1)} {p : Fin (m + 1)} {e : Fin (a + 1) → Fin (m + 1)}
    (he : StrictMono e) (hi : e i = p) {f : Fin (a + 2) → Fin (m + 2)}
    (h₁ : ∀ j, f (i.castSucc.succAbove j) = p.castSucc.succAbove (e j))
    (h₂ : f i.castSucc = p.castSucc) : StrictMono f := by
  intro x y hxy
  obtain rfl | ⟨x, rfl⟩ := Fin.eq_self_or_eq_succAbove i.castSucc x
  · obtain rfl | ⟨y, rfl⟩ := Fin.eq_self_or_eq_succAbove i.castSucc y
    · exact absurd hxy (lt_irrefl _)
    · rw [h₁, h₂, Fin.lt_succAbove_iff_le_castSucc, Fin.castSucc_le_castSucc_iff, ← hi,
        he.le_iff_le]
      rwa [Fin.lt_succAbove_iff_le_castSucc, Fin.castSucc_le_castSucc_iff] at hxy
  · obtain rfl | ⟨y, rfl⟩ := Fin.eq_self_or_eq_succAbove i.castSucc y
    · rw [h₁, h₂, Fin.succAbove_lt_iff_castSucc_lt, Fin.castSucc_lt_castSucc_iff, ← hi,
        he.lt_iff_lt]
      rwa [Fin.succAbove_lt_iff_castSucc_lt, Fin.castSucc_lt_castSucc_iff] at hxy
    · rw [h₁, h₁, (Fin.strictMono_succAbove _).lt_iff_lt, he.lt_iff_lt]
      exact (Fin.strictMono_succAbove _).lt_iff_lt.1 hxy

/-- The doubled numbering of a union. -/
def graftUnionEquiv {i : Fin (a + 1)} (p : Fin (m + 1)) (e : Fin (a + 1) ⊕ Fin b ≃ Fin (m + 1)) :
    Fin (a + 2) ⊕ Fin b ≃ Fin (m + 2) :=
  ((graftEquiv i).symm.sumCongr (Equiv.refl _)).trans
    ((newLast _ _).trans ((e.sumCongr (Equiv.refl _)).trans (graftEquiv p)))

/-- The values of the doubled numbering. -/
theorem graftUnionEquiv_apply {i : Fin (a + 1)} (p : Fin (m + 1))
    (e : Fin (a + 1) ⊕ Fin b ≃ Fin (m + 1)) :
    (∀ j, graftUnionEquiv (i := i) p e (.inl (i.castSucc.succAbove j)) =
        p.castSucc.succAbove (e (.inl j))) ∧
      graftUnionEquiv (i := i) p e (.inl i.castSucc) = p.castSucc ∧
      ∀ j, graftUnionEquiv (i := i) p e (.inr j) = p.castSucc.succAbove (e (.inr j)) := by
  refine ⟨fun j => ?_, ?_, fun j => rfl⟩
  · simp [graftUnionEquiv, newLast, show (graftEquiv i).symm (i.castSucc.succAbove j) = .inl j from
      (graftEquiv i).symm_apply_eq.2 rfl]
  · simp [graftUnionEquiv, newLast, show (graftEquiv i).symm i.castSucc = .inr 0 from
      (graftEquiv i).symm_apply_eq.2 rfl]

/-- Membership of the doubled numbering in a lifted block. -/
theorem graftUnionEquiv_mem {i : Fin (a + 1)} {p : Fin (m + 1)}
    {e : Fin (a + 1) ⊕ Fin b ≃ Fin (m + 1)} (hi : e (.inl i) = p) {S : Finset (Fin (m + 1))}
    {P : Prop} (hS : ∀ x, e x ∈ S ↔ (x.isLeft = true ↔ P)) (y : Fin (a + 2) ⊕ Fin b) :
    graftUnionEquiv (i := i) p e y ∈ liftBlock p S ↔ (y.isLeft = true ↔ P) := by
  obtain ⟨h₁, h₂, h₃⟩ := graftUnionEquiv_apply (i := i) p e
  rw [mem_liftBlock]
  rcases y with y | y
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i.castSucc y
    · rw [h₂, Fin.predAbove_castSucc_self, ← hi]
      exact hS _
    · rw [h₁, Fin.predAbove_succAbove]
      exact hS _
  · rw [h₃, Fin.predAbove_succAbove]
    exact hS _

/-- An exchange inside one block. -/
theorem swap_graftUnionEquiv {i : Fin (a + 1)} {p : Fin (m + 1)}
    {e : Fin (a + 1) ⊕ Fin b ≃ Fin (m + 1)} (hi : e (.inl i) = p) :
    (graftUnionEquiv (i := i) p e).trans (Equiv.swap p.castSucc p.succ) =
      ((Equiv.swap i.castSucc i.succ).sumCongr (Equiv.refl _)).trans
        (graftUnionEquiv (i := i) p e) := by
  obtain ⟨h₁, h₂, -⟩ := graftUnionEquiv_apply (i := i) p e
  have h₄ : graftUnionEquiv (i := i) p e (.inl i.succ) = p.succ := by
    rw [← Fin.succAbove_castSucc_self i, h₁, hi, Fin.succAbove_castSucc_self]
  refine Equiv.ext fun x => ?_
  simp only [Equiv.trans_apply]
  rw [← h₂, ← h₄, Function.Injective.swap_apply (graftUnionEquiv (i := i) p e).injective]
  refine congrArg _ ?_
  rcases x with x | x
  · exact (Sum.inl_injective.swap_apply _ _ x)
  · simp [Equiv.swap_apply_of_ne_of_ne]

/-- The exchange carries the set of points to the image. -/
theorem mem_map_swap {p : Fin (m + 1)} {S : Finset (Fin (m + 2))} {y : Fin (m + 2)} :
    y ∈ S.map (Equiv.swap p.castSucc p.succ).toEmbedding ↔ Equiv.swap p.castSucc p.succ y ∈ S := by
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

omit [Algebra ℚ R] in
/-- The terms of the blocks with one of two neighbouring points cancel. -/
theorem blockTerm_sub_of_mixed (F G : ∀ b, LeggedSpace R (Fin b)) (p : Fin (m + 1))
    (S : Finset (Fin (m + 2)))
    (h : ¬(p.castSucc ∈ S ↔ p.succ ∈ S)) :
    blockTerm F G S - mapLegsCls R (Equiv.swap p.castSucc p.succ)
      (blockTerm F G (S.map (Equiv.swap p.castSucc p.succ).toEmbedding)) = 0 := by
  set s := Equiv.swap p.castSucc p.succ
  set T := S.map s.toEmbedding
  have hT : p.castSucc ∈ T ↔ p.succ ∈ S := by
    rw [mem_map_swap, Equiv.swap_apply_left]
  have hT' : p.succ ∈ T ↔ p.castSucc ∈ S := by
    rw [mem_map_swap, Equiv.swap_apply_right]
  let E := (finSumEquivOfFinset (s := T) rfl rfl).trans s
  have hE : ∀ x, (finSumEquivOfFinset (s := T) rfl rfl) x ∈ T ↔ x.isLeft = true :=
    finSumEquivOfFinset_mem T rfl rfl
  have hsep : ∀ x y : Fin T.card ⊕ Fin Tᶜ.card, x.isLeft = y.isLeft →
      finSumEquivOfFinset rfl rfl x < finSumEquivOfFinset rfl rfl y → E x < E y := by
    intro x y hxy hlt
    refine (swap_lt_iff p ?_ ?_).2 hlt
    all_goals
      rintro ⟨hx, hy⟩
      have h1 := hE x
      have h2 := hE y
      rw [hx] at h1
      rw [hy] at h2
      rw [hxy, ← h2] at h1
      tauto
  rw [blockTerm_eq F G S E (fun x y hxy => hsep _ _ rfl (by simpa using hxy))
    (fun x y hxy => hsep _ _ rfl (by simpa using hxy)) fun x => by
      rw [← hE x, mem_map_swap]; rfl]
  rw [blockTerm, mapLegsCls_trans, sub_self]

omit [Algebra ℚ R] in
/-- STU for two classes side by side, summed over the blocks in a family: when the family is
closed under the exchange and consists of lifts of a family one size down, exchanging two
neighbours changes the sum by the grafted sum one size down. -/
theorem sum_blockTerm_stu {F G : ∀ b, LeggedSpace R (Fin b)}
    (hF : ∀ (b : ℕ) (p : Fin (b + 1)), F (b + 2) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (F (b + 2)) = graftCls R p (F (b + 1)))
    (hG : ∀ (b : ℕ) (p : Fin (b + 1)), G (b + 2) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (G (b + 2)) = graftCls R p (G (b + 1)))
    (p : Fin (m + 1)) {P : Finset (Fin (m + 2)) → Prop} {P' : Finset (Fin (m + 1)) → Prop}
    [DecidablePred P] [DecidablePred P']
    (hswap : ∀ S, P (S.map (Equiv.swap p.castSucc p.succ).toEmbedding) ↔ P S)
    (hlift : ∀ T, P (liftBlock p T) ↔ P' T) :
    (∑ S, if P S then blockTerm F G S else 0) -
        mapLegsCls R (Equiv.swap p.castSucc p.succ) (∑ S, if P S then blockTerm F G S else 0) =
      graftCls R p (∑ T, if P' T then blockTerm F G T else 0) := by
  classical
  set s := Equiv.swap p.castSucc p.succ with hs
  rw [map_sum, map_sum]
  rw [show ∑ S, mapLegsCls R s (if P S then blockTerm F G S else 0) =
      ∑ S, mapLegsCls R s (if P S then blockTerm F G (S.map s.toEmbedding) else 0) by
    rw [← (Equiv.finsetCongr s).sum_comp]
    exact Finset.sum_congr rfl fun S _ => by simp only [Equiv.finsetCongr_apply, hswap],
    ← Finset.sum_sub_distrib]
  refine (Fintype.sum_of_injective (liftBlock p) (liftBlock_injective p) _ _ (fun S hS => ?_)
    fun T => ?_).symm
  · split_ifs
    · exact blockTerm_sub_of_mixed F G p S fun h => hS (exists_liftBlock p h)
    · simp
  simp only [hlift]
  split_ifs with hT
  swap
  · simp
  set e := finSumEquivOfFinset (s := T) rfl rfl
  have hmem := finSumEquivOfFinset_mem T (rfl : T.card = _) (rfl : Tᶜ.card = _)
  have hfix : (liftBlock p T).map s.toEmbedding = liftBlock p T := by
    ext y
    rw [hs, mem_map_swap, mem_liftBlock, mem_liftBlock]
    refine iff_of_eq (congrArg (· ∈ T) ?_)
    rcases eq_or_ne y p.castSucc with rfl | h1
    · rw [Equiv.swap_apply_left, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    rcases eq_or_ne y p.succ with rfl | h2
    · rw [Equiv.swap_apply_right, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hfix]
  by_cases hp : p ∈ T
  · obtain ⟨a, ha⟩ : ∃ a, T.card = a + 1 :=
      ⟨T.card - 1, by have := Finset.card_pos.2 ⟨p, hp⟩; omega⟩
    set e' := finSumEquivOfFinset (s := T) ha (rfl : Tᶜ.card = _)
    have hmem' := finSumEquivOfFinset_mem T ha (rfl : Tᶜ.card = _)
    obtain ⟨x, hx⟩ := e'.surjective p
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ i, x = .inl i) ∨ ∃ i, x = .inr i := by
      rcases x with i | i <;> simp
    swap
    · exact absurd ((hmem' _).1 (hx ▸ hp)) (by simp)
    obtain ⟨h₁, h₂, h₃⟩ := graftUnionEquiv_apply (i := i) p e'
    rw [blockTerm_eq F G (liftBlock p T) (graftUnionEquiv (i := i) p e')
        (strictMono_of_graft (fun a b h => by simpa [e'] using h) hx h₁ h₂)
        (fun a b h => by
          simp only [h₃]
          exact Fin.strictMono_succAbove _ (by simpa [e'] using h))
        (fun y => by
          simpa using graftUnionEquiv_mem hx (P := True) (S := T)
            (fun z => by simpa using hmem' z) y),
      blockTerm_eq F G T e' (fun a b h => by simpa [e'] using h)
        (fun a b h => by simpa [e'] using h) hmem',
      ← mapLegsCls_union_graftCls_left e' hx _ h₁ h₂ h₃, mapLegsCls_trans, swap_graftUnionEquiv hx,
      ← mapLegsCls_trans, ← map_sub, ← unionCls_mapLegsCls_left, ← LinearMap.sub_apply,
      ← map_sub, hF]
  · obtain ⟨b, hb⟩ : ∃ b, Tᶜ.card = b + 1 :=
      ⟨Tᶜ.card - 1, by have := Finset.card_pos.2 ⟨p, Finset.mem_compl.2 hp⟩; omega⟩
    set e' := finSumEquivOfFinset (s := T) (rfl : T.card = _) hb
    have hmem' : ∀ x, e' x ∈ T ↔ x.isLeft = true :=
      finSumEquivOfFinset_mem T (rfl : T.card = _) hb
    obtain ⟨x, hx⟩ := e'.surjective p
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ i, x = .inr i) ∨ ∃ i, x = .inl i := by
      rcases x with i | i <;> simp
    swap
    · exact absurd (hx ▸ (hmem' _).2 rfl) hp
    set e'' := (Equiv.sumComm _ _).trans e'
    have hx' : e'' (.inl i) = p := hx
    obtain ⟨h₁, h₂, h₃⟩ := graftUnionEquiv_apply (i := i) p e''
    set E := (Equiv.sumComm _ _).trans (graftUnionEquiv (i := i) p e'')
    have hcomm : ∀ u v, mapLegsCls R (Equiv.swap p.castSucc p.succ)
        (mapLegsCls R E (unionCls R u v)) =
          mapLegsCls R E (unionCls R u (mapLegsCls R (Equiv.swap i.castSucc i.succ) v)) := by
      intro u v
      rw [mapLegsCls_trans, show E.trans (Equiv.swap p.castSucc p.succ) =
        ((Equiv.refl _).sumCongr (Equiv.swap i.castSucc i.succ)).trans E from ?_,
        ← mapLegsCls_trans, ← unionCls_mapLegsCls, mapLegsCls_refl]
      have h := swap_graftUnionEquiv hx'
      refine Equiv.ext fun y => ?_
      rcases y with y | y
      · exact Equiv.congr_fun h (.inr y)
      · exact Equiv.congr_fun h (.inl y)
    rw [blockTerm_eq F G (liftBlock p T) E
        (fun a b h => by
          show graftUnionEquiv (i := i) p e'' (.inr a) < graftUnionEquiv (i := i) p e'' (.inr b)
          simp only [h₃]
          exact Fin.strictMono_succAbove _ (by simpa [e', e''] using h))
        (strictMono_of_graft (e := fun j => e'' (.inl j))
          (fun a b h => by simpa [e', e''] using h) hx h₁ h₂)
        (fun y => by
          refine (graftUnionEquiv_mem hx' (P := False) (S := T) (fun z => ?_) _).trans ?_
          · rcases z with z | z <;> simp [e'', hmem']
          · rcases y with y | y <;> simp),
      blockTerm_eq F G T e' (fun a b h => by simpa [e'] using h)
        (fun a b h => by simpa [e'] using h) hmem',
      ← mapLegsCls_union_graftCls_right e' hx E h₁ h₂ h₃, hcomm, ← map_sub, ← map_sub, hG]

/-- STU for the forests, one size down being known. -/
theorem forest_stu_step (n : ℕ)
    (ih : ∀ (m : ℕ) (p : Fin (m + 1)), forest R n (m + 2) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (forest R n (m + 2)) =
        graftCls R p (forest R n (m + 1)))
    (m : ℕ) (p : Fin (m + 1)) : forest R (n + 1) (m + 2) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (forest R (n + 1) (m + 2)) =
        graftCls R p (forest R (n + 1) (m + 1)) := by
  rw [forest_succ, forest_succ, map_smul, map_smul, ← smul_sub]
  refine congrArg _ ?_
  simpa [forestTerm] using sum_blockTerm_stu (F := treeOn R) (G := forest R n) treeOn_stu ih p
    (P := fun _ => True) (P' := fun _ => True) (fun _ => Iff.rfl) fun _ => Iff.rfl

/-- STU for the forests (Le, Murakami and Ohtsuki, Proposition 2.8). -/
theorem forest_stu : ∀ (n m : ℕ) (p : Fin (m + 1)), forest R n (m + 2) -
    mapLegsCls R (Equiv.swap p.castSucc p.succ) (forest R n (m + 2)) =
      graftCls R p (forest R n (m + 1))
  | 0, m, p => by simp [forest]
  | n + 1, m, p => forest_stu_step n (forest_stu n) m p

/-- The rotation, on numbers. -/
theorem val_finRotate (i : Fin (m + 1)) :
    ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = if i = Fin.last m then 0 else (i : ℕ) + 1 := by
  rcases eq_or_ne i (Fin.last m) with rfl | h
  · simp
  · rw [if_neg h, finRotate_apply, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)]

/-- The order of a block with the last point, rotated. -/
theorem strictMono_rotate_last {k : ℕ} (f : Fin (k + 1) → Fin (m + 1)) (hf : StrictMono f)
    (hlast : f (Fin.last k) = Fin.last m) :
    StrictMono fun j => finRotate (m + 1) (f ((finRotate (k + 1)).symm j)) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := (finRotate (k + 1)).surjective x
  obtain ⟨y, rfl⟩ := (finRotate (k + 1)).surjective y
  simp only [Equiv.symm_apply_apply]
  rw [Fin.lt_def, val_finRotate, val_finRotate] at hxy
  have hfy : f y = Fin.last m ↔ y = Fin.last k := by rw [← hlast, hf.injective.eq_iff]
  have hfx : f x = Fin.last m ↔ x = Fin.last k := by rw [← hlast, hf.injective.eq_iff]
  simp only [Fin.lt_def, val_finRotate, hfx, hfy]
  split_ifs at hxy ⊢ with h₁ h₂
  all_goals first
    | omega
    | (have := hf (show x < y by rw [Fin.lt_def]; omega); rw [Fin.lt_def] at this; omega)

/-- The order of a block without the last point, rotated. -/
theorem strictMono_rotate {k : ℕ} (f : Fin k → Fin (m + 1)) (hf : StrictMono f)
    (hne : ∀ j, f j ≠ Fin.last m) : StrictMono fun j => finRotate (m + 1) (f j) := by
  intro x y hxy
  show finRotate (m + 1) (f x) < finRotate (m + 1) (f y)
  rw [Fin.lt_def, val_finRotate, val_finRotate, if_neg (hne x), if_neg (hne y),
    Nat.add_lt_add_iff_right]
  exact hf hxy

omit [Algebra ℚ R] in
/-- What rotation fixes, its inverse fixes. -/
theorem rotate_symm {k : ℕ} (v : LeggedSpace R (Fin k))
    (hv : mapLegsCls R (finRotate k) v = v) : mapLegsCls R (finRotate k).symm v = v := by
  conv_lhs => rw [← hv, mapLegsCls_trans, Equiv.self_trans_symm]
  exact mapLegsCls_refl v

/-- Rotation carries the term of a block to that of the rotated block. -/
theorem forestTerm_rotate (n : ℕ)
    (ih : ∀ k, mapLegsCls R (finRotate k) (forest R n k) = forest R n k)
    (S : Finset (Fin (m + 1))) :
    forestTerm R n (S.map (finRotate (m + 1)).toEmbedding) =
      mapLegsCls R (finRotate (m + 1)) (forestTerm R n S) := by
  set ρ := finRotate (m + 1)
  have hmem : ∀ y, ρ y ∈ S.map ρ.toEmbedding ↔ y ∈ S := fun y => by simp
  by_cases hl : Fin.last m ∈ S
  · obtain ⟨a, ha⟩ : ∃ a, S.card = a + 1 :=
      ⟨S.card - 1, by have := Finset.card_pos.2 ⟨_, hl⟩; omega⟩
    set e := finSumEquivOfFinset (s := S) ha (rfl : Sᶜ.card = _)
    have hme : ∀ x, e x ∈ S ↔ x.isLeft = true :=
      finSumEquivOfFinset_mem S ha (rfl : Sᶜ.card = _)
    have hmono : StrictMono fun i => e (.inl i) := fun x y h => by simpa [e] using h
    have hmono' : StrictMono fun i => e (.inr i) := fun x y h => by simpa [e] using h
    have hlast : e (.inl (Fin.last a)) = Fin.last m := by
      obtain ⟨x, hx⟩ := e.surjective (Fin.last m)
      rcases x with i | i
      · exact le_antisymm (Fin.le_last _) (hx ▸ hmono.monotone (Fin.le_last i))
      · exact absurd ((hme _).1 (hx ▸ hl)) (by simp)
    rw [forestTerm_eq n S e hmono hmono' hme,
      forestTerm_eq n (S.map ρ.toEmbedding)
        ((((finRotate (a + 1)).symm.sumCongr (Equiv.refl _)).trans e).trans ρ)
        (strictMono_rotate_last (fun j => e (.inl j)) hmono hlast)
        (strictMono_rotate (fun j => e (.inr j)) hmono' fun j h =>
          Sum.inr_ne_inl (e.injective (h.trans hlast.symm)))
        (fun x => (hmem _).trans ((hme _).trans (by rcases x with x | x <;> simp)))]
    rw [← mapLegsCls_trans _ ρ, ← mapLegsCls_trans _ e, ← unionCls_mapLegsCls_left,
      rotate_symm _ (treeOn_rotate _)]
  · obtain ⟨b, hb⟩ : ∃ b, Sᶜ.card = b + 1 :=
      ⟨Sᶜ.card - 1, by have := Finset.card_pos.2 ⟨_, Finset.mem_compl.2 hl⟩; omega⟩
    set e := finSumEquivOfFinset (s := S) (rfl : S.card = _) hb
    have hme : ∀ x, e x ∈ S ↔ x.isLeft = true :=
      finSumEquivOfFinset_mem S (rfl : S.card = _) hb
    have hmono : StrictMono fun i => e (.inl i) := fun x y h => by simpa [e] using h
    have hmono' : StrictMono fun i => e (.inr i) := fun x y h => by simpa [e] using h
    have hlast : e (.inr (Fin.last b)) = Fin.last m := by
      obtain ⟨x, hx⟩ := e.surjective (Fin.last m)
      rcases x with i | i
      · exact absurd (hx ▸ (hme _).2 rfl) hl
      · exact le_antisymm (Fin.le_last _) (hx ▸ hmono'.monotone (Fin.le_last i))
    rw [forestTerm_eq n S e hmono hmono' hme,
      forestTerm_eq n (S.map ρ.toEmbedding)
        ((((Equiv.refl _).sumCongr (finRotate (b + 1)).symm).trans e).trans ρ)
        (strictMono_rotate (fun j => e (.inl j)) hmono fun j h =>
          Sum.inl_ne_inr (e.injective (h.trans hlast.symm)))
        (strictMono_rotate_last (fun j => e (.inr j)) hmono' hlast)
        (fun x => (hmem _).trans ((hme _).trans (by rcases x with x | x <;> simp)))]
    rw [← mapLegsCls_trans _ ρ, ← mapLegsCls_trans _ e, ← unionCls_mapLegsCls, mapLegsCls_refl,
      rotate_symm _ (ih _)]

/-- The forests are invariant under rotation. -/
theorem forest_rotate : ∀ n m : ℕ, mapLegsCls R (finRotate m) (forest R n m) = forest R n m
  | n, 0 => by
    rw [show finRotate 0 = Equiv.refl (Fin 0) from Equiv.ext fun i => i.elim0]
    exact mapLegsCls_refl _
  | 0, m + 1 => map_zero _
  | n + 1, m + 1 => by
    rw [forest_succ, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.finsetCongr (finRotate (m + 1))) _ _ fun S => ?_)
    rw [Equiv.finsetCongr_apply, forestTerm_rotate n (forest_rotate n) S]
termination_by n => n

/-- A forest of `n` trees needs `2n` points. -/
theorem forest_eq_zero : ∀ {n m : ℕ}, m < 2 * n → forest R n m = 0
  | 0, _, h => absurd h (by omega)
  | n + 1, m, h => by
    rw [forest_succ]
    refine (congrArg _ (Finset.sum_eq_zero fun S _ => ?_)).trans (smul_zero _)
    rw [forestTerm, blockTerm]
    have hc := S.card_compl
    simp only [Fintype.card_fin] at hc
    rcases Nat.lt_or_ge S.card 2 with hS | hS
    · have : treeOn R S.card = 0 := by
        obtain h | h : S.card = 0 ∨ S.card = 1 := by omega
        all_goals
          generalize S.card = c at h ⊢
          subst h
          rfl
      rw [this, map_zero, LinearMap.zero_apply, map_zero]
    · have := S.card_le_univ
      simp only [Fintype.card_fin] at this
      rw [forest_eq_zero (n := n) (m := Sᶜ.card) (by omega), map_zero, map_zero]

end Canon.FiniteType.LMO
