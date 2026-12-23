/-
The relation between the discs on a path is a cycle.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Blocks

/-!
# The A∞ relation is a cycle

The boundary of the disc of a path is the sum of all discs of blocks that feed the disc of the path
that is left. We show that this sum is a cycle as soon as the relation holds on all shorter paths:
two disjoint blocks occur twice with opposite signs, and so do two nested blocks.

## Main results

* `StatementNotions.OpenModuli.Universal.d_relationSum`: the relation is a cycle.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {a b c e : List (L × L)}

theorem d_same (h : a = b) :
    ChainDGCategory.d _ _ (same h : (sequence a : ChainCategory S K d) ⟶ sequence b) = 0 :=
  d_strips (X := sequence a) (Y := sequence b) _

theorem same_mem (h : a = b) :
    (same h : (sequence a : ChainCategory S K d) ⟶ sequence b) ∈ homDeg _ _ 0 :=
  perm_mem _

theorem d_comp_closed {X Y Z : ChainCategory S K d} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : g ∈ homDeg Y Z 0)
    (hg' : ChainDGCategory.d Y Z g = 0) :
    ChainDGCategory.d X Z (f ≫ g) = ChainDGCategory.d X Y f ≫ g := by
  rw [d_comp _ hg, hg', Limits.comp_zero, zero_add, Int.negOnePow_zero, one_smul]

theorem d_closed_comp {X Y Z : ChainCategory S K d} {f : X ⟶ Y} (g : Y ⟶ Z)
    (hf : ChainDGCategory.d X Y f = 0) :
    ChainDGCategory.d X Z (f ≫ g) = f ≫ ChainDGCategory.d Y Z g := by
  induction g using DirectSum.Decomposition.inductionOn (homDeg Y Z) with
  | zero => simp
  | homogeneous g => rw [d_comp _ g.2, hf, Limits.zero_comp, smul_zero, add_zero]
  | add g g' h h' => rw [Preadditive.comp_add, map_add, h, h', map_add, Preadditive.comp_add]

theorem d_between (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    ChainDGCategory.d _ _ (between c f e) = between c (ChainDGCategory.d _ _ f) e := by
  have h : ∀ {a b : List (L × L)} (σ : IntervalPerm a b),
      ChainDGCategory.d _ _ (perm σ : (sequence a : ChainCategory S K d) ⟶ _) = 0 := fun σ =>
    d_strips (X := sequence _) (Y := sequence _) _
  rw [between, d_closed_comp _ (h _), d_comp_closed _ (perm_mem _) (h _), d_beside, between]

/-- Two blocks of a path that are composed one after the other: pairs of disjoint blocks cancel, as
do nested blocks in `F` and `G`. -/
theorem sum_blocks_eq_zero {M : Type*} [AddCommGroup M] (N : ℕ) (F G : ℕ → ℕ → ℕ → ℕ → M)
    (hF : ∀ r s r' s', ¬((r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N) ∧
      r' + s' < N + 1 - s ∧ 2 ≤ s' ∧ s' + 2 ≤ N + 1 - s) → F r s r' s' = 0)
    (hG : ∀ r s k l, ¬((r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N) ∧ k + l < s + 1 ∧ 2 ≤ l ∧ l + 2 ≤ s + 1) →
      G r s k l = 0)
    (hFF : ∀ r s r' s', r + s < N → 2 ≤ s → s + 2 ≤ N → r' + s' < N + 1 - s → 2 ≤ s' →
      s' + 2 ≤ N + 1 - s → r < r' → F r s r' s' + F (r' + s - 1) s' r s = 0)
    (hFG : ∀ r s r' s', r + s < N → 2 ≤ s → s + 2 ≤ N → r' + s' < N + 1 - s → 2 ≤ s' →
      s' + 2 ≤ N + 1 - s → r' ≤ r → r < r' + s' → F r s r' s' + G r' (s + s' - 1) (r - r') s = 0) :
    ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, ∑ r' ∈ Finset.range N, ∑ s' ∈ Finset.range N,
      (F r s r' s' + G r s r' s') = 0 := by
  let I := Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N
  have h : ∑ x ∈ I.disjSum I, Sum.elim (fun x : ℕ × ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x => G x.1 x.2.1 x.2.2.1 x.2.2.2) x = 0 := by
    classical
    let g : (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ) :=
      Sum.elim (fun (r, s, r', s') => if (r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N) ∧
          r' + s' < N + 1 - s ∧ 2 ≤ s' ∧ s' + 2 ≤ N + 1 - s then
          if r < r' then .inl (r' + s - 1, s', r, s) else
            if r < r' + s' then .inr (r', s + s' - 1, r - r', s) else .inl (r', s', r + 1 - s', s)
        else .inl (r, s, r', s'))
      fun (r, s, k, l) => if (r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N) ∧ k + l < s + 1 ∧ 2 ≤ l ∧ l + 2 ≤ s + 1
        then .inl (r + k, l, r, s + 1 - l) else .inr (r, s, k, l)
    refine Finset.sum_involution (fun a _ => g a) (fun a _ => ?_) (fun a _ ha => ?_)
      (fun a ha => ?_) (fun a _ => ?_)
    · rcases a with ⟨r, s, r', s'⟩ | ⟨r, s, k, l⟩
      · simp only [g, Sum.elim_inl]
        split_ifs with h₁ h₂ h₃
        · exact hFF r s r' s' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h₂
        · exact hFG r s r' s' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) h₃
        · have := hFF r' s' (r + 1 - s') s (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          rw [show r + 1 - s' + s' - 1 = r by omega, add_comm] at this
          exact this
        · simp [hF r s r' s' h₁]
      · simp only [g, Sum.elim_inr]
        split_ifs with h₁
        · have := hFG (r + k) l r (s + 1 - l) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [show l + (s + 1 - l) - 1 = s by omega, show r + k - r = k by omega, add_comm] at this
          exact this
        · simp [hG r s k l h₁]
    · rcases a with ⟨r, s, r', s'⟩ | ⟨r, s, k, l⟩
      · simp only [g, Sum.elim_inl] at ha ⊢
        split_ifs with h₁ h₂ h₃
        · simp; omega
        · simp
        · simp; omega
        · exact (ha (hF r s r' s' h₁)).elim
      · simp only [g, Sum.elim_inr] at ha ⊢
        split_ifs with h₁
        · simp
        · exact (ha (hG r s k l h₁)).elim
    · rcases a with ⟨r, s, r', s'⟩ | ⟨r, s, k, l⟩
      · simp only [g, Sum.elim_inl, I, Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_range]
          at ha ⊢
        split_ifs with h₁ h₂ h₃ <;> simp <;> omega
      · simp only [g, Sum.elim_inr, I, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_range]
          at ha ⊢
        split_ifs with h₁ <;> simp <;> omega
    · rcases a with ⟨r, s, r', s'⟩ | ⟨r, s, k, l⟩
      · simp only [g, Sum.elim_inl]
        split_ifs with h₁ h₂ h₃
        · simp only [Sum.elim_inl]
          rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
          simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, and_true]
          omega
        · simp only [Sum.elim_inr]
          rw [if_pos (by omega)]
          simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
          omega
        · simp only [Sum.elim_inl]
          rw [if_pos (by omega), if_pos (by omega)]
          simp only [Sum.inl.injEq, Prod.mk.injEq, and_true]
          omega
        · simp only [Sum.elim_inl]
          rw [if_neg h₁]
      · simp only [g, Sum.elim_inr]
        split_ifs with h₁
        · simp only [Sum.elim_inl]
          rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
          omega
        · simp only [Sum.elim_inr]
          rw [if_neg h₁]
  rw [Finset.sum_disjSum] at h
  simp only [Finset.sum_add_distrib]
  simpa [I, Finset.sum_product] using h

variable (disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target)

theorem map_relationSum {M : Type*} [AddCommGroup M] (P : List L) (hP : 3 ≤ P.length)
    (φ : ((sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
      sequence (Disc.mult P hP).target) →+ M) {N : ℕ} (hN : P.length ≤ N) :
    φ (relationSum disc P hP) = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
      if h : r + s < P.length ∧ 2 ≤ s ∧ s + 2 ≤ P.length then
        ((r : ℤ) + s * ((P.length : ℤ) - 1 - r - s)).negOnePow •
          φ (relationTerm disc P hP r s h.1 h.2.1 h.2.2)
      else 0 := by
  rw [relationSum, map_sum]
  refine (Finset.sum_congr rfl fun r _ => (map_sum φ _ _).trans (Finset.sum_subset
    (Finset.range_mono hN) fun s hs hs' => ?_)).trans ((Finset.sum_subset (Finset.range_mono hN)
      fun r hr hr' => Finset.sum_eq_zero fun s _ => ?_).trans
        (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_))
  · rw [dif_neg (by rw [Finset.mem_range] at hs'; omega), map_zero]
  · rw [dif_neg (by rw [Finset.mem_range] at hr'; omega), map_zero]
  · split_ifs with h
    · rw [map_zsmul, Units.smul_def]
    · exact map_zero φ

/-- What follows the operation on a block, as a function of the disc that is left. -/
def afterBlock (P : List L) (hP : 3 ≤ P.length) (r s : ℕ) (h : r + s < P.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ P.length) :
    ((sequence (Disc.mult (outer P r s) (length_outer P r s h hs')).source :
        ChainCategory S K d) ⟶
          sequence (Disc.mult (outer P r s) (length_outer P r s h hs')).target) →+
      ((sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
        sequence (Disc.mult P hP).target) :=
  (Preadditive.leftComp _ (blockMap disc P r s h hs)).comp
    (Preadditive.rightComp _ (same (span_outer P r s h _ _)))

/-- What precedes the disc that is left, as a function of the operation on the block. -/
def beforeOuter (P : List L) (hP : 3 ≤ P.length) (r s : ℕ) (h : r + s < P.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ P.length) :
    ((sequence (Disc.mult (block P r s) (length_block P r s h hs)).source :
      ChainCategory S K d) ⟶ sequence (Disc.mult (block P r s) (length_block P r s h hs)).target) →+
      ((sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
        sequence (Disc.mult P hP).target) :=
  ((Preadditive.leftComp _ (same (arcs_eq_block P r s h))).comp
    (Preadditive.rightComp _ (same (arcs_outer P r s h) ≫
      disc (.mult (outer P r s) (length_outer P r s h hs')) ≫ same (span_outer P r s h _ _)))).comp
    (AddMonoidHom.mk' (fun f => between (arcs (P.take (r + 1))) f (arcs (P.drop (r + s))))
      between_add)

variable {disc} (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d))

include hdisc in
theorem d_relationTerm (P : List L) (hP : 3 ≤ P.length) (r s : ℕ) (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) :
    ChainDGCategory.d _ _ (relationTerm disc P hP r s h hs hs') =
      afterBlock disc P hP r s h hs hs' (ChainDGCategory.d _ _
        (disc (.mult (outer P r s) (length_outer P r s h hs')))) +
      ((P.length : ℤ) - s - 2).negOnePow • beforeOuter disc P hP r s h hs hs'
        (ChainDGCategory.d _ _ (disc (.mult (block P r s) (length_block P r s h hs)))) := by
  let D := disc (.mult (outer P r s) (length_outer P r s h hs'))
  have hD : D ∈ homDeg _ _ ((P.length : ℤ) - s - 2) := by
    have := hdisc (.mult (outer P r s) (length_outer P r s h hs'))
    rwa [Disc.deg, length_outer_eq P h (by omega), show ((P.length + 1 - s : ℕ) : ℤ) - 3 =
      P.length - s - 2 by omega] at this
  let B := between (arcs (P.take (r + 1))) (disc (.mult (block P r s) (length_block P r s h hs)))
    (arcs (P.drop (r + s)))
  let e₀ := arcs_eq_block P r s h
  let e := arcs_outer P r s h
  have e₁ := span_outer P r s h (List.ne_nil_of_length_pos (by
    have := length_outer P r s h hs'; omega)) (List.ne_nil_of_length_pos (by omega))
  have hg : same e ≫ D ≫ same e₁ ∈ homDeg _ _ ((P.length : ℤ) - s - 2) := by
    have := comp_mem (same_mem e) (comp_mem hD (same_mem e₁))
    rwa [add_zero, zero_add] at this
  have dg : ChainDGCategory.d _ _ (same e ≫ D ≫ same e₁) =
      same e ≫ ChainDGCategory.d _ _ D ≫ same e₁ :=
    (d_closed_comp _ (d_same _)).trans (congrArg (same e ≫ ·)
      (d_comp_closed D (same_mem e₁) (d_same e₁)))
  refine (d_closed_comp (B ≫ same e ≫ D ≫ same e₁) (d_same e₀)).trans ((congrArg (same e₀ ≫ ·)
    ((d_comp B hg).trans (congrArg₂ (fun x y => B ≫ x + ((P.length : ℤ) - s - 2).negOnePow •
      (y ≫ same e ≫ D ≫ same e₁)) dg (d_between _)))).trans ?_)
  refine (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact ((Category.assoc _ _ _).trans (congrArg (same e₀ ≫ ·) (Category.assoc _ _ _))).symm
  · exact Preadditive.comp_zsmul _ _ _

variable (disc) in
theorem agree_afterBlock (P : List L) (hP : 3 ≤ P.length) {r s r' s' : ℕ} (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) (h' : r' + s' < (outer P r s).length) (h₁ : 2 ≤ s')
    (h₂ : s' + 2 ≤ (outer P r s).length) :
    Agree (afterBlock disc P hP r s h hs hs' (relationTerm disc (outer P r s)
        (length_outer P r s h hs') r' s' h' h₁ h₂))
      ((blockMap disc P r s h hs ≫ blockMap disc (outer P r s) r' s' h' h₁) ≫
        disc (.mult (outer (outer P r s) r' s') (length_outer _ r' s' h' h₂))) := by
  refine Agree.trans (Agree.comp (Agree.refl _) ((agree_comp_same _ _).trans (Agree.of_eq
    (relationTerm_eq disc (outer P r s) _ r' s' h' h₁ h₂)))) ?_
  refine Agree.trans (Agree.of_eq (Category.assoc _ _ _).symm) ?_
  exact (Agree.refl _).comp (agree_comp_same _ _)

include hdisc in
theorem afterBlock_exchange (P : List L) (hP : 3 ≤ P.length) {r s r' s' q : ℕ}
    (h : r + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (h' : r' + s' < (outer P r s).length) (h₁ : 2 ≤ s') (h₂ : s' + 2 ≤ (outer P r s).length)
    (hr : r < r') (hq : r' + s = q + 1) (h₃ : q + s' < P.length) (h₄ : s' + 2 ≤ P.length)
    (h₅ : r + s < (outer P q s').length) (h₆ : s + 2 ≤ (outer P q s').length) :
    afterBlock disc P hP r s h hs hs' (relationTerm disc (outer P r s) (length_outer P r s h hs')
        r' s' h' h₁ h₂) = ((s : ℤ) * s').negOnePow • afterBlock disc P hP q s' h₃ h₁ h₄
      (relationTerm disc (outer P q s') (length_outer P q s' h₃ h₄) r s h₅ hs h₆) := by
  refine Agree.eq ((agree_afterBlock disc P hP h hs hs' h' h₁ h₂).trans (Agree.trans ?_
    ((agree_afterBlock disc P hP h₃ h₁ h₄ h₅ hs h₆).smul _).symm))
  refine ((blockMap_exchange hdisc P h hs hr hq h' h₁ h₃ h₅).comp (agree_mult disc ?_ _
    (length_outer _ r s h₅ h₆))).trans (Agree.of_eq ?_)
  · exact outer_outer P h hs hr hq h' h₁
  · exact Preadditive.zsmul_comp _ _ _

theorem beforeOuter_nest (P : List L) (hP : 3 ≤ P.length) {r s k l t : ℕ} (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) (hk : k + l < (block P r s).length) (hl : 2 ≤ l)
    (hl' : l + 2 ≤ (block P r s).length) (h₁ : (r + k) + l < P.length) (h₂ : l + 2 ≤ P.length)
    (ht : t + l = s + 1) (h₃ : r + t < (outer P (r + k) l).length) (ht' : 2 ≤ t)
    (h₄ : t + 2 ≤ (outer P (r + k) l).length) :
    beforeOuter disc P hP r s h hs hs' (relationTerm disc (block P r s) (length_block P r s h hs)
        k l hk hl hl') =
      afterBlock disc P hP (r + k) l h₁ hl h₂ (relationTerm disc (outer P (r + k) l)
        (length_outer P (r + k) l h₁ h₂) r t h₃ ht' h₄) := by
  refine Agree.eq (Agree.trans ?_ (agree_afterBlock disc P hP h₁ hl h₂ h₃ ht' h₄).symm)
  refine (agree_same_comp _ _).trans ((blockMap_nest P h hs hk hl hl' h₁ ht h₃ ht').comp
    ((agree_same_comp _ _).trans ((agree_comp_same _ _).trans (agree_mult disc ?_ _ _))))
  exact (outer_nest P h hs (by rwa [length_block_eq P h] at hk) hl ht ht').symm

theorem negOnePow_smul_add_smul {M : Type*} [AddCommGroup M] {a b : ℤ} (h : Even (a - b + 1))
    (x : M) : a.negOnePow • x + b.negOnePow • x = 0 := by
  rw [(Int.negOnePow_eq_iff a (b + 1)).2 (by
    rw [show a - (b + 1) = a - b + 1 - 2 by ring]
    exact h.sub even_two), Int.negOnePow_succ, Units.smul_def, Units.smul_def, Units.val_neg,
    neg_smul, neg_add_cancel]

include hdisc in
/-- **The A∞ relation on a path is a cycle** if it holds on all shorter paths. -/
theorem d_relationSum (P : List L) (hP : 3 ≤ P.length) (hd : ∀ (Q : List L) (hQ : 3 ≤ Q.length),
    Q.length < P.length → ChainDGCategory.d _ _ (disc (.mult Q hQ)) = -relationSum disc Q hQ) :
    ChainDGCategory.d _ _ (relationSum disc P hP) = 0 := by
  let N := P.length
  let ε (n r s : ℕ) : ℤˣ := ((r : ℤ) + s * ((n : ℤ) - 1 - r - s)).negOnePow
  let F (r s r' s' : ℕ) : (sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
      sequence (Disc.mult P hP).target :=
    if h : r + s < P.length ∧ 2 ≤ s ∧ s + 2 ≤ P.length then
      if h' : r' + s' < (outer P r s).length ∧ 2 ≤ s' ∧ s' + 2 ≤ (outer P r s).length then
        ε P.length r s • ε (outer P r s).length r' s' • afterBlock disc P hP r s h.1 h.2.1 h.2.2
          (relationTerm disc (outer P r s) (length_outer P r s h.1 h.2.2) r' s' h'.1 h'.2.1 h'.2.2)
      else 0
    else 0
  let G (r s k l : ℕ) : (sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
      sequence (Disc.mult P hP).target :=
    if h : r + s < P.length ∧ 2 ≤ s ∧ s + 2 ≤ P.length then
      if h' : k + l < (block P r s).length ∧ 2 ≤ l ∧ l + 2 ≤ (block P r s).length then
        ε P.length r s • ((P.length : ℤ) - s - 2).negOnePow • ε (block P r s).length k l •
          beforeOuter disc P hP r s h.1 h.2.1 h.2.2
            (relationTerm disc (block P r s) (length_block P r s h.1 h.2.1) k l h'.1 h'.2.1 h'.2.2)
      else 0
    else 0
  have key := sum_blocks_eq_zero P.length F G (fun r s r' s' h => ?_) (fun r s k l h => ?_)
    (fun r s r' s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_) (fun r s r' s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_)
  · refine (map_relationSum disc P hP (ChainDGCategory.d _ _).toAddMonoidHom le_rfl).trans
      (Eq.trans ?_ ((congrArg Neg.neg key).trans neg_zero))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · have e₁ := length_outer_eq P h.1 (by omega)
      have e₂ := length_block_eq P h.1
      refine (congrArg (_ • ·) ((d_relationTerm hdisc P hP r s h.1 h.2.1 h.2.2).trans (congrArg₂
        (fun x y => afterBlock disc P hP r s h.1 h.2.1 h.2.2 x +
          ((P.length : ℤ) - s - 2).negOnePow • beforeOuter disc P hP r s h.1 h.2.1 h.2.2 y)
            (hd (outer P r s) _ (by omega)) (hd (block P r s) _ (by omega))))).trans ?_
      rw [map_neg, map_neg, map_relationSum disc _ _ (afterBlock disc P hP r s h.1 h.2.1 h.2.2)
        (N := P.length) (by omega), map_relationSum disc _ _
          (beforeOuter disc P hP r s h.1 h.2.1 h.2.2) (N := P.length) (by omega)]
      simp only [Finset.sum_add_distrib]
      rw [smul_add, smul_neg, smul_neg, smul_neg, neg_add]
      refine congrArg₂ (fun x y => -x + -y) ?_ ?_
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        simp only [F]
        rw [dif_pos h]
        split_ifs
        · rfl
        · exact smul_zero _
      · rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [G]
        rw [dif_pos h]
        split_ifs
        · rfl
        · rw [smul_zero, smul_zero]
    · refine (neg_eq_zero.2 (Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun s' _ => ?_)).symm
      simp only [F, G, dif_neg h, add_zero]
  · simp only [F]
    split_ifs with h₁ h₂
    · rw [length_outer_eq P h₁.1 (by omega)] at h₂
      exact (h ⟨h₁, h₂⟩).elim
    · rfl
    · rfl
  · simp only [G]
    split_ifs with h₁ h₂
    · rw [length_block_eq P h₁.1] at h₂
      exact (h ⟨h₁, h₂⟩).elim
    · rfl
    · rfl
  · have e₁ := length_outer_eq P h₁ (by omega)
    have e₂ := length_outer_eq P (r := r' + s - 1) (s := s') (by omega) (by omega)
    simp only [F]
    rw [dif_pos ⟨h₁, h₂, h₃⟩, dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
      afterBlock_exchange hdisc P hP h₁ h₂ h₃ (by omega) h₅ (by omega) h₇ (q := r' + s - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega), smul_smul, smul_smul, smul_smul]
    simp only [ε, e₁, e₂, ← Int.negOnePow_add]
    refine negOnePow_smul_add_smul ⟨(s : ℤ) * s' - s + 1, ?_⟩ _
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₇
    rw [Nat.add_sub_cancel_left]
    have e₁ := length_outer_eq P h₁ (by omega)
    have e₂ := length_block_eq P (r := r') (s := s + s' - 1) (by omega)
    simp only [F, G]
    rw [dif_pos ⟨h₁, h₂, h₃⟩, dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
      beforeOuter_nest P hP _ _ _ _ _ _ h₁ h₃ (t := s') (by omega) (by omega) h₅ (by omega),
      smul_smul, smul_smul, smul_smul]
    simp only [ε, e₁, e₂, ← Int.negOnePow_add]
    refine negOnePow_smul_add_smul ⟨1, ?_⟩ _
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

end StatementNotions.OpenModuli.Universal

end
